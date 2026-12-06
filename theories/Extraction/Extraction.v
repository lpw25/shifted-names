(** * Extraction settings for the library

    Import this file before extracting code that uses the library.

    - Numbers ([nat]) become Zarith integers, and so do extension witnesses
      ([ext]): a witness is extracted as the number of binders it stands
      for, so going under a binder is [succ] and [ext_depth] is the
      identity.
    - Strings become OCaml strings, and trie keys are computed from them
      without building intermediate lists.
    - The realizers below are trusted (unverified) OCaml code, in the same
      way as the stdlib's [ExtrOcamlNatBigInt]; each one computes exactly
      the Rocq function it replaces. *)

From Stdlib Require Extraction.
From Stdlib Require Import PArith Arith ExtrOcamlBasic ExtrOcamlNatBigInt ExtrOcamlNativeString.
From ShiftedNames.Core Require Import Label Syntax Lookup Single SingleLaws SingleSubst.

(** Matching on a [nat] tests for zero by physical equality: Zarith
    represents every integer that fits in an OCaml [int] as that [int], so
    zero is always [Big_int_Z.zero_big_int] itself. ([ExtrOcamlNatBigInt]
    tests its sign, a C call at every match.) *)
Extract Inductive nat => "Big_int_Z.big_int"
  [ "Big_int_Z.zero_big_int" "Big_int_Z.succ_big_int" ]
  "(fun fO fS n -> if n == Big_int_Z.zero_big_int then fO () else fS (Big_int_Z.pred_big_int n))".

(** Comparisons on [nat] that [ExtrOcamlNatBigInt] does not cover. *)
Extract Inlined Constant Nat.ltb => "Big_int_Z.lt_big_int".
Extract Inlined Constant Nat.leb => "Big_int_Z.le_big_int".
Extract Inlined Constant Compare_dec.lt_dec => "Big_int_Z.lt_big_int".

(** Halving, used for the sizes of skew-binary trees, and [min]. *)
Extract Inlined Constant Init.Nat.div2 => "(fun n -> Big_int_Z.shift_right_big_int n 1)".
Extract Inlined Constant PeanoNat.Nat.div2 => "(fun n -> Big_int_Z.shift_right_big_int n 1)".
Extract Inlined Constant Init.Nat.min => "Big_int_Z.min_big_int".
Extract Inlined Constant PeanoNat.Nat.min => "Big_int_Z.min_big_int".

(** Extension witnesses are their depth. *)
Extraction Implicit ext_under [K L].
Extract Inductive ext => "Big_int_Z.big_int"
  [ "Big_int_Z.zero_big_int" "Big_int_Z.succ_big_int" ]
  "(fun fO fS n -> if n == Big_int_Z.zero_big_int then fO () else fS (Big_int_Z.pred_big_int n))".
Extraction Implicit ext_depth [N M K L].
Extraction Implicit ext_shift [N M K L].
Extraction Implicit ext_unshift [N M K L].
Extraction Implicit ext_app [N M K L K' L'].
Extraction Implicit ext_mid [N P K L].
Extraction Implicit ext_left [N P K L].
Extraction Implicit ext_right [N P K L].
Extract Inlined Constant ext_depth => "(fun e -> e)".

(** Trie keys of labels, without going through character lists: the same
    bits as [string_key], last character innermost, bit 7 first.  The
    operations ask for the same labels' keys over and over, so the last
    keys are kept in a small direct-mapped cache (bounded, so a program
    making many fresh names does not keep them all; its initial entries,
    [""] with key [XH], are right). *)
Extract Constant string_key =>
  "(let ks = Array.make 1024 """" and vs = Array.make 1024 XH in
    fun s -> let h = Hashtbl.hash s land 1023 in
     if String.equal ks.(h) s then vs.(h) else begin
     let p = ref XH in
     for i = String.length s - 1 downto 0 do
       let c = Char.code s.[i] in
       for b = 7 downto 0 do
         p := (if (c lsr b) land 1 = 1 then XI !p else XO !p)
       done
     done; ks.(h) <- s; vs.(h) <- !p; !p end)".

(** Decoding a key back to its label ([key_label]), reading eight bits per
    character into a buffer instead of through bit lists. *)
Extract Constant key_label =>
  "(fun k -> match k with
     | XH -> Some None
     | XI _ -> None
     | XO q ->
       let buf = Buffer.create 16 in
       let rec go p c i = match p with
         | XH -> if i = 0 then Some (Some (Buffer.contents buf)) else None
         | XO q -> step q c i
         | XI q -> step q (c lor (1 lsl i)) i
       and step q c i =
         if i = 7 then (Buffer.add_char buf (Char.chr c); go q 0 0)
         else go q c (i + 1) in
       go q 0 0)".

(** The lookups' section variables [k0 t0 B0] / [i0 s0 B0] only appear in
    the types of their location proofs. *)
Extraction Implicit aget_with' [k0 t0 B0].
Extraction Implicit ktnth_with' [i0 s0 B0].
Extraction Implicit spnth_with' [i0 s0 B0].
Extraction Implicit knth_with' [i0 s0 B0].

(** The one-sort core: a step's scopes only type it; a shift keeps what
    it shifts by. *)
Extraction Implicit act [B M K L].
Extraction Implicit pas [B M K].
Extraction Implicit shf [K L].
Extraction Implicit shf_var [K L].
Extraction Implicit sc_under [m B M K L].
Extraction Implicit csel [md B0 M0 K0 L0].
Extraction Implicit sc_depth [md B M K L].

(** Vectors of scopes and steps, by their length: a vector of length 0 is
    [tt] (OCaml's [()], an immediate) and a longer one a pair (a block),
    so the length is read from the vector, not computed and passed (it is
    a count of a family's sorts, [cnt mask n]). The position is kept. *)
Extraction Implicit Single.get [n].
Extract Constant Single.get =>
  "(fun p v -> let rec go p v =
       if Obj.is_int (Obj.repr v) then Big_int_Z.zero_big_int
       else let (a, w) = Obj.magic v in
         if p == Big_int_Z.zero_big_int then a else go (Big_int_Z.pred_big_int p) w in
     go p v)".
Extraction Implicit upd [n].
Extract Constant upd =>
  "(fun p k v -> let rec go p v =
       if Obj.is_int (Obj.repr v) then v
       else let (a, w) = Obj.magic v in
         if p == Big_int_Z.zero_big_int then Obj.magic (k, w)
         else Obj.magic (a, go (Big_int_Z.pred_big_int p) w) in
     go p v)".
Extraction Implicit const_val [m].
Extract Constant const_val => "(fun _ -> Obj.magic ())".

(** A step's shifts and choices as polymorphic variants, so that the
    realizers below can build and read them. *)
Extract Inductive sc =>
  "[ `Act of Big_int_Z.big_int | `Pas of Big_int_Z.big_int
   | `Shf of Big_int_Z.big_int * Big_int_Z.big_int * Big_int_Z.big_int ]"
  [ "`Act" "`Pas" "`Shf" ].
Extract Inductive choice => "[ `Is_act | `Is_ren of (rvar -> rvar) ]" [ "`Is_act" "`Is_ren" ].

(** A step's vector of shifts, by its length as above; at the position,
    [sc_under], [csel] and [sc_depth] (with [shf_var]) written out. *)
Extraction Implicit under [S0 n B M K L].
Extract Constant under =>
  "(fun t x -> let rec go t x =
       if Obj.is_int (Obj.repr x) then x
       else let (c, w) = Obj.magic x in
         if t == Big_int_Z.zero_big_int then
           Obj.magic ((match c with
             | `Act e -> `Act (Big_int_Z.succ_big_int e)
             | `Pas e -> `Pas (Big_int_Z.succ_big_int e)
             | `Shf (b, m, e) -> `Shf (b, m, Big_int_Z.succ_big_int e)), w)
         else Obj.magic (c, go (Big_int_Z.pred_big_int t) w) in
     go t x)".
Extraction Implicit dsel [n S0 B M K L].
Extract Constant dsel =>
  "(fun i x -> let rec go i x =
       if Obj.is_int (Obj.repr x) then `Is_ren (fun v -> v)
       else let (c, w) = Obj.magic x in
         if i == Big_int_Z.zero_big_int then
           (match c with
            | `Act _ -> `Is_act
            | `Pas _ -> `Is_ren (fun v -> v)
            | `Shf (b, m, e) ->
                let d = Big_int_Z.max_big_int Big_int_Z.zero_big_int (Big_int_Z.sub_big_int m b) in
                `Is_ren (fun (v : rvar) -> match v.v_label with
                  | Some _ -> v
                  | None -> if Big_int_Z.lt_big_int v.v_index e then v
                            else { v_label = None; v_index = Big_int_Z.add_big_int d v.v_index }))
         else go (Big_int_Z.pred_big_int i) w in
     go i x)".
Extraction Implicit dsc_depth [m S0 B M K L].
Extract Constant dsc_depth =>
  "(fun p x -> let rec go p x =
       if Obj.is_int (Obj.repr x) then Big_int_Z.zero_big_int
       else let (c, w) = Obj.magic x in
         if p == Big_int_Z.zero_big_int then
           (match c with `Act e | `Pas e | `Shf (_, _, e) -> e)
         else go (Big_int_Z.pred_big_int p) w in
     go p x)".
