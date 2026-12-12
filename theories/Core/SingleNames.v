(** * [names] on the one-sort core

    A substitution, as the user writes it, is a family's function along
    [gsub sig gi Ht Bi cs kl a G KG]: the sort [gi]'s substitution by the
    adjustment [a], whose payloads are at the scopes [Bi], on the family
    [G] at the scopes [KG].  What [cbn] leaves of one is the function
    pushed through the term's constructors: under binders, along [up]s of
    it, or along the record [up] and [on] compute to; at a variable of
    [gi], the adjustment's morphism.  [names]'s normaliser reads them
    through this file's reader ([read_sub]), in its own traversal, each
    with the proof it needs; nothing is written in the goal first:
    1. the descents emptied: a substitution along binders (as [up]s, the
       record [on] computes to, or the morphism at a variable) is the one
       at the root, [a] lifted past the sort's own binders and its
       payloads weakened past the others' ([asub_liftn], [asub_empty]),
       the weakening shown as the other sorts' substitutions by
       [⟦ \ · as _ ⟧] ([wkp_shift1], [wkp_comp]); at the root, by
       conversion;
    2. a stack of substitutions of several sorts sorted: one of another
       sort outside one, pushed inside when its payloads have no variable
       of the inner one's sort
       ([asub_commute], [bmap_asub]);
    3. the substitutions at the root as nodes of the laws of
       [SingleNamesLaws], by conversion;
    4. a sort's variable at a function on variables
       ([tv K (vshift_free x w)], [vshift_bound], [rn_var]) as
       the substitution it is, by the function's lemma ([var_laws]);
    and after, ([post]) the nodes as the user's substitutions again.  The
    laws are read off the user's instances: the syntax's, [Lawful S]
    of its definition [S := Syn sig ks cs], off a sort's [Subst] instance, and a family's that is no sort's
    own off its [SubstOn] instance. *)

From Stdlib Require Import PArith NArith Arith Lia List StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax Names GPMap Trie Counts Based Skew ATrie Repr Point Deep Normalise HShow Braun HShowB Laws
  Single SingleLaws SingleSubst SingleSubstLaws SingleComp SingleWeak SingleCommute SingleNamesLaws SingleEmpty RenamingBase.
From ShiftedNames.Core Require Context CtxNorm Chain.
From Ltac2 Require Import Ltac2 RedFlags.
Set Default Proof Mode "Classic".
Import ListNotations.

(** [cbn] leaves adjustments as written: it would unfold their builders
    at every copy of an adjustment (one at each variable a substitution
    reaches) only to fold them back. *)
Arguments identity : simpl never.
(** [cbn] stops at a variable's substitution, the morphism [amorph] of
    the adjustment: evaluating it on a composite adjustment only to give
    up would cost the size of the adjustment at each variable; likewise
    its descent at the root, [top_step], which [cbn] cannot make a
    constructor of. *)
Arguments amorph : simpl never.
Arguments top_step : simpl never.
(** At a variable, [cbn] stops at the user's [at_var] (its [var_at]):
    computing which sorts a substitution acts on, through the descent's
    types, would cost [cbn] milliseconds at each variable.  [names] puts
    it back as the user's function on the variable, by conversion; for
    that conversion, the user's function is unfolded before [var_at]
    (which, unfolded first, has the same cost). *)
Arguments var_at : simpl never.
(** [on] on a family inside stops at [kl (narrow f) A] rather than the
    record it computes to. *)
Arguments narrow : simpl never.
#[global] Strategy 100 [var_at].
Arguments compose : simpl never.
Arguments out_bound : simpl never.
Arguments out_free : simpl never.
Arguments in_bound : simpl never.
Arguments in_free : simpl never.
Arguments in_look_free : simpl never.
Arguments in_look_bound : simpl never.
Arguments cform_id : simpl never.
Arguments cform : simpl never.
Arguments cnil : simpl never.
Arguments cent : simpl never.
Arguments cbnd : simpl never.
Arguments csub : simpl never.
Arguments csubb : simpl never.
Arguments csuba : simpl never.
Arguments csubba : simpl never.
Arguments cren : simpl never.
Arguments crenb : simpl never.

(** ** A syntax and its laws

    [Syn sig ks cs]: the families [sig] with the Kleisli functions [ks]
    and the variable constructors [cs] (each a tuple, in the sorts'
    order), defined once by the user as a constant
    ([Definition sysF := Syn sysF_sig (kl_ty, kl_tm) (@tyvar, @tmvar)]).
    Terms name the tuples through it ([sy_ks sysF], [sy_cs sysF]), not
    written out: they are then typed once, with the constant, and not
    at each copy, by the kernel or by [names].  [cbn] leaves [sy_cs]
    alone (nothing it computes takes a constructor from it), so that
    what it leaves of a substitution names the constructors; [sy_ks] it
    reduces, to reach the user's function. *)
Record syn {n} (sig : list (fam n)) : Type := Syn { sy_ks : klts sig sig; sy_cs : ctors sig 0 }.
Arguments Syn {n} sig sy_ks sy_cs.
Arguments sy_ks {n sig} _.
Arguments sy_cs {n sig} _ : simpl never.

(** [Laws sig ks cs]: the families [sig] with the functions [ks] and the
    constructors [cs] have the laws. *)
Record Laws {n} (sig : list (fam n)) (ks : klts sig sig) (cs : ctors sig 0) : Prop := {
  lawful_all : kl_all sig ks cs;
  lawful_vars : kl_vars sig ks cs }.

(** [Lawful S]: the syntax [S]'s laws, proved once ([lawful]) as a
    lemma ([sysF_laws : Lawful sysF]) and given to the builders of its
    substitutions' instances. *)
Definition Lawful {n} {sig : list (fam n)} (S : syn sig) : Prop := Laws sig (sy_ks S) (sy_cs S).

(** ** A sort's substitution, declared

    [lawful_subst_ H gi Ht Bo] is the substitution of sort [gi] of the
    syntax with laws [H], on its own family at the other sorts' scopes
    [Bo] (sort [gi]'s entry is not read): what the user's
    [Instance tm_subst : Subst tm _ := lawful_subst lam_laws]
    is. *)
Definition lawful_subst_ {n} {sig : list (fam n)} {ks cs} (H : Laws sig ks cs) (gi : nat)
    (Ht : Is_true_s (nthb gi (f_mask (fnth sig gi)))) (Bo : vec n)
  : Subst (pterm sig gi Bo) (@SingleNamesLaws.tv n sig gi Ht Bo cs) :=
  {| subst := @SingleNamesLaws.lsub n sig gi Ht Bo cs ks;
     NamesLaws.subst_law := @SingleNamesLaws.subst_law n sig gi Ht Bo cs ks (@lawful_all n sig ks cs H) (@lawful_vars n sig ks cs H) |}.


(** [lawful_subst_on_ H gi Ht Bi HG KG] is sort [gi]'s substitution (at
    its other sorts' scopes [Bi]) acting on the family [G] whose
    function's laws are [HG], at [G]'s other scopes [KG] (the entry of
    sort [gi] is not read): what the user's
    [Instance tm_tysubst N : SubstOn ty (fun K => tm K N) := lawful_subst_on sysF_laws]
    is. *)
Definition lawful_subst_on_ {n} {sig : list (fam n)} {ks cs} (H : Laws sig ks cs) (gi : nat)
    (Ht : Is_true_s (nthb gi (f_mask (fnth sig gi)))) (Bi : vec (cnt (f_mask (fnth sig gi)) n))
    {G : fam n} {kG : klt sig G} (HG : kl_laws sig ks cs G kG) (KG : vec (cnt (f_mask G) n))
  : @NamesLaws.SubstOn (pterm sig gi (ext_vec (f_mask (fnth sig gi)) n Bi (SingleLaws.zeros n))) _
      (lawful_subst_ H gi Ht (ext_vec (f_mask (fnth sig gi)) n Bi (SingleLaws.zeros n)))
      (fun k => f_fam G @ restr (f_mask G) n
                  (upd n gi k (ext_vec (f_mask (fnth sig gi)) n Bi (ext_vec (f_mask G) n KG (SingleLaws.zeros n))))) :=
  @Build_SubstOn _ _ (lawful_subst_ H gi Ht (ext_vec (f_mask (fnth sig gi)) n Bi (SingleLaws.zeros n))) _
    (@gfsub n sig gi Ht Bi cs ks G kG KG)
    (@gfam_law n sig gi Ht Bi cs ks (@lawful_all n sig ks cs H) (@lawful_vars n sig ks cs H) G kG HG KG).

Lemma neq_eqb a b : Nat.eqb a b = false -> a <> b.
Proof. intros H E; subst; rewrite Nat.eqb_refl in H; discriminate. Qed.

(** The payloads' families are in [fam]'s universe: the constraints
    the lemmas [names] uses on them need, once. *)
Definition univ_pterm {n} (sig : list (fam n)) gi (B B' : vec n) :=
  (@pmap_ext (pterm sig gi B) (pterm sig gi B'), @pmap (pterm sig gi B) (pterm sig gi B'),
   @pmapf (pterm sig gi B) (pterm sig gi B'), @g_pmap_def (pterm sig gi B) (pterm sig gi B'),
   @pmap_pmap (pterm sig gi B) (pterm sig gi B) (pterm sig gi B'),
   @cons_eq (radj {K & pterm sig gi B K})).

(** The side conditions of the commuting law, when [a]'s payloads are
    at [b]'s scope ([get n gj B = N]) and [b]'s payloads at [a]'s. *)
Section CommSide.
Context {n : nat} (gj : nat) (B : vec n) {N : nat} (HN : get n gj B = N).

Lemma comm_hn : N <= get n gj B.
Proof. lia. Qed.

Lemma comm_hj M : Nat.ltb gj n = true -> get n gj (upd n gj M B) = get n gj B - N + M.
Proof. intros H; rewrite get_upd, Nat.eqb_refl, H; lia. Qed.

End CommSide.

Lemma comm_hnd {n} gj (B : vec n) d N : get n gj B = d + N -> N <= get n gj B.
Proof. lia. Qed.

Lemma comm_hjd {n} gj (B : vec n) d N M : get n gj B = d + N -> Nat.ltb gj n = true -> get n gj (upd n gj (d + M) B) = get n gj B - N + M.
Proof. intros E H; rewrite get_upd, Nat.eqb_refl, H; lia. Qed.

Lemma comm_hle {n} gj M (B : vec n) : forall o, o <> gj -> get n o B <= get n o (upd n gj M B).
Proof. intros o H; rewrite get_upd; apply Nat.eqb_neq in H; rewrite H; lia. Qed.

Lemma comm_same {n} gj M (B : vec n) : forall o, o <> gj -> get n o (upd n gj M B) = get n o B.
Proof. intros o H; rewrite get_upd; apply Nat.eqb_neq in H; rewrite H; reflexivity. Qed.

Lemma comm_hbb {n} tj gj (B : vec n) :
  forall o, nthb o tj = true -> o <> gj -> get n o (ext_vec tj n (restr tj n (upd n gj 0 B)) (zeros n)) <= get n o B.
Proof.
  intros o H1 H2; rewrite get_ext_vec, H1, get_restr by exact H1.
  rewrite get_upd; apply Nat.eqb_neq in H2; rewrite H2; lia.
Qed.

(** The laws of a syntax: each sort's function's (proved, or in the
    context), and the variables'. *)
Ltac kleisli_all :=
  let rec go :=
    first [ let o := fresh "o" in let Ho := fresh "Ho" in intros o Ho; exfalso; cbn in Ho; lia
          | let o := fresh "o" in let Ho := fresh "Ho" in
            intros [|o] Ho; [first [assumption | kleisli_laws] | apply PeanoNat.Nat.succ_lt_mono in Ho; revert o Ho; go] ] in
  let o := fresh "o" in let Ho := fresh "Ho" in intros o Ho; cbn in Ho; revert o Ho; go.

Ltac lawful0 := constructor; [kleisli_all | kleisli_vars].

(** ** Reading terms *)

(** Globals read often, by reference (no elaboration). *)
Ltac2 c_pair () := Env.instantiate reference:(pair).
Ltac2 c_tt () := Env.instantiate reference:(tt).
Ltac2 c_O () := Env.instantiate reference:(O).
Ltac2 c_S () := Env.instantiate reference:(S).
Ltac2 c_cons () := Env.instantiate reference:(cons).
Ltac2 c_nil () := Env.instantiate reference:(nil).
Ltac2 c_true () := Env.instantiate reference:(true).
Ltac2 c_nat () := Env.instantiate reference:(nat).
Ltac2 c_vec () := Env.instantiate reference:(vec).
Ltac2 c_fam () := Env.instantiate reference:(Fam).
Ltac2 c_fnth () := Env.instantiate reference:(fnth).
Ltac2 c_Syn () := Env.instantiate reference:(Syn).
Ltac2 c_sy_ks () := Env.instantiate reference:(sy_ks).
Ltac2 c_sy_cs () := Env.instantiate reference:(sy_cs).

(** A syntax's constant [S] as written, [Syn sig ks cs]: its arguments. *)
Ltac2 syn_body (s : constr) : constr array option :=
  let b := match Constr.Unsafe.kind s with
    | Constr.Unsafe.Constant k _ => Names.const_body k s
    | Constr.Unsafe.Var id => (match Names.local_body id with Some b => b | None => s end)
    | _ => s end in
  let (h, a) := Names.split_app b in
  if Constr.equal h (c_Syn ()) then (if Int.equal (Array.length a) 4 then Some a else None) else None.

(** [sy_ks S], [sy_cs S]: the tuple written in [S]. *)
Ltac2 Set Names.tuple_src := fun t =>
  let (h, a) := Names.split_app t in
  if Int.equal (Array.length a) 3 then
    let i := if Constr.equal h (c_sy_ks ()) then 2 else if Constr.equal h (c_sy_cs ()) then 3 else 0 in
    if Int.equal i 0 then t else
    match syn_body (Array.get a 2) with Some x => Array.get x i | None => t end
  else t.

Ltac2 is_app (h : constr) (n : int) (c : constr) : constr array option :=
  let (f, a) := Names.split_app c in
  if (if Constr.equal f h then Int.equal (Array.length a) n else false) then Some a else None.

Ltac2 rec list_of_vec (v : constr) : constr list option :=
  match is_app (c_pair ()) 4 v with
  | Some a => match list_of_vec (Array.get a 3) with Some r => Some (Array.get a 2 :: r) | None => None end
  | None => if Constr.equal v (c_tt ()) then Some [] else None
  end.

Ltac2 rec nat_of_int (n : int) : constr :=
  if Int.equal n 0 then (c_O ()) else Names.app (c_S ()) [nat_of_int (Int.sub n 1)].

Ltac2 int_of_nat (c : constr) : int option :=
  (* the constants fetched once: each global call costs *)
  let s := c_S () in
  let o := c_O () in
  let rec go c acc :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f a =>
        if Constr.equal f s then (if Int.equal (Array.length a) 1 then go (Array.get a 0) (Int.add acc 1) else None) else None
    | Constr.Unsafe.Constructor _ _ => if Constr.equal c o then Some acc else None
    | _ => None
    end in
  go c 0.

Ltac2 rec build_vec (xs : constr list) : constr :=
  match xs with
  | [] => (c_tt ())
  | x :: r => Names.app (c_pair ()) [(c_nat ()); Names.app (c_vec ()) [nat_of_int (List.length r)]; x; build_vec r]
  end.

Ltac2 rec list_of_bools (c : constr) : bool list :=
  match is_app (c_cons ()) 3 c with
  | Some a => Constr.equal (Array.get a 1) (c_true ()) :: list_of_bools (Array.get a 2)
  | None => []
  end.

(** A family's mask, computed. *)

Ltac2 nth_bool (l : bool list) (i : int) : bool := match List.nth_opt l i with Some b => b | None => false end.

(** The number of [true]s before position [i]. *)
Ltac2 rec cnt_before (l : bool list) (i : int) : int :=
  if Int.le i 0 then 0 else
  match l with
  | [] => 0
  | b :: r => Int.add (if b then 1 else 0) (cnt_before r (Int.sub i 1))
  end.

Ltac2 rec set_nth (xs : 'a list) (i : int) (y : 'a) : 'a list :=
  match xs with
  | [] => []
  | x :: r => if Int.equal i 0 then y :: r else x :: set_nth r (Int.sub i 1) y
  end.

Ltac2 unfold_const (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant _ _ => (match Control.case (fun () => Std.eval_red c) with Val (r, _) => r | Err _ => c end)
  | _ => c
  end.

(** The [i]th element of a list, written out (after unfolding the
    constant it is). *)
Ltac2 rec nth_list (l : constr) (i : int) : constr option :=
  match is_app (c_cons ()) 3 l with
  | Some a => if Int.equal i 0 then Some (Array.get a 1) else nth_list (Array.get a 2) (Int.sub i 1)
  | None => None
  end.

Ltac2 rec strip_casts (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Cast x _ _ => strip_casts x
  | _ => Constr.Unsafe.map strip_casts c
  end.

(** The casts at the head (a notation's ascription). *)
Ltac2 rec uncast (c : constr) : constr :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Cast x _ _ => uncast x
  | _ => c
  end.

(** The entries of a tuple [(a, b, c)], [((a, b), c)] (after unfolding
    the constant or local definition it is): no entry (a function, a
    constructor) is a pair; a single entry is the tuple itself. *)
Ltac2 tuple_elems (t : constr) : constr list :=
  let t := Names.tuple_src t in
  let rec peel c acc :=
    match Names.is_dpair c with
    | Some a => peel (Array.get a 2) (Array.get a 3 :: acc)
    | None => c :: acc
    end in
  match Names.is_dpair t with
  | Some _ => peel t []
  | None =>
      let u := match Constr.Unsafe.kind t with
               | Constr.Unsafe.Var id => (match Names.local_body id with Some b => b | None => t end)
               | _ => unfold_const t end in
      match Names.is_dpair u with Some _ => peel u [] | None => [t] end
  end.

Ltac2 tuple_nth (t : constr) (i : int) : constr option := List.nth_opt (tuple_elems t) i.

(** The user's function of sort [i] in [ks], its family in [sig]. *)
Ltac2 kl_of (ks : constr) (i : int) : constr option := tuple_nth ks i.
Ltac2 fam_of (sig : constr) (i : int) : constr option := nth_list (unfold_const sig) i.

Ltac2 list_of_nats (c : constr) : int list option :=
  let cons := c_cons () in
  let rec go c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f a =>
        if (if Constr.equal f cons then Int.equal (Array.length a) 3 else false) then
          match int_of_nat (Array.get a 1), go (Array.get a 2) with
          | Some k, Some r => Some (k :: r) | _, _ => None end
        else if Constr.equal c (Names.app (c_nil ()) [c_nat ()]) then Some [] else None
    | _ => None
    end in
  go c.

(** A family's mask: read from the indices it is written with
    ([Fam]), else computed. *)
Ltac2 mask_of (f : constr) : bool list :=
  let fc := match is_app (c_fnth ()) 3 f with
            | Some x => (match int_of_nat (Array.get x 2) with Some i => fam_of (Array.get x 1) i | None => None end)
            | None => Some f
            end in
  let fast := match fc with
              | Some fc =>
                  (match is_app (c_fam ()) 3 (unfold_const fc) with
                   | Some y =>
                       (match int_of_nat (Array.get y 0), list_of_nats (Array.get y 1) with
                        | Some n, Some idx => Some (List.init n (fun o => List.exist (Int.equal o) idx))
                        | _, _ => None
                        end)
                   | None => None
                   end)
              | None => None
              end in
  match fast with Some m => m | None => list_of_bools (Std.eval_vm None '(f_mask $f)) end.

(** The payloads' family [pterm sig gi Bo], as the user's ([tm],
    [tm N]): by computation, then eta. *)
Ltac2 user_fam (pt : constr) : constr :=
  let read r :=
    match Constr.Unsafe.kind r with
    | Constr.Unsafe.Lambda _ b =>
        (match Constr.Unsafe.kind b with
         | Constr.Unsafe.App h args =>
             let k := Array.length args in
             if Int.equal k 0 then None else
             if Constr.equal (Array.get args (Int.sub k 1)) (Constr.Unsafe.make (Constr.Unsafe.Rel 1)) then
               let f := Names.app h (Array.to_list (Array.sub args 0 (Int.sub k 1))) in
               if Constr.Unsafe.is_closed f then Some f else None
             else None
         | _ => None
         end)
    | _ => None
    end in
  match read (Std.eval_cbn RedFlags.all pt) with
  | Some f => f
  | None =>
      (* not a function once computed: applied to a scope first *)
      match read (Std.eval_cbn RedFlags.all (Names.lam_in (Names.fresh @k) (c_nat ()) (fun k => Names.app pt [k]))) with
      | Some f => f
      | None => pt
      end
  end.

Ltac2 pterm_u (n : constr) (sig : constr) (gi : constr) (bo : constr) : constr :=
  user_fam (Names.app constr:(@pterm) [n; sig; gi; bo]).

(** ** Substitutions as the user writes them *)
Ltac2 Type gs := { g_n : constr; g_sig : constr; g_gi : constr; g_gii : int; g_ht : constr; g_bi : constr list;
                   g_cs : constr; g_kl : constr; g_nn : constr; g_mm : constr; g_a : constr; g_g : constr;
                   g_kg : constr list; g_ti : bool list; g_tg : bool list; g_nint : int }.

(** A mask's positions kept from all the sorts' list. *)
Ltac2 keep_bits (t : bool list) (xs : 'a list) : 'a list :=
  List.concat (List.mapi (fun o y => if nth_bool t o then [y] else []) xs).

(** [gsub …], or [asub …] (a sort's own family): read. *)
Ltac2 gs_of (c : constr) : gs option :=
  match is_app constr:(@gsub) 12 c with
  | Some x =>
      match int_of_nat (Array.get x 0), int_of_nat (Array.get x 2), list_of_vec (Array.get x 4), list_of_vec (Array.get x 11) with
      | Some nint, Some gii, Some bi, Some kg =>
          let fi := Names.app (c_fnth ()) [Array.get x 0; Array.get x 1; Array.get x 2] in
          Some { g_n := Array.get x 0; g_sig := Array.get x 1; g_gi := Array.get x 2; g_gii := gii; g_ht := Array.get x 3;
                 g_bi := bi; g_cs := Array.get x 5; g_kl := Array.get x 6; g_nn := Array.get x 7; g_mm := Array.get x 8;
                 g_a := uncast (Array.get x 9); g_g := Array.get x 10; g_kg := kg;
                 g_ti := mask_of fi; g_tg := mask_of (Array.get x 10); g_nint := nint }
      | _, _, _, _ => None
      end
  | None =>
      match is_app constr:(@asub) 11 c with
      | Some x =>
          match int_of_nat (Array.get x 0), int_of_nat (Array.get x 2), list_of_vec (Array.get x 4) with
          | Some nint, Some gii, Some bo =>
              let fi := Names.app (c_fnth ()) [Array.get x 0; Array.get x 1; Array.get x 2] in
              let ti := mask_of fi in
              let tg := mask_of (Array.get x 10) in
              Some { g_n := Array.get x 0; g_sig := Array.get x 1; g_gi := Array.get x 2; g_gii := gii; g_ht := Array.get x 3;
                     g_bi := keep_bits ti bo; g_cs := Array.get x 5; g_kl := Array.get x 6; g_nn := Array.get x 7;
                     g_mm := Array.get x 8; g_a := uncast (Array.get x 9); g_g := Array.get x 10;
                     g_kg := keep_bits tg (List.init nint (fun _ => (c_O ())));
                     g_ti := ti; g_tg := tg; g_nint := nint }
          | _, _, _ => None
          end
      | None => None
      end
  end.

(** The sort of a [gsub] or an [asub], read cheaply. *)
Ltac2 sub_sort (sb : constr) : constr option :=
  match is_app constr:(@gsub) 12 sb with
  | Some x => Some (Array.get x 2)
  | None => match is_app constr:(@asub) 11 sb with Some x => Some (Array.get x 2) | None => None end
  end.

(** [c], an application [f … S t], is the user's function's, not
    [narrow … S H] (a substitution and a proof last). *)
Ltac2 user_app (c : constr) : bool :=
  let (h, _) := Names.split_app c in Bool.neg (Constr.equal h constr:(@narrow)).

(** [f … g K L S t]: the function (with its other arguments), [S], [t]. *)
Ltac2 kl_app (c : constr) : (constr * constr * constr * constr * constr * constr) option :=
  let (h, a) := Names.split_app c in
  let k := Array.length a in
  if Int.lt k 5 then None else
  let f := Names.app h (Array.to_list (Array.sub a 0 (Int.sub k 5))) in
  Some (f, Array.get a (Int.sub k 5), Array.get a (Int.sub k 4), Array.get a (Int.sub k 3), Array.get a (Int.sub k 2),
        Array.get a (Int.sub k 1)).

(** ** A sort's declared substitution

    [names] reads a sort's substitution as the user's function along
    [asub]: a declared one, [subst a t] at an instance [lawful_subst_ H gi
    Bo], is read as that (it is, by conversion), and the nodes of a sort
    with an instance are written back as [subst a t]
    ([Names.sub_render]). *)

(** The number of arguments of a function that is its last one, the
    instance it is given ([lawful_subst H], [lawful_subst_on H], …;
    set below): [0] for any other head. *)
Ltac2 mutable inst_wrapper : constr -> int := fun _ => 0.

(** [b] (a constant's body) at [args], down to the instance a wrapper is
    given ([inst_wrapper]): only that is substituted, not the
    wrapper's other arguments (the syntax's tuples, the laws). *)
Ltac2 body_at (b : constr) (args : constr array) : constr :=
  let (m, p) := Names.strip_lams 0 b in
  let k := Array.length args in
  if Int.le m k then
    let p := (let (ph, pa) := Names.split_app p in
              let w := inst_wrapper ph in
              if (if Int.lt 0 w then Int.equal (Array.length pa) w else false) then Array.get pa (Int.sub w 1) else p) in
    let p := Constr.Unsafe.substnl (List.rev (Array.to_list (Array.sub args 0 m))) 0 p in
    if Int.equal m k then p else Names.app p (Array.to_list (Array.sub args m (Int.sub k m)))
  else Std.eval_cbv RedFlags.beta (Names.app b (Array.to_list args)).

(** The instance [s], unfolded down to [h] at [k] arguments: its
    arguments. *)
Ltac2 rec inst_args (h : constr) (k : int) (s : constr) : constr array option :=
  let s := uncast s in
  match is_app h k s with
  | Some x => Some x
  | None =>
      let (hd, args) := Names.split_app s in
      match Constr.Unsafe.kind hd with
      | Constr.Unsafe.Constant c _ =>
          let w := inst_wrapper hd in
          if (if Int.lt 0 w then Int.equal (Array.length args) w else false) then inst_args h k (Array.get args (Int.sub w 1))
          else inst_args h k (body_at (Names.const_body c hd) args)
      | _ => None
      end
  end.

Ltac2 subst_args (s : constr) : constr array option := inst_args constr:(@lawful_subst_) 8 s.
Ltac2 subst_on_args (s : constr) : constr array option := inst_args constr:(@lawful_subst_on_) 12 s.

(** What [subst a t] or [subst_on a t] is along its instance, given
    [N M a t]: the user's function along [asub] or [gsub] (no
    elaboration: the function's scopes written as [lsub] and [gfsub]
    have them). *)
Ltac2 Type subst_info := constr -> constr -> constr -> constr -> constr.

Ltac2 subst_info_of (s : constr) : subst_info option :=
  match subst_args s with
  | Some y =>
      let (n, sig, ks, cs, gi, ht, bo) := (Array.get y 0, Array.get y 1, Array.get y 2, Array.get y 3, Array.get y 5,
                                           Array.get y 6, Array.get y 7) in
      (match int_of_nat gi with
       | Some gii =>
           (match kl_of ks gii, fam_of sig gii with
            | Some kl, Some f =>
                let mask := Names.app constr:(@f_mask) [n; f] in
                Some (fun nn mm a t =>
                  let sc k := Names.app constr:(@restr) [mask; n; Names.app constr:(@upd) [n; gi; k; bo]] in
                  Names.app kl [gi; sc nn; sc mm; Names.app constr:(@asub) [n; sig; gi; ht; bo; cs; kl; nn; mm; a; f]; t])
            | _, _ => None
            end)
       | None => None
       end)
  | None =>
  match subst_on_args s with
  | Some y =>
      let (n, sig, ks, cs, gi, ht, bi) := (Array.get y 0, Array.get y 1, Array.get y 2, Array.get y 3, Array.get y 5,
                                           Array.get y 6, Array.get y 7) in
      let (g, kg, kgv) := (Array.get y 8, Array.get y 9, Array.get y 11) in
      (match int_of_nat gi with
       | Some gii =>
           (match kl_of ks gii with
            | Some kl =>
                let mg := Names.app constr:(@f_mask) [n; g] in
                let mi := Names.app constr:(@f_mask) [n; Names.app (c_fnth ()) [n; sig; gi]] in
                let v := Names.app constr:(@ext_vec) [mi; n; bi; Names.app constr:(@ext_vec) [mg; n; kgv; Names.app constr:(@SingleLaws.zeros) [n]]] in
                Some (fun nn mm a t =>
                  let sc k := Names.app constr:(@restr) [mg; n; Names.app constr:(@upd) [n; gi; k; v]] in
                  Names.app kg [gi; sc nn; sc mm; Names.app constr:(@gsub) [n; sig; gi; ht; bi; cs; kl; nn; mm; a; g; kgv]; t])
            | None => None
            end)
       | None => None
       end)
  | None => None
  end
  end.

(** [subst a t] or [subst_on a t]: its instance and [N M a t]. *)
Ltac2 subst_parts (c : constr) : (constr * constr array) option :=
  let (h, x) := Names.split_app c in
  if (if Constr.equal h constr:(@NamesLaws.subst) then Int.equal (Array.length x) 7 else false) then
    Some (Array.get x 2, Array.sub x 3 4)
  else if (if Constr.equal h constr:(@NamesLaws.subst_on) then Int.equal (Array.length x) 9 else false) then
    Some (Array.get x 4, Array.sub x 5 4)
  else None.

(** [subst a t] or [subst_on a t] as the user's function along [asub] or
    [gsub], given how to read an instance. *)
Ltac2 subst_user_with (info : constr -> subst_info option) (c : constr) : constr option :=
  match subst_parts c with
  | Some (s, x) =>
      (match info s with
       | Some mk => Some (mk (Array.get x 0) (Array.get x 1) (Array.get x 2) (Array.get x 3))
       | None => None
       end)
  | None => None
  end.

Ltac2 subst_user (c : constr) : constr option := subst_user_with subst_info_of c.

Ltac2 is_subst (c : constr) : bool :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App h a =>
      if Constr.equal h constr:(@NamesLaws.subst) then Int.equal (Array.length a) 7
      else if Constr.equal h constr:(@NamesLaws.subst_on) then Int.equal (Array.length a) 9 else false
  | _ => false
  end.

Ltac2 fail_d () := Control.zero (Tactic_failure (Some (Message.of_string "no derived instance"))).

Ltac2 lower (x : constr) : constr := Constr.Unsafe.substnl [(c_O ())] 0 x.

(** The sort's variables as the user's constructor at the other sorts'
    scopes [Bo] ([@tmvar N]): the syntax's constructor [cs] of sort
    [gi], at those scopes, computed and eta-reduced. *)
Ltac2 tv_eta (t : constr) : constr option :=
  let rec eta t :=
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Lambda _ b =>
        let b := eta b in
        (match Constr.Unsafe.kind b with
         | Constr.Unsafe.App h a =>
             let k := Array.length a in
             if Constr.equal (Array.get a (Int.sub k 1)) (Constr.Unsafe.make (Constr.Unsafe.Rel 1)) then
               let f := if Int.equal k 1 then h else Constr.Unsafe.make (Constr.Unsafe.App h (Array.sub a 0 (Int.sub k 1))) in
               if Constr.Unsafe.noccurn 1 f then lower f else Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make None (c_nat ())) b)
             else t
         | _ => t
         end)
    | _ => t
    end in
  let r := eta t in
  match Constr.Unsafe.kind r with Constr.Unsafe.Lambda _ _ => None | _ => Some r end.

(** The instance of the sort of [lsub n sig gi ht bo cs …] on terms of
    family [fam] ([True] when not known), when it has one and it is that
    substitution (the same syntax, function and scopes). *)
Ltac2 instance_of (fam : constr) (n : constr) (sig : constr) (gi : constr) (bo : constr) (cs : constr) (kl : constr) : (constr * constr * constr) option :=
  (* the family as the user's ([tm], [tm K]): the node's, else at a
     scope [k], computed, then eta *)
  let t :=
    let (h, _) := Names.split_app fam in
    if (if Constr.equal fam constr:(True) then true else Constr.equal h constr:(@pterm)) then
      let pt := Names.app constr:(@pterm) [n; sig; gi; bo] in
      user_fam constr:(fun k : nat => $pt k)
    else fam in
  (* elaborated as a statement's [subst] is: the variables as there *)
  match Control.case (fun () => constr:(@NamesLaws.subst $t _ _)) with
  | Val (sb, _) =>
      let (_, ta) := Names.split_app sb in
      let s := uncast (Array.get ta 2) in
      (match subst_args s, int_of_nat gi with
       | Some x, Some gii =>
           let same_bo :=
             match list_of_vec bo, list_of_vec (Array.get x 7) with
             | Some l1, Some l2 =>
                 if Int.equal (List.length l1) (List.length l2) then
                   List.for_all (fun b => b) (List.mapi (fun o y => if Int.equal o gii then true else Constr.equal y (List.nth l2 o)) l1)
                 else false
             | _, _ => false
             end in
           let same_kl := match kl_of (Array.get x 2) gii with Some k => Constr.equal k kl | None => false end in
           if (if (if Constr.equal (Array.get x 1) sig then Constr.equal (Array.get x 5) gi else false)
               then (if Constr.equal (Array.get x 3) cs then same_kl else false) else false)
           then (if same_bo then Some (t, Array.get ta 1, s) else None)
           else None
       | _, _ => None
       end)
  | Err _ => None
  end.

(** The sort's terms [pterm n sig gi Bo], written as the user's family
    at the payloads' scopes, [fun K => f B0 … K … Bk] (eta-reduced when
    [K] is the last): what its terms are typed with, so that the
    kernel need not unfold [pterm] at each of them.  [None] when the
    family is not written with [Fam]. *)
Ltac2 fam_carrier (fc : constr) (comps : constr list) (p : int) : constr option :=
  match is_app (c_fam ()) 3 (unfold_const fc) with
  | Some y =>
      let f := Array.get y 2 in
      let k := List.length comps in
      if Int.equal p (Int.sub k 1) then
        Some (match List.firstn p comps with [] => f | xs => Names.app f xs end)
      else
        let args := List.mapi (fun j x => if Int.equal j p then Constr.Unsafe.make (Constr.Unsafe.Rel 1) else x) comps in
        Some (Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make None (c_nat ())) (Names.app f args)))
  | None => None
  end.

(** [gfsub n sig gi Ht Bi cs ks G kG KG] (its arguments [x]), written
    back as [subst_on] when the family it acts on, as the user's
    ([fun K => tm K N]), has an instance for the sort and it is that
    substitution (the same syntax, functions and scopes): the body under
    [N M a t]. *)
Ltac2 instance_on_of (x : constr array) : constr option :=
  let (n, sig, gi, bi, cs, ks, g, kg, kgv) := (Array.get x 0, Array.get x 1, Array.get x 2, Array.get x 4, Array.get x 5,
                                                Array.get x 6, Array.get x 7, Array.get x 8, Array.get x 9) in
  let gii := match int_of_nat gi with Some i => i | None => -1 end in
  match int_of_nat n, list_of_vec bi, list_of_vec kgv, fam_of sig gii with
  | Some nint, Some bl, Some kl, Some fc =>
      let ti := mask_of fc in
      let tg := mask_of g in
      let cbi l := set_nth l (cnt_before ti gii) (c_O ()) in
      let ckg l := List.mapi (fun j y =>
        let rec pos o k := if Int.ge o nint then o else
                           if nth_bool tg o then (if Int.equal k 0 then o else pos (Int.add o 1) (Int.sub k 1)) else pos (Int.add o 1) k in
        let o := pos 0 j in
        if Int.equal o gii then (c_O ()) else if nth_bool ti o then (c_O ()) else y) l in
      let same l1 l2 := if Int.equal (List.length l1) (List.length l2) then List.for_all2 Constr.equal l1 l2 else false in
      let comps := List.concat (List.init nint (fun o =>
        if nth_bool tg o then
          [if Int.equal o gii then (c_O ())
           else if nth_bool ti o then (match List.nth_opt bl (cnt_before ti o) with Some y => y | None => (c_O ()) end)
           else (match List.nth_opt kl (cnt_before tg o) with Some y => y | None => (c_O ()) end)]
        else [])) in
      (match fam_carrier fc bl (cnt_before ti gii), fam_carrier g comps (cnt_before tg gii) with
       | Some a, Some fam =>
           (* elaborated as a statement's [subst_on] is: [A]'s
              variables and instance as there, not as [inst]'s type
              has them *)
           (match Control.case (fun () => constr:(@NamesLaws.subst_on $a _ _ $fam _)) with
            | Val (so, _) =>
                let (_, sa) := Names.split_app so in
                let inst := uncast (Array.get sa 4) in
                (match subst_on_args inst with
                 | Some y =>
                     let ok :=
                       if (if Constr.equal (Array.get y 1) sig then Constr.equal (Array.get y 5) gi else false) then
                         if (if Constr.equal (Array.get y 3) cs then Constr.equal (Array.get y 2) ks else false) then
                           if (if Constr.equal (Array.get y 8) g then Constr.equal (Array.get y 9) kg else false) then
                             (match list_of_vec (Array.get y 7), list_of_vec (Array.get y 11) with
                              | Some bl', Some kl' => if same (cbi bl) (cbi bl') then same (ckg kl) (ckg kl') else false
                              | _, _ => false
                              end)
                           else false
                         else false
                       else false in
                     if ok then
                       Some (Names.app constr:(@NamesLaws.subst_on)
                               [a; Array.get sa 1; Array.get sa 2; fam; inst;
                                Constr.Unsafe.make (Constr.Unsafe.Rel 4); Constr.Unsafe.make (Constr.Unsafe.Rel 3);
                                Constr.Unsafe.make (Constr.Unsafe.Rel 2); Constr.Unsafe.make (Constr.Unsafe.Rel 1)])
                     else None
                 | None => None
                 end)
            | Err _ => None
            end)
       | _, _ => None
       end)
  | _, _, _, _ => None
  end.

(** [lawful] proves [Lawful S], [S] defined as [Syn sig ks cs]: as
    [Laws sig ks cs], each family's laws in turn
    ([kleisli_laws], each available to the later families' proofs,
    unless already in the context), then the syntax's. *)
Ltac2 kleisli_pre () :=
  lazy_match! goal with
  | [ |- @Lawful ?n ?sig ?sy ] =>
      let (ks, cs) := match syn_body sy with
        | Some x => (Array.get x 2, Array.get x 3)
        | None => Control.throw (Tactic_failure (Some (Message.concat
                    (Message.of_string "lawful: not a syntax defined as Syn sig ks cs: ") (Message.of_constr sy))))
        end in
      Std.change None (fun _ => Names.app constr:(@Laws) [n; sig; ks; cs]) (Names.concl ());
      let rec go o :=
        match fam_of sig o, kl_of ks o with
        | Some f, Some k =>
            let t := constr:(@kl_laws $n $sig $ks $cs $f $k) in
            let id := Fresh.in_goal @HL in
            Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier id))) t
                          (Some (fun () => ltac1:(first [assumption | kleisli_laws]))));
            go (Int.add o 1)
        | _, _ => ()
        end in
      go 0
  end.

Ltac lawful := ltac2:(kleisli_pre ()); lawful0.

(** ** Instances from the syntax's laws

    A syntax's laws, [Lawful S] of its definition [S := Syn sig ks cs],
    are proved once, as a lemma ([sysF_laws]); each substitution's instance is then that lemma given
    to [lawful_subst] ([Subst T _], for [T] a sort's own family at the
    other sorts' scopes: [ty], [tm K]) or [lawful_subst_on] ([SubstOn A
    T], for [A] a sort's own family and [T] a family of the syntax with
    [A]'s sort's scope varying: [fun K => tm K N]); [lawful_subst_on_fam]
    for a family no sort's own (CBPV's computations), given its
    function's laws:

    [#[export] Instance tm_subst K : Subst (tm K) _ := lawful_subst sysF_laws.]

    The sort, the family and the scopes are read off [T] and [A] when
    the instance is declared (by a hint for the classes below), and the
    instance is [lawful_subst_] or [lawful_subst_on_] at them. *)

Ltac2 cnt_true (l : bool list) : int := List.length (List.filter (fun b => b) l).

Ltac2 fam_head (fc : constr) : constr option :=
  match is_app (c_fam ()) 3 (unfold_const fc) with Some y => Some (Array.get y 2) | None => None end.

Ltac2 head_index (sig : constr) (h : constr) : int option :=
  let l := unfold_const sig in
  let rec go o :=
    match nth_list l o with
    | None => None
    | Some fc => match fam_head fc with
                 | Some f => if Constr.equal f h then Some o else go (Int.add o 1)
                 | None => go (Int.add o 1)
                 end
    end in
  if Constr.is_evar sig then None else go 0.

(** The family as a body over its varying scope, [Rel 1]. *)
Ltac2 eta_body (t : constr) : constr :=
  let t := Std.eval_cbv RedFlags.beta t in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Lambda _ b => b
  | _ => let (h, a) := Names.split_app (Constr.Unsafe.liftn 1 1 t) in
         Names.app h (List.append (Array.to_list a) [Constr.Unsafe.make (Constr.Unsafe.Rel 1)])
  end.

(** A sort's own family's scopes [Bo] read off its arguments [l] (in
    the order of the sorts it has, [t]), [0] at the sorts it has not. *)
Fixpoint bo_of (t : list bool) (n : nat) (l : list nat) : vec n :=
  match n with
  | 0 => tt
  | S n => if hd t then pair (List.hd 0 l) (bo_of (tl t) n (List.tl l)) else pair 0 (bo_of (tl t) n l)
  end.

(** The arguments [args] of sort [gi]'s family, its scope varying
    ([Rel 1]): the scopes [Bo] and the user's variable constructor, by
    one reduction (reading the family's mask in Ltac2 costs more), and
    the arguments checked: as many as the family's sorts, the varying
    one at [gi]'s. *)
Ltac2 sort_info (n : constr) (sig : constr) (cs : constr) (gi : constr) (args : constr array) : constr * constr :=
  let nat := c_nat () in
  let pr := c_pair () in
  let rel i := Constr.Unsafe.make (Constr.Unsafe.Rel i) in
  let t := Names.app (Env.instantiate reference:(f_mask)) [n; Names.app (Env.instantiate reference:(fnth)) [n; sig; gi]] in
  let l := Array.fold_right (fun a acc => Names.app (c_cons ()) [nat; lower a; acc]) args (Names.app (c_nil ()) [nat]) in
  let bo := Names.app (Env.instantiate reference:(bo_of)) [t; n; l] in
  let tv := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @k) nat)
              (Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @v) (Names.app constr:(var) [rel 1]))
                 (Names.app (Env.instantiate reference:(cg))
                    [n; sig; cs; gi;
                     Names.app (Env.instantiate reference:(restr)) [t; n; Names.app (Env.instantiate reference:(upd)) [n; gi; rel 2; bo]];
                     rel 1])))) in
  let cnt := Env.instantiate reference:(cnt) in
  (* reduced together, an ill-typed tuple: nothing checks its type *)
  let r := Std.eval_lazy RedFlags.all
             (Names.app pr [nat; nat; bo; Names.app pr [nat; nat; Names.app cnt [t; gi]; Names.app pr [nat; nat; Names.app cnt [t; n]; tv]]]) in
  match is_app pr 4 r with
  | Some y =>
      (match is_app pr 4 (Array.get y 3) with
       | Some z =>
           (match is_app pr 4 (Array.get z 3) with
            | Some w =>
                let p := match int_of_nat (Array.get z 2) with Some k => k | None => fail_d () end in
                let c := match int_of_nat (Array.get w 2) with Some k => k | None => fail_d () end in
                let ok := if Int.equal c (Array.length args) then
                            let rec go j := if Int.equal j c then true else
                              if (if Int.equal j p then Constr.equal (Array.get args j) (rel 1)
                                  else Constr.Unsafe.noccurn 1 (Array.get args j)) then go (Int.add j 1) else false in
                            go 0
                          else false in
                if ok then
                  let tv := Array.get w 3 in
                  (Array.get y 2, (match tv_eta tv with Some r => r | None => tv end))
                else fail_d ()
            | None => fail_d () end)
       | None => fail_d () end)
  | None => fail_d ()
  end.

(** The syntax of the laws [hh]; the sort whose family has head [h]. *)
Ltac2 syn_from (hh : constr) (h : constr) :=
  let (_, ta) := Names.split_app (Constr.type hh) in
  let (n, sig, sy) := (Array.get ta 0, Array.get ta 1, Array.get ta 2) in
  (n, sig, Names.app constr:(@sy_ks) [n; sig; sy], Names.app constr:(@sy_cs) [n; sig; sy],
   (match head_index sig h with
   | Some o => o
   | None => Control.throw (Tactic_failure (Some (Message.concat (Message.of_string "lawful_subst: no family of the syntax has head ")
                                                                (Message.of_constr h))))
   end)).

(** Sort [gi]'s substitution on its own family [a] (at the other sorts'
    scopes), from the laws [hh]; its variables [tv] made the user's
    constructor. *)
Ltac2 derive_subst_from (hh : constr) (a : constr) (tv : constr) :=
  let (h, args) := Names.split_app (eta_body a) in
  let (n, sig, ks, cs, o) := syn_from hh h in
  let gi := nat_of_int o in
  let (bo, tvu) := sort_info n sig cs gi args in
  Std.unify tv tvu;
  Std.exact_no_check (Names.app constr:(@lawful_subst_) [n; sig; ks; cs; hh; gi; constr:(stt); bo]).

(** The scopes [G]'s sorts other than [gi] and [A]'s ([ta]) are at,
    read off its arguments [l] (in the order of [G]'s sorts, [tg]); [0]
    at the rest. *)
Fixpoint kg_of (tg ta : list bool) (n gi o : nat) (l : list nat) : vec (cnt tg n) :=
  match n return vec (cnt tg n) with
  | 0 => tt
  | S n =>
      match hd tg as b return vec (if b then S (cnt (tl tg) n) else cnt (tl tg) n) with
      | true => pair (if (Nat.eqb gi o || hd ta)%bool then 0 else List.hd 0 l) (kg_of (tl tg) (tl ta) n gi (S o) (List.tl l))
      | false => kg_of (tl tg) (tl ta) n gi (S o) l
      end
  end.

(** The scopes both [A] (at [B]) and [G] (its arguments [l]) have,
    other than [gi]'s: pairs to be the same. *)
Fixpoint shared (ta tg : list bool) (n gi o : nat) : vec n -> list nat -> list (nat * nat) :=
  match n return vec n -> list nat -> list (nat * nat) with
  | 0 => fun _ _ => nil
  | S n => fun B l =>
      let r := shared (tl ta) (tl tg) n gi (S o) (second B) (if hd tg then List.tl l else l) in
      if (hd ta && hd tg && negb (Nat.eqb gi o))%bool then (first B, List.hd 0 l) :: r else r
  end.

(** Sort [gi]'s substitution (the syntax's, its payloads at [bo]) on
    the family [T]: [G], its function [kG] and its laws, then by one
    reduction the scopes of [A] and of [G] the instance takes, the
    scopes they share (made the same) and [G]'s arguments checked. *)
Ltac2 derive_subst_on_from (hh : constr) (hgo : constr option) (a : constr) (t : constr) :=
      (* the syntax and [A]'s sort and scopes *)
      let (h, aargs) := Names.split_app (eta_body a) in
      let (n, sig, ks, cs, o) := syn_from hh h in
      let gi := nat_of_int o in
      let (bo, _) := sort_info n sig cs gi aargs in
      let (h, targs) := Names.split_app (eta_body t) in
      (* the family: given with its laws, else the syntax's (its laws the
         syntax's) *)
      let (g, kg, hg) :=
        match hgo with
        | Some hg =>
            let (_, fa) := Names.split_app (Constr.type hg) in
            (Array.get fa 4, Array.get fa 5, hg)
        | None =>
            match head_index sig h with
            | Some gk =>
                let g := match fam_of sig gk with Some f => f | None => fail_d () end in
                let kg := match kl_of ks gk with Some f => f | None => fail_d () end in
                let gk := nat_of_int gk in
                (g, kg, Names.app constr:(@kl_all_get) [n; sig; ks; cs; Names.app constr:(@lawful_all) [n; sig; ks; cs; hh]; gk])
            | None =>
                Control.throw (Tactic_failure (Some (Message.concat
                  (Message.of_string "lawful_subst_on: no family of the syntax has head ")
                  (Message.concat (Message.of_constr h) (Message.of_string "; give its laws: lawful_subst_on_fam")))))
            end
        end in
      let nat := c_nat () in
      let pr := c_pair () in
      let rel i := Constr.Unsafe.make (Constr.Unsafe.Rel i) in
      let fmask := Env.instantiate reference:(f_mask) in
      let ta := Names.app fmask [n; Names.app (Env.instantiate reference:(fnth)) [n; sig; gi]] in
      let tg := Names.app fmask [n; g] in
      let l := Array.fold_right (fun x acc => Names.app (c_cons ()) [nat; lower x; acc]) targs (Names.app (c_nil ()) [nat]) in
      let cnt := Env.instantiate reference:(cnt) in
      let r := Std.eval_lazy RedFlags.all
                 (Names.app pr [nat; nat; Names.app (Env.instantiate reference:(restr)) [ta; n; bo];
                  Names.app pr [nat; nat; Names.app (Env.instantiate reference:(kg_of)) [tg; ta; n; gi; c_O (); l];
                   Names.app pr [nat; nat; Names.app (Env.instantiate reference:(shared)) [ta; tg; n; gi; c_O (); bo; l];
                    Names.app pr [nat; nat; Names.app cnt [tg; gi]; Names.app cnt [tg; n]]]]]) in
      let get4 c := match is_app pr 4 c with Some y => (Array.get y 2, Array.get y 3) | None => fail_d () end in
      let (bi, r) := get4 r in
      let (kgv, r) := get4 r in
      let (sh, r) := get4 r in
      let (pc, cc) := get4 r in
      let p := match int_of_nat pc with Some k => k | None => fail_d () end in
      let c := match int_of_nat cc with Some k => k | None => fail_d () end in
      let ok := if Int.equal c (Array.length targs) then
                  let rec go j := if Int.equal j c then true else
                    if (if Int.equal j p then Constr.equal (Array.get targs j) (rel 1)
                        else Constr.Unsafe.noccurn 1 (Array.get targs j)) then go (Int.add j 1) else false in
                  go 0
                else false in
      if ok then () else fail_d ();
      (* a scope both have is [A]'s *)
      let rec unify_all c :=
        match is_app (c_cons ()) 3 c with
        | Some y =>
            let (x, z) := match Names.is_dpair (Array.get y 1) with
                          | Some q => (Array.get q 2, Array.get q 3) | None => fail_d () end in
            (if Constr.equal x z then () else
             match Control.case (fun () => Std.unify x z) with Val _ => () | Err _ => fail_d () end);
            unify_all (Array.get y 2)
        | None => ()
        end in
      unify_all sh;
      Std.exact_no_check (Names.app constr:(@lawful_subst_on_) [n; sig; ks; cs; hh; gi; constr:(stt); bi; g; kg; hg; kgv]).


Class SubstFrom {n} {sig : list (fam n)} {S : syn sig} (H : Lawful S)
    (T : nat -> Type) (tv : forall K, var K -> T K) : Type :=
  subst_from : Subst T tv.
Class SubstOnFrom {n} {sig : list (fam n)} {S : syn sig} (H : Lawful S)
    (A : nat -> Type) {tvA : forall K, var K -> A K} (SA : Subst A tvA) (T : nat -> Type) : Type :=
  subst_on_from : @SubstOn A tvA SA T.
Class SubstOnFamFrom {n} {sig : list (fam n)} {S : syn sig} (H : Lawful S)
    {G : fam n} {kG : klt sig G} (HG : kl_laws sig (sy_ks S) (sy_cs S) G kG)
    (A : nat -> Type) {tvA : forall K, var K -> A K} (SA : Subst A tvA) (T : nat -> Type) : Type :=
  subst_on_fam_from : @SubstOn A tvA SA T.

(** The substitution of a sort on its own family, from the syntax's
    laws [H]. *)
Definition lawful_subst {n} {sig : list (fam n)} {S : syn sig} (H : Lawful S)
    {T : nat -> Type} {tv : forall K, var K -> T K} {I : SubstFrom H T tv} : Subst T tv := I.

(** The substitution of a sort on another family of the syntax. *)
Definition lawful_subst_on {n} {sig : list (fam n)} {S : syn sig} (H : Lawful S)
    {A : nat -> Type} {tvA : forall K, var K -> A K} {SA : Subst A tvA} {T : nat -> Type}
    {I : SubstOnFrom H A SA T} : @SubstOn A tvA SA T := I.

(** The substitution of a sort on a family no sort's own, its
    function's laws [HG]. *)
Definition lawful_subst_on_fam {n} {sig : list (fam n)} {S : syn sig} (H : Lawful S)
    {G : fam n} {kG : klt sig G} (HG : kl_laws sig (sy_ks S) (sy_cs S) G kG)
    {A : nat -> Type} {tvA : forall K, var K -> A K} {SA : Subst A tvA} {T : nat -> Type}
    {I : SubstOnFamFrom H HG A SA T} : @SubstOn A tvA SA T := I.

Ltac2 Set inst_wrapper := fun h =>
  if Constr.equal h constr:(@lawful_subst) then 7
  else if Constr.equal h constr:(@lawful_subst_on) then 9
  else if Constr.equal h constr:(@lawful_subst_on_fam) then 12 else 0.

Ltac2 subst_from_tac () :=
  match Constr.Unsafe.kind (Control.goal ()) with
  | Constr.Unsafe.App _ ga => derive_subst_from (Array.get ga 3) (Array.get ga 4) (Array.get ga 5)
  | _ => fail_d ()
  end.

Ltac2 subst_on_from_tac () :=
  match Constr.Unsafe.kind (Control.goal ()) with
  | Constr.Unsafe.App _ ga => derive_subst_on_from (Array.get ga 3) None (Array.get ga 4) (Array.get ga 7)
  | _ => fail_d ()
  end.

Ltac2 subst_on_fam_from_tac () :=
  match Constr.Unsafe.kind (Control.goal ()) with
  | Constr.Unsafe.App _ ga => derive_subst_on_from (Array.get ga 3) (Some (Array.get ga 6)) (Array.get ga 7) (Array.get ga 10)
  | _ => fail_d ()
  end.

Ltac subst_from_l := ltac2:(subst_from_tac ()).
Ltac subst_on_from_l := ltac2:(subst_on_from_tac ()).
Ltac subst_on_fam_from_l := ltac2:(subst_on_fam_from_tac ()).
#[global] Hint Extern 0 (SubstFrom _ _ _) => subst_from_l : typeclass_instances.
#[global] Hint Extern 0 (SubstOnFrom _ _ _ _) => subst_on_from_l : typeclass_instances.
#[global] Hint Extern 0 (SubstOnFamFrom _ _ _ _ _) => subst_on_fam_from_l : typeclass_instances.

(** ** The syntax's laws, from the user's instances

    The laws a syntax gives, [Lawful S], are what its sorts'
    substitutions are built with: read off a sort's [Subst] instance,
    found by the sort's family as the user's at no other scope ([tm],
    [tm 0]).  A family no sort's own: its function's laws read off its
    [SubstOn] instance likewise, its family off the function's type. *)
Ltac2 Type syn := { s_n : constr; s_sig : constr; s_ks : constr; s_cs : constr; s_inst : constr;
                    s_fl : ((constr * constr) * constr option) list ref;
                    (* the user's forms of its substitutions, which can
                       take a type class search to find ([sub_at]) *)
                    s_sb : (constr * constr option) list ref }.

(** From [lawful_subst_]'s or [lawful_subst_on_]'s arguments. *)
Ltac2 syn_mk (x : constr array) : syn :=
  { s_n := Array.get x 0; s_sig := Array.get x 1; s_ks := Array.get x 2; s_cs := Array.get x 3; s_inst := Array.get x 4;
    s_fl := Ref.ref []; s_sb := Names.new_sub_cache () }.

Ltac2 syn_all (s : syn) : constr := Names.app constr:(@lawful_all) [s.(s_n); s.(s_sig); s.(s_ks); s.(s_cs); s.(s_inst)].
Ltac2 syn_vars (s : syn) : constr := Names.app constr:(@lawful_vars) [s.(s_n); s.(s_sig); s.(s_ks); s.(s_cs); s.(s_inst)].


(** [G]'s terms as the user's family, sort [o]'s scope varying, the
    others at [0] ([fun K => tm K 0]). *)
Ltac2 fam_user (g : constr) (o : int) : constr option :=
  let t := mask_of g in
  if nth_bool t o then fam_carrier g (List.init (cnt_true t) (fun _ => (c_O ()))) (cnt_before t o) else None.

Ltac2 syn_find (n : constr) (sig : constr) : syn option :=
  let rec go o :=
    match fam_of sig o with
    | None => None
    | Some fc =>
        let found :=
          match fam_user fc o with
          | Some t =>
              (match Control.case (fun () => constr:(_ : NamesLaws.Subst $t _)) with
               | Val (i, _) =>
                   (match subst_args (uncast i) with
                    | Some x => if Constr.equal (Array.get x 1) sig then Some (syn_mk x) else None
                    | None => None
                    end)
               | Err _ => None
               end)
          | None => None
          end in
        match found with Some y => Some y | None => go (Int.add o 1) end
    end in
  go 0.

Ltac2 syn_of (n : constr) (sig : constr) : syn :=
  match syn_find n sig with
  | Some s => s
  | None => Control.throw (Tactic_failure (Some (Message.of_string "names: no Subst instance for a sort of the syntax")))
  end.

(** Once per syntax in a pass. *)
Ltac2 syn_get (sc : ((constr * constr) * syn) list ref) (n : constr) (sig : constr) (cs : constr) : syn :=
  match List.find_opt (fun ((a, _), _) => Constr.equal a sig) (sc.(contents)) with
  | Some (_, s) => s
  | None => let s := syn_of n sig in sc.(contents) := ((sig, cs), s) :: sc.(contents); s
  end.

(** The laws of [G]'s function [kG], no sort's own: off the [SubstOn]
    instance of a sort's substitution on [G] with that function, once
    per pass. *)
Ltac2 on_laws (s : syn) (g : constr) (kg : constr) : constr option :=
  let sig := s.(s_sig) in
  let rec go o :=
    match fam_of sig o with
    | None => None
    | Some fc =>
        let found :=
          match fam_user fc o, fam_user g o with
          | Some a, Some t =>
              (match Control.case (fun () => constr:(_ : @NamesLaws.SubstOn $a _ _ $t)) with
               | Val (i, _) =>
                   (match subst_on_args (uncast i) with
                    | Some y =>
                        if (if Constr.equal (Array.get y 1) sig then Constr.equal (Array.get y 8) g else false)
                        then (if Constr.equal (Array.get y 9) kg then Some (Array.get y 10) else None) else None
                    | None => None
                    end)
               | Err _ => None
               end)
          | _, _ => None
          end in
        match found with Some h => Some h | None => go (Int.add o 1) end
    end in
  go 0.

(** The laws of [G]'s function [kG]: [G] is sort [o]'s own family, or
    off its [SubstOn] instance. *)
Ltac2 fam_laws (s : syn) (g : constr) (kg : constr) : constr :=
  let rec find o :=
    match fam_of (s.(s_sig)) o with
    | Some f => if Constr.equal f g then Some o else find (Int.add o 1)
    | None => None
    end in
  match find 0 with
  | Some o => Names.app constr:(@kl_all_get) [s.(s_n); s.(s_sig); s.(s_ks); s.(s_cs); syn_all s; nat_of_int o]
  | None =>
      let r :=
        match List.find_opt (fun ((a, b), _) => if Constr.equal a g then Constr.equal b kg else false) (s.(s_fl).(contents)) with
        | Some (_, r) => r
        | None => let r := on_laws s g kg in s.(s_fl).(contents) := ((g, kg), r) :: s.(s_fl).(contents); r
        end in
      match r with
      | Some h => h
      | None => Control.throw (Tactic_failure (Some (Message.of_string "names: no SubstOn instance for a family's function")))
      end
  end.

(** [lsub …] written back as [subst] when its sort has an instance:
    the body under [N M a t]. *)
Ltac2 Set Names.sub_render := fun fam sub =>
  match is_app constr:(@SingleNamesLaws.lsub) 7 sub with
  | Some x =>
      (match int_of_nat (Array.get x 2) with
       | Some gii =>
           (match kl_of (Array.get x 6) gii with
            | Some kl =>
                (match instance_of fam (Array.get x 0) (Array.get x 1) (Array.get x 2) (Array.get x 4) (Array.get x 5) kl with
                 | Some (t, tv, s) =>
                     Some (Names.app constr:(@NamesLaws.subst)
                             [t; tv; s; Constr.Unsafe.make (Constr.Unsafe.Rel 4); Constr.Unsafe.make (Constr.Unsafe.Rel 3);
                              Constr.Unsafe.make (Constr.Unsafe.Rel 2); Constr.Unsafe.make (Constr.Unsafe.Rel 1)])
                 | None => None
                 end)
            | None => None
            end)
       | None => None
       end)
  | None =>
  match is_app constr:(@SingleNamesLaws.gfsub) 10 sub with
  | Some x => instance_on_of x
  | None => None
  end
  end.

(** A substitution application: the laws' own substitutions, [lsub … a t]
    on a sort's own family, [gfsub … a t] on another (a node by unfolding
    [csubst] alone), or as the user writes it, the user's function along
    [asub] or [gsub] (a node by conversion): the family's function, the
    substitution read, the term. *)
Ltac2 rec app_of (c : constr) : (constr * gs * constr) option :=
  if is_subst c then (match subst_user c with Some c' => app_of c' | None => None end) else
  match is_app constr:(@lsub) 11 c with
  | Some x =>
      match int_of_nat (Array.get x 0), int_of_nat (Array.get x 2), list_of_vec (Array.get x 4) with
      | Some nint, Some gii, Some bo =>
          match kl_of (Array.get x 6) gii, fam_of (Array.get x 1) gii with
          | Some kl, Some fi =>
              let ti := mask_of fi in
              Some (kl, { g_n := Array.get x 0; g_sig := Array.get x 1; g_gi := Array.get x 2; g_gii := gii; g_ht := Array.get x 3;
                          g_bi := keep_bits ti bo; g_cs := Array.get x 5; g_kl := kl; g_nn := Array.get x 7; g_mm := Array.get x 8;
                          g_a := uncast (Array.get x 9); g_g := fi; g_kg := keep_bits ti (List.init nint (fun _ => (c_O ())));
                          g_ti := ti; g_tg := ti; g_nint := nint }, Array.get x 10)
          | _, _ => None
          end
      | _, _, _ => None
      end
  | None =>
      match is_app constr:(@gfsub) 14 c with
      | Some x =>
          match int_of_nat (Array.get x 0), int_of_nat (Array.get x 2), list_of_vec (Array.get x 4), list_of_vec (Array.get x 9) with
          | Some nint, Some gii, Some bi, Some kg =>
              match kl_of (Array.get x 6) gii with
              | Some kl =>
                  let fi := Names.app (c_fnth ()) [Array.get x 0; Array.get x 1; Array.get x 2] in
                  Some (Array.get x 8, { g_n := Array.get x 0; g_sig := Array.get x 1; g_gi := Array.get x 2; g_gii := gii;
                                         g_ht := Array.get x 3; g_bi := bi; g_cs := Array.get x 5; g_kl := kl; g_nn := Array.get x 10;
                                         g_mm := Array.get x 11; g_a := uncast (Array.get x 12); g_g := Array.get x 7; g_kg := kg;
                                         g_ti := mask_of fi; g_tg := mask_of (Array.get x 7); g_nint := nint }, Array.get x 13)
              | None => None
              end
          | _, _, _, _ => None
          end
      | None =>
          (* as written, and as [names] and [cbn] leave it: the user's
             function along [asub] or [gsub] *)
          match (if user_app c then kl_app c else None) with
          | Some (f, _, _, _, sb, t) =>
              (match sub_sort sb with
               | Some _ => (match gs_of sb with Some g => Some (f, g, t) | None => None end)
               | None => None
               end)
          | None => None
          end
      end
  end.

(** The payloads' scopes, the substituted sort's at [0]. *)
Ltac2 canon_bi (g : gs) : constr list := set_nth (g.(g_bi)) (cnt_before (g.(g_ti)) (g.(g_gii))) (c_O ()).

(** The family's other scopes, those the payloads' scopes give at [0]. *)
Ltac2 canon_kg (g : gs) : constr list :=
  List.mapi (fun j x =>
    let rec pos o k := if Int.ge o (g.(g_nint)) then o else
                       if nth_bool (g.(g_tg)) o then (if Int.equal k 0 then o else pos (Int.add o 1) (Int.sub k 1)) else pos (Int.add o 1) k in
    let o := pos 0 j in
    if Int.equal o (g.(g_gii)) then (c_O ()) else if nth_bool (g.(g_ti)) o then (c_O ()) else x) (g.(g_kg)).

(** The payloads' scopes, all the sorts: [ext_vec ti n Bi (zeros n)]
    written out. *)
Ltac2 bo_of (g : gs) (bi : constr list) : constr :=
  build_vec (List.init (g.(g_nint)) (fun o =>
    if nth_bool (g.(g_ti)) o then
      match List.nth_opt bi (cnt_before (g.(g_ti)) o) with Some x => x | None => (c_O ()) end
    else (c_O ()))).

(** [f x₁ … xₙ] with [f] an application: one application. *)
Ltac2 app_flat (f : constr) (xs : constr list) : constr :=
  let (h, a) := Names.split_app f in Names.app h (List.append (Array.to_list a) xs).

Ltac2 sub_arr (b : constr array) (i : int) (k : int) : constr list := Array.to_list (Array.sub b i k).

(** [change] at each match of [p] ([f] gives the replacement, from the
    bindings), until none is left. *)
Ltac2 rec change_all (p : pattern) (f : (unit -> unit) -> constr array -> constr) : unit :=
  let hit := { contents := false } in
  Std.change (Some p) (f (fun () => hit.(contents) := true)) (Names.concl ());
  if hit.(contents) then change_all p f else ().

(** [p] (a constant, or a pattern with no variables) occurs in the
    goal: one traversal. *)
Ltac2 occurs (p : pattern) (c : constr) : bool :=
  let hit := { contents := false } in
  (* the first match ends the traversal: nothing is rebuilt *)
  let _ := Control.case (fun () =>
    Std.change (Some p) (fun _ => hit.(contents) := true; Control.zero Not_found) (Names.concl ()); Control.zero Not_found) in
  let _ := c in
  hit.(contents).

(** ** Nodes *)

(** The universe constraints [names]'s lemmas on a family's nodes need
    (as [Names.univs_node] does for the sort's). *)
Ltac2 univs_fam (a0 : constr) (a1 : constr) (a2 : constr) (a3 : constr) (a4 : constr) (a5 : constr) : unit :=
  let _ := constr:(@fsubst $a0 $a1 $a2 $a3 $a4 $a5) in let _ := constr:(@fsubst_rel $a0 $a1 $a2 $a3 $a4 $a5) in
  let _ := constr:(@fnode_id $a0 $a1 $a2 $a3 $a4 $a5) in let _ := constr:(@ffch_apply $a0 $a1 $a2 $a3 $a4 $a5) in
  let _ := constr:(@ffch_fuse $a0 $a1 $a2 $a3 $a4 $a5) in
  ().

Ltac2 carrier (g : gs) (bi : constr list) : constr option :=
  match fam_of (g.(g_sig)) (g.(g_gii)) with
  | Some fc => fam_carrier fc bi (cnt_before (g.(g_ti)) (g.(g_gii)))
  | None => None
  end.

(** Likewise [G]'s terms at [KG], the sort's scope varying. *)
Ltac2 gcarrier (g : gs) (bi : constr list) (kg : constr list) : constr option :=
  let comps := List.concat (List.init (g.(g_nint)) (fun o =>
    if nth_bool (g.(g_tg)) o then
      [if Int.equal o (g.(g_gii)) then (c_O ())
       else if nth_bool (g.(g_ti)) o then
         (match List.nth_opt bi (cnt_before (g.(g_ti)) o) with Some x => x | None => (c_O ()) end)
       else (match List.nth_opt kg (cnt_before (g.(g_tg)) o) with Some x => x | None => (c_O ()) end)]
    else [])) in
  fam_carrier (g.(g_g)) comps (cnt_before (g.(g_tg)) (g.(g_gii))).

(** The node [f … gi K L (gsub … a G KG) t] is. *)
Ltac2 node_of (sc : ((constr * constr) * syn) list ref) (f : constr) (g : gs) (t : constr) : constr :=
  let s := syn_get sc (g.(g_n)) (g.(g_sig)) (g.(g_cs)) in
  let (n, sig, gi, ht, cs, ks) := (g.(g_n), g.(g_sig), g.(g_gi), g.(g_ht), g.(g_cs), s.(s_ks)) in
  let bi := canon_bi g in
  let bo := bo_of g bi in
  let term := Names.app constr:(@pterm) [n; sig; gi; bo] in
  let tv := Names.app constr:(@tv) [n; sig; gi; ht; bo; cs] in
  let sub := Names.app constr:(@SingleNamesLaws.lsub) [n; sig; gi; ht; bo; cs; ks] in
  let l := Names.app constr:(@subst_law) [n; sig; gi; ht; bo; cs; ks; syn_all s; syn_vars s] in
  let termc := match carrier g bi with Some c => c | None => term end in
  if Constr.equal f (g.(g_kl)) then Names.app constr:(@csubst) [termc; tv; sub; l; g.(g_nn); g.(g_mm); g.(g_a); t]
  else
    let kg := build_vec (canon_kg g) in
    let fl := Names.app constr:(@gfam_law)
                [n; sig; gi; ht; build_vec bi; cs; ks; syn_all s; syn_vars s; g.(g_g); f; fam_laws s (g.(g_g)) f; kg] in
    let (_, ta) := Names.split_app (Constr.type fl) in
    let (tT, ts) := (Array.get ta 4, Array.get ta 5) in
    let tT := match gcarrier g bi (canon_kg g) with Some c => c | None => tT end in
    univs_fam termc tv sub l tT ts;
    Names.app constr:(@fsubst) [termc; tv; sub; l; tT; ts; fl; g.(g_nn); g.(g_mm); g.(g_a); t].

(** [c] with every substitution in it a node, innermost first: nested
    ones (in a chain, or in an adjustment's terms) at once. *)
Ltac2 has (ps : pattern list) (c : constr) : bool :=
  List.exist (fun p => match Control.case (fun () => Pattern.matches_subterm p c) with Val _ => true | Err _ => false end) ps.

(** ** Emptying the descents *)

(** [c] is [S (S … b)]: how many. *)
Ltac2 rec peel (c : constr) (b : constr) : int option :=
  if Constr.equal c b then Some 0 else
  match is_app (c_S ()) 1 c with
  | Some x => match peel (Array.get x 0) b with Some k => Some (Int.add k 1) | None => None end
  | None => None
  end.

Ltac2 rec succ_n (k : int) (c : constr) : constr := if Int.le k 0 then c else Names.app (c_S ()) [succ_n (Int.sub k 1) c].

(** The global sort of a family's [j]th. *)
Ltac2 glob_of (t : bool list) (j : int) : int :=
  let rec go o k l := match l with
                      | [] => o
                      | b :: r => if b then (if Int.equal k 0 then o else go (Int.add o 1) (Int.sub k 1) r) else go (Int.add o 1) k r
                      end in
  go 0 j t.

(** A substitution along a descent, read: the raw's pieces, the family
    and its function, its scopes [K L] (written out), the descent. *)
Ltac2 Type rs := { r_n : constr; r_sig : constr; r_gi : constr; r_gii : int; r_ht : constr; r_bi : constr list;
                   r_cs : constr; r_kl : constr; r_nn : constr; r_mm : constr; r_a : constr; r_f : constr;
                   r_ti : bool list; r_tf : bool list; r_nint : int; r_x : constr; r_kg : constr list }.

(** The payloads' scopes of a raw's [Bo]: its sorts'. *)
Ltac2 bi_of_bo (ti : bool list) (bo : constr list) : constr list :=
  List.concat (List.mapi (fun o y => if nth_bool ti o then [y] else []) bo).

(** [S] along [up]s of a [gsub]: the [gsub], read. *)
Ltac2 rec root_gsub (sb : constr) : gs option :=
  match is_app constr:(@up) 8 sb with
  | Some x => root_gsub (Array.get x 7)
  | None => gs_of sb
  end.

(** [amorph … a K L (top_step … X) v]: the raw's pieces, [X]. *)
Ltac2 amorph_parts (c : constr) : (constr array * constr) option :=
  match is_app constr:(@amorph) 14 c with
  | Some x =>
      match is_app constr:(@top_step) 10 (Array.get x 12) with
      | Some y => Some (x, Array.get y 9)
      | None => None
      end
  | None => None
  end.

(** The record [mksub … (fun K' L' x v => amorph … a K' L' (top_step … x) v) X …]
    is: the raw's pieces. *)
Ltac2 record_parts (c : constr) : (constr array * constr * constr) option :=
  match is_app constr:(@mksub) 12 c with
  | Some x =>
      let sp := Array.get x 9 in
      let rec under4 k c := if Int.equal k 0 then Some c else
                             match Constr.Unsafe.kind c with
                             | Constr.Unsafe.Lambda _ b => under4 (Int.sub k 1) b
                             | _ => None
                             end in
      match under4 4 sp with
      | Some b =>
          match is_app constr:(@amorph) 14 b with
          | Some y =>
              let pre := Array.sub y 0 10 in
              if Array.for_all Constr.Unsafe.is_closed pre then Some (pre, Array.get x 10, Array.get x 2) else None
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Ltac2 rs_of_raw (pre : constr array) (f : constr) (x : constr) : rs option :=
  match int_of_nat (Array.get pre 0), int_of_nat (Array.get pre 2), list_of_vec (Array.get pre 4) with
  | Some nint, Some gii, Some bo =>
      let fi := Names.app (c_fnth ()) [Array.get pre 0; Array.get pre 1; Array.get pre 2] in
      let ti := mask_of fi in
      Some { r_n := Array.get pre 0; r_sig := Array.get pre 1; r_gi := Array.get pre 2; r_gii := gii; r_ht := Array.get pre 3;
             r_bi := bi_of_bo ti bo; r_cs := Array.get pre 5; r_kl := Array.get pre 6; r_nn := Array.get pre 7;
             r_mm := Array.get pre 8; r_a := uncast (Array.get pre 9); r_f := f; r_ti := ti; r_tf := mask_of f;
             r_nint := nint; r_x := x; r_kg := [] }
  | _, _, _ => None
  end.

(** The family whose function [f] is, by its type
    ([forall g K L, sub sig G g K L -> …], or [klt sig G]), of the
    syntax [sig]. *)
Ltac2 fun_fam_ty (sig : constr) (f : constr) : constr option :=
  let ty := Constr.type f in
  let of_sub b :=
    match is_app constr:(@subm) 6 b with
    | Some x => if Constr.equal (Array.get x 1) sig then
                  (match is_app constr:(@f_mask) 2 (Array.get x 2) with Some y => Some (Array.get y 1) | None => None end)
                else None
    | None => None
    end in
  match is_app constr:(@klt) 3 ty with
  | Some x => if Constr.equal (Array.get x 1) sig then Some (Array.get x 2) else None
  | None =>
      let rec skip k t :=
        match Constr.Unsafe.kind t with
        | Constr.Unsafe.Prod b r => if Int.equal k 0 then of_sub (Constr.Binder.type b) else skip (Int.sub k 1) r
        | _ => None
        end in
      skip 3 ty
  end.

(** The family whose function [f] is: a sort's own (its function in the
    syntax's tuple), else by [f]'s type. *)
Ltac2 fun_fam (sc : ((constr * constr) * syn) list ref) (n : constr) (sig : constr) (cs : constr) (f : constr) : constr option :=
  let s := syn_get sc n sig cs in
  let ks := s.(s_ks) in
  let rec own o :=
    match kl_of ks o with
    | Some k => if Constr.equal k f then fam_of sig o else own (Int.add o 1)
    | None => None
    end in
  match own 0 with
  | Some fF => Some fF
  | None => fun_fam_ty sig f
  end.

(** The substitution [S] of an application [f … g K L S t], read. *)
Ltac2 rs_of_sub (sc : ((constr * constr) * syn) list ref) (fn : constr) (k : constr) (l : constr) (sb : constr) : rs option :=
  let rec under_ups s := match is_app constr:(@up) 8 s with Some x => under_ups (Array.get x 7) | None => s end in
  match is_app constr:(@narrow) 9 (under_ups sb) with
  | Some y =>
      (* [narrow f] (along [up]s): [f]'s substitution, on the family inside *)
      match root_gsub (Array.get y 7) with
      | Some g =>
          let x := Names.app constr:(@sx) [g.(g_n); g.(g_sig); Names.app constr:(@f_mask) [g.(g_n); Array.get y 3]; g.(g_gi); k; l; sb] in
          Some { r_n := g.(g_n); r_sig := g.(g_sig); r_gi := g.(g_gi); r_gii := g.(g_gii); r_ht := g.(g_ht); r_bi := g.(g_bi);
                 r_cs := g.(g_cs); r_kl := g.(g_kl); r_nn := g.(g_nn); r_mm := g.(g_mm); r_a := g.(g_a); r_f := Array.get y 3;
                 r_ti := g.(g_ti); r_tf := mask_of (Array.get y 3); r_nint := g.(g_nint); r_x := x; r_kg := [] }
      | None => None
      end
  | None =>
  match root_gsub sb with
  | Some g =>
      let (_, sa) := Names.split_app sb in
      let x := Names.app constr:(@sx) [g.(g_n); g.(g_sig); Array.get sa 2; g.(g_gi); k; l; sb] in
      Some { r_n := g.(g_n); r_sig := g.(g_sig); r_gi := g.(g_gi); r_gii := g.(g_gii); r_ht := g.(g_ht); r_bi := g.(g_bi);
             r_cs := g.(g_cs); r_kl := g.(g_kl); r_nn := g.(g_nn); r_mm := g.(g_mm); r_a := g.(g_a); r_f := g.(g_g);
             r_ti := g.(g_ti); r_tf := g.(g_tg); r_nint := g.(g_nint); r_x := x; r_kg := g.(g_kg) }
  | None =>
      (* the record [on] computes to (along [up]s: their descent) *)
      let r0 := under_ups sb in
      match record_parts r0 with
      | Some (pre, x, t) =>
          (* the record's family: the function's *)
          (match fun_fam sc (Array.get pre 0) (Array.get pre 1) (Array.get pre 5) fn with
           | Some f =>
               if Constr.equal r0 sb then rs_of_raw pre f x
               else rs_of_raw pre f (Names.app constr:(@sx) [Array.get pre 0; Array.get pre 1; t; Array.get pre 2; k; l; sb])
           | None => None
           end)
      | None => None
      end
  end
  end.

(** The user's variable constructor [c] of a family with [m] sorts, at
    the scopes [K] and the variable [v]: [c (get m 0 K) … (get m (m-1) K) v]. *)
Ltac2 ctor_app (c : constr) (m : int) (k : constr) (v : constr) : constr :=
  let mm := nat_of_int m in
  let g := Env.instantiate reference:(get) in
  Names.app c (List.append (List.init m (fun j => Names.app g [mm; nat_of_int j; k])) [v]).

(** The user's variable constructor of sort [gi], at [K] and [v]. *)
Ltac2 ctor_at (sig : constr) (cs : constr) (gii : int) (k : constr) (v : constr) : constr option :=
  match tuple_nth cs gii, fam_of sig gii with
  | Some c, Some f =>
      let m := cnt_true (mask_of f) in
      let fl := { RedFlags.beta_iota with Std.rConst := [reference:(get)] } in
      Some (Std.eval_cbn fl (ctor_app c m k v))
  | _, _ => None
  end.

(** The family [F] at [L]: the type of a substitution's result. *)
Ltac2 fam_ty (n : constr) (f : constr) (l : constr) : constr :=
  Names.app constr:(@fam_at) [Names.app constr:(@cnt) [Names.app constr:(@f_mask) [n; f]; n]; l; Names.app constr:(@f_fam) [n; f]].

(** [⟦ · | a ⟧ : adj T (S N) (S M)], over [T N M a]: elaborated once. *)
Ltac2 lift_tpl () : constr :=
  let rec under4 k c := if Int.equal k 0 then c else
                         match Constr.Unsafe.kind c with
                         | Constr.Unsafe.Lambda _ b => under4 (Int.sub k 1) b
                         | _ => Control.throw Not_found
                         end in
  under4 4 (strip_casts constr:(fun (T : nat -> Type) (nn mm : nat) (a : adj T nn mm) => (⟦ · | a ⟧ : adj T (S nn) (S mm)))).

(** [d] times [lift]: the template instantiated, the scopes counted (no
    typing of the growing term). *)
Ltac2 liftn_c (d : int) (a : constr) : constr :=
  if Int.le d 0 then a else
  match is_app constr:(@adj) 3 (Constr.type a) with
  | Some x =>
      let tpl := lift_tpl () in
      let tT := Array.get x 0 in
      let rec go d nn mm a :=
        if Int.le d 0 then a else
        go (Int.sub d 1) (Names.app (c_S ()) [nn]) (Names.app (c_S ()) [mm])
           (Constr.Unsafe.substnl [a; mm; nn; tT] 0 tpl) in
      go d (Array.get x 1) (Array.get x 2) a
  | None =>
      let rec go d a := if Int.le d 0 then a else go (Int.sub d 1) constr:(⟦ · | $a ⟧) in
      go d a
  end.

(** The vector [xs] of all the sorts, [ti]'s kept. *)
Ltac2 restr_l (t : bool list) (xs : constr list) : constr list := bi_of_bo t xs.

(** All the sorts' scopes from [ti]'s [bi] (others [0]). *)
Ltac2 ext_l (nint : int) (t : bool list) (bi : constr list) (rest : int -> constr) : constr list :=
  List.init nint (fun o => if nth_bool t o then
                             match List.nth_opt bi (cnt_before t o) with Some x => x | None => (c_O ()) end
                           else rest o).

(** One weakening step of sort [j] at [Bo] (all the sorts' scopes): the
    payload [w] at [k] substituted by [⟦ \ · as _ ⟧]. *)
Ltac2 shift_step (r : rs) (ks : constr) (j : int) (bo : constr list) (k : constr) (w : constr) : constr * constr * constr :=
  let (n, sig, gi, cs, nint, ti) := (r.(r_n), r.(r_sig), r.(r_gi), r.(r_cs), r.(r_nint), r.(r_ti)) in
  let jc := nat_of_int j in
  let fj := Names.app (c_fnth ()) [n; sig; jc] in
  let tj := mask_of fj in
  let nj := match List.nth_opt bo j with Some x => x | None => (c_O ()) end in
  let bo' := set_nth bo j (Names.app (c_S ()) [nj]) in
  let bj := List.mapi (fun i x => if Int.equal (glob_of tj i) j then (c_O ()) else x) (restr_l tj bo) in
  let bjv := build_vec bj in
  let bjfull := build_vec (ext_l nint tj bj (fun _ => (c_O ()))) in
  let kgj := restr_l ti (List.init nint (fun o => if nth_bool tj o then (c_O ()) else
                                                  if Int.equal o (r.(r_gii)) then k else
                                                  match List.nth_opt bo o with Some x => x | None => (c_O ()) end)) in
  let kgjv := build_vec kgj in
  let klj := match kl_of ks j with Some f => f | None => Control.throw Not_found end in
  let fi := match fam_of sig (r.(r_gii)) with Some f => f | None => Control.throw Not_found end in
  let k1 := build_vec (restr_l ti (set_nth bo (r.(r_gii)) k)) in
  let l1 := build_vec (restr_l ti (set_nth bo' (r.(r_gii)) k)) in
  let pt := pterm_u n sig jc bjfull in
  let sh := strip_casts constr:((⟦ \ · as _ ⟧ : adj $pt $nj (S $nj))) in
  let gs := Names.app constr:(@gsub) [n; sig; jc; constr:(stt); bjv; cs; klj; nj; Names.app (c_S ()) [nj]; sh; fi; kgjv] in
  let xj := Names.app constr:(@rgen) [Names.app constr:(@f_mask) [n; fj]; Names.app constr:(@f_mask) [n; Names.app (c_fnth ()) [n; sig; gi]];
                                      n; jc; nj; Names.app (c_S ()) [nj]; bjv; kgjv] in
  let _ := (k1, l1, gs) in
  (Names.app constr:(@gfsub) [n; sig; jc; constr:(stt); bjv; cs; ks; fi; r.(r_kl); kgjv; nj; Names.app (c_S ()) [nj]; sh; w], xj, bjfull).

(** [gfsub … a t] (each step's display, nested) as [Names.sub_body]
    writes a syntax's substitution, the form [cbn] leaves. *)
Ltac2 rec user_form (cache : (constr * constr option) list ref) (c : constr) : constr :=
  match is_app constr:(@gfsub) 14 c with
  | Some x =>
      Names.sub_at cache constr:(True) (Names.app constr:(@gfsub) (Array.to_list (Array.sub x 0 10)))
        [Array.get x 10; Array.get x 11; Array.get x 12; user_form cache (Array.get x 13)]
  | None => c
  end.

Ltac2 nth_c (l : constr list) (i : int) : constr := match List.nth_opt l i with Some x => x | None => (c_O ()) end.

(** [g] is sort [gii]'s own family. *)
Ltac2 own_fam (sig : constr) (gii : int) (g : constr) : bool :=
  match fam_of sig gii with Some f => Constr.equal f g | None => false end.

(** The payloads' scopes, all the sorts, the substituted sort's at [0]. *)
Ltac2 bo_full (nint : int) (ti : bool list) (gii : int) (bi : constr list) : constr :=
  build_vec (set_nth (ext_l nint ti bi (fun _ => (c_O ()))) gii (c_O ())).

(** The user's substitution application, as [names] writes it back
    ([Names.sub_body] of [lsub] on the sort's own family, of [gfsub] on
    another, [f] its function). *)
Ltac2 mk_app (cache : (constr * constr option) list ref) (n : constr) (sig : constr) (gi : constr) (gii : int) (ht : constr) (ti : bool list) (nint : int)
    (bi : constr list) (cs : constr) (ks : constr) (nn : constr) (mm : constr) (a : constr) (g : constr) (kg : constr list)
    (f : constr) (t : constr) : constr :=
  let sub :=
    if own_fam sig gii g then Names.app constr:(@lsub) [n; sig; gi; ht; bo_full nint ti gii bi; cs; ks]
    else Names.app constr:(@gfsub) [n; sig; gi; ht; build_vec bi; cs; ks; g; f; build_vec kg] in
  Names.sub_at cache constr:(True) sub [nn; mm; a; t].

Ltac2 mk_desc (n : constr) (sig : constr) (gi : constr) (gii : int) (ti : bool list) (nint : int)
    (bi : constr list) (nn : constr) (mm : constr) (g : constr) (kg : constr list) : constr :=
  let mg := Names.app constr:(@f_mask) [n; g] in
  if own_fam sig gii g then
    Names.app constr:(@rhere1) [mg; n; gi; nn; mm; bo_full nint ti gii bi]
  else Names.app constr:(@rgen) [Names.app constr:(@f_mask) [n; Names.app (c_fnth ()) [n; sig; gi]]; mg; n; gi; nn; mm;
                                 build_vec bi; build_vec kg].

(** [f … gi K L S t] (or a variable's morphism), [S] along a descent: the
    substitution at the root, and the proof. *)
Ltac2 empty_with (sc : ((constr * constr) * syn) list ref) (r : rs) (f : constr) (kv : constr) (lv : constr) (t : constr) (c : constr) : (constr * constr) option :=
  match list_of_vec kv with
  | None => None
  | Some kl =>
  let (n, sig, gi, gii, ht, cs, nint, ti, tf) := (r.(r_n), r.(r_sig), r.(r_gi), r.(r_gii), r.(r_ht), r.(r_cs), r.(r_nint), r.(r_ti), r.(r_tf)) in
  let s := syn_get sc n sig cs in
  let ks := s.(s_ks) in
  let kglob o := nth_c kl (cnt_before tf o) in
  let bi := set_nth (r.(r_bi)) (cnt_before ti gii) (c_O ()) in
  let bo := ext_l nint ti bi (fun _ => (c_O ())) in
  match peel (kglob gii) (r.(r_nn)) with
  | None => None
  | Some d =>
  (* the steps of the other sorts, and the payloads' scopes past them *)
  let cnts := List.init nint (fun o =>
    if Int.equal o gii then Some 0 else
    if (if nth_bool ti o then nth_bool tf o else false) then peel (kglob o) (nth_c bo o) else Some 0) in
  if List.exist (fun x => match x with None => true | Some _ => false end) cnts then None else
  let cnt o := match List.nth_opt cnts o with Some (Some k) => k | _ => 0 end in
  let steps := List.concat (List.init nint (fun o => List.init (cnt o) (fun _ => o))) in
  let bo' := List.init nint (fun o => if Int.equal (cnt o) 0 then nth_c bo o else kglob o) in
  let bi' := restr_l ti bo' in
  let kg' := restr_l tf (List.init nint (fun o => if Int.equal o gii then (c_O ()) else if nth_bool ti o then (c_O ()) else kglob o)) in
  let (bov, bov', biv', kgv') := (build_vec bo, build_vec bo', build_vec bi', build_vec kg') in
  let (nn, mm, a) := (r.(r_nn), r.(r_mm), r.(r_a)) in
  let (dn, dm) := (succ_n d nn, succ_n d mm) in
  let dc := nat_of_int d in
  let fF := r.(r_f) in
  let fi := Names.app (c_fnth ()) [n; sig; gi] in
  let x' := mk_desc n sig gi gii ti nint bi' dn dm fF kg' in
  let hf := fam_laws s fF f in
  let disp a0 := mk_app (s.(s_sb)) n sig gi gii ht ti nint bi' cs ks dn dm (liftn_c d a0) fF kg' f t in
  match steps with
  | [] =>
      let rhs := disp a in
      if Int.equal d 0 then
        (* at the root: the same substitution, by conversion *)
        Some (rhs, Names.app constr:(@eq_refl) [fam_ty n fF lv; c])
      else
      let pf := Names.app constr:(@asub_liftn) [n; sig; gi; ht; cs; ks; syn_all s; fF; f; hf; bov; dc; nn; mm; a; kv; lv; r.(r_x); x'; t] in
      Some (rhs, pf)
  | _ =>
      (* the scopes after each step, and that they are past [Bo] *)
      let rec scan bo0 js := (match js with [] => [] | j :: js => let b := set_nth bo0 j (Names.app (c_S ()) [nth_c bo0 j]) in b :: scan b js end) in
      let bos := scan bo steps in
      let lebo_s j b := Names.app constr:(@lebo_S) [n; gi; nat_of_int j; build_vec b] in
      let rec hs prev hprev js bs :=
        match js, bs with
        | j :: js, b :: bs =>
            let h := (match hprev with None => lebo_s j prev | Some hp => Names.app constr:(@lebo_trans) [n; gi; bov; build_vec prev; build_vec b; hp; lebo_s j prev] end) in
            (j, prev, b, h) :: hs b (Some h) js bs
        | _, _ => []
        end in
      let chain := hs bo None steps bos in
      let hm := match List.last_opt chain with Some (_, _, _, h) => h | None => Control.throw Not_found end in
      let tT := pterm_u n sig gi bov in
      let tU := pterm_u n sig gi bov' in
      let wk := Names.app constr:(@wkp) [n; sig; gi; cs; ks; bov; bov'; hm] in
      (* the steps on [u] at [k]: the display, and the proof *)
      let walk k u :=
        let rec go hprev w q ch :=
          match ch with
          | [] => (w, q)
          | (j, prev, b, h) :: ch =>
              let (w', xj, bj) := shift_step r ks j prev k w in
              let jc := nat_of_int j in
              let hj := lebo_s j prev in
              let neq := Names.app constr:(@neq_eqb) [jc; gi; Names.app constr:(@eq_refl) [constr:(bool); constr:(false)]] in
              let sh1 := Names.app constr:(@wkp_shift1) [n; sig; gi; cs; ks; syn_all s; build_vec prev; jc; constr:(stt); neq; bj; hj; k; w; xj] in
              let q' :=
                match hprev, q with
                | Some hp, Some q =>
                    let comp := Names.app constr:(@wkp_comp) [n; sig; gi; ht; cs; ks; syn_all s; syn_vars s; bov; build_vec prev; build_vec b; hp; hj; h; k; u] in
                    let g := Names.app constr:(@wkp) [n; sig; gi; cs; ks; build_vec prev; build_vec b; hj; k] in
                    constr:(eq_trans (eq_sym $comp) (eq_trans (f_equal $g $q) $sh1))
                | _, _ => sh1
                end in
              go (Some h) w' (Some q') ch
          end in
        go None u None chain in
      let fresh_k := Names.fresh @k in
      let lam2 (body : constr -> constr -> constr) :=
        Names.lam_in fresh_k (c_nat ()) (fun k =>
          let fresh_u := Names.fresh @u in
          let ut := Std.eval_cbn RedFlags.all (Names.app tT [k]) in
          Names.lam_in fresh_u ut (fun u => body k u)) in
      let ucache := s.(s_sb) in
      (* [hdisp] and [e] are built under the same names: the steps once *)
      let walked := { contents := [] } in
      let walk1 k u :=
        match List.find_opt (fun (k', u', _) => if Constr.equal k k' then Constr.equal u u' else false) (walked.(contents)) with
        | Some (_, _, r) => r
        | None => let r := walk k u in walked.(contents) := (k, u, r) :: walked.(contents); r
        end in
      let hdisp := lam2 (fun k u => let (w, _) := walk1 k u in user_form ucache w) in
      let e := lam2 (fun k u => match walk1 k u with (_, Some q) => q | (_, None) => Control.throw Not_found end) in
      let pe := Names.app constr:(@pmap_ext) [tT; tU; wk; hdisp; e; nn; mm; a] in
      (* shown one map a step: [a <&> h₁ <&> … <&> hₘ], one map by [pmap_pmap] *)
      let lam_at (ti : constr) (body : constr -> constr -> constr) :=
        Names.lam_in fresh_k (c_nat ()) (fun k =>
          let fresh_u := Names.fresh @u in
          let ut := Std.eval_cbn RedFlags.all (Names.app ti [k]) in
          Names.lam_in fresh_u ut (fun u => body k u)) in
      let rec maps ch prevT acc g q :=
        match ch with
        | [] => (acc, q)
        | (j, prev, b, _) :: ch =>
            let tI := pterm_u n sig gi (build_vec b) in
            let h := lam_at prevT (fun k u => let (w, _, _) := shift_step r ks j prev k u in user_form ucache w) in
            let acc' := Names.app constr:(@pmap) [prevT; tI; h; nn; mm; acc] in
            let g' := lam_at tT (fun k u => Names.app h [k; Names.app g [k; u]]) in
            let q' := match q with
                      | None => Names.app constr:(@eq_refl) [Names.app constr:(@adj) [tI; nn; mm]; acc']
                      | Some q =>
                          let fe := Names.app constr:(@f_equal)
                                      [Names.app constr:(@adj) [prevT; nn; mm]; Names.app constr:(@adj) [tI; nn; mm];
                                       Names.app constr:(@pmap) [prevT; tI; h; nn; mm]; acc;
                                       Names.app constr:(@pmap) [tT; prevT; g; nn; mm; a]; q] in
                          let pp := Names.app constr:(@pmap_pmap) [tT; prevT; tI; h; g; nn; mm; a] in
                          Names.app constr:(@eq_trans) [Names.app constr:(@adj) [tI; nn; mm]; acc';
                                                        Names.app constr:(@pmap) [prevT; tI; h; nn; mm; Names.app constr:(@pmap) [tT; prevT; g; nn; mm; a]];
                                                        Names.app constr:(@pmap) [tT; tI; g'; nn; mm; a]; fe; pp]
                      end in
            maps ch tI acc' g' (Some q')
        end in
      let id_k := lam_at tT (fun _ u => u) in
      let (a1, qopt) := maps chain tT a id_k None in
      let q := match qopt with Some q => q | None => Control.throw Not_found end in
      (* [pmap wk a = pmap hdisp a = a1] *)
      let pe := Names.app constr:(@eq_trans) [Names.app constr:(@adj) [tU; nn; mm];
                  Names.app constr:(@pmap) [tT; tU; wk; nn; mm; a]; Names.app constr:(@pmap) [tT; tU; hdisp; nn; mm; a]; a1;
                  pe; Names.app constr:(@eq_sym) [Names.app constr:(@adj) [tU; nn; mm]; a1; Names.app constr:(@pmap) [tT; tU; hdisp; nn; mm; a]; q]] in
      let fa := Names.fresh @a0 in
      let lam := Names.lam_in fa (Names.app constr:(@adj) [tU; nn; mm]) disp in
      let p1 := Names.app constr:(@asub_empty) [n; sig; gi; ht; cs; ks; syn_all s; syn_vars s; fF; f; hf; bov; bov'; hm; dc; nn; mm; a; kv; lv; r.(r_x); x'; t] in
      let rhs := disp a1 in
      let ty := fam_ty n fF lv in
      let mid := disp (Names.app constr:(@pmap) [tT; tU; wk; nn; mm; a]) in
      let pf := Names.app constr:(@eq_trans) [ty; c; mid; rhs; p1;
                  Names.app constr:(@f_equal) [Names.app constr:(@adj) [tU; nn; mm]; ty; lam;
                                               Names.app constr:(@pmap) [tT; tU; wk; nn; mm; a]; a1; pe]] in
      Some (rhs, pf)
  end
  end
  end.

Ltac2 empty_one (sc : ((constr * constr) * syn) list ref) (c : constr) : (constr * constr) option :=
  match amorph_parts c with
  | Some (x, xd) =>
      match int_of_nat (Array.get x 2) with
      | Some gii =>
          match fam_of (Array.get x 1) gii, ctor_at (Array.get x 1) (Array.get x 5) gii (Array.get x 10) (Array.get x 13) with
          | Some fF, Some t =>
              match rs_of_raw (Array.sub x 0 10) fF xd with
              | Some r => empty_with sc r (r.(r_kl)) (Array.get x 10) (Array.get x 11) t c
              | None => None
              end
          | _, _ => None
          end
      | None => None
      end
  | None =>
      match kl_app c with
      | Some (f, _, kv, lv, sb, t) =>
          match (match is_app constr:(@gsub) 12 sb with Some x => Some x | None => is_app constr:(@asub) 11 sb end) with
          | Some _ => None
          | None =>
              match rs_of_sub sc f kv lv sb with
              | Some r => empty_with sc r f kv lv t c
              | None => None
              end
          end
      | None => None
      end
  end.

Ltac2 is_refl (pf : constr) : bool :=
  let (h, _) := Names.split_app pf in Constr.equal h constr:(@eq_refl).

(** [c] with every substitution in it a node, top-down: a node's term,
    and its adjustment when the matcher finds a substitution in it, at
    once.  Under binders, nothing (a term there may have free
    variables). *)
(** [h] is the constant [r]. *)
Ltac2 is_const (r : Std.reference) (h : constr) : bool :=
  match Constr.Unsafe.kind h, r with
  | Constr.Unsafe.Constant c _, Std.ConstRef c' => Constant.equal c c'
  | Constr.Unsafe.Constructor c _, Std.ConstructRef c' => Constructor.equal c c'
  | _, _ => false
  end.

(** [t] a variable of a sort other than the substitution's (its
    constructor among the syntax's, [cs], at another sort): unchanged by
    the substitution but for its scope of the substitution's sort, now
    [M] ([subst_on a (tmvar v)] is [tmvar v] at [M]), by conversion.  The
    constructor's arguments are the family's scopes, in the sorts'
    order, then the variable. *)
Ltac2 passive_var (g : gs) (t : constr) : constr option :=
  (* another sort in the family, checked first: none in a one-sort
     family, where this is every node *)
  let rec others i l := match l with [] => false | b :: l =>
    if b then (if Int.equal i (g.(g_gii)) then others (Int.add i 1) l else true) else others (Int.add i 1) l end in
  if Bool.neg (others 0 (g.(g_tg))) then None else
  let (h, ta) := Names.split_app t in
  match Constr.Unsafe.kind h with
  | Constr.Unsafe.Constructor _ _ =>
      let rec go o l :=
        match l with
        | c :: l =>
            if Constr.equal c h then
              (if Int.equal o (g.(g_gii)) then None else
               let p := cnt_before (g.(g_tg)) (g.(g_gii)) in
               if Int.lt p (Int.sub (Array.length ta) 1) then
                 (let ta' := Array.copy ta in Array.set ta' p (g.(g_mm)); Some (Names.app h (Array.to_list ta')))
               else None)
            else go (Int.add o 1) l
        | [] => None
        end in
      if nth_bool (g.(g_tg)) (g.(g_gii)) then go 0 (tuple_elems (g.(g_cs))) else None
  | _ => None
  end.

(** ** Commuting: a substitution of [gj] outside one of [gi], pushed in

    When [gj]'s payloads have no [gi] ([nthb gi tj = false]) and [gi]'s
    payloads are at [b]'s scope in [gj]: [t [a] [b] = t [b] [h <$> a]],
    [h] substituting [b] in a payload ([asub_commute], [bmap_asub]). *)

Ltac2 comm_one (sc : ((constr * constr) * syn) list ref) (c : constr) : (constr * constr) option :=
  match app_of c with
  | None => None
  | Some (f, gj0, inner) =>
  match app_of inner with
  | None => None
  | Some (f', gi0, tm) =>
  if Bool.neg (Constr.equal f f') then None else
  match Some gj0, Some gi0 with
  | Some gj, Some gi =>
    let (gii, gji, nint) := (gi.(g_gii), gj.(g_gii), gi.(g_nint)) in
    let (ti, tj, tf) := (gi.(g_ti), gj.(g_ti), gi.(g_tg)) in
    if Bool.neg (Constr.equal (gi.(g_g)) (gj.(g_g))) then None else
    if Int.equal gii gji then None else
    (* [b]'s payloads have no [gi]; and when [a]'s have no [gj] either,
       only the lower sort goes inside *)
    if nth_bool tj gii then None else
    let indep := Bool.neg (nth_bool ti gji) in
    if (if indep then Int.lt gii gji else false) then None else
    let ba := set_nth (ext_l nint ti (gi.(g_bi)) (fun _ => (c_O ()))) gii (c_O ()) in
    let (nb, mb, b) := (gj.(g_nn), gj.(g_mm), gj.(g_a)) in
    (* [a]'s payloads [d] past [b]'s scope in [gj] *)
    let dopt := if indep then Some 0 else peel (nth_c ba gji) nb in
    match dopt with
    | None => None
    | Some d =>
    (* [b]'s payloads at [a]'s scopes *)
    let bb := List.init nint (fun o => if Int.equal o gji then (c_O ()) else if nth_bool tj o then nth_c ba o else (c_O ())) in
    let bj_ok := List.for_all (fun o => if nth_bool tj o then Constr.equal (nth_c bb o) (nth_c (ext_l nint tj (gj.(g_bi)) (fun _ => (c_O ()))) o) else true)
                   (List.filter (fun o => Bool.neg (Int.equal o gji)) (List.init nint (fun o => o))) in
    if (if indep then false else Bool.neg bj_ok) then None else
    let bb := if indep then set_nth (ext_l nint tj (gj.(g_bi)) (fun _ => (c_O ()))) gji (c_O ()) else bb in
    let ba' := if indep then ba else set_nth ba gji (succ_n d mb) in
    let (n, sig, cs) := (gi.(g_n), gi.(g_sig), gi.(g_cs)) in
    let s := syn_get sc n sig cs in
    let ks := s.(s_ks) in
    let (gic, gjc) := (gi.(g_gi), gj.(g_gi)) in
    let (bav, ba'v, bbv) := (build_vec ba, build_vec ba', build_vec bb) in
    let (na, ma, a) := (gi.(g_nn), gi.(g_mm), gi.(g_a)) in
    let fF := gi.(g_g) in
    (* the scopes: [K] of [tm], [Lm] after [a], [L] after both, [Lm'] after [b] *)
    let kfull o := if Int.equal o gii then na else if nth_bool ti o then nth_c (gi.(g_bi)) (cnt_before ti o) else nth_c (gi.(g_kg)) (cnt_before tf o) in
    let kl := List.init nint kfull in
    let lml := set_nth kl gii ma in
    let ll := set_nth lml gji mb in
    let lm'l := set_nth kl gji mb in
    let (kv, lmv, lv, lm'v) := (build_vec (restr_l tf kl), build_vec (restr_l tf lml), build_vec (restr_l tf ll), build_vec (restr_l tf lm'l)) in
    let bjl := restr_l tj bb in
    let bil' := restr_l ti ba' in
    let kg3 := restr_l tf (List.init nint (fun o => if Int.equal o gji then (c_O ()) else if nth_bool tj o then (c_O ()) else nth_c kl o)) in
    let kg4 := restr_l tf (List.init nint (fun o => if Int.equal o gii then (c_O ()) else if nth_bool ti o then (c_O ()) else nth_c lm'l o)) in
    let mti := Names.app constr:(@f_mask) [n; Names.app (c_fnth ()) [n; sig; gic]] in
    let mtj := Names.app constr:(@f_mask) [n; Names.app (c_fnth ()) [n; sig; gjc]] in
    let x1 := mk_desc n sig gic gii ti nint (gi.(g_bi)) na ma fF (gi.(g_kg)) in
    let x2 := mk_desc n sig gjc gji tj nint (gj.(g_bi)) nb mb fF (gj.(g_kg)) in
    let x3 := mk_desc n sig gjc gji tj nint bjl nb mb fF kg3 in
    let x4 := mk_desc n sig gic gii ti nint bil' na ma fF kg4 in
    let hij := Names.app constr:(@neq_eqb) [gic; gjc; Names.app constr:(@eq_refl) [constr:(bool); constr:(false)]] in
    let hfr := Names.app constr:(@eq_refl) [constr:(bool); constr:(false)] in
    let hf := fam_laws s fF f in
    let kli := gi.(g_kl) in
    let inner' := mk_app (s.(s_sb)) n sig gjc gji (gj.(g_ht)) tj nint bjl cs ks nb mb b fF kg3 f tm in
    let disp a0 := mk_app (s.(s_sb)) n sig gic gii (gi.(g_ht)) ti nint bil' cs ks na ma a0 fF kg4 f inner' in
    let ty := fam_ty n fF lv in
    if indep then
      let pf := Names.app constr:(@asub_swap)
                  [n; sig; gic; gjc; gi.(g_ht); gj.(g_ht); hij; hfr; cs; ks; syn_all s; syn_vars s; bbv; bav; nb; mb; b;
                   hfr; fF; f; hf; na; ma; a; kv; lmv; lm'v; lv; x1; x2; x3; x4; tm] in
      Some (disp a, pf)
    else
    let dc := nat_of_int d in
    let refl_n := Names.app constr:(@eq_refl) [(c_nat ()); nth_c ba gji] in
    let hn := Names.app constr:(@comm_hnd) [n; gjc; bav; dc; nb; refl_n] in
    let hj := Names.app constr:(@comm_hjd) [n; gjc; bav; dc; nb; mb; refl_n; Names.app constr:(@eq_refl) [constr:(bool); (c_true ())]] in
    let hle := Names.app constr:(@comm_hle) [n; gjc; succ_n d mb; bav] in
    let hbb := Names.app constr:(@comm_hbb) [n; mtj; gjc; bav] in
    let p1 := Names.app constr:(@asub_commute)
                [n; sig; gic; gjc; gi.(g_ht); gj.(g_ht); hij; hfr; cs; ks; syn_all s; syn_vars s; bbv; bav; ba'v; nb; mb; b;
                 hn; hj; hle; hbb; fF; f; hf; na; ma; a; kv; lmv; lm'v; lv; x1; x2; x3; x4; tm] in
    let bm := Names.app constr:(@bmap) [n; sig; gic; gjc; gj.(g_ht); hij; hfr; cs; ks; bbv; bav; ba'v; nb; mb; b; hn; hj; hle; hbb] in
    (* [h]: [b], lifted [d] times, on a payload at [k] *)
    let fi := match fam_of sig gii with Some x => x | None => Control.throw Not_found end in
    let tT := pterm_u n sig gic bav in
    let tU := pterm_u n sig gic ba'v in
    let bl := liftn_c d b in
    let (dn, dm) := (succ_n d nb, succ_n d mb) in
    let kgk k := restr_l ti (List.init nint (fun o => if Int.equal o gji then (c_O ()) else if nth_bool tj o then (c_O ()) else
                                                      if Int.equal o gii then k else nth_c ba o)) in
    let at_k k := (build_vec (restr_l ti (set_nth ba gii k)), build_vec (restr_l ti (set_nth ba' gii k))) in
    let lam2 (body : constr -> constr -> constr) :=
      let fk := Names.fresh @k in
      Names.lam_in fk (c_nat ()) (fun k =>
        let fu := Names.fresh @u in
        let ut := Std.eval_cbn RedFlags.all (Names.app tT [k]) in
        Names.lam_in fu ut (fun u => body k u)) in
    let ucache := s.(s_sb) in
    let hdisp := lam2 (fun k u =>
      let (kk, lk) := at_k k in
      let _ := (kk, lk) in
      user_form ucache (Names.app constr:(@gfsub) [n; sig; gjc; gj.(g_ht); build_vec bjl; cs; ks; fi; kli; build_vec (kgk k); dn; dm; bl; u])) in
    let e := lam2 (fun k u =>
      let xk := mk_desc n sig gjc gji tj nint bjl dn dm fi (kgk k) in
      Names.app constr:(@bmap_liftn) [n; sig; gic; gjc; gj.(g_ht); hij; hfr; cs; ks; syn_all s; bbv; bav; ba'v; nb; mb; b; hn; hj; hle; hbb;
                                      dc; refl_n; Names.app constr:(@comm_same) [n; gjc; succ_n d mb; bav]; k; u; xk]) in
    let pe := Names.app constr:(@pmap_ext) [tT; tU; bm; hdisp; e; na; ma; a] in
    let fa := Names.fresh @a0 in
    let lam := Names.lam_in fa (Names.app constr:(@adj) [tU; na; ma]) disp in
    let a1 := Names.app constr:(@pmap) [tT; tU; hdisp; na; ma; a] in
    let am := Names.app constr:(@pmap) [tT; tU; bm; na; ma; a] in
    let rhs := disp a1 in
    let pf := Names.app constr:(@eq_trans) [ty; c; disp am; rhs; p1;
                Names.app constr:(@f_equal) [Names.app constr:(@adj) [tU; na; ma]; ty; lam; am; a1; pe]] in
    Some (rhs, pf)
    end
  | _, _ => None
  end
  end
  end.

(** The syntax [n sig] of a substitution in the goal (along [asub] or
    [gsub], or a sort's declared [subst]): the matcher's traversals,
    each ended by its first match. *)
Ltac2 first_sub () : (constr * constr * syn option) option :=
  let r := { contents := None } in
  let grab p f :=
    match r.(contents) with
    | Some _ => ()
    | None =>
        let _ := Control.case (fun () =>
          Std.change (Some p) (fun b => r.(contents) := f b; Control.zero Not_found) (Names.concl ()); Control.zero Not_found) in ()
    end in
  (* the user's [subst] first: what goals are written with *)
  grab pat:(@NamesLaws.subst _ _ ?s _ _ _ _)
    (fun b => match subst_args (Array.get b 0) with Some x => Some (Array.get x 0, Array.get x 1, Some (syn_mk x)) | None => None end);
  grab pat:(@asub ?a ?b _ _ _ _ _ _ _ _ _) (fun b => Some (Array.get b 0, Array.get b 1, None));
  grab pat:(@gsub ?a ?b _ _ _ _ _ _ _ _ _ _) (fun b => Some (Array.get b 0, Array.get b 1, None));
  (* a substitution on another family, only when nothing else is there
     (what [cbn] leaves of it is along [gsub]) *)
  grab pat:(@NamesLaws.subst_on _ _ _ _ ?s _ _ _ _)
    (fun b => match subst_on_args (Array.get b 0) with Some x => Some (Array.get x 0, Array.get x 1, Some (syn_mk x)) | None => None end);
  r.(contents).

(** ** Back: the nodes as the user's substitutions *)

(** A substitution as the laws unfold it, as the user's: the user's
    substitution ([lsub] or [gfsub], to be written as [Names.sub_body]
    writes it) and its [N M a t]: [kget sig sig gi ks gi K L (asub … a F) t]
    is [lsub … a t]; a function along [gsub … (kget sig sig gi ks) a G KG]
    is [gfsub … a t]. *)
Ltac2 fold_back (c : constr) : (constr * constr list) option :=
  let (h, a) := Names.split_app c in
  if (if Constr.equal h constr:(@kget) then Int.equal (Array.length a) 10 else false) then
    match is_app constr:(@asub) 11 (Array.get a 8) with
    | Some x =>
        (* [asub n sig gi Ht Bo cs kl N M a F] *)
        Some (Names.app constr:(@lsub) [Array.get x 0; Array.get x 1; Array.get x 2; Array.get x 3; Array.get x 4; Array.get x 5;
                                        Array.get a 4],
              [Array.get x 7; Array.get x 8; Array.get x 9; Array.get a 9])
    | None => None
    end
  else
    match (if user_app c then kl_app c else None) with
    | Some (f, _, _, _, sb, t) =>
        match is_app constr:(@gsub) 12 sb with
        | Some x =>
            (* [gsub n sig gi Ht Bi cs kl N M a G KG], [kl] the laws' [kget sig sig gi ks] *)
            match is_app constr:(@kget) 5 (Array.get x 6) with
            | Some y =>
                Some (Names.app constr:(@gfsub) [Array.get x 0; Array.get x 1; Array.get x 2; Array.get x 3; Array.get x 4; Array.get x 5;
                                                 Array.get y 4; Array.get x 10; f; Array.get x 11],
                      [Array.get x 7; Array.get x 8; Array.get x 9; t])
            | None => None
            end
        | None => None
        end
    | None => None
    end.

(** Top-down, as [node_deep]: the term, and the adjustment when there is
    something to fold in it. *)
Ltac2 rec back_deep cache (li : inductive list) (ps : pattern list) (d : int) (c : constr) : constr :=
  if Names.is_lit li c then c else
  let deep_in x := if has ps x then back_deep cache li ps 0 x else x in
  let r :=
    if Int.equal d 0 then
      match fold_back c with
      | Some (sub, args) =>
          (match args with
           | [n; m; a; t] => Some (Names.sub_at cache constr:(True) sub [n; m; deep_in a; deep_in t])
           | _ => None
           end)
      | None => None
      end
    else None in
  match r with
  | Some u => u
  | None => Constr.Unsafe.map_with_binders (fun d _ => Int.add d 1)
              (fun d x => if Int.equal d 0 then (if has ps x then back_deep cache li ps d x else x) else x) d c
  end.

(** The body of the user's variable constructor for sort [gi] in [cs]
    ([fun K v => c … v]), under its two binders. *)
Ltac2 ctor_body (sig : constr) (cs : constr) (gi : constr) : constr option :=
  match int_of_nat gi with
  | Some gii =>
      match tuple_nth cs gii, fam_of sig gii with
      | Some c, Some f =>
          Some (ctor_app c (cnt_true (mask_of f)) (Constr.Unsafe.make (Constr.Unsafe.Rel 2)) (Constr.Unsafe.make (Constr.Unsafe.Rel 1)))
      | _, _ => None
      end
  | None => None
  end.

(** The law's variable [tv … K v] ([x], its eight arguments), with the
    user's constructor (by conversion: [var] has primitive projections);
    [None] when it has none.  The constructors' bodies are kept in
    [cache]. *)
Ltac2 tv_user (cache : ((constr * constr) * constr option) list ref) (x : constr array) : constr option :=
  let body sig cs gi :=
    match List.find_opt (fun ((c, g), _) => if Constr.equal c cs then Constr.equal g gi else false) (cache.(contents)) with
    | Some (_, b) => b
    | None => let b := ctor_body sig cs gi in cache.(contents) := ((cs, gi), b) :: cache.(contents); b
    end in
  match body (Array.get x 1) (Array.get x 5) (Array.get x 2) with
  | Some b =>
      let (n, sig, gi, bo, k) := (Array.get x 0, Array.get x 1, Array.get x 2, Array.get x 4, Array.get x 6) in
      let mask := Names.app constr:(@f_mask) [n; Names.app (c_fnth ()) [n; sig; gi]] in
      let kv := Names.app constr:(@restr) [mask; n; Names.app constr:(@upd) [n; gi; k; bo]] in
      Some (Constr.Unsafe.substnl [Array.get x 7; kv] 0 b)
  | None => None
  end.

(** The law's variables [tv … K v], with the user's constructor. *)
Ltac2 unfold_tvs () : unit :=
  let cache := Ref.ref [] in
  change_all pat:(@tv ?a ?b ?c ?d ?e ?f ?g ?h)
    (fun hit x =>
       match tv_user cache x with
       | Some u => hit (); u
       | None => Names.app constr:(@tv) (Array.to_list x)
       end).

Ltac2 post () : unit :=
  unfold_tvs ();
  (* the nodes are written back as the syntax's substitutions by
     [Names.names_post] ([Names.sub_body]); what is left is the laws'
     functions ([kget]) written out *)
  if Bool.neg (occurs pat:(@kget) constr:(@kget)) then () else
  let li := Names.lit_inds () in
  let cache := { contents := [] } in
  let ps := [pat:(@kget _ _ _ _ _); pat:(@gsub _ _ _ _ _ _ _ _ _ _ _ _)] in
  change_all pat:(@kget ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j)
    (fun hit b => let c := Names.app constr:(@kget) (Array.to_list b) in
              (let r := back_deep cache li ps 0 c in (if Constr.equal r c then () else hit ()); r));
  change_all pat:(?a ?b ?c ?d (@gsub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 (@kget ?e07a ?e07b ?e07c ?e07d ?e07e) ?e08 ?e09 ?e10 ?e11 ?e12) ?z)
    (fun hit b =>
       let kg := Names.app constr:(@kget) (sub_arr b 10 5) in
       let gsb := Names.app constr:(@gsub) (List.concat [sub_arr b 4 6; [kg]; sub_arr b 15 5]) in
       let c := app_flat (Array.get b 0) [Array.get b 1; Array.get b 2; Array.get b 3; gsb; Array.get b 20] in
       (let r := back_deep cache li ps 0 c in (if Constr.equal r c then () else hit ()); r)).

(** [f x₁ … xₖ], beta-reduced when [f] is a [fun]. *)
Ltac2 rec beta_app (f : constr) (xs : constr list) : constr :=
  match xs with
  | [] => f
  | x :: xs' =>
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Lambda _ b => beta_app (Constr.Unsafe.substnl [x] 0 b) xs'
      | _ => Names.app f xs
      end
  end.

(** [s] (through [up]s, down to [asub] or [gsub]) at the family [F]: the
    same substitution when [F] has the same sorts, by conversion. *)
Ltac2 rec at_fam (f : constr) (s : constr) : constr option :=
  let (h, a) := Names.split_app s in
  let k := Array.length a in
  let at_i i x := let a' := Array.copy a in Array.set a' i x; Names.app h (Array.to_list a') in
  if is_const reference:(up) h then
    (if Int.equal k 8 then
       match at_fam f (Array.get a 7) with
       | Some s1 => Some (at_i 7 s1)
       | None => None
       end
     else None)
  else if is_const reference:(asub) h then (if Int.equal k 11 then Some (at_i 10 f) else None)
  else if is_const reference:(gsub) h then (if Int.equal k 12 then Some (at_i 10 f) else None)
  else None.

(** A sort's function calls a function of a family no sort's own: one
    defined with it (a mutual fixpoint), or one whose type says so.  Only
    the bodies' terms are read (not the binders' types or the matches'
    return types), and each constant once. *)
Ltac2 other_funs (sig : constr) (ks : constr) : bool :=
  let rec owns o := match kl_of ks o with Some k => k :: owns (Int.add o 1) | None => [] end in
  let own := owns 0 in
  let seen := { contents := own } in
  let found := { contents := false } in
  let rec scan c :=
    if found.(contents) then () else
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Fix _ _ _ bs => if Int.gt (Array.length bs) 1 then (found.(contents) := true) else Array.iter scan bs
    | Constr.Unsafe.Constant _ _ =>
        if List.exist (Constr.equal c) (seen.(contents)) then () else
        (seen.(contents) := c :: seen.(contents);
         match fun_fam_ty sig c with Some _ => (found.(contents) := true) | None => () end)
    | Constr.Unsafe.Lambda _ b => scan b
    | Constr.Unsafe.LetIn _ v b => scan v; scan b
    | Constr.Unsafe.Prod _ _ => ()
    | Constr.Unsafe.Cast t _ _ => scan t
    | Constr.Unsafe.Case _ _ _ x bl => scan x; Array.iter scan bl
    | _ => Constr.Unsafe.iter scan c
    end in
  List.iter (fun k => scan (unfold_const k)) own;
  found.(contents).

(** A function over another family's substitution (a mutually
    inductive family's function passing its substitution on) is only met
    on a syntax with two families of the same sorts: a family no sort's
    own (whose function a sort's calls), or two sorts' own families
    alike.  Read off the first
    substitution's syntax (its probe stops there), so that other
    syntaxes' goals are not traversed for it. *)
Ltac2 fam_maps (fs : (constr * constr) option) (ks : unit -> constr) : bool :=
  match fs with
  | None => true
  | Some (_, sig) =>
      let unf x := match Constr.Unsafe.kind x with
        | Constr.Unsafe.Constant k _ => Names.const_body k x
        | _ => x end in
      let rec fams l := match is_app (c_cons ()) 3 (unf l) with
        | Some x => Array.get x 1 :: fams (Array.get x 2)
        | None => [] end in
      let ms := List.map mask_of (fams sig) in
      let rec dup ms := match ms with
        | [] => false
        | m :: ms => if List.exist (List.equal Bool.equal m) ms then true else dup ms end in
      if dup ms then true else other_funs sig (ks ())
  end.

(** ** Reading substitutions for the normaliser

    What [names_norm] is given to read a syntax's substitutions with
    ([Names.reader]): at a subterm, the node it is and why.  The user's
    function along [asub] or [gsub] is its node by conversion, at the
    function's own family; a variable of a passive sort under it is the
    variable; what [cbn] leaves (a variable's [var_at] or morphism, a
    substitution along [up]s, [narrow] or the record [on] computes to)
    is its node at the root, with the emptying lemma's proof.  Nothing is
    rewritten in the goal: the normaliser composes the proofs with its
    own. *)
Ltac2 Type rstate := { rs_sc : ((constr * constr) * syn) list ref; mutable rs_fm : bool option;
                       rs_multi : bool; rs_fs : (constr * constr) option;
                       rs_si : (constr * subst_info option) list ref;
                       mutable rs_vl : (constr * constr) list option;
                       rs_vi : (constr * (constr * constr) option) list ref }.

(** How [subst] reads along an instance ([subst_info_of]), once per
    instance. *)
Ltac2 rs_info (st : rstate) (s : constr) : subst_info option :=
  match List.find_opt (fun (a, _) => Constr.equal a s) (st.(rs_si).(contents)) with
  | Some (_, x) => x
  | None => let x := subst_info_of s in st.(rs_si).(contents) := (s, x) :: st.(rs_si).(contents); x
  end.

(** A syntax's functions [ks], by instance search, once per signature. *)
Ltac2 rs_ks (st : rstate) (n : constr) (sig : constr) : constr := (syn_get (st.(rs_sc)) n sig (c_tt ())).(s_ks).

(** [fam_maps], once per call. *)
Ltac2 rs_fam_maps (st : rstate) : bool :=
  match st.(rs_fm) with
  | Some b => b
  | None =>
      let ks () := match st.(rs_fs) with Some (n, sig) => rs_ks st n sig | None => (c_tt ()) end in
      let b := fam_maps (st.(rs_fs)) ks in st.(rs_fm) := Some b; b
  end.

(** The node of a substitution at the root ([app_of]'s reading): [None]
    for a passive variable, given as the variable. *)
Ltac2 root_view (st : rstate) (occ : constr) (c : constr) (pf : constr option) : Names.view option :=
  match app_of c with
  | Some (f, g, t) =>
      (match passive_var g t with
       | Some t' => Some { Names.v_occ := occ; Names.v_as := (match pf with Some _ => occ | None => t' end); Names.v_node := t'; Names.v_pf := pf; Names.v_ty := Constr.type t'; Names.v_repl := true; Names.v_next := None; Names.v_copy := false }
       | None =>
           let nd := node_of (st.(rs_sc)) f g t in
           Some { Names.v_occ := occ; Names.v_as := (match pf with Some _ => occ | None => nd end); Names.v_node := nd; Names.v_pf := pf;
                  Names.v_ty := constr:(True); Names.v_repl := false; Names.v_next := None; Names.v_copy := false }
       end)
  | None => None
  end.

(** [c] (an application of a function to a substitution along [up]s down
    to [asub] or [gsub]) at the function's family, when it has another
    with the same sorts. *)
Ltac2 at_fun_fam (st : rstate) (c : constr) : constr :=
  if Bool.neg (rs_fam_maps st) then c else
  match (if user_app c then kl_app c else None) with
  | Some (f, g0, k, l, sb, t) =>
      (match root_gsub sb with
       | Some g =>
           (match fun_fam (st.(rs_sc)) (g.(g_n)) (g.(g_sig)) (g.(g_cs)) f with
            | Some fF =>
                if Constr.equal fF (g.(g_g)) then c else
                (match at_fam fF sb with
                 | Some sb' => app_flat f [g0; k; l; sb'; t]
                 | None => c
                 end)
            | None => c
            end)
       | None => c
       end)
  | None => c
  end.

(** What [cbn] leaves, at the root by the emptying lemma ([empty_one]).
    A reflexivity is kept unless [c] is the root form itself: the
    normaliser rewrites a node already normal only when it has a proof,
    and [c] (a substitution of one sort on a family of another, or
    lifted past another sort's binder) is to be written as the root
    form. *)
Ltac2 empty_form (st : rstate) (c : constr) : (constr * constr option) option :=
  match empty_one (st.(rs_sc)) c with
  | Some (r, pf) => Some (r, (if (if is_refl pf then Constr.equal r c else false) then None else Some pf))
  | None => None
  end.

(** A variable's substitution, [var_at f … v]: the user's function on the
    variable, [kl f (c K v)], by conversion. *)
Ltac2 var_at_form (st : rstate) (c : constr) : constr option :=
  match is_app constr:(@var_at) 10 c with
  | Some x =>
      (match int_of_nat (Array.get x 2) with
       | Some o =>
           (match kl_of (rs_ks st (Array.get x 0) (Array.get x 1)) o with
            | Some kl => Some (Names.app kl [Array.get x 3; Array.get x 4; Array.get x 5; Array.get x 6;
                                             beta_app (Array.get x 8) [Array.get x 4; Array.get x 9]])
            | None => None
            end)
       | None => None
       end)
  | None => None
  end.

(** [c], a substitution application, at the root: the user's function
    along [asub] or [gsub] (or the laws' [lsub], [gfsub]), at the
    function's family, and the proof ([None]: by conversion). *)
Ltac2 root_form (st : rstate) (c : constr) : (constr * constr option) option :=
  let c := if is_subst c then (match subst_user_with (rs_info st) c with Some c' => c' | None => c end) else c in
  let c := if (let (h0, _) := Names.split_app c in is_const reference:(var_at) h0) then
             (match var_at_form st c with Some c' => c' | None => c end) else c in
  let (h, args) := Names.split_app c in
  let laws := if is_const reference:(SingleNamesLaws.lsub) h then true else is_const reference:(gfsub) h in
  if is_const reference:(amorph) h then empty_form st c else
  let n := Array.length args in
  if Int.lt n 5 then (if laws then Some (c, None) else None) else
  let (hb, _) := Names.split_app (Array.get args (Int.sub n 2)) in
  if (if is_const reference:(asub) hb then true else is_const reference:(gsub) hb) then Some (at_fun_fam st c, None)
  else if is_const reference:(up) hb then empty_form st (at_fun_fam st c)
  else if (if is_const reference:(narrow) hb then true else is_const reference:(mksub) hb) then
    (if is_const reference:(narrow) h then None else empty_form st c)
  else if laws then Some (c, None)
  else None.

(** [c]'s head is one the reader reads. *)
Ltac2 sub_head (c : constr) : bool :=
  let (h, args) := Names.split_app c in
  if is_subst c then true
  else if is_const reference:(var_at) h then true
  else if is_const reference:(amorph) h then true
  else if is_const reference:(SingleNamesLaws.lsub) h then true
  else if is_const reference:(gfsub) h then true
  else
    let n := Array.length args in
    if Int.lt n 5 then false else
    let (hb, _) := Names.split_app (Array.get args (Int.sub n 2)) in
    if is_const reference:(asub) hb then true
    else if is_const reference:(gsub) hb then true
    else if is_const reference:(up) hb then true
    else if is_const reference:(narrow) hb then true
    else is_const reference:(mksub) hb.

(** *** Several sorts: a stack of substitutions, sorted

    [t [a₁] … [aₙ]], each [aᵢ] of some sort: each at the root, and a
    substitution of one sort outside one of another pushed inside when
    the laws allow ([comm_one]), all the way down, as the commuting law
    orders them.  Read as a whole, so that the normaliser is given the
    stack it would have read after commuting, level by level
    ([v_next]), with one proof for the top. *)

Ltac2 last_arg (r : constr) : constr := let (_, a) := Names.split_app r in Array.get a (Int.sub (Array.length a) 1).

Ltac2 with_last (r : constr) (x : constr) : constr :=
  let (h, a) := Names.split_app r in
  let a := Array.copy a in
  Array.set a (Int.sub (Array.length a) 1) x;
  Names.app h (Array.to_list a).

(** The type of a substitution application: the user's family at the
    result's scopes, or its node's. *)
Ltac2 lvl_ty (st : rstate) (r : constr) : constr :=
  match is_app constr:(@NamesLaws.subst) 7 r with
  | Some x => Names.app (Array.get x 0) [Array.get x 4]
  | None =>
  match is_app constr:(@NamesLaws.subst_on) 9 r with
  | Some x =>
      let (t, m) := (Array.get x 3, Array.get x 6) in
      (match Constr.Unsafe.kind t with
       | Constr.Unsafe.Lambda _ b => Constr.Unsafe.substnl [m] 0 b
       | _ => Names.app t [m]
       end)
  | None =>
  match (if user_app r then kl_app r else None) with
  | Some (_, _, _, l, sb, _) =>
      (match gs_of sb with
       | Some g => fam_ty (g.(g_n)) (g.(g_g)) l
       | None => Control.zero Not_found
       end)
  | None =>
  match app_of r with
  | Some (f, g, t) => Names.node_ty (node_of (st.(rs_sc)) f g t)
  | None => Control.zero Not_found
  end
  end
  end
  end.

(** [p : x = y] then [q : y = z] ([None]: by conversion). *)
Ltac2 trans (st : rstate) (x : constr) (y : constr) (z : constr) (p : constr option) (q : constr option) : constr option :=
  match p, q with
  | None, _ => q
  | Some _, None => p
  | Some p, Some q => Some (Names.app constr:(@eq_trans) [lvl_ty st y; x; y; z; p; q])
  end.

(** [r]'s term [t], [t = t'] by [pt]: [r] with [t'], and [r = r'] when
    [pt] is a proof. *)
Ltac2 congr (st : rstate) (r : constr) (t' : constr) (pt : constr option) : constr * constr option :=
  let r' := with_last r t' in
  match pt with
  | None => (r', None)
  | Some pt =>
      let t := last_arg r in
      (* [t] may be what [cbn] leaves, [t'] is at the root: its type *)
      let aty := lvl_ty st t' in
      let fn := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make None Constr.Binder.Relevant aty)
                  (with_last r (Constr.Unsafe.make (Constr.Unsafe.Rel 1)))) in
      (r', Some (Names.app constr:(@f_equal) [aty; lvl_ty st r; fn; t; t'; pt]))
  end.

(** [c] sorted, and [c = c'] *)
Ltac2 rec sort_at (st : rstate) (c : constr) : (constr * constr option) option :=
  match root_form st c with
  | None => None
  | Some (r, p0) =>
      let t := last_arg r in
      let (r1, p1) :=
        match (if sub_head t then sort_at st t else None) with
        | Some (t', pt) => if Constr.equal t t' then (r, None) else congr st r t' pt
        | None => (r, None)
        end in
      Some (insert st c r1 (trans st c r r1 p0 p1))
  end
(* [r]'s term sorted; [r]'s substitution pushed in as far as it goes *)
with insert (st : rstate) (x : constr) (r : constr) (p : constr option) : constr * constr option :=
  match (if user_app r then comm_one (st.(rs_sc)) r else None) with
  | None => (r, p)
  | Some (rhs, pc) =>
      let p := trans st x r rhs p (Some pc) in
      let inner := last_arg rhs in
      let (inner', pi) := insert st inner inner None in
      if Constr.equal inner inner' then (rhs, p) else
      let (r2, pg) := congr st rhs inner' pi in
      (r2, trans st x rhs r2 p pg)
  end.

(** [pf], with each stack it mentions bound once ([Names.let_sharing]):
    the steps ([trans], [congr]) mention the stacks over and over, and
    the stacks contain one another.  Only the steps are walked: a law's
    proof is large, and mentions a stack only as an argument. *)
Ltac2 share_stack (pf : constr) : constr :=
  let ents := { contents := [] } in
  (* looked up by depth, which equal stacks share *)
  let rec depth x n := if sub_head x then depth (last_arg x) (Int.add n 1) else n in
  let key x := depth x 0 in
  let seen := { contents := FMap.empty FSet.Tags.int_tag } in
  let is_app x := match Constr.Unsafe.kind x with Constr.Unsafe.App _ _ => true | _ => false end in
  let add ty x :=
    if (if is_app x then Constr.Unsafe.is_closed x else false) then
      let k := key x in
      let l := Option.default [] (FMap.find_opt k (seen.(contents))) in
      if List.exist (Constr.equal x) l then ()
      else (seen.(contents) := FMap.add k (x :: l) (seen.(contents));
            ents.(contents) := (x, ty) :: ents.(contents))
    else () in
  let step p :=
    let (h, a) := Names.split_app p in
    if Int.equal (Array.length a) 6 then
      if Constr.equal h constr:(@eq_trans) then Some (true, a)
      else if Constr.equal h constr:(@f_equal) then Some (false, a) else None
    else None in
  let rec collect p :=
    match step p with
    | Some (true, a) =>
        let ty := Array.get a 0 in
        add ty (Array.get a 1); add ty (Array.get a 2); add ty (Array.get a 3);
        collect (Array.get a 4); collect (Array.get a 5)
    | Some (false, a) =>
        let ty := Array.get a 0 in
        add ty (Array.get a 3); add ty (Array.get a 4); collect (Array.get a 5)
    | None => ()
    end in
  collect pf;
  if Int.lt (List.length (ents.(contents))) 2 then pf else
  (* a stack's levels are in its last argument *)
  let (_, close, find) := Names.let_sharing (fun abst u => with_last u (abst (last_arg u))) key (ents.(contents)) in
  let heads := List.fold_left (fun acc (u, _) => let (f, _) := Names.split_app u in
                 if List.exist (Constr.equal f) acc then acc else f :: acc) [] (ents.(contents)) in
  let v x :=
    let (f, a) := Names.split_app x in
    if (if Int.equal (Array.length a) 0 then false else List.exist (Constr.equal f) heads)
    then (match find x with Some y => y | None => x end) else x in
  let rec put p :=
    let (h, a) := Names.split_app p in
    match step p with
    | Some (true, _) =>
        Names.app h [Array.get a 0; v (Array.get a 1); v (Array.get a 2); v (Array.get a 3); put (Array.get a 4); put (Array.get a 5)]
    | Some (false, _) =>
        Names.app h [Array.get a 0; Array.get a 1; Array.get a 2; v (Array.get a 3); v (Array.get a 4); put (Array.get a 5)]
    | None => if Int.equal (Array.length a) 0 then p else Names.app h (List.map v (Array.to_list a))
    end in
  close (put pf).

(** The stack [r] (sorted, at the root) as views, top first. *)
Ltac2 rec stack_views (st : rstate) (copy : bool) (occ : constr) (r : constr) (pf : constr option) : Names.view option :=
  match root_view st occ r pf with
  | Some v =>
      if v.(Names.v_repl) then Some v else
      let t := last_arg r in
      (* read by conversion: the term under it is the goal's own; else
         built here *)
      let (ot, oc) := match pf with
                | None => let t0 := last_arg occ in if sub_head t0 then (t0, copy) else (t, true)
                | Some _ => (t, true)
                end in
      let nx := if sub_head t then stack_views st oc ot t None else None in
      match nx with
      | Some w =>
          if w.(Names.v_repl) then
            (* the level under it a variable it leaves as it is (by
               conversion): this level is on the variable, and is
               rewritten to it even when normal (a proof by conversion) *)
            let r' := with_last r (w.(Names.v_node)) in
            let pf' := match pf with
                       | Some _ => pf
                       | None => Some (Names.app constr:(@eq_refl) [lvl_ty st r'; r'])
                       end in
            stack_views st copy occ r' pf'
          else stack_level v copy t ot nx
      | None => stack_level v copy t ot nx
      end
  | None => None
  end
(* [v] with the levels under it [nx], read from [ot] ([t] at the root) *)
with stack_level (v : Names.view) (copy : bool) (t : constr) (ot : constr) (nx : Names.view option) : Names.view option :=
      (* the node's term as the level under it is read: what this level
         is rewritten to then contains it, as written in the goal *)
      let nd := if (match nx with Some _ => Constr.equal ot t | None => true end) then v.(Names.v_node) else
                  let nd := v.(Names.v_node) in
                  let (_, na) := Names.split_app nd in
                  let o := Names.node_off nd in
                  Names.node_with nd (Array.get na o) (Array.get na (Int.add o 1)) (Array.get na (Int.add o 2)) ot in
      (* read by conversion, the proof starts from the node *)
      let as_ := if Constr.equal (v.(Names.v_as)) (v.(Names.v_node)) then nd else v.(Names.v_as) in
      Some { Names.v_occ := v.(Names.v_occ); Names.v_as := as_; Names.v_node := nd;
             Names.v_pf := v.(Names.v_pf); Names.v_ty := v.(Names.v_ty); Names.v_repl := false; Names.v_next := nx;
             Names.v_copy := copy }.

(** *** Variables computed from one

    A variable written with a function on variables, [vshift_free x w]
    or [vshift_bound w] or [rn_var r w], as the argument of
    a sort's variable constructor, [tv K (vshift_free x w)]: read as
    the substitution it is, [subst ⟦ \ x as _ ⟧ (tv K w)], by the
    function's lemma ([Context.tv_shift_free], [tv_shift_bound],
    [RenamingBase.tv_rn_var]; not by
    conversion, as [w] is not written out).  Each lemma's arguments are
    the sort's [T tv Sb], then the function's; its right side is read
    as any substitution, so a chain of such functions is a chain of
    substitutions. *)
Ltac2 var_laws () : (pattern * constr * constr) list :=
  [(pat:(@vshift_free), constr:(@vshift_free), constr:(@Context.tv_shift_free));
   (pat:(@vshift_bound), constr:(@vshift_bound), constr:(@Context.tv_shift_bound));
   (pat:(@rn_var), constr:(@rn_var), constr:(@tv_rn_var))].

(** The functions' heads and lemmas, once per call. *)
Ltac2 rs_vlaws (st : rstate) : (constr * constr) list :=
  match st.(rs_vl) with
  | Some l => l
  | None => let l := List.map (fun (_, h, lem) => (h, lem)) (var_laws ()) in st.(rs_vl) := Some l; l
  end.

(** The sort's variables and instance, [tv] and [Sb] of [Subst T tv], by
    instance search, once per family. *)
Ltac2 rs_inst (st : rstate) (tT : constr) : (constr * constr) option :=
  match List.find_opt (fun (a, _) => Constr.equal a tT) (st.(rs_vi).(contents)) with
  | Some (_, x) => x
  | None =>
      let x := Names.attempt (fun () =>
                 let (_, a) := Names.split_app constr:(@NamesLaws.subst_law $tT _ _) in
                 Some (Array.get a 1, Array.get a 2)) (fun _ => None) in
      st.(rs_vi).(contents) := (tT, x) :: st.(rs_vi).(contents); x
  end.

(** [c], [tv K (f ā)] with [f] a function of [var_laws] and [lem] its
    lemma, read by [rd] as the substitution the lemma's right side is. *)
Ltac2 var_read (st : rstate) (rd : constr -> Names.view option) (c : constr) (lem : constr) (ga : constr array)
  : Names.view option :=
  let rec prods c n := match Constr.Unsafe.kind c with Constr.Unsafe.Prod _ b => prods b (Int.add n 1) | _ => n end in
  if Bool.neg (Int.equal (Int.sub (prods (Constr.type lem) 0) 3) (Array.length ga)) then None else
  match Control.case (fun () =>
    let ty := Constr.type c in
    let (tf, ta) := Names.split_app ty in
    let k := Array.length ta in
    if Int.lt k 1 then None else
    let tT := if Int.equal k 1 then tf else Names.app tf (Array.to_list (Array.sub ta 0 (Int.sub k 1))) in
    match rs_inst st tT with
    | Some (tv, sb) =>
        let pf := Names.app lem (List.append [tT; tv; sb] (Array.to_list ga)) in
        let (_, ea) := Names.split_app (Constr.type pf) in
        let (lhs, rhs) := (Array.get ea 1, Array.get ea 2) in
        (* [c] is the lemma's left side: [tv K (f ā)], or the constructor
           [tv] unfolds to *)
        let ok := if Constr.equal lhs c then true else
                  match Names.var_term (Names.var_heads tv) c with
                  | Some (_, v) => Constr.equal v (last_arg lhs)
                  | None => false
                  end in
        if Bool.neg ok then None else
        match rd rhs with
        | Some w =>
            if w.(Names.v_repl) then None else
            let p := match w.(Names.v_pf) with
                     | None => pf
                     | Some q => Names.app constr:(@eq_trans) [ty; c; rhs; w.(Names.v_node); pf; q]
                     end in
            Some { w with Names.v_occ := c; Names.v_as := c; Names.v_pf := Some p; Names.v_copy := false }
        | None => None
        end
    | None => None
    end) with
  | Val (r, _) => r
  | Err _ => None
  end.

(** [c] a sort's variable at a function of [var_laws]: a head test
    first. *)
Ltac2 var_view (st : rstate) (rd : constr -> Names.view option) (c : constr) : Names.view option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App _ a =>
      (match Constr.Unsafe.kind (Array.get a (Int.sub (Array.length a) 1)) with
       | Constr.Unsafe.App g ga =>
           (match List.find_opt (fun (h, _) => Constr.equal h g) (rs_vlaws st) with
            | Some (_, lem) => if Constr.Unsafe.is_closed c then var_read st rd c lem ga else None
            | None => None
            end)
       | _ => None
       end)
  | _ => None
  end.

(** The reader: a head test first, closedness after. *)
Ltac2 rec read_sub (st : rstate) (c : constr) : Names.view option :=
  if Bool.neg (sub_head c) then var_view st (read_sub st) c else
  if Bool.neg (Constr.Unsafe.is_closed c) then None else
  match Control.case (fun () =>
    if st.(rs_multi) then
      (match sort_at st c with
       | Some (r, pf) => stack_views st false c r (match pf with Some p => Some (share_stack p) | None => None end)
       | None => None
       end)
    else
      (match root_form st c with Some (r, pf) => root_view st c r pf | None => None end)) with
  | Val (r, _) => r
  | Err _ => None
  end.

(** The syntax's laws seeded from the goal's first substitution, when
    read along an instance. *)
Ltac2 new_rstate (multi : bool) (fs : (constr * constr * syn option) option) : rstate :=
  let (fs, sc) := match fs with
    | Some (n, sig, y) => (Some (n, sig), (match y with Some y => [((sig, (c_tt ())), y)] | None => [] end))
    | None => (None, [])
    end in
  { rs_sc := Ref.ref sc; rs_fm := None; rs_multi := multi; rs_fs := fs; rs_si := Ref.ref [];
    rs_vl := None; rs_vi := Ref.ref [] }.

(** ** Mapped substitutions

    An opaque substitution's payloads substituted twice,
    [pmap (fun k u => subst_on c u) (pmap (fun k u => subst_on b u) a)], are substituted once by the composite
    ([pmap_fuse]), before the pass (as the user wrote it) and after it
    (as it pushed a substitution in), and the composite normalised; only
    with several sorts, as a substitution on another family needs. *)

(** [h k u], a substitution on another family of [u]: its arguments. *)
Ltac2 on_args (h : constr) : constr array option :=
  match Constr.Unsafe.kind h with
  | Constr.Unsafe.Lambda _ b1 =>
      match Constr.Unsafe.kind b1 with
      | Constr.Unsafe.Lambda bu b2 =>
          let (f, a) := Names.split_app b2 in
          if (if Constr.equal f constr:(@NamesLaws.subst_on) then Int.equal (Array.length a) 9 else false) then
            (match Constr.Unsafe.kind (Array.get a 8) with
             | Constr.Unsafe.Rel 1 => Some (Array.append a [| Constr.Binder.type bu |])
             | _ => None
             end)
          else None
      | _ => None
      end
  | _ => None
  end.

(** [pmap h (pmap g a)], [h] and [g] substitutions of the same family:
    the proof that it is [a] mapped by the composite ([pmap_fuse]). *)
Ltac2 fuse_pf (tT : constr) (tV : constr) (tU : constr) (h : constr) (g : constr) (n : constr) (m : constr) (a : constr) : constr option :=
  match on_args h, on_args g with
  | Some x, Some y =>
      (* [x]: [A tvA SA F I M P c u (T k)], [y]: [A tvA SA F I N M b u (T k)] *)
      if Bool.neg (List.for_all (fun i => Constr.equal (Array.get x i) (Array.get y i)) [0; 1; 2; 3; 4]) then None else
      if Bool.neg (Constr.equal (Array.get x 5) (Array.get y 6)) then None else
      let (c, b) := (Array.get x 7, Array.get y 7) in
      if Bool.neg (if Constr.Unsafe.is_closed c then Constr.Unsafe.is_closed b else false) then None else
      let (ca, tva, sa, fa, ia) := (Array.get x 0, Array.get x 1, Array.get x 2, Array.get x 3, Array.get x 4) in
      let (nn, mm, pp) := (Array.get y 5, Array.get x 5, Array.get x 6) in
      let cb := Names.app constr:(@compose) [ca; nn; mm; pp; c; b] in
      let lam2 body :=
        Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @k) constr:(nat))
          (Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @u) (Array.get y 9)) body))) in
      let u := Constr.Unsafe.make (Constr.Unsafe.Rel 1) in
      let f := lam2 (Names.app constr:(@NamesLaws.subst_on) [ca; tva; sa; fa; ia; nn; pp; cb; u]) in
      let e := lam2 (Names.app constr:(@NamesLaws.subst_on_comp) [ca; tva; sa; fa; ia; nn; mm; pp; c; b; u]) in
      Some (Names.app constr:(@NamesLaws.pmap_fuse) [tT; tV; tU; h; g; f; e; n; m; a])
  | _, _ => None
  end.

Ltac2 rec pmap_fuse () : bool :=
  let r := { contents := None } in
  let _ := Control.case (fun () =>
    match! goal with
    | [ |- context [ @pmap ?tV ?tU ?h ?n ?m (@pmap ?tT _ ?g _ _ ?a) ] ] =>
        match fuse_pf tT tV tU h g n m a with
        | Some pf => r.(contents) := Some pf
        | None => Control.zero Not_found
        end
    end) in
  match r.(contents) with
  | Some pf => rewrite $pf; let _ := pmap_fuse () in true
  | None => false
  end.

(** The adjustments the maps of the goal substitute by, normalised: an
    adjustment inside a substitution's is not read by the pass. *)
Ltac2 pmap_norm () : unit :=
  let acc := { contents := [] } in
  let rec scan c :=
    (match Constr.Unsafe.kind c with
     | Constr.Unsafe.App f a =>
         if (if Constr.equal f constr:(@pmap) then Int.equal (Array.length a) 6 else false) then
           (match on_args (Array.get a 2) with
            | Some x =>
                let b := Array.get x 7 in
                if Constr.Unsafe.is_closed b then
                  (if List.exist (Constr.equal b) (acc.(contents)) then () else acc.(contents) := b :: acc.(contents))
                else ()
            | None => ()
            end)
         else ()
     | _ => ()
     end);
    Constr.Unsafe.iter scan c in
  scan (Control.goal ());
  List.iter (fun b => let _ := Names.show_adj b in ()) (List.rev (acc.(contents))).

(** What [cbn] leaves of [subst a t] where the normaliser has nothing to
    rewrite (normal already, or in an adjustment's payload): the user's
    function along [asub] or [gsub], written back as [subst a t] (or
    [subst_on a t]), which it is by conversion. *)
Ltac2 refold_subst (st : rstate) : unit :=
  (* nothing to do unless a function along [asub] or [gsub] is left *)
  if Bool.neg (if occurs pat:(@asub) constr:(@asub) then true else occurs pat:(@gsub) constr:(@gsub)) then () else
  let cache := Names.new_sub_cache () in
  let li := Names.lit_inds () in
  let hit := { contents := false } in
  (* each function along a substitution read once: [subst … a] for it *)
  let seen := { contents := [] } in
  let read c f :=
    match read_sub st c with
    | Some v =>
        if v.(Names.v_repl) then None else
        let z := Names.node_to_sub cache (v.(Names.v_node)) in
        if is_subst z then
          (let (h, a) := Names.split_app z in
           let k := Array.length a in
           if Constr.equal (Array.get a (Int.sub k 1)) (Array.get (snd (Names.split_app c)) (Int.sub (Array.length (snd (Names.split_app c))) 1))
           then Some (Names.app h (Array.to_list (Array.sub a 0 (Int.sub k 1)))) else None)
        else None
    | None => None
    end in
  let along c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App _ a =>
        let k := Array.length a in
        if Int.lt k 5 then false else
        (match Constr.Unsafe.kind (Array.get a (Int.sub k 2)) with
         | Constr.Unsafe.App h _ => if Constr.equal h constr:(@asub) then true else if Constr.equal h constr:(@gsub) then true else Constr.equal h constr:(@up)
         | _ => false
         end)
    | _ => false
    end in
  let direct c :=
    if Bool.neg (along c) then None else
    match kl_app c with
    | Some (_, _, _, _, sb, t) =>
        let (h, a) := Names.split_app sb in
        if (if Constr.equal h constr:(@asub) then Int.equal (Array.length a) 11
            else if Constr.equal h constr:(@gsub) then Int.equal (Array.length a) 12 else false)
        then
          (if Constr.Unsafe.is_closed c then
             (let (ch, ca) := Names.split_app c in
              let f := Names.app ch (Array.to_list (Array.sub ca 0 (Int.sub (Array.length ca) 1))) in
              let p := match List.find_opt (fun (g, _) => Constr.equal g f) (seen.(contents)) with
                       | Some (_, p) => p
                       | None => let p := read c f in seen.(contents) := (f, p) :: seen.(contents); p
                       end in
              match p with Some p => Some (Names.app p [t]) | None => None end)
           else None)
        else None
    | None => None
    end in
  (* in a substitution, only its adjustment and its term are looked in
     (its other arguments, the syntax and the instance, are large) *)
  let rec go d c :=
    if Names.is_lit li c then c else
    match direct c with
    | Some z => hit.(contents) := true; in_subst d z
    | None =>
        if is_subst c then in_subst d c else
        if along c then
          (let (ch, ca) := Names.split_app c in
           let k := Array.length ca in
           Array.set ca (Int.sub k 1) (go d (Array.get ca (Int.sub k 1)));
           Names.app ch (Array.to_list ca))
        else Constr.Unsafe.map_with_binders (fun d _ => Int.add d 1) go d c
    end
  with in_subst d z :=
    let (h, a) := Names.split_app z in
    let k := Array.length a in
    Array.set a (Int.sub k 2) (go d (Array.get a (Int.sub k 2)));
    Array.set a (Int.sub k 1) (go d (Array.get a (Int.sub k 1)));
    Names.app h (Array.to_list a) in
  let g' := go 0 (Control.goal ()) in
  (* the goal replaced by [g'], which it is by conversion: checked by the
     kernel, not by unification *)
  if hit.(contents) then
    (let ev := Names.nocast '(_ : $g') in
     let evid := match Constr.Unsafe.kind ev with Constr.Unsafe.Evar e _ => e | _ => Control.zero Not_found end in
     Std.exact_no_check ev;
     Control.new_goal evid)
  else ().


(** ** Renamings in a substitution's adjustment *)

(** [x] is [to_adj r] at the family [t]: [Some r]. *)
Ltac2 rn_atom (t : constr) (x : constr) : constr option :=
  let (f, a) := Names.split_app x in
  if (if Constr.equal f constr:(@pmap) then Int.equal (Array.length a) 6 else false) then
    let (hf, ha) := Names.split_app (Array.get a 2) in
    if (if Constr.equal hf constr:(@noterm_elim) then Int.equal (Array.length ha) 1 else false)
    then (if Constr.equal (Array.get ha 0) t then Some (Array.get a 5) else None)
    else None
  else None.

(** [a], an adjustment of the family [t], as a renaming: its atoms
    [to_adj r] made [r] and [t] made [noterm]; [None] when it is an atom
    [to_adj r] itself, or is not a renaming (it does not type check),
    or, with [atoms], has no atom [to_adj r]. *)
Ltac2 rn_unmap (atoms : bool) (t : constr) (a : constr) : constr option :=
  match rn_atom t a with
  | Some _ => None
  | None =>
      let li := Names.lit_inds () in
      let ne := constr:(@noterm_elim) in
      (* a look for [noterm_elim] first, labels skipped: most nodes have
         no renaming atom *)
      let rec has x :=
        if Names.is_lit li x then false else
        if Constr.equal x ne then true else
        match Constr.Unsafe.kind x with
        | Constr.Unsafe.App f b => if has f then true else Array.exist has b
        | Constr.Unsafe.Lambda bd b => if has (Constr.Binder.type bd) then true else has b
        | Constr.Unsafe.Prod bd b => if has (Constr.Binder.type bd) then true else has b
        | _ => false
        end in
      if (if atoms then Bool.neg (has a) else false) then None else
      let found := { contents := false } in
      let rec go x :=
        if Names.is_lit li x then x else
        if Constr.equal x t then constr:(noterm) else
        match rn_atom t x with
        | Some r => found.(contents) := true; r
        | None => Constr.Unsafe.map go x
        end in
      let r := go a in
      if (if atoms then found.(contents) else true) then
        (* a renaming only if it type checks: a term entry, or an atom of
           the family, does not at [noterm] *)
        match Constr.Unsafe.check r with Val r => Some r | Err _ => None end
      else None
  end.

(** ** A substitution on a variable, shown as the variable

    What the pass leaves of [subst a (tv K v)], [v] not written out, when
    [a] is a renaming (no terms, its atoms renamings [to_adj r]): the
    variable [a] sends [v] to, the inverse of the reading of [var_laws].
    [a] is split at its composites, each step shown as its function on
    variables, the first one innermost: a weakening as [vshift_free x] or
    [vshift_bound] ([subst_wk_tv], [subst_wkb_tv]), an atom [to_adj r]
    as [rn_var r] ([rename_var]), and any other renaming [a'] as
    [rn_var r'], [r'] being [a'] at [noterm] with [to_adj] taken off its
    atoms ([rn_unmap]), by the equation [to_adj r' = a'], proved by the
    pass on it alone ([subst_ren_tv]); a composite by
    [subst_compose_tv].  The normal form of [a] being one, so is what is
    shown, and read again it gives [a]. *)
Ltac2 Type rec vstep := [ VWk (constr, constr list, constr -> constr)
                        (* the lemma, its arguments between [T tv Sb] and [v], the variable *)
                    | VAtom (constr, constr, constr)
                        (* [N M r] *)
                    | VRen (constr, constr, constr, constr, ident option ref)
                        (* [N M a r], the equation's hypothesis *)
                    | VComp (constr, constr, constr, constr, constr, vstep, vstep)
                        (* [N M P a b] of [compose a b], [b]'s step, [a]'s *) ].

(** The weakenings' lemmas, with their adjustment under their binders. *)
Ltac2 Type vwk := { vw_free : (constr * constr) list; vw_bound : (constr * constr) list }.

Ltac2 vs_lemmas () : vwk :=
  let adj_of lem k :=
    let rec strip c k := if Int.equal k 0 then c else
                         match Constr.Unsafe.kind c with Constr.Unsafe.Prod _ b => strip b (Int.sub k 1) | _ => c end in
    let (_, ea) := Names.split_app (strip (Constr.type lem) k) in
    let (_, la) := Names.split_app (Array.get ea 1) in
    (lem, Array.get la 5) in
  { vw_free := [adj_of constr:(@subst_wk_tv) 6; adj_of constr:(@subst_wk_tv_written) 6];
    vw_bound := [adj_of constr:(@subst_wkb_tv) 5; adj_of constr:(@subst_wkb_tv_written) 5] }.

(** [a : adj T N M] as a step on a variable, if it is a renaming. *)
Ltac2 rec vs_plan (wk : vwk) (tT : constr) (tv : constr) (sb : constr) (n : constr) (m : constr) (a : constr) : vstep option :=
  let (f, fa) := Names.split_app a in
  if (if Constr.equal f constr:(@compose) then Int.equal (Array.length fa) 6 else false) then
    let (n', p, m') := (Array.get fa 1, Array.get fa 2, Array.get fa 3) in
    match vs_plan wk tT tv sb n' p (Array.get fa 5) with
    | Some sb' =>
        (match vs_plan wk tT tv sb p m' (Array.get fa 4) with
         | Some sa => Some (VComp n' p m' (Array.get fa 4) (Array.get fa 5) sb' sa)
         | None => None
         end)
    | None => None
    end
  else
    let wkv :=
      if (if Constr.equal f constr:(@cform_id) then Int.equal (Array.length fa) 7 else false) then
        let (o, oa) := Names.split_app (Array.get fa 6) in
        let at_ l args :=
          List.find_opt (fun (_, b) => Constr.equal a (Constr.Unsafe.substnl args 0 b)) l in
        if (if Constr.equal o constr:(@ONamF) then Int.equal (Array.length oa) 12 else false) then
          let x := Array.get oa 10 in
          match at_ (wk.(vw_free)) [constr:(I); x; n; sb; tv; tT] with
          | Some (lem, _) => Some (VWk lem [n; x] (fun v => Names.app constr:(@vshift_free) [n; x; v]))
          | None => None
          end
        else if Constr.equal o constr:(@ONamB) then
          match at_ (wk.(vw_bound)) [constr:(I); n; sb; tv; tT] with
          | Some (lem, _) => Some (VWk lem [n] (fun v => Names.app constr:(@vshift_bound) [n; v]))
          | None => None
          end
        else None
      else None in
    match wkv with
    | Some s => Some s
    | None =>
        match rn_atom tT a with
        | Some r => Some (VAtom (Array.get fa 3) (Array.get fa 4) r)
        | None =>
            match rn_unmap false tT a with
            | Some r =>
                (* a renaming from [N] to [M]: not, say, an atom of the
                   family, which [rn_unmap] leaves as it is *)
                let ta := Names.app constr:(@pmap) [constr:(noterm); tT; Names.app constr:(@noterm_elim) [tT]; n; m; r] in
                (match Constr.Unsafe.check ta with
                 | Val _ => Some (VRen n m a r (Ref.ref None))
                 | Err _ => None
                 end)
            | None => None
            end
        end
    end.

(** The equations of the step's renamings ([VRen]), proved by [prove]
    as hypotheses; [false] when one is not. *)
Ltac2 rec vs_prove (prove : unit -> unit) (tT : constr) (s : vstep) : bool :=
  match s with
  | VRen n m a r e =>
      (match e.(contents) with
       | Some _ => true
       | None =>
           let id := Fresh.in_goal @vs_e in
           let goal := '(@eq (adj $tT $n $m) (@pmap noterm $tT (@noterm_elim $tT) $n $m $r) $a) in
           match Control.case (fun () =>
             Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier id))) goal
               (Some (fun () =>
                  prove ();
                  Control.enter (fun () =>
                    lazy_match! goal with
                    | [ |- ?x = ?y ] => if Constr.equal x y then Std.reflexivity () else Control.zero Not_found
                    end);
                  Control.enter (fun () => Control.zero Not_found))))) with
           | Val _ => e.(contents) := Some id; true
           | Err _ => false
           end
       end)
  | VComp _ _ _ _ _ sb sa => if vs_prove prove tT sb then vs_prove prove tT sa else false
  | _ => true
  end.

(** The variable [s] sends [v] to, and the proof of
    [subst a (tv N v) = tv M w]. *)
Ltac2 rec vs_proof (tT : constr) (tv : constr) (sb : constr) (s : vstep) (v : constr) : constr * constr :=
  match s with
  | VWk lem args w => (w v, Names.app lem (List.append (tT :: tv :: sb :: args) [v]))
  | VAtom n m r => (Names.app constr:(@rn_var) [n; m; r; v], Names.app constr:(@rename_var) [tT; tv; sb; n; m; r; v])
  | VRen n m a r e =>
      let h := match e.(contents) with Some id => Control.hyp id | None => Control.zero Not_found end in
      (Names.app constr:(@rn_var) [n; m; r; v], Names.app constr:(@subst_ren_tv) [tT; tv; sb; n; m; a; r; v; h])
  | VComp n p m a b sb' sa =>
      let (w1, p1) := vs_proof tT tv sb sb' v in
      let (w2, p2) := vs_proof tT tv sb sa w1 in
      (w2, Names.app constr:(@subst_compose_tv) [tT; tv; sb; n; p; m; a; b; v; w1; w2; p1; p2])
  end.

(** The hypotheses of the step's equations. *)
Ltac2 rec vs_hyps (s : vstep) : ident list :=
  match s with
  | VRen _ _ _ _ e => (match e.(contents) with Some id => [id] | None => [] end)
  | VComp _ _ _ _ _ sb sa => List.append (vs_hyps sb) (vs_hyps sa)
  | _ => []
  end.

Ltac2 var_show (prove : unit -> unit) : unit :=
  if Bool.neg (occurs pat:(@NamesLaws.subst) constr:(@NamesLaws.subst)) then () else
  let li := Names.lit_inds () in
  let heads := { contents := [] } in
  let heads_of tv :=
    match List.find_opt (fun (t, _) => Constr.equal t tv) (heads.(contents)) with
    | Some (_, h) => h
    | None => let h := Names.var_heads tv in heads.(contents) := (tv, h) :: heads.(contents); h
    end in
  (* the substitutions on a variable, closed, once each; in a
     substitution, only its term is looked in (its adjustment's payloads
     are read by conversion only, and its instance is large) *)
  let occs := { contents := [] } in
  let rec go c :=
    if Names.is_lit li c then () else
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App f a =>
        let k := Array.length a in
        if (if Constr.equal f constr:(@NamesLaws.subst) then Int.equal k 7 else false) then
          (match Names.var_term (heads_of (Array.get a 1)) (Array.get a 6) with
           | Some _ =>
               if List.exist (Constr.equal c) (occs.(contents)) then ()
               else if Constr.Unsafe.is_closed c then occs.(contents) := c :: occs.(contents) else ()
           | None => go (Array.get a 6)
           end)
        else if (if Constr.equal f constr:(@NamesLaws.subst_on) then Int.equal k 9 else false) then go (Array.get a 8)
        else (go f; Array.iter go a)
    | _ => Constr.Unsafe.iter go c
    end in
  go (Control.goal ());
  match occs.(contents) with
  | [] => ()
  | _ =>
      let wk := vs_lemmas () in
      let tvc := Ref.ref [] in
      (* each adjustment planned and its equations proved once *)
      let plans := { contents := [] } in
      let plan_of tT tv sb n m a :=
        match List.find_opt (fun ((t', a'), _) => if Constr.equal a a' then Constr.equal tT t' else false) (plans.(contents)) with
        | Some (_, p) => p
        | None =>
            let p := match vs_plan wk tT tv sb n m a with
                     | Some s =>
                         if vs_prove prove tT s then Some s
                         else
                           (* the equations proved before the one that
                              is not, cleared *)
                           (match vs_hyps s with
                            | [] => ()
                            | hs => Control.enter (fun () => Std.clear hs)
                            end; None)
                     | None => None
                     end in
            plans.(contents) := ((tT, a), p) :: plans.(contents); p
        end in
      let eqs := List.fold_left (fun eqs c =>
        let (_, ca) := Names.split_app c in
        let (tT, tv, sb, n, m, a, t) := (Array.get ca 0, Array.get ca 1, Array.get ca 2, Array.get ca 3, Array.get ca 4, Array.get ca 5, Array.get ca 6) in
        match plan_of tT tv sb n m a with
        | None => eqs
        | Some s =>
            let (th, ta) := Names.split_app t in
            let k := Array.length ta in
            let v := Array.get ta (Int.sub k 1) in
            let (w, pf) := vs_proof tT tv sb s v in
            (* [tv M w], written as [t] is: [h K v] with [h] a head of
               [tv], or the user's constructor of the law's [tv] *)
            let hs := heads_of tv in
            let full := if Int.lt k 2 then false else
                        let hd := if Int.equal k 2 then th else Names.app th (Array.to_list (Array.sub ta 0 (Int.sub k 2))) in
                        List.exist (Constr.equal hd) (hs.(Names.vh_full)) in
            let d := if full then Some (Names.app th (List.append (Array.to_list (Array.sub ta 0 (Int.sub k 2))) [m; w]))
                     else
                       let (vf, va) := Names.split_app tv in
                       if (if Constr.equal vf constr:(@tv) then Int.equal (Array.length va) 6 else false)
                       then tv_user tvc (Array.append va [| m; w |]) else None in
            match d with
            | Some d => (c, d, pf) :: eqs
            | None => eqs
            end
        end) [] (List.rev (occs.(contents))) in
      let hyps := List.flat_map (fun (_, p) => match p with Some s => vs_hyps s | None => [] end) (plans.(contents)) in
      (match eqs with [] => () | _ => Names.rewrite_many (List.rev eqs) end);
      match hyps with [] => () | _ => Control.enter (fun () => Std.clear hyps) end
  end.

(** ** The tactic

    [names], in one pass (see [Names] for the steps): the substitutions
    read and normalised ([names_norm_with] with [read_sub]), variables
    evaluated ([names_apply]), the nodes written back as the
    laws' substitutions ([names_post]) and in the syntax's notations
    ([post]). *)
Ltac2 rec names_pass () : unit :=
  let av := occurs pat:(@var_at) constr:(@var_at) in
  let fs := first_sub () in
  let rs := match fs with Some _ => true | None => false end in
  let rm := occurs pat:(@amorph) constr:(@amorph) in
  (* no substitution of the core: nothing to read or [post]
     (the laws' variables and functions they fold come from one) *)
  let single := if av then true else if rs then true else if rm then true else
                (* a sort's variable at a function of [var_laws] is a
                   substitution *)
                List.exist (fun (p, _, _) => occurs p constr:(I)) (var_laws ()) in
  (* several sorts: substitutions of two may commute *)
  let multi := if single then (match fs with Some (n, _, _) => (match int_of_nat n with Some k => Int.lt 1 k | None => false end) | None => false end) else false in
  (* maps of substitutions on another family: only with several sorts *)
  let pm := if multi then occurs pat:(@pmap) constr:(@pmap) else false in
  let phase := Names.phase in
  (if pm then phase "pmap" (fun () => let _ := pmap_fuse () in pmap_norm ()) else ());
  let st := new_rstate multi fs in
  phase "norm" (fun () => Names.names_norm_with (if single then read_sub st else Names.no_reader));
  phase "apply" Names.names_apply;
  phase "post" Names.names_post;
  (if single then phase "post2" post else ());
  (* a map the pass made (pushing a substitution under another sort's
     binder) is fused too, though the goal had none before *)
  (if (if pm then true else if multi then occurs pat:(@pmap) constr:(@pmap) else false)
   then (if pmap_fuse () then pmap_norm () else ()) else ());
  (if single then phase "refold" (fun () => refold_subst st) else ());
  (if single then phase "vars" (fun () => var_show names_pass) else ()).

(** ** Relation goals

    [σ ∷ Γ ⇒[ P ] Δ] is rewritten, not solved: what is left is closed by
    tactics that know nothing of [P] ([assumption], [exact H]).  With
    [Γ] built by [&], it splits into one goal per entry,
    [P Δ ((var x) [σ]) A] (marked [entry]), and one for the rest,
    [⟦ \ x as _ ⟧ ⨾ σ ∷ Γ ⇒[ P ] Δ]; the pass then computes the
    substituted variables and normalises the adjustments.  At [∅] the
    goal goes, and, by the judgement's kit (its variable rule; the kind's
    class, found by instance resolution), so do the identity from [Γ] to
    itself and an entry at a variable of [Δ].  An empty binding in [Γ]
    goes ([crel_skip_iff]), and, by the kit, while [σ] is weakened past
    [y] and [Δ] ends with an empty binding on [y], the goal is [σ]
    without that weakening to [Δ] without it ([crel_wk_skip_iff]: its
    inverse contracts the binding away).  Without a kit, the identity is
    left as its variable case ([crel_id]).  These steps are
    equivalences.

    Two more, by the kit, are not in general, but are for every
    judgement with strengthening (an entry its terms do not mention can
    be dropped), as typing judgements have: under a binder, while [σ] is
    lifted past it and the entries' values agree, the goal is the one
    below it ([crel_lift_kit]); and while [σ] is weakened past [y] and
    [Δ] ends with an entry on [y], the entry's value is forgotten
    ([crel_forget_kit]) and the empty binding left goes as above
    ([crel_wk_kit]).  [names_equiv] does not take them. *)

(** What the steps run on the goals they make (equations of
    adjustments, look-ups): the look-up at the top and the pass, not the
    whole of [names]. *)
Ltac2 mutable names_fwd : unit -> unit := fun () => names_pass ().

Ltac2 fail0 () := Control.zero (Tactic_failure None).

(** [x = y] closed when [names] left the same form on both sides. *)
Ltac2 eq_same () : unit :=
  lazy_match! goal with
  | [ |- ?x = ?y ] => if Constr.equal x y then Std.reflexivity () else fail0 ()
  | [ |- _ ] => fail0 ()
  end.

(** [f] solves the goal, or fails. *)
Ltac2 solves (f : unit -> unit) : unit := f (); Control.enter fail0.

Ltac2 rec first_of (l : (unit -> unit) list) : unit :=
  match l with [] => fail0 () | f :: r => Control.plus f (fun _ => first_of r) end.

(** An instance of the class [c], if one is found. *)
Ltac2 instance (c : constr) : constr option :=
  match Control.case (fun () =>
    let k := open_constr:(_ : $c) in
    Std.resolve_tc k;
    (* its value, not the evar, which a later backtrack would undeclare *)
    let k := Std.eval_cbv { Std.rStrength := Std.Norm; Std.rBeta := false; Std.rMatch := false; Std.rFix := false;
                            Std.rCofix := false; Std.rZeta := false; Std.rDelta := false; Std.rConst := [] } k in
    (if Constr.has_evar k then fail0 () else ()); k) with
  | Val (k, _) => Some k
  | Err _ => None
  end.

(** A kind of relation ([crel] from [Renaming], [trel] from [TeleNorm]):
    its head and arity, where [P] is (with [σ], [Γ], [Δ] after it, the
    family [T tv Sb] first), its contexts' [&] and [∅], and its lemmas. *)
Ltac2 Type relk := {
  r_rel : constr; r_n : int; r_p : int;
  r_cons : constr; r_skip : constr; r_empty : constr;
  r_split : unit -> unit;                       (* [Γ & x ~ A]: the entry and the rest *)
  r_skip_split : unit -> unit;                  (* [Γ & x]: the rest *)
  r_nil : unit -> unit;                         (* [∅] *)
  r_kit : constr array -> constr;               (* the kit's class, or [True] for none needed *)
  r_key : constr array -> constr;               (* [P], as its entries' goals start *)
  r_eq : constr array -> constr -> constr;      (* [σ = τ'], and at [τ'] *)
  r_wk : constr array -> constr -> constr;      (* past an entry, by the kit: applied to [σ' Γ Δ y B] *)
  r_wk_id : constr array -> constr -> constr;   (* the identity past an entry: applied to [Γ Δ y B] *)
  r_wk_skip : constr array -> constr -> constr; (* past an empty binding, by the kit: applied to [σ' Γ Δ y] *)
  r_wk_skip_id : constr array -> constr -> constr; (* the identity past one: applied to [Γ Δ y] *)
  r_id : constr array -> constr -> constr;      (* the identity, by the kit *)
  r_lift : constr array -> constr -> constr;    (* under a binder, by the kit: applied to [σ' Γ Δ x y A B] *)
  r_lift_eq : constr -> constr -> constr -> constr; (* its entries' equation, from [σ' A B] *)
  r_noid : unit -> unit;                        (* the identity's variable case *)
  r_evar : constr -> constr -> constr           (* the variable rule, from [P] and the kit *)
}.

(** In the form [names] leaves it. *)
Ltac2 wk_after_body () : constr :=
  constr:(fun (T : nat -> Type) (y : label) (s : adj T 0 0) =>
    @compose T 0 0 0 (@cform_id T 1 0 0 0 0 (@ONamF T 1 0 0 0 0 0 0 0 None y (fun _ => @OEnd T 1 0 0 0 0 (@IEmpty T 1 0 0)))) s).

Ltac2 rec lam_body (n : int) (c : constr) : constr :=
  if Int.equal n 0 then c else
  match Constr.Unsafe.kind c with Constr.Unsafe.Lambda _ b => lam_body (Int.sub n 1) b | _ => c end.

(** [⟦ \ yₙ ⟧ ∘ … ∘ ⟦ \ y₁ ⟧ ∘ s]. *)
Ltac2 wk_after (tT : constr) (ys : constr list) (s : constr) : constr :=
  let b := lam_body 3 (wk_after_body ()) in
  List.fold_left (fun acc y => Constr.Unsafe.substnl [acc; y; tT] 0 b) s ys.

(** The weakening past [y], [⟦ \ y as _ ⟧], as [names] leaves it and as
    written. *)
Ltac2 wk_of (tT : constr) (y : constr) : constr :=
  let (_, a) := Names.split_app (wk_after tT [y] constr:(I)) in Array.get a 4.

Ltac2 wk_written_body () : constr :=
  constr:(fun (T : nat -> Type) (y : label) => (⟦ \ y as _ ⟧ : adj T 0 0)).

Ltac2 is_wk (tT : constr) (w : constr) (y : constr) : bool :=
  if Constr.equal w (wk_of tT y) then true
  else Constr.equal w (Constr.Unsafe.substnl [y; tT] 0 (lam_body 2 (wk_written_body ()))).

(** [s] when [σ] is [s] weakened past [y]: its [compose]'s arguments. *)
Ltac2 peel_of (tT : constr) (sg : constr) (y : constr) : constr array option :=
  let (f, a) := Names.split_app sg in
  if (if Constr.equal f constr:(@compose) then Int.equal (Array.length a) 6 else false) then
    if is_wk tT (Array.get a 4) y then Some a else None
  else None.

(** The labels [σ] is weakened past, outermost first, and what is below
    them. *)
Ltac2 rec wk_chain (sg : constr) : constr list * constr :=
  let (f, a) := Names.split_app sg in
  if (if Constr.equal f constr:(@compose) then Int.equal (Array.length a) 6 else false) then
    let (w, wa) := Names.split_app (Array.get a 4) in
    if (if Constr.equal w constr:(@cform_id) then Int.equal (Array.length wa) 7 else false) then
      let (o, oa) := Names.split_app (Array.get wa 6) in
      if (if Constr.equal o constr:(@ONamF) then Int.equal (Array.length oa) 12 else false) then
        let y := Array.get oa 10 in
        if is_wk (Array.get a 0) (Array.get a 4) y then
          let (ys, s) := wk_chain (Array.get a 5) in (y :: ys, s)
        else ([], sg)
      else ([], sg)
    else ([], sg)
  else ([], sg).

Ltac2 rel_args (k : relk) (c : constr) : constr array option :=
  let (f, a) := Names.split_app c in
  if (if Constr.equal f (k.(r_rel)) then Int.equal (Array.length a) (k.(r_n)) else false) then Some a else None.

(** The kinds of relation [names] knows, extended by [Renaming] and
    [TeleNorm]. *)
Ltac2 mutable rel_kinds : unit -> relk list := fun () => [].

Ltac2 rec kind_of (ks : relk list) (g : constr) : (relk * constr array) option :=
  match ks with
  | [] => None
  | k :: ks => match rel_args k g with Some a => Some (k, a) | None => kind_of ks g end
  end.

(** [σ'] when [σ] is [σ'] lifted past a binder from [x] to [y]:
    [⟦ x | Γ \ y | Γ[σ'] ⟧]. *)
Ltac2 lift_of (sg : constr) (x : constr) (y : constr) : constr option :=
  let (f, a) := Names.split_app sg in
  if (if Constr.equal f constr:(@cform) then Int.equal (Array.length a) 9 else false) then
    match Constr.Unsafe.kind (Array.get a 7) with
    | Constr.Unsafe.Lambda _ b =>
        let (g, ba) := Names.split_app b in
        if (if Constr.equal g constr:(@OPosF) then Constr.equal (Array.get ba (Int.sub (Array.length ba) 1)) y else false) then
          let (e, ea) := Names.split_app (Array.get ba (Int.sub (Array.length ba) 2)) in
          if Constr.equal e constr:(@OEndT) then
            let (c, ca) := Names.split_app (Array.get ea (Int.sub (Array.length ea) 1)) in
            if (if Constr.equal c constr:(@cent) then Constr.equal (Array.get ca (Int.sub (Array.length ca) 1)) x else false)
            then Some (Array.get a 8) else None
          else None
        else None
    | _ => None
    end
  else None.

(** The kits found in this run of [names], by [P]: an entry's kit is
    the one of the relation it came from (found with the family, which
    [P] alone does not give). *)
Ltac2 Type kit_cache := { mutable kc : (constr * (relk * constr) option) list }.
Ltac2 kit_for (kits : kit_cache) (k : relk) (a : constr array) : constr option :=
  let p := k.(r_key) a in
  match List.find_opt (fun (q, _) => Constr.equal p q) (kits.(kc)) with
  | Some (_, r) => match r with Some (_, kt) => Some kt | None => None end
  | None =>
      let c := k.(r_kit) a in
      let r := if Constr.equal c constr:(True) then Some constr:(I) else instance c in
      kits.(kc) := (p, (match r with Some kt => Some (k, kt) | None => None end)) :: kits.(kc);
      r
  end.

(** A new goal [ty], as an evar. *)
Ltac2 goal_ev (ty : constr) : constr * evar :=
  let ev := Names.nocast '(_ : $ty) in
  match Constr.Unsafe.kind ev with Constr.Unsafe.Evar e _ => (ev, e) | _ => Control.zero Not_found end.

(** A level of [fill_step]: under a binder, or past a weakening. *)
Ltac2 Type level := [ Lift (constr array, constr, constr, constr, constr, constr, constr, constr)
                        (* [σ]'s [cform] arguments, the contexts' value types, [x y A B σ'] *)
                    | Peel (constr array, constr, constr, constr)
                        (* [σ]'s [compose] arguments, [Δ]'s value type, [y B] *)
                    | PeelId (constr, constr, constr, constr)
                        (* [σ], the weakening itself, [Δ]'s value type, [y B] *)
                    | Skip (constr array, constr, constr)
                        (* past an empty binding: [σ]'s [compose] arguments, [Δ]'s value type, [y] *)
                    | SkipId (constr, constr, constr)
                        (* [σ], the weakening itself, [Δ]'s value type, [y] *) ].

(** Under binders and past weakenings, by the kit, while [σ] is lifted
    past a binder the contexts both add (the entries' values equal, by
    the pass, unless they are the same) or weakened past an entry or an
    empty binding the target adds: the relation left below them.  Past
    an empty binding is an equivalence; under a binder and past an entry
    (its value forgotten, then past the empty binding) are not, and are
    taken only with [fill].

    The chain of steps is built from the goal's own parts, as one term,
    and not checked here (by unification each step would compare the
    contexts); the kernel checks it.  Each step names the contexts and
    the adjustment below it, which hold the levels below, so those are
    shared by [let]s, one level each, and the term is linear. *)
(** ** A chain of steps as data ([Chain.chain_sound])

    The forms each step builds are read off its lemma's statement:
    [prods k c] strips [k] products, giving their types (innermost
    first) and the body; [abs_rels nb body keep tys] abstracts the body
    under [nb] binders over the ones [keep] maps to new indices, checking
    that no other one occurs, under lambdas of types [tys] (outermost
    first). *)
Ltac2 rec prods (k : int) (c : constr) (acc : constr list) : (constr list * constr) option :=
  if Int.equal k 0 then Some (acc, c) else
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Prod b body => prods (Int.sub k 1) body (Constr.Binder.type b :: acc)
  | _ => None
  end.

Ltac2 abs_rels (nb : int) (body : constr) (keep : (int * int) list) (tys : constr list) : constr option :=
  let rec look i l := match l with [] => None | (o, n) :: l => if Int.equal o i then Some n else look i l end in
  let rec ok i := if Int.gt i nb then true else
    match look i keep with
    | Some _ => ok (Int.add i 1)
    | None => if Constr.Unsafe.noccur_between i 1 body then ok (Int.add i 1) else false
    end in
  if ok 1 then
    let rec sub i := if Int.gt i nb then [] else
      (match look i keep with Some n => Constr.Unsafe.make (Constr.Unsafe.Rel n) | None => constr:(I) end) :: sub (Int.add i 1) in
    let b := Constr.Unsafe.substnl (sub 1) 0 body in
    Some (List.fold_right (fun ty acc => Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make None ty) acc)) tys b)
  else None.

(** The relation's arguments [σ Γ Δ] in a statement's conclusion. *)
Ltac2 chain_rel_args (k : relk) (c : constr) : (constr * constr * constr) option :=
  let (h, args) := Names.split_app c in
  if Constr.equal h (k.(r_rel)) then
    if Int.equal (Array.length args) (k.(r_n)) then
      let pi := k.(r_p) in Some (Array.get args (Int.add pi 1), Array.get args (Int.add pi 2), Array.get args (Int.add pi 3))
    else None
  else None.

Ltac2 Type chain_fns := { c_ls : constr; c_lg : constr; c_ld : constr; c_le : constr; c_v : constr;
  c_ws : constr; c_wd : constr; c_ks : constr; c_kd : constr }.

(** The forms of the three step lemmas, [ad] and [cc] the types of the
    adjustments and contexts; [None] when a binder's equation mentions
    the adjustment. *)
Ltac2 chain_fns (k : relk) (ad : constr) (cc : constr) (pl : constr) (pw : constr) (pws : constr) : chain_fns option :=
  let lab := constr:(label) in
  let bind o f := match o with Some x => f x | None => None end in
  let at_ g i := if Constr.equal g (Constr.Unsafe.make (Constr.Unsafe.Rel i)) then Some () else None in
  (* under a binder: [σ Γ Δ x y A B], the equation, the relation *)
  bind (prods 9 (Constr.type pl) []) (fun (tys, c) =>
  let v := List.nth tys 3 in
  bind (chain_rel_args k c) (fun (s, g, d) =>
  bind (abs_rels 9 s [(9, 3); (6, 2); (5, 1)] [ad; lab; lab]) (fun ls =>
  bind (abs_rels 9 g [(8, 3); (6, 2); (4, 1)] [cc; lab; v]) (fun lg =>
  bind (abs_rels 9 d [(7, 3); (5, 2); (3, 1)] [cc; lab; v]) (fun ld =>
  bind (abs_rels 7 (List.nth tys 1) [(2, 2); (1, 1)] [v; v]) (fun le =>
  (* past an entry: [σ Γ Δ y B] *)
  bind (prods 6 (Constr.type pw) []) (fun (_, c) =>
  bind (chain_rel_args k c) (fun (s, g, d) =>
  bind (at_ g 5) (fun _ =>
  bind (abs_rels 6 s [(6, 2); (3, 1)] [ad; lab]) (fun ws =>
  bind (abs_rels 6 d [(4, 3); (3, 2); (2, 1)] [cc; lab; v]) (fun wd =>
  (* past an empty binding: [σ Γ Δ y] *)
  bind (prods 5 (Constr.type pws) []) (fun (_, c) =>
  bind (chain_rel_args k c) (fun (s, g, d) =>
  bind (at_ g 4) (fun _ =>
  bind (abs_rels 5 s [(5, 2); (2, 1)] [ad; lab]) (fun ks =>
  bind (abs_rels 5 d [(3, 2); (2, 1)] [cc; lab]) (fun kd =>
  Some { c_ls := ls; c_lg := lg; c_ld := ld; c_le := le; c_v := v; c_ws := ws; c_wd := wd; c_ks := ks; c_kd := kd })))))))))))))))).

Ltac2 fill_step (kits : kit_cache) (fill : bool) (k : relk) (a : constr array) : unit :=
  let pi := k.(r_p) in
  let tT := Array.get a 0 in
  (* the levels, outermost first *)
  let rec walk sg g d acc :=
    let (fg, ga) := Names.split_app g in
    let (fd, da) := Names.split_app d in
    let stop () := (sg, g, d, acc) in
    let gc := if Constr.equal fg (k.(r_cons)) then Int.equal (Array.length ga) 4 else false in
    if (if Constr.equal fd (k.(r_skip)) then Int.equal (Array.length da) 3 else false) then
      let y := Array.get da 2 in
      match peel_of tT sg y with
      | Some sa => walk (Array.get sa 5) g (Array.get da 1) (Skip sa (Array.get da 0) y :: acc)
      | None =>
          if is_wk tT sg y then
            (Names.app constr:(@identity) [tT; constr:(0)], g, Array.get da 1, SkipId sg (Array.get da 0) y :: acc)
          else stop ()
      end
    else if (if fill then (if Constr.equal fd (k.(r_cons)) then Int.equal (Array.length da) 4 else false) else false) then
      let y := Array.get da 2 in
      match (if gc then lift_of sg (Array.get ga 2) y else None) with
      | Some sg' =>
          let (_, sa) := Names.split_app sg in
          walk sg' (Array.get ga 1) (Array.get da 1)
            (Lift sa (Array.get ga 0) (Array.get da 0) (Array.get ga 2) y (Array.get ga 3) (Array.get da 3) sg' :: acc)
      | None =>
          match peel_of tT sg y with
          | Some sa => walk (Array.get sa 5) g (Array.get da 1) (Peel sa (Array.get da 0) y (Array.get da 3) :: acc)
          | None =>
              if is_wk tT sg y then
                (Names.app constr:(@identity) [tT; constr:(0)], g, Array.get da 1, PeelId sg (Array.get da 0) y (Array.get da 3) :: acc)
              else stop ()
          end
      end
    else stop () in
  let (s0, g0, d0, lv) := walk (Array.get a (Int.add pi 1)) (Array.get a (Int.add pi 2)) (Array.get a (Int.add pi 3)) [] in
  (* [lv]: innermost first *)
  let lv := Array.of_list lv in
  let n := Array.length lv in
  if Int.equal n 0 then fail0 () else
  match kit_for kits k a with
  | None => fail0 ()
  | Some kt =>
      let pre_l := k.(r_lift) a kt in
      let pre_w := k.(r_wk) a kt in
      let pre_wi := k.(r_wk_id) a kt in
      let pre_ws := k.(r_wk_skip) a kt in
      let pre_wsi := k.(r_wk_skip_id) a kt in
      let rel i := Constr.Unsafe.make (Constr.Unsafe.Rel i) in
      let mk_s sa i r := (let sa := Array.copy sa in Array.set sa i r; Names.app (if Int.equal i 8 then constr:(@cform) else constr:(@compose)) (Array.to_list sa)) in
      let mk_c v r x aa := Names.app (k.(r_cons)) [v; r; x; aa] in
      let mk_k v r x := Names.app (k.(r_skip)) [v; r; x] in
      (* the residual goal, and the equations not by reflexivity *)
      let a' := Array.copy a in
      Array.set a' (Int.add pi 1) s0; Array.set a' (Int.add pi 2) g0; Array.set a' (Int.add pi 3) d0;
      let (h, hid) := goal_ev (Names.app (k.(r_rel)) (Array.to_list a')) in
      let eqs := { contents := [] } in
      let eqp := Array.init n (fun j =>
        match Array.get lv j with
        | Lift _ _ _ _ _ aa bb sg' =>
            let ety := k.(r_lift_eq) sg' aa bb in
            let (_, ea) := Names.split_app ety in
            if Constr.equal (Array.get ea 1) (Array.get ea 2) then
              (Names.app constr:(@eq_refl) [Array.get ea 0; Array.get ea 1], ety)
            else (let (e, eid) := goal_ev ety in eqs.(contents) := eid :: eqs.(contents); (e, ety))
        | _ => (constr:(I), constr:(True))
        end) in
      (* [let]s for levels [1 .. n-1] (level [j] is below step [j]),
         [s], [Γ], [Δ] each; inside them the level [j] (from 1) is at
         [Rel (dp - 3 (j - 1))], and so on, at depth [dp] *)
      let ty_s := Constr.type s0 in
      let ty_g := Constr.type g0 in
      let ty_d := Constr.type d0 in
      let dp := Int.mul 3 (Int.sub n 1) in
      let at_ j off := if Int.equal j 0 then None else Some (rel (Int.sub (Int.sub dp (Int.mul 3 (Int.sub j 1))) off)) in
      let get j off c0 := match at_ j off with Some r => r | None => c0 end in
      let rec body j p :=
        if Int.equal j n then p else
        let (s, g, d) := (get j 0 s0, get j 1 g0, get j 2 d0) in
        body (Int.add j 1)
          (match Array.get lv j with
           | Lift _ _ _ x y aa bb _ => Names.app pre_l [s; g; d; x; y; aa; bb; (let (e, _) := Array.get eqp j in e); p]
           | Peel _ _ y bb => Names.app pre_w [s; g; d; y; bb; p]
           | PeelId _ _ y bb => Names.app pre_wi [g; d; y; bb; p]
           | Skip _ _ y => Names.app pre_ws [s; g; d; y; p]
           | SkipId _ _ y => Names.app pre_wsi [g; d; y; p]
           end) in
      let rec lets j :=
        if Int.equal j n then body 0 h else
        if Int.equal j 0 then lets 1 else
        let prev d c0 := if Int.equal j 1 then c0 else rel d in
        let (vs, vg, vd) :=
          match Array.get lv (Int.sub j 1) with
          | Lift sa gv dv x y aa bb _ => (mk_s sa 8 (prev 3 s0), mk_c gv (prev 3 g0) x aa, mk_c dv (prev 3 d0) y bb)
          | Peel sa dv y bb => (mk_s sa 5 (prev 3 s0), prev 3 g0, mk_c dv (prev 3 d0) y bb)
          | PeelId sg dv y bb => (sg, prev 3 g0, mk_c dv (prev 3 d0) y bb)
          | Skip sa dv y => (mk_s sa 5 (prev 3 s0), prev 3 g0, mk_k dv (prev 3 d0) y)
          | SkipId sg dv y => (sg, prev 3 g0, mk_k dv (prev 3 d0) y)
          end in
        let bs := Constr.Binder.make None ty_s in
        let bg := Constr.Binder.make None ty_g in
        let bd := Constr.Binder.make None ty_d in
        Constr.Unsafe.make (Constr.Unsafe.LetIn bs vs
          (Constr.Unsafe.make (Constr.Unsafe.LetIn bg vg
            (Constr.Unsafe.make (Constr.Unsafe.LetIn bd vd (lets (Int.add j 1))))))) in
      (* the chain as data, when the step lemmas' forms can be read *)
      let app2 h args := (let (f, xs) := Names.split_app h in Names.app f (List.append (Array.to_list xs) args)) in
      let lam ty b := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make None ty) b) in
      let chain () :=
        if Bool.neg (Constr.equal ty_g ty_d) then None else
        match chain_fns k ty_s ty_g pre_l pre_w pre_ws with
        | None => None
        | Some f =>
            let v := f.(c_v) in
            let le := f.(c_le) in
            let stT := '(@Chain.cstep $v $le) in
            let hL := '(@Chain.SLift $v $le) in let hP := '(@Chain.SPeel $v $le) in let hS := '(@Chain.SSkip $v $le) in
            let a2 := Array.copy a in
            Array.set a2 (Int.add pi 1) (rel 3); Array.set a2 (Int.add pi 2) (rel 2); Array.set a2 (Int.add pi 3) (rel 1);
            let rl := lam ty_s (lam ty_g (lam ty_g (Names.app (k.(r_rel)) (Array.to_list a2)))) in
            let cns hd tl := Names.app constr:(@cons) [stT; hd; tl] in
            (* an identity step innermost is applied first, outside the list *)
            let (j0, s0', d0', h') :=
              match Array.get lv 0 with
              | PeelId sg dv y bb => (1, sg, mk_c dv d0 y bb, Names.app pre_wi [g0; d0; y; bb; h])
              | SkipId sg dv y => (1, sg, mk_k dv d0 y, Names.app pre_wsi [g0; d0; y; h])
              | _ => (0, s0, d0, h)
              end in
            let rec go j l :=
              if Int.equal j n then Some l else
              match Array.get lv j with
              | Lift _ _ _ x y aa bb _ =>
                  let (e, _) := Array.get eqp j in go (Int.add j 1) (cns (app2 hL [x; y; aa; bb; e]) l)
              | Peel _ _ y bb => go (Int.add j 1) (cns (app2 hP [y; bb]) l)
              | Skip _ _ y => go (Int.add j 1) (cns (app2 hS [y]) l)
              | _ => None
              end in
            match go j0 (Names.app constr:(@nil) [stT]) with
            | None => None
            | Some l =>
                Some (app2 '(@Chain.chain_sound $ty_s $ty_g $v)
                        [rl; le; f.(c_ls); f.(c_lg); f.(c_ld); pre_l; f.(c_ws); f.(c_wd); pre_w; f.(c_ks); f.(c_kd); pre_ws;
                         l; s0'; g0; d0'; h'])
            end
        end in
      Std.exact_no_check (match chain () with Some t => t | None => lets 0 end);
      let eqs := List.rev (eqs.(contents)) in
      List.iter Control.new_goal eqs; Control.new_goal hid;
      match eqs with
      | [] => ()
      | _ => Control.focus 1 (List.length eqs) (fun () =>
               Control.enter (fun () => solves (fun () => names_pass (); Control.enter eq_same)))
      end
  end.

(** [σ] weakened past [y] below other weakenings, with [Δ] ending with
    [y] (an entry, with [fill], or an empty binding): [σ] with that
    weakening outermost (an equation the pass shows). *)
Ltac2 reorder_step (kits : kit_cache) (fill : bool) (k : relk) (a : constr array) : unit :=
  let pi := k.(r_p) in
  let (tT, sg, d) := (Array.get a 0, Array.get a (Int.add pi 1), Array.get a (Int.add pi 3)) in
  let (fd, da) := Names.split_app d in
  if (if (if fill then (if Constr.equal fd (k.(r_cons)) then Int.equal (Array.length da) 4 else false) else false) then true
      else if Constr.equal fd (k.(r_skip)) then Int.equal (Array.length da) 3 else false) then
    let y := Array.get da 2 in
    let (ys, s) := wk_chain sg in
    match ys with
    | [] => fail0 ()
    | y0 :: _ =>
        if Constr.equal y0 y then fail0 () else
        if List.exist (Constr.equal y) ys then
          let rest := List.filter (fun z => Bool.neg (Constr.equal z y)) ys in
          let tau' := wk_after tT [y] (wk_after tT (List.rev rest) s) in
          (match kit_for kits k a with None => fail0 () | Some _ => () end);
          refine (k.(r_eq) a tau');
          Control.focus 1 1 (fun () => solves (fun () => names_pass (); Control.enter eq_same))
        else fail0 ()
    end
  else fail0 ().

(** The identity from [Γ] to itself, by the kit. *)
Ltac2 id_step (kits : kit_cache) (k : relk) (a : constr array) : unit :=
  let pi := k.(r_p) in
  let (tT, sg, g, d) := (Array.get a 0, Array.get a (Int.add pi 1), Array.get a (Int.add pi 2), Array.get a (Int.add pi 3)) in
  if Constr.equal g d then
    match kit_for kits k a with
    | None => fail0 ()
    | Some kt =>
        let idn := Names.app constr:(@identity) [tT; constr:(0)] in
        (if Constr.equal sg idn then () else
          (refine (k.(r_eq) a idn);
           Control.focus 1 1 (fun () => solves (fun () => names_pass (); Control.enter eq_same))));
        Control.enter (fun () => refine (k.(r_id) a kt))
    end
  else fail0 ().

(** [fill]: with the steps that need strengthening; [spl]: over the
    source's entries. *)
Ltac2 rec names_rel (kits : kit_cache) (fill : bool) (spl : bool) : unit :=
  match kind_of (rel_kinds ()) (Control.goal ()) with
  | Some (k, a) =>
      let (f, ga) := Names.split_app (Array.get a (Int.add (k.(r_p)) 2)) in
      if Constr.equal f (k.(r_empty)) then k.(r_nil) () else
      let again () := Control.enter (fun () => names_rel kits fill spl) in
      first_of [
        (fun () => id_step kits k a);
        (fun () => fill_step kits fill k a; again ());
        (fun () => reorder_step kits fill k a; again ());
        (fun () => if (if spl then (if Constr.equal f (k.(r_cons)) then Int.equal (Array.length ga) 4 else false) else false)
                   then (let _ := kit_for kits k a in k.(r_split) (); again ()) else fail0 ());
        (fun () => if (if spl then (if Constr.equal f (k.(r_skip)) then Int.equal (Array.length ga) 3 else false) else false)
                   then (k.(r_skip_split) (); again ()) else fail0 ());
        (fun () => ()) ]
  | None => ()
  end.

(** An entry by the variable rule of its relation's kit. *)
Ltac2 entry_kit (kits : kit_cache) (p : constr) : unit :=
  match List.find_opt (fun (q, _) => Constr.equal p q) (kits.(kc)) with
  | Some (_, Some (k, kt)) => solves (fun () => refine (k.(r_evar) p kt); names_fwd (); Control.enter eq_same)
  | _ => fail0 ()
  end.

(** After the pass: relation goals again (their adjustments now
    normalised), without splitting, and, with no kit, the identity's
    variable case; entries unmarked, and by the variable rule. *)
Ltac2 names_rel_post (kits : kit_cache) (fill : bool) : unit :=
  let g := Control.goal () in
  let ks := rel_kinds () in
  match kind_of ks g with
  | Some _ =>
      names_rel kits fill false;
      Control.enter (fun () =>
        match kind_of ks (Control.goal ()) with
        | Some (k, a) =>
            let pi := k.(r_p) in
            let idn := Names.app constr:(@identity) [Array.get a 0; constr:(0)] in
            if (if Constr.equal (Array.get a (Int.add pi 1)) idn then Constr.equal (Array.get a (Int.add pi 2)) (Array.get a (Int.add pi 3)) else false)
            then k.(r_noid) () else ()
        | None => ()
        end)
  | None =>
      let (f, ea) := Names.split_app g in
      if (if Constr.equal f constr:(@Context.entry) then Int.equal (Array.length ea) 1 else false) then
        let q := Array.get ea 0 in
        let (ph, pa) := Names.split_app q in
        let n := Array.length pa in
        Std.change None (fun _ => q) { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences };
        if Int.lt n 3 then () else
        let p := Names.app ph (Array.to_list (Array.sub pa 0 (Int.sub n 3))) in
        first [ entry_kit kits p | () ]
      else ()
  end.

(** ** Context expressions

    Before the pass, maps of contexts are pushed into the entries, each
    context put in normal form and each look-up made ([CtxNorm.ctx_pass]),
    and a look-up [has Γ v A] that is the goal made ([CtxNorm.has_goal]);
    the values these leave are then normalised by the pass.  After it, a
    substitution of a context's values left as the identity goes
    ([ctx_subst_id]). *)
Ltac2 rec ctx_post () : unit :=
  first [ rewrite Context.ctx_subst_id; ctx_post () | () ].

(** A pass run last on each goal [names] leaves, set by libraries that extend
    [names] (e.g. [UsageNorm], for usage vectors), so that only developments
    which load them pay for them. *)
Ltac2 mutable names_hook : unit -> unit := fun () => ().

(** Passes run before the main one, and on [H] after [names in H], set by
    the same libraries (e.g. [TeleNorm], for look-ups in telescopes); one
    that sets them runs the earlier value too. *)
Ltac2 mutable names_pre_hook : unit -> unit := fun () => ().
Ltac2 mutable names_hyp_hook : ident -> unit := fun _ => ().

(** A pass run first, around the first steps on relation goals, for
    libraries whose operations [names] would read by their equations
    (none now: [Renaming]'s are read as they are). *)
Ltac2 mutable names_first_hook : unit -> unit := fun () => ().

(** ** Under a binder that a node uses

    A node that mentions a bound variable cannot be rewritten in place:
    the rewrite would abstract a subterm with a free variable, and the
    equation under the binder, [∀ z, B z = B' z], gives
    [(fun z => B z) = (fun z => B' z)] only by functional extensionality.
    Where the binder is the function argument of an operation with a
    congruence for pointwise equal functions, [map f l] by [map_ext],
    the operation is rewritten as a whole: its body [B z] is normalised
    by [names] with [z] a local variable ([Constr.in_context]) on the
    goal [B z = ?r], [?r] then [B' z], and [map (fun z => B z) l] is
    rewritten to [map (fun z => B' z) l] by the congruence at
    [fun z => (proof)].  Nested binders are taken by the [names] run on
    the body.

    [binder_congr] lists the congruences, each with a pattern for its
    operation, so that a goal without one pays one look for each (and
    one look in all when the goal has no [fun]); a
    development adds its own with [Ltac2 Set binder_congr as prev := fun
    () => (pat:(@op), constr:(@op_ext)) :: prev ()].  A congruence is
    stated [∀ p̄ (f g : _), (∀ z, f z = g z) → ∀ q̄, F p̄ f q̄ = F p̄ g q̄]
    (the shape of [map_ext]), and needs no axiom when [F] recurses on
    its data. *)
Ltac2 mutable binder_congr : unit -> (pattern * constr) list := fun () =>
  [(pat:(@List.map), constr:(@List.map_ext)); (pat:(@List.flat_map), constr:(@List.flat_map_ext));
   (pat:(@List.filter), constr:(@List.filter_ext))].

(** [names] itself, for the bodies (set below). *)
Ltac2 mutable names_body : unit -> unit := fun () => ().

(** A congruence's shape: the numbers of [p̄] and [q̄], and [F]. *)
Ltac2 congr_shape (lem : constr) : (int * int * constr) option :=
  let is_eq c := let (h, a) := Names.split_app c in
                 if Constr.equal h constr:(@eq) then Int.equal (Array.length a) 3 else false in
  let rec pre c k :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Prod bd b =>
        let hyp := match Constr.Unsafe.kind (Constr.Binder.type bd) with
                   | Constr.Unsafe.Prod _ e => is_eq e
                   | _ => false
                   end in
        if (if hyp then Int.le 2 k else false) then Some (Int.sub k 2, b) else pre b (Int.add k 1)
    | _ => None
    end in
  let rec post c k :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Prod _ b => post b (Int.add k 1)
    | _ => if is_eq c then let (f, _) := Names.split_app (Array.get (snd (Names.split_app c)) 1) in Some (k, f) else None
    end in
  match pre (Constr.type lem) 0 with
  | Some (p, b) => match post b 0 with Some (q, f) => Some (p, q, f) | None => None end
  | None => None
  end.

(** The goal's applications [F p̄ (fun z => B) q̄] of a listed [F], closed,
    [B] using [z] (not inside one another), each rewritten with [B]
    normalised. *)
Ltac2 binder_pass () : unit :=
  let ls := if occurs pat:(fun _ => _) constr:(I)
            then List.filter (fun (p, _) => occurs p constr:(I)) (binder_congr ()) else [] in
  match ls with
  | [] => ()
  | _ =>
  let shapes := List.flat_map (fun (_, l) => match congr_shape l with Some (p, q, f) => [(l, p, q, f)] | None => [] end) ls in
  let li := Names.lit_inds () in
  let found := { contents := [] } in
  let rec go c :=
    if Names.is_lit li c then () else
    let hit :=
      match Constr.Unsafe.kind c with
      | Constr.Unsafe.App f a =>
          match List.find_opt (fun (_, p, q, g) =>
                  if Constr.equal f g then Int.equal (Array.length a) (Int.add (Int.add p 1) q) else false) shapes with
          | Some (l, p, _, _) =>
              match Constr.Unsafe.kind (Array.get a p) with
              | Constr.Unsafe.Lambda bd b =>
                  if (if Constr.Unsafe.is_closed c then Bool.neg (Constr.Unsafe.noccur_between 1 1 b) else false) then
                    ((if List.exist (fun (c', _, _, _, _, _) => Constr.equal c c') (found.(contents)) then ()
                      else found.(contents) := (c, l, p, a, bd, b) :: found.(contents)); true)
                  else false
              | _ => false
              end
          | None => false
          end
      | _ => false
      end in
    if hit then () else Constr.Unsafe.iter go c in
  go (Control.goal ());
  let eqs := List.flat_map (fun (c, l, p, a, bd, b) =>
    let z := Fresh.in_goal (match Constr.Binder.name bd with Some n => n | None => @z end) in
    let res := { contents := None } in
    let pf := Constr.in_context z (Constr.Binder.type bd) (fun () =>
      let bz := Constr.Unsafe.substnl [Control.hyp z] 0 b in
      let rv := open_constr:(_) in
      Std.unify (Control.goal ()) '($bz = $rv);
      names_body ();
      Control.enter (fun () =>
        lazy_match! goal with
        | [ |- ?x = ?y ] => res.(contents) := Some x; Std.unify y x; Std.exact_no_check '(eq_refl $x)
        end)) in
    match res.(contents) with
    | Some x =>
        let b' := Constr.Unsafe.closenl [z] 1 x in
        if Constr.equal b' b then [] else
        let g := Constr.Unsafe.make (Constr.Unsafe.Lambda bd b') in
        let args := Array.to_list a in
        let pre := List.firstn p args in
        let post := List.skipn (Int.add p 1) args in
        let c' := Names.app (fst (Names.split_app c)) (List.append pre (g :: post)) in
        [(c, c', Names.app l (List.append pre (Array.get a p :: g :: pf :: post)))]
    | None => []
    end) (List.rev (found.(contents))) in
  match eqs with [] => () | _ => Names.rewrite_many eqs end
  end.

(** [names] commits to what it does: a failure after it does not backtrack
    into it. *)
Ltac2 names_with (fill : bool) : unit :=
  Control.enter (fun () => Control.once (fun () =>
    let kits := { kc := [] } in
    (* relation goals first, as their steps can leave much less for the
       first hook to look through, and again after it, for what it made *)
    Control.enter (fun () => names_rel kits fill true);
    Control.enter names_first_hook;
    Control.enter (fun () => names_rel kits fill true); Control.enter (fun () =>
      let c := CtxNorm.ctx_pass () in
      CtxNorm.has_goal ();
      Control.enter names_pre_hook;
      Control.enter binder_pass;
      Control.enter (fun () =>
      names_pass ();
      (if c then ctx_post () else ());
      names_rel_post kits fill;
      names_hook ())))).

Ltac2 names_tac () : unit := names_with true.

#[global] Ltac2 Set names_body := names_tac.

#[global] Ltac2 Set names_fwd := fun () =>
  names_first_hook (); Control.enter CtxNorm.has_goal; Control.enter names_pre_hook; Control.enter names_pass.

Ltac2 Notation "names" := names_tac ().

(** [names] with the relation steps that are equivalences only: not
    under binders or past weakenings. *)
Ltac2 Notation "names_equiv" := names_with false.

(** [names in H]: [names] on the hypothesis [H], the goal left as it is
    (set aside as a local definition while [names] works on [H -> P]); a
    look-up [has Γ v A] that is [H] then made ([CtxNorm.has_hyp]). *)
Ltac2 names_in_plain (id : ident) : unit :=
  let p := Fresh.in_goal @P in
  let g := Control.goal () in
  Std.pose (Some p) g;
  Std.change None (fun _ => Control.hyp p) { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences };
  Std.revert [id];
  names_tac ();
  Control.enter (fun () =>
    Std.intros false [Std.IntroNaming (Std.IntroIdentifier id)];
    Std.change None (fun _ => g) { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences };
    Std.clear [p]).

(** [Prod bd b] is opened when [b] uses its variable, or when [bd] is not
    a proposition (a premise stays in the statement, normalised with
    it). *)
Ltac2 opens (vars : ident list) (c : constr) : (binder * constr) option :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Prod bd b =>
      if Bool.neg (Constr.Unsafe.noccur_between 1 1 b) then Some (bd, b)
      else
        let tx := Constr.Unsafe.substnl (List.map Control.hyp vars) 0 (Constr.Binder.type bd) in
        if Constr.equal (Constr.type tx) constr:(Prop) then None else Some (bd, b)
  | _ => None
  end.

(** [H : ∀ x̄, Q x̄], its nodes using [x̄]: [Q x̄] normalised with [x̄]
    local variables ([Constr.in_context]), on the goal [Q x̄ -> ?r], [?r]
    then [Q' x̄]; the proof [e : ∀ x̄, Q x̄ -> Q' x̄] gives
    [H' := fun x̄ => e x̄ (H x̄) : ∀ x̄, Q' x̄], which replaces [H].  The
    binders opened are the leading ones that are variables (not
    premises); a premise ends them, and what follows it is normalised
    as an implication. *)
Ltac2 names_in_under (id : ident) (first : binder * constr) : unit :=
  let res := { contents := None } in
  let bds := { contents := [] } in
  let sub vars c := Constr.Unsafe.substnl (List.map Control.hyp vars) 0 c in
  let rec level (bd, b) vars :=
    bds.(contents) := bd :: bds.(contents);
    let x := Fresh.in_goal (match Constr.Binder.name bd with Some n => n | None => @x end) in
    let tx := sub vars (Constr.Binder.type bd) in
    let r := { contents := None } in
    let t := Constr.in_context x tx (fun () =>
      let vars := x :: vars in
      match opens vars b with
      | Some nx =>
          r.(contents) := Some (level nx vars);
          Std.unify (Control.goal ()) constr:(True); Std.exact_no_check constr:(I)
      | None =>
          let qx := sub vars b in
          let rv := open_constr:(_) in
          Std.unify (Control.goal ()) '($qx -> $rv);
          names_tac ();
          Control.enter (fun () =>
            lazy_match! goal with
            | [ |- ?a -> ?c ] =>
                res.(contents) := Some (a, vars);
                Std.unify c a;
                let h := Fresh.in_goal @h in
                Std.intros false [Std.IntroNaming (Std.IntroIdentifier h)];
                Std.exact_no_check (Control.hyp h)
            end)
      end) in
    match r.(contents) with
    | Some b => Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.unsafe_make (Some x) Constr.Binder.Relevant tx)
                                                         (Constr.Unsafe.closenl [x] 1 b))
    | None => t
    end in
  let pf := level first [] in
  match res.(contents) with
  | Some (q', vars) =>
      let bds := List.rev (bds.(contents)) in
      let newty := List.fold_right (fun bd b => Constr.Unsafe.make (Constr.Unsafe.Prod bd b)) bds
                     (Constr.Unsafe.closenl vars 1 q') in
      let n := List.length bds in
      let rels := List.init n (fun i => Constr.Unsafe.make (Constr.Unsafe.Rel (Int.sub n i))) in
      let body := Names.app pf (List.append rels [Names.app (Control.hyp id) rels]) in
      let term := List.fold_right (fun bd b => Constr.Unsafe.make (Constr.Unsafe.Lambda bd b)) bds body in
      let h' := Fresh.in_goal id in
      Std.assert (Std.AssertType (Some (Std.IntroNaming (Std.IntroIdentifier h'))) newty
                    (Some (fun () => Std.exact_no_check term)));
      Std.clear [id];
      Std.rename [(h', id)]
  | None => Control.zero Not_found
  end.

(** [names in H]: as [names_in_plain], or, when [H] quantifies over
    variables, under them ([names_in_under]). *)
Ltac2 names_in (id : ident) : unit :=
  Control.enter (fun () =>
    (match opens [] (Constr.type (Control.hyp id)) with
     | Some first =>
         match Control.case (fun () => names_in_under id first) with
         | Val _ => ()
         | Err _ => names_in_plain id
         end
     | None => names_in_plain id
     end);
    Control.enter (fun () =>
      CtxNorm.has_hyp id;
      Control.enter (fun () => names_hyp_hook id))).

Ltac2 Notation "names" "in" id(ident) := names_in id.

Tactic Notation "names" "in" hyp(h) := let f := ltac2:(h |- names_in (Option.get (Ltac1.to_ident h))) in f h.

(** ** [names apply c]

    [apply c] up to [names]: the goal and [c]'s statement are put in
    normal form, and then [c] is applied, its premises left as goals
    (after [names]) and then the holes of [c] the user left.  Arguments of
    [c] not given are found from the goal: a bare one ([Δ] in
    [Δ ⊢ …]) is what the goal has there, and an adjustment [σ] that [c]
    concludes with as [subst σ (subst o t)], [o] an opening
    ([⟦ · \ x ⟧] or [⟦ ·; · \ x; y ⟧]), against [subst g t] in the goal,
    is [o]'s inverse then [g] ([⟦ x \ · ⟧ ⨾ g]), which [names] then
    writes as [⟦ x | σ ⟧] when [g] is [⟦ · | G \ x | G[σ] ⟧].  So an
    induction hypothesis under an opened binder is applied as
    [names apply (IH x)], with no substitution and no cast written.  The
    other arguments are given ([names apply (IH x _ _ H)]); the
    statement left must have none missing, as [names] reads it.  Only
    the statement is unfolded, at its head when the goal's is another
    ([wfk Δ A k], defined as [wf Δ A]); the goal is read as it is. *)

(** The adjustment [σ] (of type [ty]) with [o ⨾ σ = g], for an opening
    [o]: [o]'s inverse, then [g]. *)
Ltac2 divide (ty : constr) (o : constr) (g : constr) : constr option :=
  lazy_match! o with
  | ⟦ · \ ?x ⟧ => Some constr:((⟦ $x \ · ⟧ ⨾ $g : $ty))
  | ⟦ ·; · \ ?x; ?y ⟧ => Some constr:((⟦ $x; $y \ ·; · ⟧ ⨾ $g : $ty))
  | _ => None
  end.

Ltac2 try_unify (a : constr) (b : constr) : unit :=
  match Control.case (fun () => Unification.unify_with_current_ts a b) with
  | Val _ => ()
  | Err _ => ()
  end.

(** [c] (a statement with evars for the arguments not given) and the
    goal [g], walked together while they have the same head: an evar
    of [c] is set from [g] as above, at substitutions first ([bare]
    false), then where it is bare ([bare] true), so that an adjustment
    is not taken from where it is not one of a substitution
    ([ctx_subst ?σ Γ]). *)
Ltac2 rec na_walk (bare : bool) (c : constr) (g : constr) : unit :=
  if Constr.is_evar c then (if bare then try_unify c g else ()) else
  match subst_parts c, subst_parts g with
  | Some (_, xc), Some (_, xg) =>
      let (a, t) := (Array.get xc 2, Array.get xc 3) in
      if Constr.is_evar a then
        match subst_parts t with
        | Some (_, xt) =>
            match divide (Constr.type a) (Array.get xt 2) (Array.get xg 2) with
            | Some d => try_unify a d
            | None => ()
            end
        | None => try_unify a (Array.get xg 2)
        end
      else ()
  | _, _ =>
      let (fc, ac) := Names.split_app c in
      let (fg, ag) := Names.split_app g in
      if (if Int.equal (Array.length ac) (Array.length ag) then Constr.equal fc fg else false)
      then Array.iter2 (na_walk bare) ac ag else ()
  end.

(** The statement's conclusion [c] against the goal [g]; with different
    heads, [c] unfolded to the goal's ([wfk Δ A k] defined as [wf Δ A]). *)
Ltac2 na_root (bare : bool) (c : constr) (g : constr) : unit :=
  let (fc, _) := Names.split_app c in
  let (fg, _) := Names.split_app g in
  if Constr.equal fc fg then na_walk bare c g else na_walk bare (Std.eval_hnf c) g.

(** [t : ty] applied to an evar for each argument a later one or the
    conclusion depends on, up to the first that none does (a premise). *)
Ltac2 rec na_inst (t : constr) (ty : constr) : constr * constr :=
  match Constr.Unsafe.kind ty with
  | Constr.Unsafe.Prod b body =>
      if Constr.Unsafe.noccurn 1 body then (t, ty) else
      let bt := Constr.Binder.type b in
      let e := Names.nocast open_constr:(_ : $bt) in
      na_inst (Names.app t [e]) (Constr.Unsafe.substnl [e] 0 body)
  | _ => (t, ty)
  end.

Ltac2 rec na_concl (ty : constr) : constr :=
  match Constr.Unsafe.kind ty with
  | Constr.Unsafe.Prod _ body => na_concl body
  | _ => ty
  end.

(** [c] with its evars that are set replaced by their values. *)
Ltac2 rec nf_evars (c : constr) : constr := Constr.Unsafe.map nf_evars c.

(** The evars left in [c], each once, in order. *)
Ltac2 na_holes (c : constr) : evar list :=
  let acc := { contents := [] } in
  let rec go c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Evar e _ =>
        if List.exist (Evar.equal e) (acc.(contents)) then () else acc.(contents) := e :: acc.(contents)
    | _ => Constr.Unsafe.iter go c
    end in
  go c; List.rev (acc.(contents)).

Ltac2 names_apply_tac (p : preterm) : unit :=
  names_tac ();
  Control.enter (fun () =>
    let c := Constr.Pretype.pretype Constr.Pretype.Flags.open_constr_flags_with_tc
               Constr.Pretype.expected_without_type_constraint p in
    let (t, ty) := na_inst c (Constr.type c) in
    let (cc, g) := (na_concl ty, Control.goal ()) in
    na_root false cc g;
    na_root true cc g;
    let t := nf_evars t in
    let ty := Constr.type t in
    (if Constr.has_evar ty then
       Control.zero (Tactic_failure (Some (Message.concat
         (Message.of_string "names apply: give the arguments not found from the goal in ") (Message.of_constr t))))
     else ());
    let h := Names.fresh @H in
    Std.assert (Std.AssertValue h t);
    names_in h;
    Control.enter (fun () =>
      let hty := Constr.type (Control.hyp h) in
      Control.plus (fun () => Std.apply false false [fun () => (Control.hyp h, Std.NoBindings)] None)
        (fun _ => Control.zero (Tactic_failure (Some (Message.concat
          (Message.of_string "names apply: in normal form, the statement is ")
          (Message.concat (Message.of_constr hty) (Message.concat (Message.of_string " and the goal ")
          (Message.of_constr (Control.goal ())))))))));
    Control.enter (fun () => Std.clear [h]; names_tac ());
    List.iter Control.new_goal (na_holes (nf_evars t))).

Ltac2 Notation "names" "apply" c(preterm) := names_apply_tac c.

Tactic Notation "names" "apply" uconstr(c) :=
  let f := ltac2:(c |- names_apply_tac (Option.get (Ltac1.to_preterm c))) in f c.

(** For Ltac1 proofs. *)
Ltac names := ltac2:(names_tac ()).
Ltac names_equiv := ltac2:(names_with false).
