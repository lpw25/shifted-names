(** * [names] on the one-sort core

    A substitution, as the user writes it, is a family's function along
    [gsub sig gi Ht Bi cs kl a G KG]: the sort [gi]'s substitution by the
    adjustment [a], whose payloads are at the scopes [Bi], on the family
    [G] at the scopes [KG].  What [cbn] leaves of one is the function
    pushed through the term's constructors: under binders, along [up]s of
    it, or along the record [up] and [on] compute to; at a variable of
    [gi], the adjustment's morphism.  Before [names] normalises, this
    file's hook writes them back:
    1. the descents emptied: a substitution along binders (as [up]s, the
       record [on] computes to, or the morphism at a variable) is the one
       at the root, [a] lifted past the sort's own binders and its
       payloads weakened past the others' ([asub_liftn], [asub_empty]),
       the weakening shown as the other sorts' substitutions by
       [⟦ \ · as _ ⟧] ([wkp_shift1], [wkp_comp]); at the root, by
       conversion;
    2. a substitution of another sort outside one, pushed inside when its
       payloads have no variable of the inner one's sort
       ([asub_commute], [bmap_asub]);
    3. the substitutions at the root as nodes of the laws of
       [SingleNamesLaws], by conversion;
    and after, ([post]) the nodes as the user's substitutions again.  The
    laws are found by instance search: [Syn sig ks cs] for the syntax,
    and [FamKl] for a family that is no sort's own. *)

From Stdlib Require Import PArith NArith Arith Lia List StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax Names GPMap Trie Counts Based Skew ATrie Repr Point Deep Normalise HShow Braun HShowB Laws
  Single SingleLaws SingleSubst SingleSubstLaws SingleComp SingleWeak SingleCommute SingleNamesLaws SingleEmpty.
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
(** At a variable, [cbn] stops at the user's [at_var] (its [at_var_gen]):
    computing which sorts a substitution acts on, through the descent's
    types, would cost [cbn] milliseconds at each variable.  [names] puts
    it back as the user's function on the variable, by conversion; for
    that conversion, the user's function is unfolded before [at_var_gen]
    (which, unfolded first, has the same cost). *)
Arguments at_var_gen : simpl never.
#[global] Strategy 100 [at_var_gen].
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

(** ** The laws a syntax gives *)
Class Syn {n} (sig : list (fam n)) (ks : klts sig sig) (cs : ctors sig 0) : Prop := {
  syn_all : kl_all sig ks cs;
  syn_vars : kl_vars sig ks cs }.

(** A family that is no sort's own: its function's laws. *)
Class FamKl {n} (sig : list (fam n)) (ks : klts sig sig) (cs : ctors sig 0) (G : fam n) (kG : klt sig G) : Prop :=
  fam_kl : kl_laws sig ks cs G kG.

Lemma neq_eqb a b : Nat.eqb a b = false -> a <> b.
Proof. intros H E; subst; rewrite Nat.eqb_refl in H; discriminate. Qed.

(** ** [names] on [pmap]

    The equation of the definition [names] reads [pmap h a] as: [a]
    reified on its own ([Hd], by conversion, as for any adjustment), its
    terms and atoms mapped at the end of the node's tables ([Ht], [Ha],
    computed by the kernel). *)
Definition g_pmap_def {T U : nat -> Type} (h : forall K, T K -> U K) {N M} (a : adj T N M)
    Le (la : list {K & T K}) (aa : list (radj {K & T K})) (te : list {K & U K}) (ael : list (radj {K & U K}))
    ot oa e
    (Ht : firstn (length la) (skipn (N.to_nat ot) te) = map (pmapf h) la)
    (Ha : firstn (length aa) (skipn (N.to_nat oa) ael) = map (rmap (pmapf h)) aa)
    (Hb : abound (N.of_nat (length la)) (N.of_nat (length aa)) e = true)
    (Hd : adj_raw a = aedenB Le (bof la) (bof aa) e) :
  adj_raw (pmap h a) = aedenB Le (bof te) (bof ael) (ashift ot oa e) :=
  eq_trans (f_equal (rmap (pmapf h)) Hd) (eq_sym (proj1 (aedenB_map (pmapf h) Le la aa te ael ot oa Ht Ha) e Hb)).


Lemma cons_eq {A} (x y : A) xs ys : x = y -> xs = ys -> x :: xs = y :: ys.
Proof. intros -> ->; reflexivity. Qed.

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

Ltac kleisli_syntax := constructor; [kleisli_all | kleisli_vars].

(** ** Reading terms *)

Ltac2 is_app (h : constr) (n : int) (c : constr) : constr array option :=
  let (f, a) := Names.split_app c in
  if (if Constr.equal f h then Int.equal (Array.length a) n else false) then Some a else None.

Ltac2 rec list_of_vec (v : constr) : constr list option :=
  match is_app constr:(@pair) 4 v with
  | Some a => match list_of_vec (Array.get a 3) with Some r => Some (Array.get a 2 :: r) | None => None end
  | None => if Constr.equal v constr:(tt) then Some [] else None
  end.

Ltac2 rec nat_of_int (n : int) : constr :=
  if Int.equal n 0 then constr:(O) else Names.app constr:(S) [nat_of_int (Int.sub n 1)].

Ltac2 rec int_of_nat (c : constr) : int option :=
  if Constr.equal c constr:(O) then Some 0 else
  match is_app constr:(S) 1 c with
  | Some a => match int_of_nat (Array.get a 0) with Some k => Some (Int.add k 1) | None => None end
  | None => None
  end.

Ltac2 rec build_vec (xs : constr list) : constr :=
  match xs with
  | [] => constr:(tt)
  | x :: r => Names.app constr:(@pair) [constr:(nat); Names.app constr:(vec) [nat_of_int (List.length r)]; x; build_vec r]
  end.

Ltac2 rec list_of_bools (c : constr) : bool list :=
  match is_app constr:(@cons) 3 c with
  | Some a => Constr.equal (Array.get a 1) constr:(true) :: list_of_bools (Array.get a 2)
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
  | Constr.Unsafe.Constant k _ => Std.eval_unfold [(Std.ConstRef k, Std.AllOccurrences)] c
  | _ => c
  end.

(** The [i]th first of a chain of pairs, the [i]th element of a list,
    written out (after unfolding the constant they are). *)
Ltac2 rec nth_pair (v : constr) (i : int) : constr option :=
  match is_app constr:(@pair) 4 v with
  | Some a => if Int.equal i 0 then Some (Array.get a 2) else nth_pair (Array.get a 3) (Int.sub i 1)
  | None => None
  end.

Ltac2 rec nth_list (l : constr) (i : int) : constr option :=
  match is_app constr:(@cons) 3 l with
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

(** ** The syntax's laws *)
Ltac2 Type syn := { s_n : constr; s_sig : constr; s_ks : constr; s_cs : constr; s_inst : constr }.

Ltac2 syn_of (n : constr) (sig : constr) (cs : constr) : syn :=
  let inst := constr:(_ : @Syn $n $sig _ $cs) in
  let (_, ta) := Names.split_app (Constr.type inst) in
  { s_n := n; s_sig := sig; s_ks := Array.get ta 2; s_cs := cs; s_inst := inst }.

Ltac2 syn_all (s : syn) : constr := Names.app constr:(@syn_all) [s.(s_n); s.(s_sig); s.(s_ks); s.(s_cs); s.(s_inst)].
Ltac2 syn_vars (s : syn) : constr := Names.app constr:(@syn_vars) [s.(s_n); s.(s_sig); s.(s_ks); s.(s_cs); s.(s_inst)].

(** The user's function of sort [i] in [ks], its family in [sig]. *)
Ltac2 kl_of (ks : constr) (i : int) : constr option := nth_pair (unfold_const ks) i.
Ltac2 fam_of (sig : constr) (i : int) : constr option := nth_list (unfold_const sig) i.

Ltac2 rec list_of_nats (c : constr) : int list option :=
  match is_app constr:(@cons) 3 c with
  | Some a => match int_of_nat (Array.get a 1), list_of_nats (Array.get a 2) with
              | Some k, Some r => Some (k :: r) | _, _ => None end
  | None => if Constr.equal c constr:(@nil nat) then Some [] else None
  end.

(** A family's mask: read from the indices it is made with ([mkfam]),
    else computed. *)
Ltac2 mask_of (f : constr) : bool list :=
  let fc := match is_app constr:(@fnth) 3 f with
            | Some x => (match int_of_nat (Array.get x 2) with Some i => fam_of (Array.get x 1) i | None => None end)
            | None => Some f
            end in
  let fast := match fc with
              | Some fc =>
                  (match is_app constr:(@mkfam) 3 (unfold_const fc) with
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

(** Instance search, once per syntax in a pass. *)
Ltac2 syn_get (sc : ((constr * constr) * syn) list ref) (n : constr) (sig : constr) (cs : constr) : syn :=
  match List.find_opt (fun ((a, b), _) => if Constr.equal a sig then Constr.equal b cs else false) (sc.(contents)) with
  | Some (_, s) => s
  | None => let s := syn_of n sig cs in sc.(contents) := ((sig, cs), s) :: sc.(contents); s
  end.

(** The laws of [G]'s function [kG]: [G] is sort [o]'s own family, or
    instance search. *)
Ltac2 fam_laws (s : syn) (g : constr) (kg : constr) : constr :=
  let rec find o :=
    match fam_of (s.(s_sig)) o with
    | Some f => if Constr.equal f g then Some o else find (Int.add o 1)
    | None => None
    end in
  match find 0 with
  | Some o => Names.app constr:(@kl_all_get) [s.(s_n); s.(s_sig); s.(s_ks); s.(s_cs); syn_all s; nat_of_int o]
  | None =>
      let (n, sig, ks, cs) := (s.(s_n), s.(s_sig), s.(s_ks), s.(s_cs)) in
      constr:(_ : @FamKl $n $sig $ks $cs $g $kg)
  end.

(** The payloads' family [pterm sig gi Bo], as the user's ([tm],
    [tm N]): by computation, then eta. *)
Ltac2 user_fam (pt : constr) : constr :=
  let r := Std.eval_cbn RedFlags.all pt in
  match Constr.Unsafe.kind r with
  | Constr.Unsafe.Lambda _ b =>
      (match Constr.Unsafe.kind b with
       | Constr.Unsafe.App h args =>
           let k := Array.length args in
           if Int.equal k 0 then pt else
           if Constr.equal (Array.get args (Int.sub k 1)) (Constr.Unsafe.make (Constr.Unsafe.Rel 1)) then
             let f := Names.app h (Array.to_list (Array.sub args 0 (Int.sub k 1))) in
             if Constr.Unsafe.is_closed f then f else pt
           else pt
       | _ => pt
       end)
  | _ => pt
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
          let fi := Names.app constr:(@fnth) [Array.get x 0; Array.get x 1; Array.get x 2] in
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
              let fi := Names.app constr:(@fnth) [Array.get x 0; Array.get x 1; Array.get x 2] in
              let ti := mask_of fi in
              let tg := mask_of (Array.get x 10) in
              Some { g_n := Array.get x 0; g_sig := Array.get x 1; g_gi := Array.get x 2; g_gii := gii; g_ht := Array.get x 3;
                     g_bi := keep_bits ti bo; g_cs := Array.get x 5; g_kl := Array.get x 6; g_nn := Array.get x 7;
                     g_mm := Array.get x 8; g_a := uncast (Array.get x 9); g_g := Array.get x 10;
                     g_kg := keep_bits tg (List.init nint (fun _ => constr:(O)));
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

(** A substitution application as the user writes it: [lsub … a t] on a
    sort's own family, [gfsub … a t] on another (the laws' own
    substitutions, so a node is one by unfolding [csubst] alone): the
    family's function, the substitution read, the term. *)
Ltac2 app_of (c : constr) : (constr * gs * constr) option :=
  match is_app constr:(@lsub) 11 c with
  | Some x =>
      match int_of_nat (Array.get x 0), int_of_nat (Array.get x 2), list_of_vec (Array.get x 4) with
      | Some nint, Some gii, Some bo =>
          match kl_of (Array.get x 6) gii, fam_of (Array.get x 1) gii with
          | Some kl, Some fi =>
              let ti := mask_of fi in
              Some (kl, { g_n := Array.get x 0; g_sig := Array.get x 1; g_gi := Array.get x 2; g_gii := gii; g_ht := Array.get x 3;
                          g_bi := keep_bits ti bo; g_cs := Array.get x 5; g_kl := kl; g_nn := Array.get x 7; g_mm := Array.get x 8;
                          g_a := uncast (Array.get x 9); g_g := fi; g_kg := keep_bits ti (List.init nint (fun _ => constr:(O)));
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
                  let fi := Names.app constr:(@fnth) [Array.get x 0; Array.get x 1; Array.get x 2] in
                  Some (Array.get x 8, { g_n := Array.get x 0; g_sig := Array.get x 1; g_gi := Array.get x 2; g_gii := gii;
                                         g_ht := Array.get x 3; g_bi := bi; g_cs := Array.get x 5; g_kl := kl; g_nn := Array.get x 10;
                                         g_mm := Array.get x 11; g_a := uncast (Array.get x 12); g_g := Array.get x 7; g_kg := kg;
                                         g_ti := mask_of fi; g_tg := mask_of (Array.get x 7); g_nint := nint }, Array.get x 13)
              | None => None
              end
          | _, _, _, _ => None
          end
      | None => None
      end
  end.

(** The sort of an [lsub] or [gfsub] application, read cheaply. *)
Ltac2 app_sort (c : constr) : constr option :=
  match is_app constr:(@lsub) 11 c with
  | Some x => Some (Array.get x 2)
  | None => match is_app constr:(@gfsub) 14 c with Some x => Some (Array.get x 2) | None => None end
  end.

(** The payloads' scopes, the substituted sort's at [0]. *)
Ltac2 canon_bi (g : gs) : constr list := set_nth (g.(g_bi)) (cnt_before (g.(g_ti)) (g.(g_gii))) constr:(O).

(** The family's other scopes, those the payloads' scopes give at [0]. *)
Ltac2 canon_kg (g : gs) : constr list :=
  List.mapi (fun j x =>
    let rec pos o k := if Int.ge o (g.(g_nint)) then o else
                       if nth_bool (g.(g_tg)) o then (if Int.equal k 0 then o else pos (Int.add o 1) (Int.sub k 1)) else pos (Int.add o 1) k in
    let o := pos 0 j in
    if Int.equal o (g.(g_gii)) then constr:(O) else if nth_bool (g.(g_ti)) o then constr:(O) else x) (g.(g_kg)).

(** The payloads' scopes, all the sorts: [ext_vec ti n Bi (zeros n)]
    written out. *)
Ltac2 bo_of (g : gs) (bi : constr list) : constr :=
  build_vec (List.init (g.(g_nint)) (fun o =>
    if nth_bool (g.(g_ti)) o then
      match List.nth_opt bi (cnt_before (g.(g_ti)) o) with Some x => x | None => constr:(O) end
    else constr:(O))).

(** [f … g K L S t]: the function (with its other arguments), [S], [t]. *)
Ltac2 kl_app (c : constr) : (constr * constr * constr * constr * constr * constr) option :=
  let (h, a) := Names.split_app c in
  let k := Array.length a in
  if Int.lt k 5 then None else
  let f := Names.app h (Array.to_list (Array.sub a 0 (Int.sub k 5))) in
  Some (f, Array.get a (Int.sub k 5), Array.get a (Int.sub k 4), Array.get a (Int.sub k 3), Array.get a (Int.sub k 2),
        Array.get a (Int.sub k 1)).

(** The closed subterms of the goal [p] matches (by the matcher, not an
    Ltac2 traversal), each rebuilt from its bindings by [mk]. *)
Ltac2 matches_where (p : pattern) (ids : ident list) (keep : constr array -> bool) (mk : constr array -> constr) : constr list :=
  let acc := { contents := [] } in
  let g := Control.goal () in
  let _ := Control.case (fun () =>
    let (_, bl) := Pattern.matches_subterm p g in
    let look id := match List.find_opt (fun (i, _) => Ident.equal i id) bl with Some (_, c) => c | None => Control.throw Not_found end in
    let b := Array.of_list (List.map look ids) in
    (if keep b then
    let c := mk b in
    (if Constr.Unsafe.is_closed c then
       (if List.exist (Constr.equal c) (acc.(contents)) then () else acc.(contents) := c :: acc.(contents))
     else ()) else ());
    Control.zero Not_found) in
  List.rev (acc.(contents)).

Ltac2 matches_of (p : pattern) (ids : ident list) (mk : constr array -> constr) : constr list :=
  matches_where p ids (fun _ => true) mk.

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

(** [change] at each match of [p], once: when the replacements hold no
    match of [p] that was not in a match (no match is checked for
    after).  A pattern with no match costs one traversal. *)
Ltac2 change_once (p : pattern) (f : constr array -> constr) : unit :=
  Std.change (Some p) f (Names.concl ()).

(** [p] (a constant, or a pattern with no variables) occurs in the
    goal: one traversal. *)
Ltac2 occurs (p : pattern) (c : constr) : bool :=
  let hit := { contents := false } in
  let _ := Control.case (fun () =>
    Std.change (Some p) (fun _ => hit.(contents) := true; c) (Names.concl ()); Control.zero Not_found) in
  hit.(contents).

(** ** Nodes *)

(** The universe constraints [names]'s lemmas on a family's nodes need
    (as [Names.univs_node] does for the sort's). *)
Ltac2 univs_fam (a0 : constr) (a1 : constr) (a2 : constr) (a3 : constr) (a4 : constr) (a5 : constr) : unit :=
  let _ := constr:(@fsubst $a0 $a1 $a2 $a3 $a4 $a5) in let _ := constr:(@fsubst_rel $a0 $a1 $a2 $a3 $a4 $a5) in
  let _ := constr:(@fnode_id $a0 $a1 $a2 $a3 $a4 $a5) in let _ := constr:(@ffch_apply $a0 $a1 $a2 $a3 $a4 $a5) in
  let _ := constr:(@ffch_fuse $a0 $a1 $a2 $a3 $a4 $a5) in
  ().

(** The sort's terms [pterm n sig gi Bo], written as the user's family
    at the payloads' scopes, [fun K => f B0 … K … Bk] (eta-reduced when
    [K] is the last): what its terms are typed with, so that the
    kernel need not unfold [pterm] at each of them.  [None] when the
    family is not made with [mkfam]. *)
Ltac2 fam_carrier (fc : constr) (comps : constr list) (p : int) : constr option :=
  match is_app constr:(@mkfam) 3 (unfold_const fc) with
  | Some y =>
      let f := Array.get y 2 in
      let k := List.length comps in
      if Int.equal p (Int.sub k 1) then
        Some (match List.firstn p comps with [] => f | xs => Names.app f xs end)
      else
        let args := List.mapi (fun j x => if Int.equal j p then Constr.Unsafe.make (Constr.Unsafe.Rel 1) else x) comps in
        Some (Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make None constr:(nat)) (Names.app f args)))
  | None => None
  end.

Ltac2 carrier (g : gs) (bi : constr list) : constr option :=
  match fam_of (g.(g_sig)) (g.(g_gii)) with
  | Some fc => fam_carrier fc bi (cnt_before (g.(g_ti)) (g.(g_gii)))
  | None => None
  end.

(** Likewise [G]'s terms at [KG], the sort's scope varying. *)
Ltac2 gcarrier (g : gs) (bi : constr list) (kg : constr list) : constr option :=
  let comps := List.concat (List.init (g.(g_nint)) (fun o =>
    if nth_bool (g.(g_tg)) o then
      [if Int.equal o (g.(g_gii)) then constr:(O)
       else if nth_bool (g.(g_ti)) o then
         (match List.nth_opt bi (cnt_before (g.(g_ti)) o) with Some x => x | None => constr:(O) end)
       else (match List.nth_opt kg (cnt_before (g.(g_tg)) o) with Some x => x | None => constr:(O) end)]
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

Ltac2 to_node (sc : ((constr * constr) * syn) list ref) (c : constr) : constr option :=
  match kl_app c with
  | Some (f, _, _, _, sb, t) =>
      match (match is_app constr:(@gsub) 12 sb with Some x => Some x | None => is_app constr:(@asub) 11 sb end) with
      | Some _ => match gs_of sb with Some g => Some (node_of sc f g t) | None => None end
      | None => None
      end
  | None => None
  end.

(** [c] with every substitution in it a node, innermost first: nested
    ones (in a chain, or in an adjustment's terms) at once. *)
Ltac2 has (ps : pattern list) (c : constr) : bool :=
  List.exist (fun p => match Control.case (fun () => Pattern.matches_subterm p c) with Val _ => true | Err _ => false end) ps.

Ltac2 sub_pats () : pattern list :=
  [pat:(@lsub _ _ _ _ _ _ _ _ _ _ _); pat:(@gfsub _ _ _ _ _ _ _ _ _ _ _ _ _ _);
   pat:(@asub _ _ _ _ _ _ _ _ _ _ _); pat:(@gsub _ _ _ _ _ _ _ _ _ _ _ _)].

(** ** Emptying the descents *)

(** [c] is [S (S … b)]: how many. *)
Ltac2 rec peel (c : constr) (b : constr) : int option :=
  if Constr.equal c b then Some 0 else
  match is_app constr:(S) 1 c with
  | Some x => match peel (Array.get x 0) b with Some k => Some (Int.add k 1) | None => None end
  | None => None
  end.

Ltac2 rec succ_n (k : int) (c : constr) : constr := if Int.le k 0 then c else Names.app constr:(S) [succ_n (Int.sub k 1) c].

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
      let fi := Names.app constr:(@fnth) [Array.get pre 0; Array.get pre 1; Array.get pre 2] in
      let ti := mask_of fi in
      Some { r_n := Array.get pre 0; r_sig := Array.get pre 1; r_gi := Array.get pre 2; r_gii := gii; r_ht := Array.get pre 3;
             r_bi := bi_of_bo ti bo; r_cs := Array.get pre 5; r_kl := Array.get pre 6; r_nn := Array.get pre 7;
             r_mm := Array.get pre 8; r_a := uncast (Array.get pre 9); r_f := f; r_ti := ti; r_tf := mask_of f;
             r_nint := nint; r_x := x; r_kg := [] }
  | _, _, _ => None
  end.

(** The substitution [S] of an application [f … g K L S t], read. *)
Ltac2 rs_of_sub (k : constr) (l : constr) (sb : constr) : rs option :=
  match root_gsub sb with
  | Some g =>
      let (_, sa) := Names.split_app sb in
      let x := Names.app constr:(@sx) [g.(g_n); g.(g_sig); Array.get sa 2; g.(g_gi); k; l; sb] in
      Some { r_n := g.(g_n); r_sig := g.(g_sig); r_gi := g.(g_gi); r_gii := g.(g_gii); r_ht := g.(g_ht); r_bi := g.(g_bi);
             r_cs := g.(g_cs); r_kl := g.(g_kl); r_nn := g.(g_nn); r_mm := g.(g_mm); r_a := g.(g_a); r_f := g.(g_g);
             r_ti := g.(g_ti); r_tf := g.(g_tg); r_nint := g.(g_nint); r_x := x; r_kg := g.(g_kg) }
  | None =>
      match record_parts sb with
      | Some (pre, x, f) => rs_of_raw pre f x
      | None => None
      end
  end.

(** The user's variable constructor of sort [gi], at [K] and [v]. *)
Ltac2 ctor_at (cs : constr) (gii : int) (k : constr) (v : constr) : constr option :=
  match nth_pair (unfold_const cs) gii with
  | Some c =>
      match Constr.Unsafe.kind c with
      | Constr.Unsafe.Lambda _ b1 =>
          match Constr.Unsafe.kind b1 with
          | Constr.Unsafe.Lambda _ b2 =>
              Some (Std.eval_cbn (RedFlags.beta_iota) (Constr.Unsafe.substnl [v; k] 0 b2))
          | _ => None
          end
      | _ => None
      end
  | None => None
  end.

(** The family [F] at [L]: the type of a substitution's result. *)
Ltac2 fam_ty (n : constr) (f : constr) (l : constr) : constr :=
  Names.app constr:(@fam_at) [Names.app constr:(@cnt) [Names.app constr:(@f_mask) [n; f]; n]; l; Names.app constr:(@f_fam) [n; f]].

(** [d] times [lift]. *)
Ltac2 rec liftn_c (d : int) (a : constr) : constr :=
  if Int.le d 0 then a else
  let a' := liftn_c (Int.sub d 1) a in
  match is_app constr:(@adj) 3 (Constr.type a') with
  | Some x => let (tT, nn, mm) := (Array.get x 0, Array.get x 1, Array.get x 2) in strip_casts constr:((⟦ · | $a' ⟧ : adj $tT (S $nn) (S $mm)))
  | None => constr:(⟦ · | $a' ⟧)
  end.

(** The vector [xs] of all the sorts, [ti]'s kept. *)
Ltac2 restr_l (t : bool list) (xs : constr list) : constr list := bi_of_bo t xs.

(** All the sorts' scopes from [ti]'s [bi] (others [0]). *)
Ltac2 ext_l (nint : int) (t : bool list) (bi : constr list) (rest : int -> constr) : constr list :=
  List.init nint (fun o => if nth_bool t o then
                             match List.nth_opt bi (cnt_before t o) with Some x => x | None => constr:(O) end
                           else rest o).

(** One weakening step of sort [j] at [Bo] (all the sorts' scopes): the
    payload [w] at [k] substituted by [⟦ \ · as _ ⟧]. *)
Ltac2 shift_step (r : rs) (ks : constr) (j : int) (bo : constr list) (k : constr) (w : constr) : constr * constr * constr :=
  let (n, sig, gi, cs, nint, ti) := (r.(r_n), r.(r_sig), r.(r_gi), r.(r_cs), r.(r_nint), r.(r_ti)) in
  let jc := nat_of_int j in
  let fj := Names.app constr:(@fnth) [n; sig; jc] in
  let tj := mask_of fj in
  let nj := match List.nth_opt bo j with Some x => x | None => constr:(O) end in
  let bo' := set_nth bo j (Names.app constr:(S) [nj]) in
  let bj := List.mapi (fun i x => if Int.equal (glob_of tj i) j then constr:(O) else x) (restr_l tj bo) in
  let bjv := build_vec bj in
  let bjfull := build_vec (ext_l nint tj bj (fun _ => constr:(O))) in
  let kgj := restr_l ti (List.init nint (fun o => if nth_bool tj o then constr:(O) else
                                                  if Int.equal o (r.(r_gii)) then k else
                                                  match List.nth_opt bo o with Some x => x | None => constr:(O) end)) in
  let kgjv := build_vec kgj in
  let klj := match kl_of ks j with Some f => f | None => Control.throw Not_found end in
  let fi := match fam_of sig (r.(r_gii)) with Some f => f | None => Control.throw Not_found end in
  let k1 := build_vec (restr_l ti (set_nth bo (r.(r_gii)) k)) in
  let l1 := build_vec (restr_l ti (set_nth bo' (r.(r_gii)) k)) in
  let pt := pterm_u n sig jc bjfull in
  let sh := strip_casts constr:((⟦ \ · as _ ⟧ : adj $pt $nj (S $nj))) in
  let gs := Names.app constr:(@gsub) [n; sig; jc; constr:(stt); bjv; cs; klj; nj; Names.app constr:(S) [nj]; sh; fi; kgjv] in
  let xj := Names.app constr:(@rgen) [Names.app constr:(@f_mask) [n; fj]; Names.app constr:(@f_mask) [n; Names.app constr:(@fnth) [n; sig; gi]];
                                      n; jc; nj; Names.app constr:(S) [nj]; bjv; kgjv] in
  let _ := (k1, l1, gs) in
  (Names.app constr:(@gfsub) [n; sig; jc; constr:(stt); bjv; cs; ks; fi; r.(r_kl); kgjv; nj; Names.app constr:(S) [nj]; sh; w], xj, bjfull).

Ltac2 nth_c (l : constr list) (i : int) : constr := match List.nth_opt l i with Some x => x | None => constr:(O) end.

(** [g] is sort [gii]'s own family. *)
Ltac2 own_fam (sig : constr) (gii : int) (g : constr) : bool :=
  match fam_of sig gii with Some f => Constr.equal f g | None => false end.

(** The payloads' scopes, all the sorts, the substituted sort's at [0]. *)
Ltac2 bo_full (nint : int) (ti : bool list) (gii : int) (bi : constr list) : constr :=
  build_vec (set_nth (ext_l nint ti bi (fun _ => constr:(O))) gii constr:(O)).

(** The user's substitution: [asub] on the sort's own family, [gsub]
    on another; and its descent at the root. *)
Ltac2 mk_sub (n : constr) (sig : constr) (gi : constr) (gii : int) (ht : constr) (ti : bool list) (nint : int)
    (bi : constr list) (cs : constr) (kl : constr) (nn : constr) (mm : constr) (a : constr) (g : constr) (kg : constr list) : constr :=
  if own_fam sig gii g then
    Names.app constr:(@asub) [n; sig; gi; ht; bo_full nint ti gii bi; cs; kl; nn; mm; a; g]
  else Names.app constr:(@gsub) [n; sig; gi; ht; build_vec bi; cs; kl; nn; mm; a; g; build_vec kg].

(** The user's substitution application: [lsub] on the sort's own
    family, [gfsub] on another ([f] its function). *)
Ltac2 mk_app (n : constr) (sig : constr) (gi : constr) (gii : int) (ht : constr) (ti : bool list) (nint : int)
    (bi : constr list) (cs : constr) (ks : constr) (nn : constr) (mm : constr) (a : constr) (g : constr) (kg : constr list)
    (f : constr) (t : constr) : constr :=
  if own_fam sig gii g then
    Names.app constr:(@lsub) [n; sig; gi; ht; bo_full nint ti gii bi; cs; ks; nn; mm; a; t]
  else Names.app constr:(@gfsub) [n; sig; gi; ht; build_vec bi; cs; ks; g; f; build_vec kg; nn; mm; a; t].

Ltac2 mk_desc (n : constr) (sig : constr) (gi : constr) (gii : int) (ti : bool list) (nint : int)
    (bi : constr list) (nn : constr) (mm : constr) (g : constr) (kg : constr list) : constr :=
  let mg := Names.app constr:(@f_mask) [n; g] in
  if own_fam sig gii g then
    Names.app constr:(@rhere1) [mg; n; gi; nn; mm; bo_full nint ti gii bi]
  else Names.app constr:(@rgen) [Names.app constr:(@f_mask) [n; Names.app constr:(@fnth) [n; sig; gi]]; mg; n; gi; nn; mm;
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
  let bi := set_nth (r.(r_bi)) (cnt_before ti gii) constr:(O) in
  let bo := ext_l nint ti bi (fun _ => constr:(O)) in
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
  let kg' := restr_l tf (List.init nint (fun o => if Int.equal o gii then constr:(O) else if nth_bool ti o then constr:(O) else kglob o)) in
  let (bov, bov', biv', kgv') := (build_vec bo, build_vec bo', build_vec bi', build_vec kg') in
  let (nn, mm, a) := (r.(r_nn), r.(r_mm), r.(r_a)) in
  let (dn, dm) := (succ_n d nn, succ_n d mm) in
  let dc := nat_of_int d in
  let fF := r.(r_f) in
  let fi := Names.app constr:(@fnth) [n; sig; gi] in
  let x' := mk_desc n sig gi gii ti nint bi' dn dm fF kg' in
  let hf := fam_laws s fF f in
  let disp a0 := mk_app n sig gi gii ht ti nint bi' cs ks dn dm (liftn_c d a0) fF kg' f t in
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
      let rec scan bo0 js := (match js with [] => [] | j :: js => let b := set_nth bo0 j (Names.app constr:(S) [nth_c bo0 j]) in b :: scan b js end) in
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
        Constr.in_context fresh_k constr:(nat) (fun () =>
          let k := Control.hyp fresh_k in
          let fresh_u := Names.fresh @u in
          let ut := Std.eval_cbn RedFlags.all (Names.app tT [k]) in
          let b := Constr.in_context fresh_u ut (fun () => let u := Control.hyp fresh_u in Control.refine (fun () => body k u)) in
          Control.refine (fun () => b)) in
      let hdisp := lam2 (fun k u => let (w, _) := walk k u in w) in
      let e := lam2 (fun k u => match walk k u with (_, Some q) => q | (_, None) => Control.throw Not_found end) in
      let pe := Names.app constr:(@pmap_ext) [tT; tU; wk; hdisp; e; nn; mm; a] in
      (* shown one map a step: [a <&> h₁ <&> … <&> hₘ], one map by [pmap_pmap] *)
      let lam_at (ti : constr) (body : constr -> constr -> constr) :=
        Constr.in_context fresh_k constr:(nat) (fun () =>
          let k := Control.hyp fresh_k in
          let fresh_u := Names.fresh @u in
          let ut := Std.eval_cbn RedFlags.all (Names.app ti [k]) in
          let b := Constr.in_context fresh_u ut (fun () => let u := Control.hyp fresh_u in Control.refine (fun () => body k u)) in
          Control.refine (fun () => b)) in
      let rec maps ch prevT acc g q :=
        match ch with
        | [] => (acc, q)
        | (j, prev, b, _) :: ch =>
            let tI := pterm_u n sig gi (build_vec b) in
            let h := lam_at prevT (fun k u => let (w, _, _) := shift_step r ks j prev k u in w) in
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
      let lam := Constr.in_context fa (Names.app constr:(@adj) [tU; nn; mm]) (fun () =>
                   Control.refine (fun () => disp (Control.hyp fa))) in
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
          match fam_of (Array.get x 1) gii, ctor_at (Array.get x 5) gii (Array.get x 10) (Array.get x 13) with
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
              match rs_of_sub kv lv sb with
              | Some r => empty_with sc r f kv lv t c
              | None => None
              end
          end
      | None => None
      end
  end.

(** A descent written out with nothing crossed: every step [ext_here]. *)
Ltac2 rec here_desc (x : constr) : bool :=
  match is_app constr:(@pair) 4 x with
  | Some p =>
      let e := (let (h, a) := Names.split_app (Array.get p 2) in
                let k := Array.length a in
                if Constr.equal h constr:(@act) then Some (Array.get a 4)
                else if Constr.equal h constr:(@pas) then Some (Array.get a 3)
                else if Constr.equal h constr:(@shf) then Some (Array.get a 4)
                else (if Int.equal k 0 then None else None)) in
      (match e with
       | Some e => (match is_app constr:(@ext_here) 2 e with Some _ => here_desc (Array.get p 3) | None => false end)
       | None => false
       end)
  | None => Constr.equal x constr:(tt)
  end.

Ltac2 is_refl (pf : constr) : bool :=
  let (h, _) := Names.split_app pf in Constr.equal h constr:(@eq_refl).

Ltac2 rec empty_subs_if (rs : bool) (rm : bool) : unit :=
  let sc := { contents := [] } in
  let app5 b sb := app_flat (Array.get b 0) [Array.get b 1; Array.get b 2; Array.get b 3; sb; Array.get b (Int.sub (Array.length b) 1)] in
  let cs := List.concat [
    if Bool.neg rs then [] else matches_of pat:(?a ?b ?c ?d (@up ?e1 ?e2 ?e3 ?e4 ?e5 ?e6 ?e7 ?e8) ?z) [@a; @b; @c; @d; @e1; @e2; @e3; @e4; @e5; @e6; @e7; @e8; @z]
      (fun b => app5 b (Names.app constr:(@up) (sub_arr b 4 8)));
    if Bool.neg rs then [] else matches_of pat:(?a ?b ?c ?d (@mksub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11 ?e12) ?z) [@a; @b; @c; @d; @e01; @e02; @e03; @e04; @e05; @e06; @e07; @e08; @e09; @e10; @e11; @e12; @z]
      (fun b => app5 b (Names.app constr:(@mksub) (sub_arr b 4 12)));
    if Bool.neg rm then [] else matches_where pat:(@amorph ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11 ?e12 ?e13 ?e14) [@e01; @e02; @e03; @e04; @e05; @e06; @e07; @e08; @e09; @e10; @e11; @e12; @e13; @e14]
      (* at the root: left to the nodes *)
      (fun b => match is_app constr:(@top_step) 10 (Array.get b 12) with Some y => Bool.neg (here_desc (Array.get y 9)) | None => true end)
      (fun b => Names.app constr:(@amorph) (Array.to_list b)) ] in
  let xs := List.flat_map (fun c => match empty_one sc c with
                                     | Some (r, pf) =>
                                         (* a variable at the root: left to the nodes, by conversion *)
                                         if (if is_refl pf then match amorph_parts c with Some _ => true | None => false end else false)
                                         then [] else [(c, r, pf)]
                                     | None => [] end) cs in
  match xs with
  | [] => ()
  | _ =>
      let bt := Names.new_rb () in
      List.iter (fun (c, r, pf) => Names.rb_push bt c r pf) xs;
      Names.rb_flush bt;
      empty_subs_if true true
  end.

Ltac2 empty_subs () : unit := empty_subs_if true true.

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

(** [c] could be a substitution [node_deep] turns into a node: a cheap
    test on heads, before the full reading. *)
Ltac2 node_cand (c : constr) : bool :=
  let (h, args) := Names.split_app c in
  if is_const reference:(SingleNamesLaws.lsub) h then true
  else if is_const reference:(gfsub) h then true
  else if is_const reference:(amorph) h then true
  else
    let n := Array.length args in
    if Int.lt n 5 then false else
    let (hb, _) := Names.split_app (Array.get args (Int.sub n 2)) in
    if is_const reference:(gsub) hb then true
    else if is_const reference:(asub) hb then true
    else is_const reference:(mksub) hb.

Ltac2 rec node_deep (sc : ((constr * constr) * syn) list ref) (li : inductive list) (ps : pattern list) (d : int) (c : constr) : constr :=
  if Names.is_lit li c then c else
  let as_node :=
    if (if Int.equal d 0 then node_cand c else false) then
      match app_of c with
      | Some (f, g, t) =>
          let t' := node_deep sc li ps 0 t in
          let a' := if has ps (g.(g_a)) then node_deep sc li ps 0 (g.(g_a)) else g.(g_a) in
          Some (node_of sc f { g with g_a := a' } t')
      | None =>
      match amorph_parts c with
      | Some _ =>
          (* a variable's substitution at the root, by conversion *)
          (match empty_one sc c with
           | Some (r, pf) => if is_refl pf then Some (node_deep sc li ps 0 r) else None
           | None => None
           end)
      | None =>
      match kl_app c with
      | Some (f, _, _, _, sb, t) =>
          (match sub_sort sb with
           | Some _ =>
               (match gs_of sb with
                | Some g =>
                    let t' := node_deep sc li ps 0 t in
                    let a' := if has ps (g.(g_a)) then node_deep sc li ps 0 (g.(g_a)) else g.(g_a) in
                    Some (node_of sc f { g with g_a := a' } t')
                | None => None
                end)
           | None =>
               (* the record [on] computes to, at the root: by conversion *)
               (match record_parts sb with
                | Some _ =>
                    (match empty_one sc c with
                     | Some (r, pf) => if is_refl pf then Some (node_deep sc li ps 0 r) else None
                     | None => None
                     end)
                | None => None
                end)
           end)
      | None => None
      end
      end
      end
    else None in
  match as_node with
  | Some n => n
  | None => Constr.Unsafe.map_with_binders (fun d _ => Int.add d 1) (node_deep sc li ps) d c
  end.

Ltac2 nodes_if (r : bool) : unit :=
  let sc := { contents := [] } in
  let li := Names.lit_inds () in
  (* The first round runs no matcher on an adjustment: substitutions in
     one are found by the next round, as the goal's outermost matches.
     When that round finds some (substitutions nested in payloads), the
     rounds after it convert an adjustment's at once, when the matcher
     finds one in it. *)
  let ps := [] in
  let ps_deep := if r then sub_pats () else [pat:(@lsub _ _ _ _ _ _ _ _ _ _ _); pat:(@gfsub _ _ _ _ _ _ _ _ _ _ _ _ _ _)] in
  (if Bool.neg r then () else (
  change_once pat:(@amorph ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11 ?e12 ?e13 ?e14)
    (fun b =>
       let c := Names.app constr:(@amorph) (Array.to_list b) in
       if Constr.Unsafe.is_closed c then node_deep sc li ps 0 c else c);
  change_once pat:(?a ?b ?c ?d (@mksub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11 ?e12) ?z)
    (fun b =>
       let c := app_flat (Array.get b 0) [Array.get b 1; Array.get b 2; Array.get b 3; Names.app constr:(@mksub) (sub_arr b 4 12); Array.get b 16] in
       if Constr.Unsafe.is_closed c then node_deep sc li ps 0 c else c)));
  let rec go (k : int) :=
    let ps := if Int.le k 1 then ps else ps_deep in
    let hit := { contents := false } in
    change_once pat:(@lsub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11)
      (fun b => let c := Names.app constr:(@lsub) (Array.to_list b) in
                if Constr.Unsafe.is_closed c then (hit.(contents) := true; node_deep sc li ps 0 c) else c);
    change_once pat:(@gfsub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11 ?e12 ?e13 ?e14)
      (fun b => let c := Names.app constr:(@gfsub) (Array.to_list b) in
                if Constr.Unsafe.is_closed c then (hit.(contents) := true; node_deep sc li ps 0 c) else c);
    if hit.(contents) then go (Int.add k 1) else () in
  go 0.

Ltac2 nodes () : unit := nodes_if true.

(** ** Commuting: a substitution of [gj] outside one of [gi], pushed in

    When [gj]'s payloads have no [gi] ([nthb gi tj = false]) and [gi]'s
    payloads are at [b]'s scope in [gj]: [t [a] [b] = t [b] [h <$> a]],
    [h] substituting [b] in a payload ([asub_commute], [bmap_asub]). *)

Ltac2 kg_for (nint : int) (tg : bool list) (ti : bool list) (gii : int) (full : int -> constr) : constr :=
  build_vec (restr_l tg (List.init nint (fun o => if Int.equal o gii then constr:(O) else if nth_bool ti o then constr:(O) else full o))).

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
    let ba := set_nth (ext_l nint ti (gi.(g_bi)) (fun _ => constr:(O))) gii constr:(O) in
    let (nb, mb, b) := (gj.(g_nn), gj.(g_mm), gj.(g_a)) in
    (* [a]'s payloads [d] past [b]'s scope in [gj] *)
    let dopt := if indep then Some 0 else peel (nth_c ba gji) nb in
    match dopt with
    | None => None
    | Some d =>
    (* [b]'s payloads at [a]'s scopes *)
    let bb := List.init nint (fun o => if Int.equal o gji then constr:(O) else if nth_bool tj o then nth_c ba o else constr:(O)) in
    let bj_ok := List.for_all (fun o => if nth_bool tj o then Constr.equal (nth_c bb o) (nth_c (ext_l nint tj (gj.(g_bi)) (fun _ => constr:(O))) o) else true)
                   (List.filter (fun o => Bool.neg (Int.equal o gji)) (List.init nint (fun o => o))) in
    if (if indep then false else Bool.neg bj_ok) then None else
    let bb := if indep then set_nth (ext_l nint tj (gj.(g_bi)) (fun _ => constr:(O))) gji constr:(O) else bb in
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
    let kg3 := restr_l tf (List.init nint (fun o => if Int.equal o gji then constr:(O) else if nth_bool tj o then constr:(O) else nth_c kl o)) in
    let kg4 := restr_l tf (List.init nint (fun o => if Int.equal o gii then constr:(O) else if nth_bool ti o then constr:(O) else nth_c lm'l o)) in
    let mti := Names.app constr:(@f_mask) [n; Names.app constr:(@fnth) [n; sig; gic]] in
    let mtj := Names.app constr:(@f_mask) [n; Names.app constr:(@fnth) [n; sig; gjc]] in
    let x1 := mk_desc n sig gic gii ti nint (gi.(g_bi)) na ma fF (gi.(g_kg)) in
    let x2 := mk_desc n sig gjc gji tj nint (gj.(g_bi)) nb mb fF (gj.(g_kg)) in
    let x3 := mk_desc n sig gjc gji tj nint bjl nb mb fF kg3 in
    let x4 := mk_desc n sig gic gii ti nint bil' na ma fF kg4 in
    let hij := Names.app constr:(@neq_eqb) [gic; gjc; Names.app constr:(@eq_refl) [constr:(bool); constr:(false)]] in
    let hfr := Names.app constr:(@eq_refl) [constr:(bool); constr:(false)] in
    let hf := fam_laws s fF f in
    let kli := gi.(g_kl) in
    let inner' := mk_app n sig gjc gji (gj.(g_ht)) tj nint bjl cs ks nb mb b fF kg3 f tm in
    let disp a0 := mk_app n sig gic gii (gi.(g_ht)) ti nint bil' cs ks na ma a0 fF kg4 f inner' in
    let ty := fam_ty n fF lv in
    if indep then
      let pf := Names.app constr:(@asub_swap)
                  [n; sig; gic; gjc; gi.(g_ht); gj.(g_ht); hij; hfr; cs; ks; syn_all s; syn_vars s; bbv; bav; nb; mb; b;
                   hfr; fF; f; hf; na; ma; a; kv; lmv; lm'v; lv; x1; x2; x3; x4; tm] in
      Some (disp a, pf)
    else
    let dc := nat_of_int d in
    let refl_n := Names.app constr:(@eq_refl) [constr:(nat); nth_c ba gji] in
    let hn := Names.app constr:(@comm_hnd) [n; gjc; bav; dc; nb; refl_n] in
    let hj := Names.app constr:(@comm_hjd) [n; gjc; bav; dc; nb; mb; refl_n; Names.app constr:(@eq_refl) [constr:(bool); constr:(true)]] in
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
    let kgk k := restr_l ti (List.init nint (fun o => if Int.equal o gji then constr:(O) else if nth_bool tj o then constr:(O) else
                                                      if Int.equal o gii then k else nth_c ba o)) in
    let at_k k := (build_vec (restr_l ti (set_nth ba gii k)), build_vec (restr_l ti (set_nth ba' gii k))) in
    let lam2 (body : constr -> constr -> constr) :=
      let fk := Names.fresh @k in
      Constr.in_context fk constr:(nat) (fun () =>
        let k := Control.hyp fk in
        let fu := Names.fresh @u in
        let ut := Std.eval_cbn RedFlags.all (Names.app tT [k]) in
        let bd := Constr.in_context fu ut (fun () => let u := Control.hyp fu in Control.refine (fun () => body k u)) in
        Control.refine (fun () => bd)) in
    let hdisp := lam2 (fun k u =>
      let (kk, lk) := at_k k in
      let _ := (kk, lk) in
      Names.app constr:(@gfsub) [n; sig; gjc; gj.(g_ht); build_vec bjl; cs; ks; fi; kli; build_vec (kgk k); dn; dm; bl; u]) in
    let e := lam2 (fun k u =>
      let xk := mk_desc n sig gjc gji tj nint bjl dn dm fi (kgk k) in
      Names.app constr:(@bmap_liftn) [n; sig; gic; gjc; gj.(g_ht); hij; hfr; cs; ks; syn_all s; bbv; bav; ba'v; nb; mb; b; hn; hj; hle; hbb;
                                      dc; refl_n; Names.app constr:(@comm_same) [n; gjc; succ_n d mb; bav]; k; u; xk]) in
    let pe := Names.app constr:(@pmap_ext) [tT; tU; bm; hdisp; e; na; ma; a] in
    let fa := Names.fresh @a0 in
    let lam := Constr.in_context fa (Names.app constr:(@adj) [tU; na; ma]) (fun () => Control.refine (fun () => disp (Control.hyp fa))) in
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

(** The number of sorts of the syntax of some substitution in the goal. *)
Ltac2 goal_sorts () : int option :=
  match Control.case (fun () => Pattern.matches_subterm pat:(@lsub ?n _ _ _ _ _ _ _ _ _ _) (Control.goal ())) with
  | Val ((_, b), _) => (match b with (_, n) :: _ => int_of_nat n | [] => None end)
  | Err _ =>
      match Control.case (fun () => Pattern.matches_subterm pat:(@gfsub ?n _ _ _ _ _ _ _ _ _ _ _ _ _) (Control.goal ())) with
      | Val ((_, b), _) => (match b with (_, n) :: _ => int_of_nat n | [] => None end)
      | Err _ => None
      end
  end.

Ltac2 rec commute_subs () : unit :=
  (* one sort: nothing to commute *)
  match goal_sorts () with Some 1 => () | Some 0 => () | None => () | _ => commute_subs_go () end
with commute_subs_go () : unit :=
  let sc := { contents := [] } in
  (* the term a substitution of another sort *)
  let other b k s := match app_sort (Array.get b k) with Some gi => Bool.neg (Constr.equal s gi) | None => false end in
  let cs := List.append
    (matches_where
      pat:(@lsub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11)
      [@e01; @e02; @e03; @e04; @e05; @e06; @e07; @e08; @e09; @e10; @e11]
      (fun b => other b 10 (Array.get b 2))
      (fun b => Names.app constr:(@lsub) (Array.to_list b)))
    (matches_where
      pat:(@gfsub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11 ?e12 ?e13 ?e14)
      [@e01; @e02; @e03; @e04; @e05; @e06; @e07; @e08; @e09; @e10; @e11; @e12; @e13; @e14]
      (fun b => other b 13 (Array.get b 2))
      (fun b => Names.app constr:(@gfsub) (Array.to_list b))) in
  let xs := List.flat_map (fun c => match comm_one sc c with Some (r, pf) => [(c, r, pf)] | None => [] end) cs in
  match xs with
  | [] => ()
  | _ =>
      let bt := Names.new_rb () in
      List.iter (fun (c, r, pf) => Names.rb_push bt c r pf) xs;
      Names.rb_flush bt;
      commute_subs_go ()
  end.

(** ** Back: the nodes as the user's substitutions *)

(** A substitution as the laws unfold it, folded back as the user writes
    it: [kget sig sig gi ks gi K L (asub … a F) t] as [lsub … a t]; a
    function along [gsub … (kget sig sig gi ks) a G KG] as [gfsub … a t]. *)
Ltac2 fold_back (c : constr) : constr option :=
  let (h, a) := Names.split_app c in
  if (if Constr.equal h constr:(@kget) then Int.equal (Array.length a) 10 else false) then
    match is_app constr:(@asub) 11 (Array.get a 8) with
    | Some x =>
        (* [asub n sig gi Ht Bo cs kl N M a F] *)
        Some (Names.app constr:(@lsub) [Array.get x 0; Array.get x 1; Array.get x 2; Array.get x 3; Array.get x 4; Array.get x 5;
                                        Array.get a 4; Array.get x 7; Array.get x 8; Array.get x 9; Array.get a 9])
    | None => None
    end
  else
    match kl_app c with
    | Some (f, _, _, _, sb, t) =>
        match is_app constr:(@gsub) 12 sb with
        | Some x =>
            (* [gsub n sig gi Ht Bi cs kl N M a G KG], [kl] the laws' [kget sig sig gi ks] *)
            match is_app constr:(@kget) 5 (Array.get x 6) with
            | Some y =>
                Some (Names.app constr:(@gfsub) [Array.get x 0; Array.get x 1; Array.get x 2; Array.get x 3; Array.get x 4; Array.get x 5;
                                                 Array.get y 4; Array.get x 10; f; Array.get x 11; Array.get x 7; Array.get x 8;
                                                 Array.get x 9; t])
            | None => None
            end
        | None => None
        end
    | None => None
    end.

(** Top-down, as [node_deep]: the term, and the adjustment when there is
    something to fold in it. *)
Ltac2 rec back_deep (li : inductive list) (ps : pattern list) (d : int) (c : constr) : constr :=
  if Names.is_lit li c then c else
  let deep_in x := if has ps x then back_deep li ps 0 x else x in
  let r :=
    if Int.equal d 0 then
      match fold_back c with
      | Some u =>
          (match is_app constr:(@lsub) 11 u with
           | Some x => Array.set x 9 (deep_in (Array.get x 9)); Array.set x 10 (deep_in (Array.get x 10));
                       Some (Names.app constr:(@lsub) (Array.to_list x))
           | None =>
               match is_app constr:(@gfsub) 14 u with
               | Some x => Array.set x 12 (deep_in (Array.get x 12)); Array.set x 13 (deep_in (Array.get x 13));
                           Some (Names.app constr:(@gfsub) (Array.to_list x))
               | None => Some u
               end
           end)
      | None => None
      end
    else None in
  match r with
  | Some u => u
  | None => Constr.Unsafe.map_with_binders (fun d _ => Int.add d 1)
              (fun d x => if Int.equal d 0 then (if has ps x then back_deep li ps d x else x) else x) d c
  end.

(** The body of the user's variable constructor for sort [gi] in [cs]
    ([fun K v => c … v]), under its two binders. *)
Ltac2 ctor_body (cs : constr) (gi : constr) : constr option :=
  match int_of_nat gi with
  | Some gii =>
      match nth_pair (unfold_const cs) gii with
      | Some c =>
          match Constr.Unsafe.kind c with
          | Constr.Unsafe.Lambda _ b1 =>
              match Constr.Unsafe.kind b1 with
              | Constr.Unsafe.Lambda _ b2 => Some b2
              | _ => None
              end
          | _ => None
          end
      | None => None
      end
  | None => None
  end.

(** The law's variables [tv … K v], with the user's constructor (by
    conversion: [var] has primitive projections). *)
Ltac2 unfold_tvs () : unit :=
  let cache := { contents := [] } in
  let body cs gi :=
    match List.find_opt (fun ((c, g), _) => if Constr.equal c cs then Constr.equal g gi else false) (cache.(contents)) with
    | Some (_, b) => b
    | None => let b := ctor_body cs gi in cache.(contents) := ((cs, gi), b) :: cache.(contents); b
    end in
  change_all pat:(@tv ?a ?b ?c ?d ?e ?f ?g ?h)
    (fun hit x =>
       let c := Names.app constr:(@tv) (Array.to_list x) in
         match body (Array.get x 5) (Array.get x 2) with
         | Some b =>
             let (n, sig, gi, bo, k) := (Array.get x 0, Array.get x 1, Array.get x 2, Array.get x 4, Array.get x 6) in
             let mask := Names.app constr:(@f_mask) [n; Names.app constr:(@fnth) [n; sig; gi]] in
             let kv := Names.app constr:(@restr) [mask; n; Names.app constr:(@upd) [n; gi; k; bo]] in
             hit (); Constr.Unsafe.substnl [Array.get x 7; kv] 0 b
         | None => c
         end).

Ltac2 post () : unit :=
  unfold_tvs ();
  (* the nodes are written back as [lsub] and [gfsub] by [names]
     ([sub_keep_hook]); what is left to fold is the laws' functions
     ([kget]) written out *)
  if Bool.neg (occurs pat:(@kget) constr:(@kget)) then () else
  let li := Names.lit_inds () in
  let ps := [pat:(@kget _ _ _ _ _); pat:(@gsub _ _ _ _ _ _ _ _ _ _ _ _)] in
  change_all pat:(@kget ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j)
    (fun hit b => let c := Names.app constr:(@kget) (Array.to_list b) in
              (let r := back_deep li ps 0 c in (if Constr.equal r c then () else hit ()); r));
  change_all pat:(?a ?b ?c ?d (@gsub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 (@kget ?e07a ?e07b ?e07c ?e07d ?e07e) ?e08 ?e09 ?e10 ?e11 ?e12) ?z)
    (fun hit b =>
       let kg := Names.app constr:(@kget) (sub_arr b 10 5) in
       let gsb := Names.app constr:(@gsub) (List.concat [sub_arr b 4 6; [kg]; sub_arr b 15 5]) in
       let c := app_flat (Array.get b 0) [Array.get b 1; Array.get b 2; Array.get b 3; gsb; Array.get b 20] in
       (let r := back_deep li ps 0 c in (if Constr.equal r c then () else hit ()); r)).

(** The roots [cbn] leaves, [f … (asub …) t] and [f … (gsub …) t], as
    the user's [lsub] and [gfsub], by conversion. *)
Ltac2 fold_roots () : unit :=
  let sc := { contents := [] } in
  change_all pat:(?a ?b ?c ?d (@asub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11) ?z)
    (fun hit b =>
       let c := app_flat (Array.get b 0) [Array.get b 1; Array.get b 2; Array.get b 3; Names.app constr:(@asub) (sub_arr b 4 11); Array.get b 15] in
       if Constr.Unsafe.is_closed c then
         hit ();
         let s := syn_get sc (Array.get b 4) (Array.get b 5) (Array.get b 9) in
         Names.app constr:(@lsub) [Array.get b 4; Array.get b 5; Array.get b 6; Array.get b 7; Array.get b 8; Array.get b 9;
                                   s.(s_ks); Array.get b 11; Array.get b 12; Array.get b 13; Array.get b 15]
       else c);
  change_all pat:(?a ?b ?c ?d (@gsub ?e01 ?e02 ?e03 ?e04 ?e05 ?e06 ?e07 ?e08 ?e09 ?e10 ?e11 ?e12) ?z)
    (fun hit b =>
       let c := app_flat (Array.get b 0) [Array.get b 1; Array.get b 2; Array.get b 3; Names.app constr:(@gsub) (sub_arr b 4 12); Array.get b 16] in
       if Constr.Unsafe.is_closed c then
         hit ();
         let s := syn_get sc (Array.get b 4) (Array.get b 5) (Array.get b 9) in
         Names.app constr:(@gfsub) [Array.get b 4; Array.get b 5; Array.get b 6; Array.get b 7; Array.get b 8; Array.get b 9;
                                    s.(s_ks); Array.get b 14; app_flat (Array.get b 0) []; Array.get b 15; Array.get b 11;
                                    Array.get b 12; Array.get b 13; Array.get b 16]
       else c).

(** The user's variable constructor for the law's [tv]. *)
Ltac2 var_ctor (vr : constr) : constr list :=
  match is_app constr:(@tv) 6 vr with
  | Some x =>
      match int_of_nat (Array.get x 2) with
      | Some gii =>
          match nth_pair (unfold_const (Array.get x 5)) gii with
          | Some c =>
              match Constr.Unsafe.kind c with
              | Constr.Unsafe.Lambda _ b1 =>
                  match Constr.Unsafe.kind b1 with
                  | Constr.Unsafe.Lambda _ b2 =>
                      let (f, _) := Names.split_app b2 in if Constr.Unsafe.is_closed f then [f] else []
                  | _ => []
                  end
              | _ => []
              end
          | None => []
          end
      | None => []
      end
  | None => []
  end.

Ltac2 reify_pmap (s : Names.st) (t : constr) (n : constr) (m : constr) (a : constr) : constr option :=
  let (f, args) := Names.split_app a in
  if (if Constr.equal f constr:(@pmap) then Int.equal (Array.length args) 6 else false) then
    let (tT, tU, h, a0) := (Array.get args 0, Array.get args 1, Array.get args 2, Array.get args 5) in
    (* [h <$> (g <$> a0)]: [(fun k u => h k (g k u)) <$> a0] ([pmap_pmap]) *)
    let beta2 f k u :=
      match Constr.Unsafe.kind f with
      | Constr.Unsafe.Lambda _ b1 =>
          match Constr.Unsafe.kind b1 with
          | Constr.Unsafe.Lambda _ b2 => Constr.Unsafe.substnl [u; k] 0 b2
          | _ => Names.app f [k; u]
          end
      | _ => Names.app f [k; u]
      end in
    let rec fuse tT h a0 eqs steps :=
      let (f0, ar0) := Names.split_app a0 in
      if (if Constr.equal f0 constr:(@pmap) then Int.equal (Array.length ar0) 6 else false) then
        let (tT', g, a00) := (Array.get ar0 0, Array.get ar0 2, Array.get ar0 5) in
        let (ik, iu) := (Names.fresh @k, Names.fresh @u) in
        let h' := Constr.in_context ik constr:(nat) (fun () =>
                    let k := Control.hyp ik in
                    let body := Constr.in_context iu (Names.app tT' [k]) (fun () =>
                      let u := Control.hyp iu in Control.refine (fun () => beta2 h k (beta2 g k u))) in
                    Control.refine (fun () => body)) in
        let e := constr:(@pmap_pmap $tT' $tT $tU $h $g $n $m $a00) in
        fuse tT' h' a00 (e :: eqs) ((tT', tT, h, g) :: steps)
      else (tT, h, a0, eqs, List.rev steps) in
    let (tT0, h0) := (tT, h) in
    let (tT, h, a0, eqs, steps) := fuse tT h a0 [] [] in
    (* the original, the fused: equal *)
    let chain := match List.rev eqs with
                 | [] => None
                 | e1 :: rest => Some (List.fold_left (fun acc e2 => constr:(eq_trans $acc $e2)) e1 rest) end in
    (* an atom [x] of [a0], mapped as written ([x <&> g₁ <&> … <&> h]), and
       that it is mapped by the fused map *)
    let nested_of n' m' x :=
      let rec inner sts := match sts with
                           | [] => x
                           | (ti, to, _, g) :: sts => Names.app constr:(@pmap) [ti; to; g; n'; m'; inner sts]
                           end in
      Names.app constr:(@pmap) [tT0; tU; h0; n'; m'; inner steps] in
    let nested_eq n' m' x :=
      let rec go sts := match sts with
                        | [] => []
                        | (ti, to, hh, g) :: sts =>
                            let rec inner sts := match sts with
                                                 | [] => x
                                                 | (ti', to', _, g') :: sts => Names.app constr:(@pmap) [ti'; to'; g'; n'; m'; inner sts]
                                                 end in
                            Names.app constr:(@pmap_pmap) [ti; to; tU; hh; g; n'; m'; inner sts] :: go sts
                        end in
      match go steps with
      | [] => None
      | e1 :: rest => Some (List.fold_left (fun acc e2 => constr:(eq_trans $acc $e2)) e1 rest)
      end in
    Names.attempt (fun () =>
      (* [a0] on its own, with the node's labels *)
      let s' := { Names.labs := s.(Names.labs); Names.terms := Names.new_tbl (); Names.atoms := Names.new_tbl ();
                  Names.ns := s.(Names.ns); Names.lets := s.(Names.lets); Names.heads := s.(Names.heads);
                  Names.sdefs := FMap.empty FSet.Tags.int_tag; Names.sproofs := FMap.empty FSet.Tags.int_tag } in
      let e := Names.reify_adj s' tT n m a0 in
      (match FMap.bindings (s'.(Names.sdefs)) with [] => () | _ => Control.zero Not_found end);
      let la := List.rev ((s'.(Names.terms)).(Names.items)) in
      let aa := List.rev ((s'.(Names.atoms)).(Names.items)) in
      (* mapped, at the end of the node's tables *)
      let ot := (s.(Names.terms)).(Names.size) in
      (* [h k u], beta-reduced when [h] is a function written out *)
      let happ k u :=
        match Constr.Unsafe.kind h with
        | Constr.Unsafe.Lambda _ b1 =>
            match Constr.Unsafe.kind b1 with
            | Constr.Unsafe.Lambda _ b2 => Constr.Unsafe.substnl [u; k] 0 b2
            | _ => Names.app h [k; u]
            end
        | _ => Names.app h [k; u]
        end in
      List.iter (fun x => let (k, u) := Names.term_parts x in
                          let _ := Names.tbl_push (s.(Names.terms)) (Names.raw_term tU k (happ k u)) in ()) la;
      let oa := (s.(Names.atoms)).(Names.size) in
      let ha := { contents := [] } in
      List.iter (fun y => let (_, ya) := Names.split_app y in
                          let (n', m', x) := (Array.get ya 1, Array.get ya 2, Array.get ya 3) in
                          let (shown, pf) :=
                            match nested_eq n' m' x with
                            | Some q =>
                                let nx := nested_of n' m' x in
                                (nx, Some (Names.app constr:(@f_equal)
                                             [Names.app constr:(@adj) [tU; n'; m']; Names.app constr:(@radj) [Names.raw_ty tU];
                                              Names.app constr:(@adj_raw) [tU; n'; m']; nx;
                                              Names.app constr:(@pmap) [tT; tU; h; n'; m'; x]; q]))
                            | None => (Names.app constr:(@pmap) [tT; tU; h; n'; m'; x], None)
                            end in
                          let ra := Names.app constr:(@adj_raw) [tU; n'; m'; shown] in
                          ha.(contents) := (ra, Names.app constr:(@rmap) [Names.raw_ty tT; Names.raw_ty tU; Names.app constr:(@pmapf) [tT; tU; h];
                                                                          Names.app constr:(@adj_raw) [tT; n'; m'; x]], pf) :: ha.(contents);
                          let _ := Names.tbl_push (s.(Names.atoms)) ra in
                          ()) aa;
      let pRU := Names.app constr:(@radj) [Names.raw_ty tU] in
      let ha_pf := List.fold_left (fun acc (l, r, pf) =>
                     let (accp, xs, ys) := acc in
                     let p := match pf with Some p => p | None => Names.refl pRU l end in
                     (Names.app constr:(@cons_eq) [pRU; l; r; xs; ys; p; accp],
                      Names.app constr:(@cons) [pRU; l; xs], Names.app constr:(@cons) [pRU; r; ys]))
                   (Names.refl (Names.app constr:(@list) [pRU]) (Names.app constr:(@nil) [pRU]),
                    Names.app constr:(@nil) [pRU], Names.app constr:(@nil) [pRU]) (ha.(contents)) in
      let (ha_pf, _, _) := ha_pf in
      let k := Names.tbl_push (s.(Names.atoms)) (Names.app constr:(@adj_raw) [tU; n; m; a]) in
      let (otc, oac) := (Names.n_lit ot, Names.n_lit oa) in
      s.(Names.sdefs) := FMap.add k (Names.app constr:(@ashift) [otc; oac; e]) (s.(Names.sdefs));
      let pT := Names.raw_ty tT in
      let pU := Names.raw_ty tU in
      let lac := Names.list_of pT la in
      let aac := Names.list_of (Names.app constr:(@radj) [pT]) aa in
      let wrap p := match chain with
                    | None => p
                    | Some ch => constr:(eq_trans (f_equal (@adj_raw $tU $n $m) $ch) $p) end in
      s.(Names.sproofs) := FMap.add k (fun lt te ael => wrap (
          Names.app constr:(@g_pmap_def)
            [tT; tU; h; n; m; a0; lt; lac; aac; te; ael; otc; oac; e;
             Names.refl (Names.app constr:(@list) [pU]) (Names.app constr:(@map) [pT; pU; Names.app constr:(@pmapf) [tT; tU; h]; lac]);
             ha_pf;
             Names.refl constr:(bool) constr:(true);
             Names.refl (Names.app constr:(@radj) [pT]) (Names.app constr:(@adj_raw) [tT; n; m; a0])])) (s.(Names.sproofs));
      Some (Names.app constr:(NAtom) [Names.n_lit k])) (fun _ => None)
  else None.

#[global] Ltac2 Set Names.reify_hook := reify_pmap.

#[global] Ltac2 Set Names.var_ctor_hook := var_ctor.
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

(** What [cbn] leaves at a variable, [at_var_gen o f Ho c v], as the
    user's function of sort [o] on it, [kl f (c K v)] (by conversion). *)
Ltac2 at_vars () : unit :=
  let cache := { contents := [] } in
  let ks_of n sig :=
    match List.find_opt (fun (a, _) => Constr.equal a sig) (cache.(contents)) with
    | Some (_, k) => k
    | None =>
        let inst := constr:(_ : @Syn $n $sig _ _) in
        let (_, ta) := Names.split_app (Constr.type inst) in
        let k := Array.get ta 2 in
        cache.(contents) := (sig, k) :: cache.(contents); k
    end in
  change_all pat:(@at_var_gen ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j)
    (fun hit x =>
       let c := Names.app constr:(@at_var_gen) (Array.to_list x) in
       match int_of_nat (Array.get x 2) with
       | Some o =>
           (match kl_of (ks_of (Array.get x 0) (Array.get x 1)) o with
            | Some kl =>
                hit ();
                Names.app kl [Array.get x 3; Array.get x 4; Array.get x 5; Array.get x 6;
                              beta_app (Array.get x 8) [Array.get x 4; Array.get x 9]]
            | None => c
            end)
       | None => c
       end).

(** What [cbn] leaves of the laws' constants (in the goal as written,
    only [lsub] and [gfsub]): an [asub] or [gsub], or a variable's
    [amorph].  Each pass that matches such residue runs only when some
    is there. *)
Ltac2 subst_nodes () : unit :=
  (if occurs pat:(@at_var_gen) constr:(@at_var_gen) then Control.plus at_vars (fun _ => ()) else ());
  let rs := if occurs pat:(@asub) constr:(@asub) then true else occurs pat:(@gsub) constr:(@gsub) in
  let rm := occurs pat:(@amorph) constr:(@amorph) in
  (if rs then empty_subs_if true rm else if rm then empty_subs_if false true else ());
  (if rs then fold_roots () else ());
  commute_subs ();
  nodes_if (if rs then true else rm).

#[global] Ltac2 Set Names.names_node_hook := subst_nodes.
#[global] Ltac2 Set Names.names_post_hook := post.
(** Nodes are written back as [lsub] and [gfsub] themselves, not their
    bodies. *)
#[global] Ltac2 Set Names.sub_keep_hook := fun s =>
  let (h, _) := Names.split_app s in
  if Constr.equal h constr:(@SingleNamesLaws.lsub) then true else Constr.equal h constr:(@gfsub).
