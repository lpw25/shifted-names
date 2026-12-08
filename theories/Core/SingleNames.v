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
    and after, ([post]) the nodes as the user's substitutions again.  The
    laws are read off the user's instances: the syntax's, [Syn sig ks
    cs], off a sort's [Subst] instance, and a family's that is no sort's
    own off its [SubstOn] instance. *)

From Stdlib Require Import PArith NArith Arith Lia List StrictProp.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax Names GPMap Trie Counts Based Skew ATrie Repr Point Deep Normalise HShow Braun HShowB Laws
  Single SingleLaws SingleSubst SingleSubstLaws SingleComp SingleWeak SingleCommute SingleNamesLaws SingleEmpty.
From ShiftedNames.Core Require Context.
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

(** ** The laws a syntax gives

    Proved once ([kleisli_syntax]) and given to the builders of its
    substitutions' instances. *)
Record Syn {n} (sig : list (fam n)) (ks : klts sig sig) (cs : ctors sig 0) : Prop := {
  syn_all : kl_all sig ks cs;
  syn_vars : kl_vars sig ks cs }.

Existing Class Syn.

(** ** A sort's substitution, declared

    [syn_subst H gi Bo] is the substitution of sort [gi] of the syntax
    with laws [H], on its own family at the other sorts' scopes [Bo]
    (sort [gi]'s entry is not read): the user declares, once per sort,
    [Instance tm_subst : Subst tm (@tvar) := syn_subst lam_syn 0 (pair 0 tt)]
    and writes [t [a]] for [subst a t]. *)
Definition syn_subst_ {n} {sig : list (fam n)} {ks cs} (H : Syn sig ks cs) (gi : nat)
    (Ht : Is_true_s (nthb gi (f_mask (fnth sig gi)))) (Bo : vec n)
  : Subst (pterm sig gi Bo) (@SingleNamesLaws.tv n sig gi Ht Bo cs) :=
  {| subst := @SingleNamesLaws.lsub n sig gi Ht Bo cs ks;
     NamesLaws.subst_law := @SingleNamesLaws.subst_law n sig gi Ht Bo cs ks (@syn_all n sig ks cs H) (@syn_vars n sig ks cs H) |}.

Notation syn_subst H gi Bo := (syn_subst_ H gi stt Bo).

(** [syn_subst_on H gi Bi HG KG] is sort [gi]'s substitution (at its
    other sorts' scopes [Bi]) acting on the family [G] whose function's
    laws are [HG], at [G]'s other scopes [KG] (the entry of sort [gi] is
    not read): the user declares
    [Instance tm_tysubst N : SubstOn ty (fun K => tm K N) := syn_subst_on sysF_syn 0 (pair 0 tt) tm_laws (pair 0 (pair N tt))]
    and writes [t {{a}}] for [subst_on a t]. *)
Definition syn_subst_on_ {n} {sig : list (fam n)} {ks cs} (H : Syn sig ks cs) (gi : nat)
    (Ht : Is_true_s (nthb gi (f_mask (fnth sig gi)))) (Bi : vec (cnt (f_mask (fnth sig gi)) n))
    {G : fam n} {kG : klt sig G} (HG : kl_laws sig ks cs G kG) (KG : vec (cnt (f_mask G) n))
  : @NamesLaws.SubstOn (pterm sig gi (ext_vec (f_mask (fnth sig gi)) n Bi (SingleLaws.zeros n))) _
      (syn_subst_ H gi Ht (ext_vec (f_mask (fnth sig gi)) n Bi (SingleLaws.zeros n)))
      (fun k => f_fam G @ restr (f_mask G) n
                  (upd n gi k (ext_vec (f_mask (fnth sig gi)) n Bi (ext_vec (f_mask G) n KG (SingleLaws.zeros n))))) :=
  @Build_SubstOn _ _ (syn_subst_ H gi Ht (ext_vec (f_mask (fnth sig gi)) n Bi (SingleLaws.zeros n))) _
    (@gfsub n sig gi Ht Bi cs ks G kG KG)
    (@gfam_law n sig gi Ht Bi cs ks (@syn_all n sig ks cs H) (@syn_vars n sig ks cs H) G kG HG KG).

Notation syn_subst_on H gi Bi HG KG := (syn_subst_on_ H gi stt Bi HG KG).

(** A type that type class search does not see as a class: the type of
    a derived instance [names] binds for a pass, so that the pass's
    searches find the user's forms, not the binding. *)
#[universes(polymorphic)] Definition hidden (T : Type) : Type := T.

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

Ltac kleisli_syntax0 := constructor; [kleisli_all | kleisli_vars].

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
Ltac2 c_mkfam () := Env.instantiate reference:(mkfam).
Ltac2 c_fnth () := Env.instantiate reference:(fnth).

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

(** The [i]th first of a chain of pairs, the [i]th element of a list,
    written out (after unfolding the constant they are). *)
Ltac2 rec nth_pair (v : constr) (i : int) : constr option :=
  match is_app (c_pair ()) 4 v with
  | Some a => if Int.equal i 0 then Some (Array.get a 2) else nth_pair (Array.get a 3) (Int.sub i 1)
  | None => None
  end.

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

(** The user's function of sort [i] in [ks], its family in [sig]. *)
Ltac2 kl_of (ks : constr) (i : int) : constr option := nth_pair (unfold_const ks) i.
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

(** A family's mask: read from the indices it is made with ([mkfam]),
    else computed. *)
Ltac2 mask_of (f : constr) : bool list :=
  let fc := match is_app (c_fnth ()) 3 f with
            | Some x => (match int_of_nat (Array.get x 2) with Some i => fam_of (Array.get x 1) i | None => None end)
            | None => Some f
            end in
  let fast := match fc with
              | Some fc =>
                  (match is_app (c_mkfam ()) 3 (unfold_const fc) with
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
    [asub]: a declared one, [subst a t] at an instance [syn_subst H gi
    Bo], is read as that (it is, by conversion), and the nodes of a sort
    with an instance are written back as [subst a t]
    ([Names.sub_render]). *)

(** The goal's local definitions; none when no goal is focussed. *)
Ltac2 local_hyps () : (ident * constr option * constr) list :=
  match Control.case Control.hyps with Val (l, _) => l | Err _ => [] end.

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
          inst_args h k (Std.eval_cbv RedFlags.beta
                           (Names.app (Std.eval_unfold [(Std.ConstRef c, Std.AllOccurrences)] hd) (Array.to_list args)))
      | Constr.Unsafe.Var id =>
          (* a derived instance bound for the pass ([hoist]) *)
          (match List.find_opt (fun (i, _, _) => Ident.equal i id) (local_hyps ()) with
           | Some (_, Some b, _) => inst_args h k (Names.abbr_apply b args)
           | _ => None
           end)
      | _ => None
      end
  end.

Ltac2 subst_args (s : constr) : constr array option := inst_args constr:(@syn_subst_) 8 s.
Ltac2 subst_on_args (s : constr) : constr array option := inst_args constr:(@syn_subst_on_) 12 s.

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

Ltac2 user_tv (cs : constr) (mask : bool list) (gi : int) (bo : constr list) : constr :=
  match nth_pair (unfold_const cs) gi with
  | Some c =>
      (* [fun k v => c K v], [K] the family's scopes written out: [k]
         at sort [gi], [bo]'s elsewhere (reducing [restr] and [upd]
         instead costs ten times more) *)
      let rel i := Constr.Unsafe.make (Constr.Unsafe.Rel i) in
      let idx := build_vec (List.concat (List.mapi (fun s b =>
                   if nth_bool mask s then [if Int.equal s gi then rel 2 else b] else []) bo)) in
      let t := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @k) (c_nat ()))
                 (Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make (Some @v) (Names.app constr:(var) [rel 1]))
                    (Names.app c [idx; rel 1])))) in
      let t := Std.eval_lazy RedFlags.all t in
      (match tv_eta t with Some r => r | None => t end)
  | None => fail_d ()
  end.

Ltac2 derived_arity (h : constr) : int :=
  if Constr.equal h constr:(@syn_subst_) then 8
  else if Constr.equal h constr:(@syn_subst_on_) then 12 else 0.

Ltac2 Set Names.abbr_head := fun h => Bool.neg (Int.equal (derived_arity h) 0).

(** A found instance with the bound instances' names: as the goal has it. *)
Ltac2 fold_derived (c : constr) : constr := Names.fold_abbr (Names.abbrevs ()) c.

(** The syntax's laws, when declared as an instance: its functions,
    its variables and the proof. *)
Ltac2 syn_inst (n : constr) (sig : constr) : (constr * constr * constr) option :=
  match Control.case (fun () => constr:(_ : @Syn $n $sig _ _)) with
  | Val (h, _) =>
      let h := uncast h in
      let (_, ta) := Names.split_app (Constr.type h) in
      Some (Array.get ta 2, Array.get ta 3, h)
  | Err _ => None
  end.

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
           then (if same_bo then Some (t, Array.get ta 1, fold_derived s) else None)
           else None
       | _, _ => None
       end)
  | Err _ => None
  end.

(** The sort's terms [pterm n sig gi Bo], written as the user's family
    at the payloads' scopes, [fun K => f B0 … K … Bk] (eta-reduced when
    [K] is the last): what its terms are typed with, so that the
    kernel need not unfold [pterm] at each of them.  [None] when the
    family is not made with [mkfam]. *)
Ltac2 fam_carrier (fc : constr) (comps : constr list) (p : int) : constr option :=
  match is_app (c_mkfam ()) 3 (unfold_const fc) with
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
                               [a; Array.get sa 1; fold_derived (Array.get sa 2); fam; fold_derived inst;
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

(** [kleisli_syntax] proves [Syn sig ks cs]: each family's laws in turn
    ([kleisli_laws], each available to the later families' proofs,
    unless already in the context), then the syntax's. *)
Ltac2 kleisli_pre () :=
  lazy_match! goal with
  | [ |- @Syn ?n ?sig ?ks ?cs ] =>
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

Ltac kleisli_syntax := ltac2:(kleisli_pre ()); kleisli_syntax0.

(** ** Instances derived from the syntax's laws

    A syntax's laws, [Syn sig ks cs], are declared once as an instance;
    every substitution's instance is then found from them: [Subst T _]
    for [T] a sort's own family at the other sorts' scopes ([ty],
    [tm K]), and [SubstOn A T] for [A] a sort's family and [T] any family
    of the syntax with [A]'s sort's scope varying ([fun N => tm N K]).
    The syntax is the one whose families include [T]'s ([SynHas], by
    its head [tm]); the sort, the family and the scopes are read off [T]
    and [A]; the laws are the syntax's ([kl_all_get]).  The instances are
    [syn_subst_] and [syn_subst_on_], as a user would write them. *)

Class SynHas {A : Type} (h : A) {n} (sig : list (fam n)) (ks : klts sig sig) (cs : ctors sig 0) : Prop :=
  syn_has : Syn sig ks cs.
Class HasHead {A : Type} (h : A) {n} (sig : list (fam n)) : Prop := has_head : True.
#[global] Instance syn_has_i {A} (h : A) {n} {sig : list (fam n)} {ks cs} {H : Syn sig ks cs} {_ : HasHead h sig}
  : SynHas h sig ks cs := H.

(** A family no sort's own (CBPV's computations): its function's laws,
    declared as an instance of [kl_laws], found by the family's head. *)
Existing Class kl_laws.
Class FamHas {A : Type} (h : A) {n} (sig : list (fam n)) (ks : klts sig sig) (cs : ctors sig 0) (G : fam n) (kG : klt sig G)
  : Prop := fam_has : kl_laws sig ks cs G kG.
Class IsHead {A : Type} (h : A) {n} (G : fam n) : Prop := is_head : True.
#[global] Instance fam_has_i {A} (h : A) {n} {sig : list (fam n)} {ks cs} {G : fam n} {kG : klt sig G}
  {H : kl_laws sig ks cs G kG} {_ : IsHead h G} : FamHas h sig ks cs G kG := H.

Ltac2 cnt_true (l : bool list) : int := List.length (List.filter (fun b => b) l).

Ltac2 fam_head (fc : constr) : constr option :=
  match is_app (c_mkfam ()) 3 (unfold_const fc) with Some y => Some (Array.get y 2) | None => None end.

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

Ltac2 has_head_tac () :=
  lazy_match! goal with
  | [ |- @HasHead _ ?h _ ?sig ] => match head_index sig h with Some _ => exact I | None => fail_d () end
  end.

Ltac2 is_head_tac () :=
  lazy_match! goal with
  | [ |- @IsHead _ ?h _ ?g ] =>
      if Constr.is_evar g then fail_d () else
      match fam_head g with Some f => if Constr.equal f h then exact I else fail_d () | None => fail_d () end
  end.

Ltac has_head_l := ltac2:(has_head_tac ()).
Ltac is_head_l := ltac2:(is_head_tac ()).
#[global] Hint Extern 0 (HasHead _ _) => has_head_l : typeclass_instances.
#[global] Hint Extern 0 (IsHead _ _) => is_head_l : typeclass_instances.

(** The family as a body over its varying scope, [Rel 1]. *)
Ltac2 eta_body (t : constr) : constr :=
  let t := Std.eval_cbv RedFlags.beta t in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.Lambda _ b => b
  | _ => let (h, a) := Names.split_app (Constr.Unsafe.liftn 1 1 t) in
         Names.app h (List.append (Array.to_list a) [Constr.Unsafe.make (Constr.Unsafe.Rel 1)])
  end.

(** [h args], the family [g] (mask [mask]) with sort [gi]'s scope
    varying, [Rel 1]: the other arguments, lowered, checked. *)
Ltac2 fam_args (mask : bool list) (gi : int) (args : constr list) : constr list :=
  let p := cnt_before mask gi in
  let one := Constr.Unsafe.make (Constr.Unsafe.Rel 1) in
  let ok := if nth_bool mask gi then
              if Int.equal (List.length args) (cnt_true mask) then
                List.for_all (fun b => b) (List.mapi (fun j x =>
                  if Int.equal j p then Constr.equal x one else Constr.Unsafe.noccurn 1 x) args)
              else false
            else false in
  if ok then List.map lower args else fail_d ().

(** A sort's own family [h args]: the syntax ([SynHas], by [h]), the
    sort, its mask and the arguments. *)
Ltac2 read_sort_in (syn : (constr * constr * constr * constr * constr) option) (body : constr) :=
  let (h, args) := Names.split_app body in
  let (n, sig, ks, cs, hh) :=
    match syn with
    | Some x => x
    | None =>
        (* the syntax declared last, when its families include [h]
           (a search for [Syn] alone is cheap), else the one that has *)
        let last := match Control.case (fun () => constr:(_ : Syn _ _ _)) with
                    | Val (s, _) =>
                        let s := uncast s in
                        let (_, ta) := Names.split_app (Constr.type s) in
                        (match head_index (Array.get ta 1) h with
                         | Some _ => Some (Array.get ta 0, Array.get ta 1, Array.get ta 2, Array.get ta 3, s)
                         | None => None end)
                    | Err _ => None end in
        match last with
        | Some x => x
        | None =>
            let s := match Control.case (fun () => constr:(_ : SynHas $h _ _ _)) with
                     | Val (s, _) => uncast s | Err _ => fail_d () end in
            let (_, ta) := Names.split_app (Constr.type s) in
            (Array.get ta 2, Array.get ta 3, Array.get ta 4, Array.get ta 5,
             match is_app constr:(@syn_has_i) 8 s with Some y => Array.get y 6 | None => s end)
        end
    end in
  let o := match head_index sig h with Some o => o | None => fail_d () end in
  let mask := mask_of (match fam_of sig o with Some f => f | None => fail_d () end) in
  (n, sig, ks, cs, hh, o, mask, fam_args mask o (Array.to_list args)).

Ltac2 read_sort (body : constr) := read_sort_in None body.

(** A sort's own family's scopes [Bo] read off its arguments [l] (in
    the order of the sorts it has, [t]), [0] at the sorts it has not. *)
Fixpoint bo_of (t : list bool) (n : nat) (l : list nat) : vec n :=
  match n with
  | 0 => tt
  | S n => if hd t then pair (List.hd 0 l) (bo_of (tl t) n (List.tl l)) else pair 0 (bo_of (tl t) n l)
  end.

(** The syntax whose families include [h]: the one declared last when
    it does (a search for [Syn] alone is cheap), else the one that has. *)
Ltac2 syn_by_head (h : constr) :=
  let last := match Control.case (fun () => constr:(_ : Syn _ _ _)) with
              | Val (s, _) =>
                  let s := uncast s in
                  let (_, ta) := Names.split_app (Constr.type s) in
                  (match head_index (Array.get ta 1) h with
                   | Some o => Some (Array.get ta 0, Array.get ta 1, Array.get ta 2, Array.get ta 3, s, o)
                   | None => None end)
              | Err _ => None end in
  match last with
  | Some x => x
  | None =>
      let s := match Control.case (fun () => constr:(_ : SynHas $h _ _ _)) with
               | Val (s, _) => uncast s | Err _ => fail_d () end in
      let (_, ta) := Names.split_app (Constr.type s) in
      let sig := Array.get ta 3 in
      (Array.get ta 2, sig, Array.get ta 4, Array.get ta 5,
       (match is_app constr:(@syn_has_i) 8 s with Some y => Array.get y 6 | None => s end),
       (match head_index sig h with Some o => o | None => fail_d () end))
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
                 (Names.app (Env.instantiate reference:(cget))
                    [n; sig; c_O (); gi; cs;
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
                  (Array.get y 2, match tv_eta tv with Some r => r | None => tv end)
                else fail_d ()
            | None => fail_d () end)
       | None => fail_d () end)
  | None => fail_d ()
  end.

(** The syntax of the laws [hh] given, else found; the sort with head
    [h]. *)
Ltac2 syn_with (known : constr option) (h : constr) :=
  match known with
  | Some hh =>
      let (_, ta) := Names.split_app (Constr.type hh) in
      let sig := Array.get ta 1 in
      (Array.get ta 0, sig, Array.get ta 2, Array.get ta 3, hh,
       match head_index sig h with Some o => o | None => fail_d () end)
  | None => syn_by_head h
  end.

Ltac2 derive_subst_with (known : constr option) :=
  match Constr.Unsafe.kind (Control.goal ()) with
  | Constr.Unsafe.App _ ga =>
      let (h, args) := Names.split_app (eta_body (Array.get ga 0)) in
      let (n, sig, ks, cs, hh, o) := syn_with known h in
      let gi := nat_of_int o in
      let (bo, tvu) := sort_info n sig cs gi args in
      Std.unify (Array.get ga 1) tvu;
      Std.exact_no_check (Names.app constr:(@syn_subst_) [n; sig; ks; cs; hh; gi; constr:(stt); bo])
  | _ => fail_d ()
  end.

Ltac2 derive_subst () := derive_subst_with None.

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
Ltac2 derive_subst_on_with (known : constr option) :=
  match Constr.Unsafe.kind (Control.goal ()) with
  | Constr.Unsafe.App _ ga =>
      let a := Array.get ga 0 in
      let sa := Array.get ga 2 in
      let t := Array.get ga 3 in
      (* the syntax and [A]'s scopes: from the derived substitution,
         else found *)
      let (n, sig, ks, cs, hh, gi, bo) :=
        match is_app constr:(@syn_subst_) 8 sa with
        | Some y => (Array.get y 0, Array.get y 1, Array.get y 2, Array.get y 3, Array.get y 4, Array.get y 5, Array.get y 7)
        | None =>
            let (h, aargs) := Names.split_app (eta_body a) in
            let (n, sig, ks, cs, hh, o) := syn_with known h in
            let gi := nat_of_int o in
            let (bo, _) := sort_info n sig cs gi aargs in
            (n, sig, ks, cs, hh, gi, bo)
        end in
      let (h, targs) := Names.split_app (eta_body t) in
      (* the family: the syntax's (its laws the syntax's), else one with
         its laws declared *)
      let (g, kg, hg) :=
        match head_index sig h with
        | Some gk =>
            let g := match fam_of sig gk with Some f => f | None => fail_d () end in
            let kg := match kl_of ks gk with Some f => f | None => fail_d () end in
            let gk := nat_of_int gk in
            (g, kg, Names.app constr:(@kl_all_get) [n; sig; ks; cs; Names.app constr:(@syn_all) [n; sig; ks; cs; hh]; gk])
        | None =>
            (match Control.case (fun () => constr:(_ : @FamHas _ $h _ $sig $ks $cs _ _)) with
             | Val (f, _) =>
                 let f := uncast f in
                 let (_, fa) := Names.split_app (Constr.type f) in
                 let hg := match is_app constr:(@fam_has_i) 10 f with Some y => Array.get y 8 | None => f end in
                 (Array.get fa 6, Array.get fa 7, hg)
             | Err _ => fail_d ()
             end)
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
            let (x, z) := match is_app (Env.instantiate reference:(Datatypes.pair)) 4 (Array.get y 1) with
                          | Some q => (Array.get q 2, Array.get q 3) | None => fail_d () end in
            (if Constr.equal x z then () else
             match Control.case (fun () => Std.unify x z) with Val _ => () | Err _ => fail_d () end);
            unify_all (Array.get y 2)
        | None => ()
        end in
      unify_all sh;
      Std.exact_no_check (Names.app constr:(@syn_subst_on_) [n; sig; ks; cs; hh; gi; constr:(stt); bi; g; kg; hg; kgv])
  | _ => fail_d ()
  end.

Ltac2 derive_subst_on () := derive_subst_on_with None.

(** ** Laws and instances declared

    [laws (f, .., g)] is the statement of the laws of the syntax whose
    Kleisli functions are [f, .., g], one a sort, in the sorts' order: the
    syntax ([sig]) read off their types, the variables' constructors off
    their variable cases ([at_var]).  [from H] is, as the body of an
    instance of [Subst T _] or [SubstOn A T], that substitution, from
    the laws [H]:

    [Lemma sysF_laws : laws (kl_ty, kl_tm).  Proof. kleisli_syntax. Qed.]
    [Instance tm_subst K : Subst (tm K) _ := from sysF_laws.] *)

(** The constructor [fun K v => c v] a sort's function applies at its
    variables. *)
Ltac2 ctor_in (kl : constr) : constr :=
  let va := Env.instantiate reference:(var_at) in
  let found := Ref.ref None in
  let rec go c :=
    match Ref.get found with
    | Some _ => c
    | None =>
        (match is_app va 10 c with
         | Some y => (if Constr.Unsafe.is_closed (Array.get y 8) then Ref.set found (Some (Array.get y 8)) else ()); c
         | None => Constr.Unsafe.map go c
         end)
    end in
  let _ := go (unfold_const kl) in
  match Ref.get found with
  | Some c => c
  | None => Control.throw (Tactic_failure (Some (Message.concat (Message.of_string "laws: no variable case (at_var) in ") (Message.of_constr kl))))
  end.

Ltac2 laws_type (ks : preterm) : constr :=
  (* the functions, a tuple [(f, g, h)]: [((f, g), h)] *)
  let k0 := Constr.pretype ks in
  let tpair := Env.instantiate reference:(Datatypes.pair) in
  let rec fns c acc :=
    match is_app tpair 4 c with
    | Some y => fns (Array.get y 2) (Array.get y 3 :: acc)
    | None => c :: acc
    end in
  let fl := fns k0 [] in
  let f0 := List.hd fl in
  (* the syntax: the type of the first function's substitution *)
  let rec dom t i :=
    match Constr.Unsafe.kind t with
    | Constr.Unsafe.Prod b r => if Int.equal i 0 then Constr.Binder.type b else dom r (Int.sub i 1)
    | _ => fail_d ()
    end in
  let (n, sig) := match is_app (Env.instantiate reference:(subm)) 6 (dom (Constr.type f0) 3) with
                  | Some y => (Array.get y 0, Array.get y 1)
                  | None => Control.throw (Tactic_failure (Some (Message.of_string "laws: not a syntax's Kleisli functions")))
                  end in
  (* typed as the library has them: [klt sig F] *)
  let rec kst fs o :=
    match fs with
    | [] => constr:(tt)
    | f :: r =>
        let fam := match fam_of sig o with Some x => x | None => fail_d () end in
        let r := kst r (Int.add o 1) in
        constr:(@pair (@klt $n $sig $fam) _ $f $r)
    end in
  let ks := kst fl 0 in
  (* the constructors, in the sorts' order *)
  let rec ctors c o :=
    match is_app (c_pair ()) 4 c with
    | Some y =>
        let f := match fam_of sig o with Some f => f | None => fail_d () end in
        let oo := nat_of_int o in
        let r := ctors (Array.get y 3) (Int.add o 1) in
        let ct := ctor_in (Array.get y 2) in
        constr:(@pair (@ctor $n $f $oo) _ $ct $r)
    | None => constr:(tt)
    end in
  let cs := ctors ks 0 in
  constr:(@Syn $n $sig $ks $cs).

Notation laws ks := ltac2:(Control.refine (fun () => laws_type ks)) (only parsing).

Notation from lw :=
  ltac2:(let hh := Constr.pretype lw in
         match Constr.Unsafe.kind (Control.goal ()) with
         | Constr.Unsafe.App c _ =>
             if Constr.equal c (Env.instantiate reference:(NamesLaws.Subst)) then derive_subst_with (Some hh)
             else derive_subst_on_with (Some hh)
         | _ => fail_d ()
         end) (only parsing).

Ltac derive_subst_l := ltac2:(derive_subst ()).
Ltac derive_subst_on_l := ltac2:(derive_subst_on ()).
#[global] Hint Extern 5 (NamesLaws.Subst _ _) => derive_subst_l : typeclass_instances.
#[global] Hint Extern 5 (NamesLaws.SubstOn _ _) => derive_subst_on_l : typeclass_instances.

(** ** The syntax's laws, from the user's instances

    The laws a syntax gives, [Syn sig ks cs], are what its sorts'
    substitutions are built with: read off a sort's [Subst] instance,
    found by the sort's family as the user's at no other scope ([tm],
    [tm 0]).  A family no sort's own: its function's laws read off its
    [SubstOn] instance likewise, its family off the function's type. *)
Ltac2 Type syn := { s_n : constr; s_sig : constr; s_ks : constr; s_cs : constr; s_inst : constr;
                    s_fl : ((constr * constr) * constr option) list ref;
                    (* the user's forms of its substitutions, which can
                       take a type class search to find ([sub_at]) *)
                    s_sb : (constr * constr option) list ref }.

(** From [syn_subst_]'s or [syn_subst_on_]'s arguments. *)
Ltac2 syn_mk (x : constr array) : syn :=
  { s_n := Array.get x 0; s_sig := Array.get x 1; s_ks := Array.get x 2; s_cs := Array.get x 3; s_inst := Array.get x 4;
    s_fl := Ref.ref []; s_sb := Names.new_sub_cache () }.

Ltac2 syn_all (s : syn) : constr := Names.app constr:(@syn_all) [s.(s_n); s.(s_sig); s.(s_ks); s.(s_cs); s.(s_inst)].
Ltac2 syn_vars (s : syn) : constr := Names.app constr:(@syn_vars) [s.(s_n); s.(s_sig); s.(s_ks); s.(s_cs); s.(s_inst)].


(** [G]'s terms as the user's family, sort [o]'s scope varying, the
    others at [0] ([fun K => tm K 0]). *)
Ltac2 fam_user (g : constr) (o : int) : constr option :=
  let t := mask_of g in
  if nth_bool t o then fam_carrier g (List.init (cnt_true t) (fun _ => (c_O ()))) (cnt_before t o) else None.

Ltac2 syn_of (n : constr) (sig : constr) : syn :=
  match syn_inst n sig with
  | Some (ks, cs, h) => { s_n := n; s_sig := sig; s_ks := ks; s_cs := cs; s_inst := h; s_fl := Ref.ref []; s_sb := Names.new_sub_cache () }
  | None =>
  let rec go o :=
    match fam_of sig o with
    | None => Control.throw (Tactic_failure (Some (Message.of_string "names: no Subst instance for a sort of the syntax")))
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
        match found with Some y => y | None => go (Int.add o 1) end
    end in
  go 0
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
      let hdisp := lam2 (fun k u => let (w, _) := walk k u in user_form ucache w) in
      let e := lam2 (fun k u => match walk k u with (_, Some q) => q | (_, None) => Control.throw Not_found end) in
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
    [M] ([(tmvar v) {{a}}] is [tmvar v] at [M]), by conversion.  The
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
      let cs := g.(g_cs) in
      let cs := match Constr.Unsafe.kind cs with
                | Constr.Unsafe.Constant k _ => Std.eval_unfold [(Std.ConstRef k, Std.AllOccurrences)] cs
                | _ => cs end in
      let rec body c :=
        match Constr.Unsafe.kind c with Constr.Unsafe.Lambda _ b => body b | _ => c end in
      let rec go o v :=
        match is_app (c_pair ()) 4 v with
        | Some x =>
            let (hc, ca) := Names.split_app (body (Array.get x 2)) in
            if (if Constr.equal hc h then Int.equal (Array.length ca) (Array.length ta) else false)
            then
              (if Int.equal o (g.(g_gii)) then None else
               let p := cnt_before (g.(g_tg)) (g.(g_gii)) in
               if Int.lt p (Int.sub (Array.length ta) 1) then
                 (let ta' := Array.copy ta in Array.set ta' p (g.(g_mm)); Some (Names.app h (Array.to_list ta')))
               else None)
            else go (Int.add o 1) (Array.get x 3)
        | None => None
        end in
      if nth_bool (g.(g_tg)) (g.(g_gii)) then go 0 cs else None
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
             let mask := Names.app constr:(@f_mask) [n; Names.app (c_fnth ()) [n; sig; gi]] in
             let kv := Names.app constr:(@restr) [mask; n; Names.app constr:(@upd) [n; gi; k; bo]] in
             hit (); Constr.Unsafe.substnl [Array.get x 7; kv] 0 b
         | None => c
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
    defined with it (a mutual fixpoint), or one whose type says so. *)
Ltac2 other_funs (sig : constr) (ks : constr) : bool :=
  let rec owns o := match kl_of ks o with Some k => k :: owns (Int.add o 1) | None => [] end in
  let own := owns 0 in
  let found := { contents := false } in
  let rec scan c :=
    if found.(contents) then () else
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.Fix _ _ bs _ => if Int.gt (Array.length bs) 1 then (found.(contents) := true) else Constr.Unsafe.iter scan c
    | Constr.Unsafe.Constant _ _ =>
        if List.exist (Constr.equal c) own then () else
        (match fun_fam_ty sig c with Some _ => (found.(contents) := true) | None => () end)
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
        | Constr.Unsafe.Constant k _ => Std.eval_unfold [(Std.ConstRef k, Std.AllOccurrences)] x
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
                       rs_si : (constr * subst_info option) list ref }.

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
       | Some t' => Some { Names.v_occ := occ; Names.v_as := (match pf with Some _ => occ | None => t' end); Names.v_node := t'; Names.v_pf := pf; Names.v_ty := Constr.type t'; Names.v_repl := true; Names.v_next := None }
       | None =>
           let nd := node_of (st.(rs_sc)) f g t in
           Some { Names.v_occ := occ; Names.v_as := (match pf with Some _ => occ | None => nd end); Names.v_node := nd; Names.v_pf := pf;
                  Names.v_ty := constr:(True); Names.v_repl := false; Names.v_next := None }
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
  | Some (r, pf) => Some (r, if (if is_refl pf then Constr.equal r c else false) then None else Some pf)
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
Ltac2 rec stack_views (st : rstate) (occ : constr) (r : constr) (pf : constr option) : Names.view option :=
  match root_view st occ r pf with
  | Some v =>
      if v.(Names.v_repl) then Some v else
      let t := last_arg r in
      let nx := if sub_head t then stack_views st t t None else None in
      Some { Names.v_occ := v.(Names.v_occ); Names.v_as := v.(Names.v_as); Names.v_node := v.(Names.v_node);
             Names.v_pf := v.(Names.v_pf); Names.v_ty := v.(Names.v_ty); Names.v_repl := false; Names.v_next := nx }
  | None => None
  end.

(** The reader: a head test first, closedness after. *)
Ltac2 read_sub (st : rstate) (c : constr) : Names.view option :=
  if Bool.neg (sub_head c) then None else
  if Bool.neg (Constr.Unsafe.is_closed c) then None else
  match Control.case (fun () =>
    if st.(rs_multi) then
      (match sort_at st c with
       | Some (r, pf) => stack_views st c r (match pf with Some p => Some (share_stack p) | None => None end)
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
    | Some (n, sig, y) => (Some (n, sig), match y with Some y => [((sig, (c_tt ())), y)] | None => [] end)
    | None => (None, [])
    end in
  { rs_sc := Ref.ref sc; rs_fm := None; rs_multi := multi; rs_fs := fs; rs_si := Ref.ref [] }.

(** ** The tactic

    [names], in one pass (see [Names] for the steps): the substitutions
    read and normalised ([names_norm_with] with [read_sub]), variables
    evaluated ([names_apply]), the nodes written back as the
    laws' substitutions ([names_post]) and in the syntax's notations
    ([post]). *)
(** ** Derived instances, bound once

    An instance found from the syntax's laws ([syn_subst_ H gi …],
    [syn_subst_on_ H gi …]) is a term, not a constant: the kernel checks
    it at each of its copies in the proof, and [names]'s proof has many.
    Its closed part (all but the scopes under the goal's binders) is
    bound once in the goal's context, as a local definition, for the
    pass, and written back after: the proof is [let i := … in …]. *)
(** A [SubstOn] instance at its family's other scopes [KG] (closed),
    bound as the user's would be declared: over those scopes it does not
    fix, [fun N… => syn_subst_on_ … (… N …)], of type
    [forall N…, SubstOn A (fun K => f … N …)], the family as
    [instance_on_of] writes it.  Its copies, at any scopes (bound ones
    under [pmap]'s function too), are then [i N…], of the type [names]
    writes, with nothing to compute.  The binding, its type and its
    arguments here; [None] when the family is not the occurrence's. *)
Ltac2 gen_on (y : constr array) (aA : constr) (tvA : constr) (sA : constr) (f : constr) : (constr * constr * constr list) option :=
  let (n, sig, gi, bi, g, kgv) := (Array.get y 0, Array.get y 1, Array.get y 5, Array.get y 7, Array.get y 8, Array.get y 11) in
  match int_of_nat n, int_of_nat gi, list_of_vec bi, list_of_vec kgv with
  | Some nint, Some gii, Some bl, Some kl =>
      (match fam_of sig gii with
       | Some fc =>
           let ti := mask_of fc in
           let tg := mask_of g in
           let rec pos o k := if Int.ge o nint then o else
                              if nth_bool tg o then (if Int.equal k 0 then o else pos (Int.add o 1) (Int.sub k 1)) else pos (Int.add o 1) k in
           let used := Ref.ref (Fresh.Free.of_goal ()) in
           let vars := List.mapi (fun j _ =>
             let o := pos 0 j in
             if (if Int.equal o gii then false else Bool.neg (nth_bool ti o)) then
               (let id := Fresh.fresh (used.(contents)) @N in
                used.(contents) := Fresh.Free.union (used.(contents)) (Fresh.Free.of_ids [id]); Some id)
             else None) kl in
           let kl' := List.map2 (fun e v => match v with Some id => Constr.Unsafe.make (Constr.Unsafe.Var id) | None => e end) kl vars in
           let comps kl := List.concat (List.init nint (fun o =>
             if nth_bool tg o then
               [if Int.equal o gii then (c_O ())
                else if nth_bool ti o then (match List.nth_opt bl (cnt_before ti o) with Some y => y | None => (c_O ()) end)
                else (match List.nth_opt kl (cnt_before tg o) with Some y => y | None => (c_O ()) end)]
             else [])) in
           let p := cnt_before tg gii in
           (match fam_carrier g (comps kl) p, fam_carrier g (comps kl') p with
            | Some f0, Some fv =>
                if Bool.neg (if Constr.equal f0 f then true else Constr.equal f0 (Std.eval_cbv RedFlags.beta f)) then None else
                let rec revec v l := match l, is_app (c_pair ()) 4 v with
                  | x :: l, Some w => Names.app (c_pair ()) [Array.get w 0; Array.get w 1; x; revec (Array.get w 3) l]
                  | _, _ => v end in
                let y' := Array.copy y in
                Array.set y' 11 (revec kgv kl');
                let body := Constr.Unsafe.make (Constr.Unsafe.App constr:(@syn_subst_on_) y') in
                let ty := Names.app constr:(@NamesLaws.SubstOn) [aA; tvA; sA; fv] in
                let ids := List.flat_map (fun v => match v with Some id => [id] | None => [] end) vars in
                let args := List.flat_map (fun (e, v) => match v with Some _ => [e] | None => [] end) (List.combine kl vars) in
                let close c := Constr.Unsafe.closenl (List.rev ids) 1 c in
                let bnd id := Constr.Binder.unsafe_make (Some id) Constr.Binder.Relevant (c_nat ()) in
                let body := List.fold_right (fun id acc => Constr.Unsafe.make (Constr.Unsafe.Lambda (bnd id) acc)) ids (close body) in
                let ty := List.fold_right (fun id acc => Constr.Unsafe.make (Constr.Unsafe.Prod (bnd id) acc)) ids (close ty) in
                Some (body, ty, args)
            | _, _ => None
            end)
       | None => None
       end)
  | _, _, _, _ => None
  end.

(** The goal's [subst] and [subst_on] with derived instances: the
    instances bound ([tbl]: binding, its type, name), their copies their
    names. *)
(** [c] has a derived instance (found natively: no term rebuilt). *)
Ltac2 has_derived (c : constr) : bool := has [pat:(@syn_subst_); pat:(@syn_subst_on_)] c.

Ltac2 hoist_in (tbl : (constr * constr * ident) list ref) (used : Fresh.Free.t ref) (c : constr) : constr :=
  let reg body ty :=
    match List.find_opt (fun (b, _, _) => Constr.equal b body) (tbl.(contents)) with
    | Some (_, _, id) => id
    | None =>
        let id := Fresh.fresh (used.(contents)) @inst in
        used.(contents) := Fresh.Free.union (used.(contents)) (Fresh.Free.of_ids [id]);
        tbl.(contents) := List.append (tbl.(contents)) [(body, ty, id)]; id
    end in
  let var id := Constr.Unsafe.make (Constr.Unsafe.Var id) in
  let (c_subst, c_subst_on, c_Subst, c_SubstOn, c_ss, c_sso) :=
    (constr:(@NamesLaws.subst), constr:(@NamesLaws.subst_on), constr:(@NamesLaws.Subst), constr:(@NamesLaws.SubstOn), constr:(@syn_subst_), constr:(@syn_subst_on_)) in
  let derived_arity h := if Constr.equal h c_ss then 8 else if Constr.equal h c_sso then 12 else 0 in
  let closed_der k x :=
    let (h, a) := Names.split_app x in
    if (if Int.equal (derived_arity h) k then Int.equal (Array.length a) k else false) then Constr.Unsafe.is_closed x else false in
  (* [Subst t tv]'s instance *)
  let sub_inst t tv s :=
    if (if closed_der 8 s then (if Constr.Unsafe.is_closed t then Constr.Unsafe.is_closed tv else false) else false)
    then var (reg s (Names.app c_Subst [t; tv])) else s in
  let rec go c :=
    match Constr.Unsafe.kind c with
    | Constr.Unsafe.App h a =>
        if (if Constr.equal h c_subst then Int.equal (Array.length a) 7 else false) then
          let a := Array.copy a in
          Array.set a 2 (sub_inst (Array.get a 0) (Array.get a 1) (Array.get a 2));
          Array.set a 6 (go (Array.get a 6)); Array.set a 5 (go (Array.get a 5));
          Constr.Unsafe.make (Constr.Unsafe.App h a)
        else if (if Constr.equal h c_subst_on then Int.equal (Array.length a) 9 else false) then
          let a := Array.copy a in
          let (aA, tvA, f) := (Array.get a 0, Array.get a 1, Array.get a 3) in
          let sA := sub_inst aA tvA (Array.get a 2) in
          Array.set a 2 sA;
          let sf := Array.get a 4 in
          (if (if closed_der 12 sf then (if Constr.Unsafe.is_closed aA then (if Constr.Unsafe.is_closed tvA then Constr.Unsafe.is_closed f else false) else false) else false) then
             let (_, y) := Names.split_app sf in
             match gen_on y aA tvA sA f with
             | Some (body, ty, args) =>
                 let v := var (reg body ty) in
                 Array.set a 4 (match args with [] => v | _ => Constr.Unsafe.make (Constr.Unsafe.App v (Array.of_list args)) end)
             | None => Array.set a 4 (var (reg sf (Names.app c_SubstOn [aA; tvA; sA; f])))
             end
           else ());
          Array.set a 8 (go (Array.get a 8)); Array.set a 7 (go (Array.get a 7));
          Constr.Unsafe.make (Constr.Unsafe.App h a)
        else if has_derived c then Constr.Unsafe.map go c else c
    | _ => if has_derived c then Constr.Unsafe.map go c else c
    end in
  go c.

(** The derived instances of the goal bound, each of the type the
    user's form of its copies has, [hidden] from type class search (the
    pass's searches find the user's instances, written with these names
    after): their names. *)
Ltac2 hoist () : ident list :=
  if Bool.neg (has [pat:(@syn_subst_on_)] (Control.goal ())) then [] else
  let tbl := Ref.ref [] in
  let used := Ref.ref (Fresh.Free.of_goal ()) in
  let g := Control.goal () in
  let g' := hoist_in tbl used g in
  match tbl.(contents) with
  | [] => []
  | l =>
      List.iter (fun (b, ty, id) =>
        (* bound at that type: [(b : hidden ty)] *)
        let hty := constr:(hidden $ty) in
        Std.pose (Some id) (Constr.Unsafe.make (Constr.Unsafe.Cast b Constr.Cast.default hty))) l;
      Std.change None (fun _ => g') (Names.concl ());
      List.map (fun (_, _, id) => id) l
  end.

(** Written back: each bound instance's body in place of its name. *)
Ltac2 unhoist (ids : ident list) : unit :=
  let defs := List.flat_map (fun (id, b, _) =>
    match b with
    | Some b => if List.exist (fun i => Ident.equal i id) ids then [(id, b)] else []
    | None => [] end) (Control.hyps ()) in
  match defs with
  | [] => ()
  | _ =>
      let find id := List.find_opt (fun (i, _) => Ident.equal i id) defs in
      let ids := List.map (fun (i, _) => i) defs in
      (* a name in [c] (found natively: abstracting it changes [c]) *)
      let mentions c := Bool.neg (Constr.equal (Constr.Unsafe.closenl ids 1 c) c) in
      let rec go c :=
        if Bool.neg (mentions c) then c else
        match Constr.Unsafe.kind c with
        | Constr.Unsafe.Var id => (match find id with Some (_, b) => Names.abbr_apply b (Array.of_list []) | None => c end)
        | Constr.Unsafe.App h a =>
            (match Constr.Unsafe.kind h with
             | Constr.Unsafe.Var id =>
                 (match find id with
                  | Some (_, b) => Names.abbr_apply b (Array.map go a)
                  | None => Constr.Unsafe.map go c end)
             | _ => Constr.Unsafe.map go c
             end)
        | _ => Constr.Unsafe.map go c
        end in
      let g := go (Control.goal ()) in
      Std.change None (fun _ => g) (Names.concl ());
      Control.plus (fun () => Std.clear (List.map (fun (i, _) => i) defs)) (fun _ => ())
  end.

Ltac2 names_pass () : unit :=
  let hs := hoist () in
  let av := occurs pat:(@var_at) constr:(@var_at) in
  let fs := first_sub () in
  let rs := match fs with Some _ => true | None => false end in
  let rm := occurs pat:(@amorph) constr:(@amorph) in
  (* no substitution of the core: nothing to read or [post]
     (the laws' variables and functions they fold come from one) *)
  let single := if av then true else if rs then true else rm in
  (* several sorts: substitutions of two may commute *)
  let multi := if single then (match fs with Some (n, _, _) => (match int_of_nat n with Some k => Int.lt 1 k | None => false end) | None => false end) else false in
  let st := new_rstate multi fs in
  Names.names_norm_with (if single then read_sub st else Names.no_reader);
  Names.names_apply ();
  Names.names_post ();
  (if single then post () else ());
  match hs with [] => () | _ => Control.enter (fun () => unhoist hs) end.

(** ** Relation goals

    [σ ∷ Γ ⇒[ P ] Δ] with [Γ] built by [&] splits into one goal per
    entry, [P Δ ((var x) [σ]) A], and one for the rest,
    [⟦ \ x as _ ⟧ ⨾ σ ∷ Γ ⇒[ P ] Δ]; the pass then computes the
    substituted variables and normalises the adjustments.  A goal left with the
    rest is closed by a hypothesis, or, for the identity, becomes the
    variable case ([crel_id]). *)
Ltac2 rec names_rel () : unit :=
  lazy_match! goal with
  | [ |- Context.crel _ _ (Context.ctx_cons _ _ _) _ ] => apply Context.crel_cons_intro; Control.enter names_rel
  | [ |- Context.crel _ _ Context.ctx_empty _ ] => apply Context.crel_empty
  | [ |- _ ] => ()
  end.

Ltac2 names_rel_post () : unit :=
  lazy_match! goal with
  | [ |- Context.crel _ _ _ _ ] => first [ assumption | apply Context.crel_id | () ]
  | [ |- _ ] => ()
  end.

(** [names] commits to what it does: a failure after it does not backtrack
    into it. *)
Ltac2 names_tac () : unit :=
  Control.enter (fun () => Control.once (fun () =>
    names_rel (); Control.enter (fun () => names_pass (); names_rel_post ()))).

Ltac2 Notation "names" := names_tac ().

(** For Ltac1 proofs. *)
Ltac names := ltac2:(names_tac ()).
