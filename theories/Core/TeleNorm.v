(** * Normalising look-ups in telescopes

    A look-up in a telescope ([tval], and so [thas]) built from atoms,
    [tempty], [tcons] and [tskip] is made by computation, labels decided by the
    goal's facts as for contexts ([CtxNorm], [LabelDec]).  Telescopes
    have no exchange, so there is no normal form of the telescope itself:
    the look-up follows the variable from the outermost entry inwards,
    past each entry on a label decided distinct, into the index for one on
    its own label, and past the entry a shift by the entry's label skips,
    each step weakening the result past the entry ([tval_there],
    [tval_other]).  It ends at the value ([tval_here]), at nothing
    ([tval_empty]), or stuck: at an atom, at an undecided label, or at a
    variable atom.

    [tlook_sound]: the result means the look-up.  [tlook_progress]: with
    a variable [x^i] and every label decided, the look-up is stuck only
    at an atom, so no law of [Tele.v] applies to what is left. *)

From Stdlib Require Import List String Bool NArith Arith Lia.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed VMap NamesLaws
  Normalise LabelDec Tele CtxNorm TeleRel.
Import ListNotations.

(** ** Look-ups of variables *)

Section Tvat.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Local Abbreviation tele := (tele (T := T)).

(** The value of [v] in [Γ]. *)
Definition tvat (Γ : tele) (v : var 0) : option (T 0) :=
  match var_raw v with mk_rvar (Some x) i => tval Γ x i | mk_rvar None _ => None end.

Lemma tvat_fvar Γ x i : tvat Γ (fvar x i) = tval Γ x i.
Proof. reflexivity. Qed.

Lemma tvat_empty v : tvat tempty v = None.
Proof. destruct v as [[[x|] i] Hv]; unfold tvat; cbn [var_raw]; [apply tval_empty|reflexivity]. Qed.

Lemma tvat_shift Γ y A (w : var 0) : tvat (tcons Γ y A) (vshift_free y w) = option_map (subst ⟦ \ y as _ ⟧) (tvat Γ w).
Proof.
  destruct w as [[[x|] i] Hw]; unfold tvat, vshift_free, shift_rvar; cbn [var_raw v_label v_index label_eqb]; [|reflexivity].
  destruct (String.eqb_spec y x) as [<-|Hne]; cbn [andb Nat.leb v_label v_index].
  - apply tval_there.
  - apply tval_other, Hne.
Qed.

Lemma tvat_skip_shift Γ y (w : var 0) : tvat (tskip Γ y) (vshift_free y w) = option_map (subst ⟦ \ y as _ ⟧) (tvat Γ w).
Proof.
  destruct w as [[[x|] i] Hw]; unfold tvat, vshift_free, shift_rvar; cbn [var_raw v_label v_index label_eqb]; [|reflexivity].
  destruct (String.eqb_spec y x) as [<-|Hne]; cbn [andb Nat.leb v_label v_index].
  - apply tval_skip_there.
  - apply tval_skip_other, Hne.
Qed.

Lemma thas_tvat Γ v A : thas Γ v A <-> tvat Γ v = Some A.
Proof. destruct v as [[[x|] i] Hv]; unfold thas, tvat; cbn [var_raw]; [reflexivity|split; [contradiction|discriminate]]. Qed.

End Tvat.

(** ** Syntax and the look-up *)

(** Telescopes: an atom, [tempty], an entry (its value an atom), an
    empty binding. *)
Inductive texp : Type := TAtom (n : N) | TEmpty | TCons (t : texp) (x : lexp) (a : N) | TSkip (t : texp) (x : lexp).

(** The end of a look-up: a value, nothing, stuck. *)
Inductive tend : Type := TSome (a : N) | TNone | TStuck (t : texp) (v : knf).

(** A look-up's result: the labels of the entries it went past, outermost
    first, and its end. *)
Definition tres : Type := (list lexp * tend)%type.

Section Look.

Variable F : order.

Definition tpast (y : lexp) (r : tres) : tres := (y :: fst r, snd r).

Fixpoint tlook (t : texp) (κ : list lexp) (k : kcore) : tres :=
  match t with
  | TEmpty => ([], TNone)
  | TAtom _ => ([], TStuck t (κ, k))
  | TCons t' y a =>
      match κ with
      | z :: κ' =>
          match ldec F z y with
          | Some true => tpast y (tlook t' κ' k)
          | _ => ([], TStuck t (κ, k))
          end
      | [] =>
          match k with
          | KFc x i =>
              match ldec F x y with
              | Some true => match i with 0 => ([y], TSome a) | S j => tpast y (tlook t' [] (KFc x j)) end
              | Some false => tpast y (tlook t' [] k)
              | None => ([], TStuck t ([], k))
              end
          | KAc _ => ([], TStuck t ([], k))
          end
      end
  | TSkip t' y =>
      match κ with
      | z :: κ' =>
          match ldec F z y with
          | Some true => tpast y (tlook t' κ' k)
          | _ => ([], TStuck t (κ, k))
          end
      | [] =>
          match k with
          | KFc x i =>
              match ldec F x y with
              | Some true => match i with 0 => ([], TNone) | S j => tpast y (tlook t' [] (KFc x j)) end
              | Some false => tpast y (tlook t' [] k)
              | None => ([], TStuck t ([], k))
              end
          | KAc _ => ([], TStuck t ([], k))
          end
      end
  end.

Definition tlookv (t : texp) (v : knf) : tres := tlook t (fst v) (snd v).

End Look.

(** ** Meaning *)

Section Den.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Local Abbreviation tele := (tele (T := T)).

Variables (le : list label) (ae : list (T 0)) (te : list tele) (xe : list (var 0)).

Local Abbreviation lab := (LabelDec.lab le).

Definition aval (a : N) : T 0 := nth (N.to_nat a) ae (tv 0 vdummy).

Fixpoint tden (t : texp) : tele :=
  match t with
  | TAtom n => nth (N.to_nat n) te tempty
  | TEmpty => tempty
  | TCons t x a => tcons (tden t) (lab x) (aval a)
  | TSkip t x => tskip (tden t) (lab x)
  end.

Definition wk1 (x : label) : T 0 -> T 0 := subst ⟦ \ x as _ ⟧.

Fixpoint wk (ws : list lexp) (o : option (T 0)) : option (T 0) :=
  match ws with [] => o | w :: ws' => option_map (wk1 (lab w)) (wk ws' o) end.

Definition eden (e : tend) : option (T 0) :=
  match e with TSome a => Some (aval a) | TNone => None | TStuck t v => tvat (tden t) (knden le xe v) end.

Definition tnden (r : tres) : option (T 0) := wk (fst r) (eden (snd r)).

Variable F : order.
Hypothesis HF : facts_ok le F.

Local Abbreviation ldec_eq := (LabelDec.ldec_eq le F HF).
Local Abbreviation ldec_neq := (LabelDec.ldec_neq le F HF).

Lemma tnden_past y r : tnden (tpast y r) = option_map (wk1 (lab y)) (tnden r).
Proof. reflexivity. Qed.

Theorem tlook_sound t κ k : tnden (tlook F t κ k) = tvat (tden t) (shifts le κ (kcden le xe k)).
Proof.
  revert κ k; induction t as [n| |t IH y a|t IH y]; intros κ k; cbn [tlook tden].
  - reflexivity.
  - symmetry; apply tvat_empty.
  - destruct κ as [|z κ].
    + destruct k as [x i|n]; [|reflexivity].
      cbn [shifts kcden]; destruct (ldec F x y) as [[]|] eqn:E; [| |reflexivity].
      * rewrite (ldec_eq _ _ E); destruct i as [|j].
        -- rewrite tvat_fvar, tval_here; reflexivity.
        -- rewrite tnden_past, IH, tvat_fvar, tval_there; cbn [shifts kcden]; rewrite tvat_fvar, (ldec_eq _ _ E); reflexivity.
      * rewrite tnden_past, IH, tvat_fvar, tval_other by exact (not_eq_sym (ldec_neq _ _ E)); reflexivity.
    + cbn [shifts]; destruct (ldec F z y) as [[]|] eqn:E; [|reflexivity|reflexivity].
      rewrite tnden_past, IH, (ldec_eq _ _ E), tvat_shift; reflexivity.
  - destruct κ as [|z κ].
    + destruct k as [x i|n]; [|reflexivity].
      cbn [shifts kcden]; destruct (ldec F x y) as [[]|] eqn:E; [| |reflexivity].
      * rewrite (ldec_eq _ _ E); destruct i as [|j].
        -- rewrite tvat_fvar, tval_skip_here; reflexivity.
        -- rewrite tnden_past, IH, tvat_fvar, tval_skip_there; cbn [shifts kcden]; rewrite tvat_fvar, (ldec_eq _ _ E); reflexivity.
      * rewrite tnden_past, IH, tvat_fvar, tval_skip_other by exact (not_eq_sym (ldec_neq _ _ E)); reflexivity.
    + cbn [shifts]; destruct (ldec F z y) as [[]|] eqn:E; [|reflexivity|reflexivity].
      rewrite tnden_past, IH, (ldec_eq _ _ E), tvat_skip_shift; reflexivity.
Qed.

(** The tactic's lemma. *)
Lemma tlook_eq t v r : tlookv F t (knorm F v) = r -> tvat (tden t) (kden le xe v) = tnden r.
Proof. intros <-; unfold tlookv; rewrite tlook_sound, <- knorm_sound with (F := F) by exact HF; reflexivity. Qed.

End Den.

(** ** Progress *)

Fixpoint tlabels (t : texp) : list lexp :=
  match t with TAtom _ | TEmpty => [] | TCons t x _ | TSkip t x => x :: tlabels t end.

Lemma decided_incl F L L' : decided F L = true -> List.incl L' L -> decided F L' = true.
Proof.
  unfold decided; intros Hd Hi; apply forallb_forall; intros a Ha; apply forallb_forall; intros b Hb.
  rewrite forallb_forall in Hd; specialize (Hd a (Hi a Ha)); rewrite forallb_forall in Hd; exact (Hd b (Hi b Hb)).
Qed.

Theorem tlook_progress F t x i :
  decided F (x :: tlabels t) = true ->
  match snd (tlook F t [] (KFc x i)) with TStuck t' _ => exists n, t' = TAtom n | _ => True end.
Proof.
  revert i; induction t as [n| |t IH y a|t IH y]; intros i Hd; cbn [tlook]; [exists n; reflexivity|exact I| |].
  - assert (Hxy : is_some (ldec F x y) = true) by (apply (decided_in F (x :: tlabels (TCons t y a))); [exact Hd|left|right; left]; reflexivity).
    assert (Ht : decided F (x :: tlabels t) = true)
      by (apply (decided_incl F _ _ Hd); intros z [<-|Hz]; [left; reflexivity|right; right; exact Hz]).
    destruct (ldec F x y) as [[]|]; [destruct i as [|j]; [exact I|apply IH, Ht]|apply IH, Ht|discriminate].
  - assert (Hxy : is_some (ldec F x y) = true) by (apply (decided_in F (x :: tlabels (TSkip t y))); [exact Hd|left|right; left]; reflexivity).
    assert (Ht : decided F (x :: tlabels t) = true)
      by (apply (decided_incl F _ _ Hd); intros z [<-|Hz]; [left; reflexivity|right; right; exact Hz]).
    destruct (ldec F x y) as [[]|]; [destruct i as [|j]; [exact I|apply IH, Ht]|apply IH, Ht|discriminate].
Qed.

(** ** The tactic

    [tele_pass] makes the look-ups [tval Γ x i] of the goal, where
    propositions' arguments are, and [tele_goal]/[tele_hyp] a look-up
    [thas Γ v A] at the top of the goal or of a hypothesis, to [B = A],
    [False], or a look-up in less.  They share the label table and the
    proof of the facts of the goal, as [CtxNorm] does. *)

Section Tac.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Variables (le : list label) (ae : list (T 0)) (te : list (tele (T := T))) (xe : list (var 0)).
Variables (l : list (lexp * lexp)).
Hypothesis hl : lfacts_ok le l.

Lemma tele_look_tac t v r : tlookv (order_of l) t (knorm (order_of l) v) = r -> tvat (@tden T tv le ae te t) (kden le xe v) = tnden le ae te xe r.
Proof. apply (tlook_eq le ae te xe (order_of l) (order_of_ok le l hl)). Qed.

End Tac.

Section Has.

Context {T : nat -> Type} {tv : forall K, var K -> T K} {Sb : Subst T tv}.

Local Abbreviation tele := (tele (T := T)).

Lemma thas_of_tvat (Γ : tele) v B A : tvat Γ v = Some B -> B = A -> thas Γ v A.
Proof. intros H E; subst; apply thas_tvat, H. Qed.

Lemma thas_of_tvat_none (Γ : tele) v A : tvat Γ v = None -> False -> thas Γ v A.
Proof. intros _ []. Qed.

Lemma thas_of_tvat_eq (Γ Γ' : tele) v v' A : tvat Γ v = tvat Γ' v' -> thas Γ' v' A -> thas Γ v A.
Proof. intros H H'; apply thas_tvat; rewrite H; apply thas_tvat, H'. Qed.

Lemma thas_of_tvat_gen (Γ : tele) v o A : tvat Γ v = o -> o = Some A -> thas Γ v A.
Proof. intros H E; rewrite E in H; apply thas_tvat, H. Qed.

Lemma tvat_of_thas (Γ : tele) v B A : tvat Γ v = Some B -> thas Γ v A -> B = A.
Proof. intros H H'; apply thas_tvat in H'; rewrite H in H'; injection H' as ->; reflexivity. Qed.

Lemma tvat_of_thas_none (Γ : tele) v A : tvat Γ v = None -> thas Γ v A -> False.
Proof. intros H H'; apply thas_tvat in H'; rewrite H in H'; discriminate. Qed.

Lemma tvat_of_thas_eq (Γ Γ' : tele) v v' A : tvat Γ v = tvat Γ' v' -> thas Γ v A -> thas Γ' v' A.
Proof. intros H H'; apply thas_tvat; rewrite <- H; apply thas_tvat, H'. Qed.

Lemma tvat_of_thas_gen (Γ : tele) v o A : tvat Γ v = o -> thas Γ v A -> o = Some A.
Proof. intros <- H; apply thas_tvat, H. Qed.

End Has.

From Ltac2 Require Import Ltac2.
From ShiftedNames.Core Require Names SingleNames.
Set Default Proof Mode "Classic".

(** A look-up of the goal: as written ([tval Γ x i], or [tvat Γ v] for
    [thas]), the family, and the tables of its atoms. *)
Ltac2 Type tcand := {
  t_orig : constr; t_fam : constr array;          (* [T; tv; Sb] *)
  t_gam : constr; t_var : constr;
  t_at : Names.tbl; t_tt : Names.tbl; t_xt : Names.tbl; mutable t_te : constr; mutable t_ke : constr }.

Ltac2 is_app (f : constr) (h : constr) (a : constr array) (n : int) : bool := CtxNorm.is_app f h a n.

Ltac2 is_tele (g : constr) : bool :=
  let (f, a) := Names.split_app g in
  if is_app f constr:(@tcons) a 4 then true else if is_app f constr:(@tskip) a 3 then true else is_app f constr:(@tempty) a 1.

Ltac2 new_tcand (x : constr) (fam : constr array) (g : constr) (v : constr) : tcand :=
  { t_orig := x; t_fam := fam; t_gam := g; t_var := v;
    t_at := Names.new_tbl (); t_tt := Names.new_tbl (); t_xt := Names.new_tbl (); t_te := constr:(I); t_ke := constr:(I) }.

Ltac2 fvar0 (x : constr) (i : constr) : constr := Names.app constr:(@fvar) [constr:(0); x; i].

(** [tval Γ x i] past an entry. *)
Ltac2 tcand_of (x : constr) : tcand option :=
  let (f, a) := Names.split_app x in
  if is_app f constr:(@tval) a 6 then
    if Names.is_nat_lit (Array.get a 5) then
      let g := Array.get a 3 in
      if is_tele g then Some (new_tcand x [|Array.get a 0; Array.get a 1; Array.get a 2|] g (fvar0 (Array.get a 4) (Array.get a 5)))
      else None
    else None
  else None.

Ltac2 rec reify_t (s : Names.st) (ls : ident FSet.t) (k : tcand) (c : constr) : constr :=
  let (f, a) := Names.split_app c in
  if is_app f constr:(@tcons) a 4 then
    Names.app constr:(TCons) [reify_t s ls k (Array.get a 1); Names.reify_lab s (Array.get a 2);
                              Names.n_lit (Names.tbl_add ls (k.(t_at)) (Array.get a 3))]
  else if is_app f constr:(@tskip) a 3 then
    Names.app constr:(TSkip) [reify_t s ls k (Array.get a 1); Names.reify_lab s (Array.get a 2)]
  else if is_app f constr:(@tempty) a 1 then constr:(TEmpty)
  else Names.app constr:(TAtom) [Names.n_lit (Names.tbl_add ls (k.(t_tt)) c)].

Ltac2 rec reify_v (s : Names.st) (ls : ident FSet.t) (k : tcand) (v : constr) : constr :=
  let (f, a) := Names.split_app v in
  if (if is_app f constr:(@fvar) a 3 then Names.is_nat_lit (Array.get a 2) else false) then
    Names.app constr:(KF) [Names.reify_lab s (Array.get a 1); Names.n_lit (Names.int_of_nat (Array.get a 2))]
  else if is_app f constr:(@vshift_free) a 3 then
    Names.app constr:(KS) [Names.reify_lab s (Array.get a 1); reify_v s ls k (Array.get a 2)]
  else Names.app constr:(KA) [Names.n_lit (Names.tbl_add ls (k.(t_xt)) v)].

Ltac2 treify (s : Names.st) (ls : ident FSet.t) (k : tcand) : unit :=
  k.(t_te) := reify_t s ls k (k.(t_gam));
  k.(t_ke) := reify_v s ls k (k.(t_var)).

(** *** Reading results back *)

Ltac2 item (t : Names.tbl) (n : constr) : constr := CtxNorm.item t n.

Ltac2 rec rb_t (labs : constr array) (k : tcand) (t : constr) : constr :=
  let (f, a) := Names.split_app t in
  let tT := Array.get (k.(t_fam)) 0 in
  if Constr.equal f constr:(TCons) then
    Names.app constr:(@tcons) [tT; rb_t labs k (Array.get a 0); CtxNorm.rb_lab labs (Array.get a 1); item (k.(t_at)) (Array.get a 2)]
  else if Constr.equal f constr:(TSkip) then
    Names.app constr:(@tskip) [tT; rb_t labs k (Array.get a 0); CtxNorm.rb_lab labs (Array.get a 1)]
  else if Constr.equal f constr:(TEmpty) then Names.app constr:(@tempty) [tT]
  else item (k.(t_tt)) (Array.get a 0).

(** A variable's normal form: [(x, i)] for [x^i], or the variable. *)
Ltac2 rb_v (labs : constr array) (k : tcand) (kn : constr) : (constr * constr) option * constr :=
  let (ks, core) := CtxNorm.snd2 kn in
  let (cf, ca) := Names.split_app core in
  let (fx, w) :=
    if Constr.equal cf constr:(KFc) then
      let (x, i) := (CtxNorm.rb_lab labs (Array.get ca 0), Array.get ca 1) in (Some (x, i), fvar0 x i)
    else (None, item (k.(t_xt)) (Array.get ca 0)) in
  let ys := CtxNorm.list_items ks in
  let w := List.fold_right (fun y acc => Names.app constr:(@vshift_free) [constr:(0); CtxNorm.rb_lab labs y; acc]) ys w in
  match ys with [] => (fx, w) | _ => (None, w) end.

(** The weakening past [x]. *)
Ltac2 wk_body () : constr :=
  constr:(fun (T : nat -> Type) (tv : forall K, var K -> T K) (Sb : Subst T tv) (x : label) => @subst T tv Sb 0 0 (cform_id (ONamF x (fun _ => OEnd cnil)))).

Ltac2 rec lam_body (n : int) (c : constr) : constr :=
  if Int.equal n 0 then c else
  match Constr.Unsafe.kind c with Constr.Unsafe.Lambda _ b => lam_body (Int.sub n 1) b | _ => c end.

Ltac2 wk_fun (k : tcand) (x : constr) : constr :=
  let fam := k.(t_fam) in
  let (tT, tv, sb) := (Array.get fam 0, Array.get fam 1, Array.get fam 2) in
  Constr.Unsafe.substnl [x; sb; tv; tT] 0 (lam_body 4 (wk_body ())).

(** The end of a look-up, the labels it went past, and, stuck, where. *)
Ltac2 Type tback := { b_val : constr; b_ws : constr list; b_end : constr; b_stuck : (constr * constr) option }.

Ltac2 rb_res (labs : constr array) (k : tcand) (r : constr) : tback :=
  let fam := k.(t_fam) in
  let (tT, tv, sb) := (Array.get fam 0, Array.get fam 1, Array.get fam 2) in
  let (_, ra) := Names.split_app r in
  let ws := List.map (CtxNorm.rb_lab labs) (CtxNorm.list_items (Array.get ra 2)) in
  let e := Array.get ra 3 in
  let (ef, ea) := Names.split_app e in
  if Constr.equal ef constr:(TSome) then
    let v := List.fold_right (fun w acc => Names.app (wk_fun k w) [acc]) ws (item (k.(t_at)) (Array.get ea 0)) in
    { b_val := Names.app constr:(@Some) ['($tT 0); v]; b_ws := ws; b_end := e; b_stuck := None }
  else if Constr.equal ef constr:(TNone) then
    { b_val := Names.app constr:(@None) ['($tT 0)]; b_ws := ws; b_end := e; b_stuck := None }
  else
    let g := rb_t labs k (Array.get ea 0) in
    let (fx, w) := rb_v labs k (Array.get ea 1) in
    let base := match fx with
                | Some (x, i) => Names.app constr:(@tval) [tT; tv; sb; g; x; i]
                | None => Names.app constr:(@tvat) [tT; tv; sb; g; w] end in
    let v := List.fold_right (fun y acc => Names.app constr:(@option_map) ['($tT 0); '($tT 0); wk_fun k y; acc]) ws base in
    { b_val := v; b_ws := ws; b_end := e; b_stuck := Some (g, w) }.

(** *** Normalising *)

(** The result read back and the proof that the look-up is it. *)
Ltac2 tnorm_one (e : CtxNorm.tenv) (k : tcand) : (tback * constr) option :=
  let (le, l, hl, labs) := (e.(CtxNorm.t_le), e.(CtxNorm.t_l), e.(CtxNorm.t_hl), e.(CtxNorm.t_labs)) in
  let fam := k.(t_fam) in
  let (tT, tv, sb) := (Array.get fam 0, Array.get fam 1, Array.get fam 2) in
  let (t, v) := (k.(t_te), k.(t_ke)) in
  let call := '(tlookv (order_of $l) $t (knorm (order_of $l) $v)) in
  let r := Std.eval_vm None call in
  let b := rb_res labs k r in
  if Constr.equal (b.(b_val)) (k.(t_orig)) then None else
  let pf := Names.vm_eq constr:(tres) call r in
  let ae := Names.list_of '($tT 0) (CtxNorm.items_of (k.(t_at))) in
  let te := Names.list_of '(@tele $tT) (CtxNorm.items_of (k.(t_tt))) in
  let xe := Names.list_of '(var 0) (CtxNorm.items_of (k.(t_xt))) in
  let p := Names.app constr:(@tele_look_tac) [tT; tv; sb; le; ae; te; xe; l; hl; t; v; r; pf] in
  (* The cast is to a look-up by [tvat], the lemma's own form: against
     [tval Γ x i] the kernel unfolds the telescope first, and each [tcons]
     mentions the one inside it more than once, exponentially. *)
  let oT := '(option ($tT 0)) in
  let (g, w, orig, bv) := (k.(t_gam), k.(t_var), k.(t_orig), b.(b_val)) in
  let at_v := Names.app constr:(@tvat) [tT; tv; sb; g; w] in
  let p := CtxNorm.cast p (CtxNorm.eq_ty oT at_v bv) in
  if Constr.equal orig at_v then Some (b, p) else
  let (_, va) := Names.split_app w in
  let e := Names.app constr:(@tvat_fvar) [tT; tv; sb; g; Array.get va 1; Array.get va 2] in
  Some (b, Names.app constr:(@eq_trans) [oT; orig; at_v; bv; Names.app constr:(@eq_sym) [oT; at_v; orig; e]; p]).

Ltac2 tele_pass () : unit :=
  let cs := CtxNorm.collect_with tcand_of (fun k => k.(t_orig)) (Control.goal ()) in
  match cs with
  | [] => ()
  | _ =>
      let s := Names.new_st () in
      let ls := CtxNorm.lets_of () in
      List.iter (treify s ls) cs;
      let e := CtxNorm.finish s in
      let eqs := List.fold_right (fun k acc => match tnorm_one e k with
                                               | Some (b, p) => (k.(t_orig), b.(b_val), p) :: acc
                                               | None => acc end) cs [] in
      Names.rewrite_many eqs
  end.

(** *** Look-ups at the top *)

Ltac2 look_one (tT : constr) (tv : constr) (sb : constr) (g : constr) (v : constr) : (tback * constr) option :=
  if is_tele g then
    let k := new_tcand (Names.app constr:(@tvat) [tT; tv; sb; g; v]) [|tT; tv; sb|] g v in
    let s := Names.new_st () in
    treify s (CtxNorm.lets_of ()) k;
    tnorm_one (CtxNorm.finish s) k
  else None.

Ltac2 tele_goal () : unit :=
  lazy_match! goal with
  | [ |- @thas ?tT ?tv ?sb ?g ?v ?a ] =>
      match look_one tT tv sb g v with
      | Some (b, pf) =>
          let (ef, _) := Names.split_app (b.(b_end)) in
          let (_, va) := Names.split_app (b.(b_val)) in
          if Constr.equal ef constr:(TSome) then
            let bb := Array.get va 1 in
            refine '(@thas_of_tvat $tT $tv $sb $g $v $bb $a $pf _);
            (if Constr.equal bb a then Control.enter (fun () => exact eq_refl)
             else if Constr.has_evar a then Control.enter (fun () => try (exact eq_refl)) else ())
          else if Constr.equal ef constr:(TNone) then refine '(@thas_of_tvat_none $tT $tv $sb $g $v $a $pf _)
          else
            match (b.(b_ws), b.(b_stuck)) with
            | ([], Some (g', w)) => refine '(@thas_of_tvat_eq $tT $tv $sb $g $g' $v $w $a $pf _)
            | _ => let o := b.(b_val) in refine '(@thas_of_tvat_gen $tT $tv $sb $g $v $o $a $pf _)
            end
      | None => ()
      end
  | [ |- _ ] => ()
  end.

Ltac2 tele_hyp (id : ident) : unit :=
  let hy := Control.hyp id in
  lazy_match! Constr.type hy with
  | @thas ?tT ?tv ?sb ?g ?v ?a =>
      match look_one tT tv sb g v with
      | Some (b, pf) =>
          let replace q :=
            let id' := Fresh.in_goal id in
            Std.assert (Std.AssertValue id' q);
            Std.clear [id]; Std.rename [(id', id)] in
          let (ef, _) := Names.split_app (b.(b_end)) in
          let (_, va) := Names.split_app (b.(b_val)) in
          if Constr.equal ef constr:(TSome) then
            let bb := Array.get va 1 in replace '(@tvat_of_thas $tT $tv $sb $g $v $bb $a $pf $hy)
          else if Constr.equal ef constr:(TNone) then exact (False_ind _ (@tvat_of_thas_none $tT $tv $sb $g $v $a $pf $hy))
          else
            match (b.(b_ws), b.(b_stuck)) with
            | ([], Some (g', w)) => replace '(@tvat_of_thas_eq $tT $tv $sb $g $g' $v $w $a $pf $hy)
            | _ => let o := b.(b_val) in replace '(@tvat_of_thas_gen $tT $tv $sb $g $v $o $a $pf $hy)
            end
      | None => ()
      end
  | _ => ()
  end.

#[global] Ltac2 Set SingleNames.names_pre_hook as prev := fun () => prev (); Control.enter (fun () => tele_goal (); Control.enter tele_pass).
#[global] Ltac2 Set SingleNames.names_hyp_hook as prev := fun id => prev id; Control.enter (fun () => tele_hyp id).

(** *** Relation goals on telescopes

    [trel] as a kind of relation for [names] ([SingleNames.relk]): split
    over [tcons] ([trel_cons_entry]), and the judgement's kit ([TKit])
    for the identity, binders and weakenings. *)
Ltac2 trel_kind () : SingleNames.relk := {
  SingleNames.r_rel := constr:(@trel); SingleNames.r_n := 7; SingleNames.r_p := 3;
  SingleNames.r_cons := constr:(@tcons); SingleNames.r_skip := constr:(@tskip); SingleNames.r_empty := constr:(@tempty);
  SingleNames.r_split := (fun () => apply trel_cons_entry);
  SingleNames.r_skip_split := (fun () => apply trel_skip_intro);
  SingleNames.r_nil := (fun () => apply trel_empty);
  SingleNames.r_kit := (fun a => let (tT, tv, sb, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
                                 '(@TKit $tT $tv $sb $p));
  SingleNames.r_key := (fun a => Array.get a (3));
  SingleNames.r_eq := (fun a t' => let (tT, tv, sb, p, sg, g, d) :=
                         (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3, Array.get a 4, Array.get a 5, Array.get a 6) in
                       '(@trel_eq $tT $tv $sb $p $sg $t' $g $d _ _));
  SingleNames.r_wk := (fun a kt => let (tT, tv, sb, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
                                   '(@trel_wk_kit $tT $tv $sb $p $kt));
  SingleNames.r_wk_id := (fun a kt => let (tT, tv, sb, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
                                      '(@trel_wk_id_kit $tT $tv $sb $p $kt));
  SingleNames.r_wk_skip := (fun a kt => let (tT, tv, sb, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
                                        '(@trel_wk_skip_kit $tT $tv $sb $p $kt));
  SingleNames.r_wk_skip_id := (fun a kt => let (tT, tv, sb, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
                                           '(@trel_wk_skip_id_kit $tT $tv $sb $p $kt));
  SingleNames.r_id := (fun a kt => let (tT, tv, sb, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
                                   '(@trel_id_kit $tT $tv $sb $p $kt _));
  SingleNames.r_lift := (fun a kt => let (tT, tv, sb, p) := (Array.get a 0, Array.get a 1, Array.get a 2, Array.get a 3) in
                                     '(@trel_lift_kit $tT $tv $sb $p $kt));
  SingleNames.r_lift_eq := (fun sg aa bb => '($bb = subst $sg $aa));
  SingleNames.r_noid := (fun () => apply trel_id);
  SingleNames.r_evar := (fun p kt => '(@tkit_var _ _ _ $p $kt _ _ _ _))
}.

#[global] Ltac2 Set SingleNames.rel_kinds as prev := fun () => trel_kind () :: prev ().
