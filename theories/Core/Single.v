(** * Sorts by one vector of scopes; a substitution acts on one sort

    A substitution [sub sig F g K L] acts on the sort [g] (its active
    sort, an index of its type).  Every other sort is passive (unchanged)
    or shifted (its variables moved out over the binders between its
    base [B] and [M], for weakening in the same pass).  It carries one part: what sort [g]'s variables
    become, terms of [g]'s family. *)
From Stdlib Require Import List StrictProp Arith Lia.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".
Import ListNotations.

Set Primitive Projections.
Record both (A B : Type) : Type := pair { first : A; second : B }.
Unset Primitive Projections.
Arguments pair {A B} first second.
Arguments first {A B} _.
Arguments second {A B} _.

(** ** Scopes, in sort order *)
Fixpoint vec (n : nat) : Type := match n with 0 => unit | S n => both nat (vec n) end.

Fixpoint get (n p : nat) : vec n -> nat :=
  match n with 0 => fun _ => 0 | S n => fun v => match p with 0 => first v | S p => get n p (second v) end end.

Fixpoint upd (n p k : nat) : vec n -> vec n :=
  match n with
  | 0 => fun v => v
  | S n => fun v => match p with 0 => pair k (second v) | S p => pair (first v) (upd n p k (second v)) end
  end.

Fixpoint arity (n : nat) : Type := match n with 0 => Type | S n => nat -> arity n end.

(** A type by [k] scopes as one by [m]: the same when [k = m]. *)
Fixpoint ar_pad (m : nat) (T : Type) : arity m := match m with 0 => T | S m => fun _ => ar_pad m T end.

Fixpoint ar_zero (k : nat) : arity k -> Type := match k with 0 => fun F => F | S k => fun F => ar_zero k (F 0) end.

Fixpoint arity_conv (k m : nat) {struct k} : arity k -> arity m :=
  match k as k0, m as m0 return arity k0 -> arity m0 with
  | 0, m => fun F => ar_pad m F
  | S k, 0 => fun F => ar_zero k (F 0)
  | S k, S m => fun F x => arity_conv k m (F x)
  end.

Fixpoint uncurry (n : nat) : arity n -> vec n -> Type :=
  match n with 0 => fun F _ => F | S n => fun F v => uncurry n (F (first v)) (second v) end.

Definition fam_at {n} (K : vec n) (F : arity n) : Type := uncurry n F K.
Notation "F @ K" := (fam_at K F) (at level 11, K at level 10, no associativity).

(** ** Masks: which of the sorts a family has *)
Definition hd (s : list bool) : bool := match s with [] => false | b :: _ => b end.
Definition tl (s : list bool) : list bool := match s with [] => [] | _ :: s => s end.

Fixpoint nthb (p : nat) (s : list bool) : bool := match p with 0 => hd s | S p => nthb p (tl s) end.

Fixpoint cnt (s : list bool) (n : nat) : nat :=
  match n with 0 => 0 | S n => if hd s then S (cnt (tl s) n) else cnt (tl s) n end.

Fixpoint restr (s : list bool) (n : nat) : vec n -> vec (cnt s n) :=
  match n with
  | 0 => fun v => v
  | S n => fun v =>
      match hd s as b return vec (if b then S (cnt (tl s) n) else cnt (tl s) n) with
      | true => pair (first v) (restr (tl s) n (second v))
      | false => restr (tl s) n (second v)
      end
  end.

(** [t]'s sorts among [s]'s (when [t]'s are among [s]'s). *)
Fixpoint rel (s t : list bool) (n : nat) : list bool :=
  match n with
  | 0 => []
  | S n => if hd s then hd t :: rel (tl s) (tl t) n else rel (tl s) (tl t) n
  end.

(** A family's scopes narrowed to those of a family inside it. *)
Fixpoint rrestr (t u : list bool) (n : nat) : vec (cnt t n) -> vec (cnt u n) :=
  match n with
  | 0 => fun v => v
  | S n =>
      match hd t as b return vec (if b then S (cnt (tl t) n) else cnt (tl t) n) -> vec (if hd u then S (cnt (tl u) n) else cnt (tl u) n) with
      | true => fun v =>
          match hd u as c return vec (if c then S (cnt (tl u) n) else cnt (tl u) n) with
          | true => pair (first v) (rrestr (tl t) (tl u) n (second v))
          | false => rrestr (tl t) (tl u) n (second v)
          end
      | false => fun v =>
          match hd u as c return vec (if c then S (cnt (tl u) n) else cnt (tl u) n) with
          | true => pair 0 (rrestr (tl t) (tl u) n v)
          | false => rrestr (tl t) (tl u) n v
          end
      end
  end.

Fixpoint subset (t s : list bool) (n : nat) : bool :=
  match n with 0 => true | S n => (implb (hd t) (hd s) && subset (tl t) (tl s) n)%bool end.

(** ** Modes: what a step does to each sort *)
Inductive mode : Type := Act | Pas | Shf.

Definition isact (m : mode) : bool := match m with Act => true | _ => false end.

Definition hdm (s : list mode) : mode := match s with [] => Pas | m :: _ => m end.
Definition tlm (s : list mode) : list mode := match s with [] => [] | _ :: s => s end.

Fixpoint nthm (p : nat) (s : list mode) : mode := match p with 0 => hdm s | S p => nthm p (tlm s) end.

(** The modes of the sorts a mask keeps. *)
Fixpoint restrM (s : list bool) (n : nat) (S0 : list mode) : list mode :=
  match n with
  | 0 => []
  | S n => if hd s then hdm S0 :: restrM (tl s) n (tlm S0) else restrM (tl s) n (tlm S0)
  end.

(** No sort but [g] (of the first [n]) is active. *)
Fixpoint noact (S0 : list mode) (n : nat) : bool :=
  match n with 0 => true | S n => (negb (isact (hdm S0)) && noact (tlm S0) n)%bool end.

Fixpoint only (g : nat) (S0 : list mode) (n : nat) {struct n} : bool :=
  match n with
  | 0 => true
  | S n => match g with 0 => noact (tlm S0) n | S g => (negb (isact (hdm S0)) && only g (tlm S0) n)%bool end
  end.

(** ** Shifting a variable out over [c] more binders, at depth [dd] *)
Definition shc (c dd : nat) (w : rvar) : rvar :=
  match v_label w with
  | None => if Nat.ltb (v_index w) dd then w else mk_rvar None (c + v_index w)
  | Some _ => w
  end.

Lemma shc_wf c G dd w : wf_var (dd + G) w = true -> wf_var (dd + (c + G)) (shc c dd w) = true.
Proof.
  destruct w as [[x|] j]; unfold shc, wf_var; cbn [v_label v_index]; [reflexivity|].
  intros Hj; apply Nat.ltb_lt in Hj.
  destruct (Nat.ltb_spec j dd); cbn [v_label v_index]; apply Nat.ltb_lt; lia.
Qed.

(** Along a step from [B] to [M] ([B <= M]): out over [M - B] binders. *)
Lemma shf_wf {B M K L} (e : ext B M K L) (H : Is_true_s (Nat.leb B M)) w :
  wf_var K w = true -> wf_var L (shc (M - B) (ext_depth e) w) = true.
Proof.
  pose proof (ext_depth_K e) as HK; pose proof (ext_depth_L e) as HL.
  apply Is_true_s_elim, Nat.leb_le in H.
  generalize (ext_depth e) HK HL; intros d -> ->.
  replace (d + M) with (d + (M - B + B)) by lia; apply shc_wf.
Qed.

Definition shf_var {B M K L} (e : ext B M K L) (H : Is_true_s (Nat.leb B M)) (v : var K) : var L :=
  mk_var (shc (M - B) (ext_depth e) (var_raw v)) (Is_true_s_intro (shf_wf e H _ (Is_true_s_elim (var_ok v)))).

(** ** A step: each sort's binders gone under *)
Inductive sc : mode -> nat -> nat -> nat -> nat -> Type :=
| act {B M K L} (e : ext B M K L) : sc Act B M K L
| pas {B M K} (e : ext B B K K) : sc Pas B M K K
| shf {B M K L} (e : ext B M K L) (H : Is_true_s (Nat.leb B M)) : sc Shf B M K L.

Fixpoint dsc (S0 : list mode) (n : nat) : vec n -> vec n -> vec n -> vec n -> Type :=
  match n with
  | 0 => fun _ _ _ _ => unit
  | S n => fun B M K L => both (sc (hdm S0) (first B) (first M) (first K) (first L)) (dsc (tlm S0) n (second B) (second M) (second K) (second L))
  end.

Definition sc_under {m B M K L} (c : sc m B M K L) : sc m B M (S K) (S L) :=
  match c with act e => act (ext_under e) | pas e => pas (ext_under e) | shf e H => shf (ext_under e) H end.

Fixpoint under (S0 : list mode) (n t : nat) : forall {B M K L}, dsc S0 n B M K L ->
    dsc S0 n B M (upd n t (S (get n t K)) K) (upd n t (S (get n t L)) L) :=
  match n with
  | 0 => fun _ _ _ _ x => x
  | S n => fun B M K L x =>
      match t with
      | 0 => pair (sc_under (first x)) (second x)
      | S t => pair (first x) (under (tlm S0) n t (second x))
      end
  end.

(** Whether every sort of a step is passive: then a family goes unchanged. *)
Definition cstep {m md B0 M0 K0 L0} {K L : vec m} (c : sc md B0 M0 K0 L0)
    (r : option (forall P' : arity m, P' @ K -> P' @ L)) : option (forall P : arity (S m), (P K0) @ K -> (P L0) @ L) :=
  match c in sc md1 B1 M1 K1 L1 return option (forall P : arity (S m), (P K1) @ K -> (P L1) @ L) with
  | pas _ => match r with Some c => Some (fun P p => c (P _) p) | None => None end
  | _ => None
  end.

Fixpoint cut (n : nat) : forall {S0 B M K L}, dsc S0 n B M K L -> option (forall P : arity n, P @ K -> P @ L) :=
  match n with
  | 0 => fun _ _ _ _ _ _ => Some (fun P p => p)
  | S n => fun S0 B M K L x => cstep (first x) (cut n (second x))
  end.

(** A family's step narrowed to the sorts of a family inside it ([u]'s
    among [t]'s). *)
Fixpoint nar (n : nat) (t u : list bool) (S0 : list mode) (B M : vec n) {struct n} :
  forall (K L : vec (cnt t n)), Is_true_s (subset u t n) ->
  dsc (restrM t n S0) (cnt t n) (restr t n B) (restr t n M) K L ->
  dsc (restrM u n S0) (cnt u n) (restr u n B) (restr u n M) (rrestr t u n K) (rrestr t u n L).
Proof.
  destruct n as [|n]; intros K L H x.
  - exact tt.
  - cbn [cnt restr rrestr restrM subset dsc hd first second] in *.
    revert K L H x; destruct (hd t), (hd u); intros K L H x; cbn [implb andb hd hdm tlm first second] in *.
    + exact (pair (first x) (nar n (tl t) (tl u) (tlm S0) (second B) (second M) (second K) (second L) H (second x))).
    + exact (nar n (tl t) (tl u) (tlm S0) (second B) (second M) (second K) (second L) H (second x)).
    + destruct H.
    + exact (nar n (tl t) (tl u) (tlm S0) (second B) (second M) K L H x).
Defined.

(** One sort's entry: active, or a renaming of its variables (unchanged
    or shifted). *)
Inductive choice (A : SProp) (K L : nat) : Type := is_act (a : A) | is_ren (r : var K -> var L).
Arguments is_act {A K L} a.
Arguments is_ren {A K L} r.

Definition csel {md B0 M0 K0 L0} (c : sc md B0 M0 K0 L0) : choice (Is_true_s (isact md)) K0 L0 :=
  match c in sc md1 B1 M1 K1 L1 return choice (Is_true_s (isact md1)) K1 L1 with
  | act _ => is_act stt
  | pas _ => is_ren (fun v => v)
  | shf e H => is_ren (shf_var e H)
  end.

Fixpoint dsel (n i : nat) : forall {S0 B M K L}, dsc S0 n B M K L ->
    choice (Is_true_s (isact (nthm i S0))) (get n i K) (get n i L) :=
  match n with
  | 0 => fun _ _ _ _ _ _ => is_ren (fun v => v)
  | S n => fun S0 B M K L x =>
      match i with
      | 0 => csel (first x)
      | S i => dsel n i (second x)
      end
  end.

(** The mask of the sorts numbered in [idx], among [n] from [k]. *)
Fixpoint mask_from (k n : nat) (idx : list nat) : list bool :=
  match n with 0 => [] | S n => existsb (Nat.eqb k) idx :: mask_from (S k) n idx end.

Lemma mask_from_len k m idx : Is_true_s (Nat.leb (length (mask_from k m idx)) m).
Proof.
  apply Is_true_s_intro, Nat.leb_le; revert k; induction m as [|m IH]; intros k; [reflexivity|].
  cbn [mask_from length]; specialize (IH (S k)); lia.
Qed.

(** The number of the [i]th sort a mask keeps. *)
Fixpoint glob (s : list bool) (i : nat) : nat :=
  match s with
  | [] => 0
  | b :: s => if b then match i with 0 => 0 | S i => S (glob s i) end else S (glob s i)
  end.

(** Sort numbers equal by [Nat.eqb], the equality computing to [eq_refl]. *)
Fixpoint eqb_eq (g o : nat) : Is_true_s (Nat.eqb g o) -> g = o :=
  match g, o return Is_true_s (Nat.eqb g o) -> g = o with
  | 0, 0 => fun _ => eq_refl
  | S g, S o => fun H => f_equal S (eqb_eq g o H)
  | 0, S _ => fun H => match H with end
  | S _, 0 => fun H => match H with end
  end.

(** A sort active in a family's step is active among all the sorts. *)
Lemma restrM_act n s S0 o :
  isact (nthm (cnt s o) (restrM s n S0)) = true -> nthb o s = true -> o < n /\ isact (nthm o S0) = true.
Proof.
  revert s S0 o; induction n as [|n IH]; intros s S0 o Ha Hb.
  - exfalso; revert Ha; cbn [restrM]; generalize (cnt s o); intros p; induction p; [discriminate|exact IHp].
  - destruct o as [|o]; cbn [cnt nthb restrM] in *.
    + rewrite Hb in Ha; cbn in Ha; split; [lia|exact Ha].
    + destruct (hd s); cbn [nthm tlm] in Ha; destruct (IH (tl s) (tlm S0) o Ha Hb); split; [lia| |lia|]; assumption.
Qed.

Lemma noact_spec S0 n o : noact S0 n = true -> o < n -> isact (nthm o S0) = false.
Proof.
  revert S0 o; induction n as [|n IH]; intros S0 o H Ho; [lia|].
  cbn [noact] in H; apply andb_prop in H as [H1 H2].
  destruct o as [|o]; cbn [nthm]; [destruct (isact (hdm S0)); [discriminate|reflexivity]|apply IH; [exact H2|lia]].
Qed.

Lemma only_spec g S0 n o : only g S0 n = true -> o < n -> isact (nthm o S0) = true -> g = o.
Proof.
  revert g S0 o; induction n as [|n IH]; intros g S0 o H Ho Ha; [lia|].
  destruct g as [|g], o as [|o]; cbn [only nthm] in *; try reflexivity.
  - rewrite (noact_spec _ n o H) in Ha; [discriminate|lia].
  - apply andb_prop in H as [H1 _]; rewrite Ha in H1; discriminate.
  - apply andb_prop in H as [_ H2]; f_equal; apply (IH g (tlm S0) o H2); [lia|exact Ha].
Qed.

(** ** The syntax: each sort's family, by the sorts it has *)
(** A family of a syntax of [n] sorts: the sorts it has, by their
    numbers in increasing order ([Fam [0; 1] tm]: [tm]'s scopes are sort
    [0]'s then sort [1]'s), and its type at their scopes.  Its type is by
    the numbers alone, so that it is checked without [n]. *)
Record fam (n : nat) : Type := Fam { f_idx : list nat; f_ar : arity (length f_idx) }.
Arguments Fam {n} f_idx f_ar.
Arguments f_idx {n} _.
Arguments f_ar {n} _.

(** A family of a syntax, as a term mentions it: sort [i]'s own, [Own i],
    or another, [Ext F].  A sort's family is never written out in a
    term: what [cbn] leaves is [Own i], not the family it reduces to
    (whose literal the kernel would type at each copy). *)
Inductive fref (n : nat) : Type := Own (i : nat) | Ext (F : fam n).
Arguments Own {n} i.
Arguments Ext {n} F.

Section Syn.
Context {n : nat}.
Local Notation fam := (fam n).


(** Its mask: which of the sorts it has, no more than the sorts.  [F]
    is taken apart first, so that the mask is computed from the indices
    written out (with [f_idx F], [cbn] would reduce [F] again at each
    sort). *)
Definition f_mask (F : fam) : list bool := match F with Fam idx _ => mask_from 0 n idx end.

(** Its type at the scopes of the sorts of its mask. *)
Definition f_fam (F : fam) : arity (cnt (f_mask F) n) :=
  match F as F0 return arity (cnt (f_mask F0) n) with Fam idx ar => arity_conv _ _ ar end.

Lemma f_len (F : fam) : Is_true_s (Nat.leb (length (f_mask F)) n).
Proof. destruct F as [idx ar]; exact (mask_from_len 0 n idx). Qed.

(** A family's step: the step of all the sorts, restricted to its own. *)
Definition kdesc (t : list bool) (S0 : list mode) (B M : vec n) (K L : vec (cnt t n)) : Type :=
  dsc (restrM t n S0) (cnt t n) (restr t n B) (restr t n M) K L.

Definition const_ar (m : nat) : arity m := arity_conv 0 m unit.

Definition dfam : fam := Fam [] unit.

(** Sort [g]'s family. *)
Fixpoint fnth (sig : list fam) (g : nat) : fam :=
  match sig with [] => dfam | s :: sig => match g with 0 => s | S g => fnth sig g end end.

(** The family a reference is to. *)
Definition rfam (sig : list fam) (r : fref n) : fam := match r with Own i => fnth sig i | Ext F => F end.

(** What sort [g]'s variables become: terms of its family, at every
    descent. *)
Definition part (sig : list fam) (g : nat) (S0 : list mode) (B M : vec n) : Type :=
  forall K L, kdesc (f_mask (fnth sig g)) S0 B M K L -> var (get _ (cnt (f_mask (fnth sig g)) g) K) -> f_fam (fnth sig g) @ L.

(** ** Substitutions

    From scopes [K] to [L] of a family with the sorts [t] (its mask),
    acting on sort [g]: the modes, the sort [g]'s part, and the binders
    gone under.  Keyed on the mask, not the family: families with the
    same sorts (mutually inductive ones) share their substitutions.
    [sub sig i] is sort [i]'s family's. *)
Set Primitive Projections.
Record subm (sig : list fam) (t : list bool) (g : nat) (K L : vec (cnt t n)) : Type := mksub {
  sS : list mode; sB : vec n; sM : vec n; sp : part sig g sS sB sM;
  sx : kdesc t sS sB sM K L; sok : Is_true_s (only g sS n) }.
Unset Primitive Projections.
Arguments mksub {sig t g K L} sS sB sM sp sx sok.
Arguments sS {sig t g K L} _.
Arguments sB {sig t g K L} _.
Arguments sM {sig t g K L} _.
Arguments sp {sig t g K L} _.
Arguments sx {sig t g K L} _.
Arguments sok {sig t g K L} _.

Local Notation subr sig r := (subm sig (f_mask (rfam sig r))).
Local Notation sub sig i := (subm sig (f_mask (rfam sig (Own i)))).

(** The scopes under a binder of sort [i]: a constant, so that [K] is
    written once (nested [up]s would otherwise write it [2^k] times). *)
Definition upv {m} (i : nat) (K : vec m) : vec m := upd m i (S (get m i K)) K.

(** Under a binder of sort [i] (numbered among the family's sorts). *)
Definition up {sig t g K L} (i : nat) (f : subm sig t g K L) : subm sig t g (upv i K) (upv i L) :=
  mksub (sS f) (sB f) (sM f) (sp f) (under _ _ i (sx f)) (sok f).

Lemma act_eqb {o g S0 s} : Is_true_s (only g S0 n) -> Is_true_s (nthb o s) ->
  Is_true_s (isact (nthm (cnt s o) (restrM s n S0))) -> Is_true_s (Nat.eqb g o).
Proof.
  intros H1 H2 H3; apply Is_true_s_elim in H1, H2, H3; apply Is_true_s_intro, Nat.eqb_eq.
  destruct (restrM_act _ _ _ _ H3 H2) as [Ho Ha]. exact (only_spec _ _ _ _ H1 Ho Ha).
Qed.

(** A variable of sort [o], in [o]'s own family: the part's image if [o]
    is the active sort, else the variable renamed, by the constructor
    [c]. *)
Definition var_at {sig} (o : nat) {g K L} (f : sub sig o g K L)
    (Ho : Is_true_s (nthb o (f_mask (rfam sig (Own o)))))
    (c : forall K', var (get _ (cnt (f_mask (rfam sig (Own o))) o) K') -> f_fam (rfam sig (Own o)) @ K')
    (v : var (get _ (cnt (f_mask (rfam sig (Own o))) o) K)) : f_fam (rfam sig (Own o)) @ L :=
  match dsel _ (cnt (f_mask (rfam sig (Own o))) o) (sx f) with
  | is_ren r => c L (r v)
  | is_act H =>
      (match eqb_eq g o (act_eqb (sok f) Ho H) in _ = o' return part sig o' (sS f) (sB f) (sM f) with eq_refl => sp f end)
        K L (sx f) v
  end.

(** A family inside: its function along the step narrowed to its sorts,
    or the subterm unchanged when all of them are passive. *)
Definition narrow {sig} {t : list bool} {F' : fref n} {g K L} (f : subm sig t g K L) (H : Is_true_s (subset (f_mask (rfam sig F')) t n))
    : subr sig F' g (rrestr t (f_mask (rfam sig F')) n K) (rrestr t (f_mask (rfam sig F')) n L) :=
  mksub (sS f) (sB f) (sM f) (sp f) (nar n t (f_mask (rfam sig F')) (sS f) (sB f) (sM f) K L H (sx f)) (sok f).

Definition on_gen {sig} {t : list bool} {F' : fref n} {g K L} (f : subm sig t g K L)
    (kl : forall g' K' L', subr sig F' g' K' L' -> f_fam (rfam sig F') @ K' -> f_fam (rfam sig F') @ L')
    (A : f_fam (rfam sig F') @ rrestr t (f_mask (rfam sig F')) n K) (H : Is_true_s (subset (f_mask (rfam sig F')) t n))
    : f_fam (rfam sig F') @ rrestr t (f_mask (rfam sig F')) n L :=
  match cut _ (nar n t (f_mask (rfam sig F')) (sS f) (sB f) (sM f) K L H (sx f)) with
  | Some c => c (f_fam (rfam sig F')) A
  | None => kl g _ _ (narrow f H) A
  end.

End Syn.

Arguments f_mask {n} _.
Arguments f_fam {n} _.
Arguments f_len {n} _.
Arguments rfam {n} sig r.

(** A syntax over [n] sorts: its families, each sort's own first, in
    the sorts' order. *)
Definition syntax (n : nat) : Type := list (fam n).
Arguments dfam {n}.
Arguments subm {n} sig t g K L.
Arguments mksub {n sig t g K L} sS sB sM sp sx sok.
Arguments sS {n sig t g K L} _.
Arguments sB {n sig t g K L} _.
Arguments sM {n sig t g K L} _.
Arguments sp {n sig t g K L} _.
Arguments sx {n sig t g K L} _.
Arguments sok {n sig t g K L} _.

(** The substitutions of [sig]'s [i]th family's terms (those of its
    mask), of a family [F] no sort's own, and of the family a reference
    [r] is to.  [F]'s too are by reference, so that [on f kl A] reads
    the reference off [kl]'s type: from [f_mask F] alone, it could
    not. *)
Notation sub sig i := (subm sig (f_mask (rfam sig (Own i)))).
Notation subf sig F := (subm sig (f_mask (rfam sig (Ext F)))).
Notation subr sig r := (subm sig (f_mask (rfam sig r))).

Arguments var_at {n sig o g K L} f {Ho c} v.
Arguments narrow {n sig t F'} & {g K L} f {H}.
Arguments on_gen {n sig t F' g K L} f kl A H.
Notation on f kl A := (on_gen f kl A stt).

(** The variable's sort, [i]th among the family's, among all the sorts. *)
Definition glob_of_sub {n sig t g K L} (i : nat) (f : @subm n sig t g K L) : nat := glob t i.

(** The variable case: [i] is the variable's sort among the family's.
    Its number among all the sorts is computed as the function is
    elaborated, so that the function holds a numeral: computing it at
    each variable instead, from [f], would cost reduction ([cbn]) the
    size of the substitution there. *)
Notation at_var i f c v :=
  ltac2:(Control.refine (fun () =>
    let ff := Constr.pretype f in
    let ii := Constr.pretype i in
    let o := Std.eval_vm None constr:(glob_of_sub $ii $ff) in
    open_constr:(@var_at _ _ $o _ _ _ $ff stt (fun _ w => $preterm:c w) $preterm:v))) (only parsing).
