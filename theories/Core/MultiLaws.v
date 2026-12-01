(** * The laws of the Kleisli functions on [sub] *)
From Stdlib Require Import List StrictProp Lia Eqdep_dec PeanoNat.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax.
From ShiftedNames.Core Require Import Multi.
Import ListNotations.

(** ** What a step's entries say *)

Lemma csel_spec {b B0 M0 K0 L0} (c : sc b B0 M0 K0 L0) :
  match csel c with
  | is_act _ => b = true
  | is_pas co => b = false /\ forall v : var K0, var_raw (co var v) = var_raw v
  end.
Proof. destruct c; cbn; auto. Qed.

Lemma dsel_spec n : forall i S0 B M K L (x : dsc S0 n B M K L), i < n ->
  match dsel n i x with
  | is_act _ => nthb i S0 = true
  | is_pas co => nthb i S0 = false /\ forall v, var_raw (co var v) = var_raw v
  end.
Proof.
  induction n as [|n IH]; intros i S0 B M K L x Hi; [lia|].
  destruct i as [|i]; cbn [dsel nthb].
  - exact (csel_spec (first x)).
  - apply IH; lia.
Qed.

(** One entry's step of [cut]. *)
Lemma cstep_some {m b B0 M0 K0 L0} {K L : vec m} (c : sc b B0 M0 K0 L0) (r : option (forall P' : arity m, P' @ K -> P' @ L)) c' : cstep c r = Some c' ->
  exists c0, r = Some c0 /\ exists E0 : K0 = L0, forall P p, c' P p = eq_rect K0 (fun k => (P k) @ L) (c0 (P K0) p) L0 E0.
Proof.
  destruct c; cbn; [discriminate|]. destruct r as [c0|]; [|discriminate].
  intros H; injection H as <-. exists c0; split; [reflexivity|]. exists eq_refl; reflexivity.
Qed.

Lemma cstep_none {m b B0 M0 K0 L0} {K L : vec m} (c : sc b B0 M0 K0 L0) (r : option (forall P' : arity m, P' @ K -> P' @ L)) :
  cstep c r = None <-> b = true \/ r = None.
Proof. destruct c; cbn; [split; auto|]. destruct r; split; intros H; try discriminate; auto; destruct H; discriminate. Qed.

(** No entry active: the step's scopes are the same on both sides, and the
    coercion is along that. *)
Lemma cut_rew n : forall S0 B M K L (x : dsc S0 n B M K L) c, cut n x = Some c ->
  exists E : K = L, forall P p, c P p = eq_rect K (fun V => P @ V) p L E.
Proof.
  induction n as [|n IH]; intros S0 B M K L x c Hc.
  - destruct K, L. cbn in Hc. injection Hc as <-. exists eq_refl; reflexivity.
  - destruct K as [k K], L as [l L], x as [c0 x]; cbn [cut first second] in Hc |- *.
    destruct (cstep_some c0 _ _ Hc) as (c1 & E1 & E0 & HE0).
    destruct (IH _ _ _ _ _ x c1 E1) as [E HE].
    cbn [first second] in *. subst l L. exists eq_refl; intros P p. rewrite HE0, HE; reflexivity.
Qed.

Lemma cut_none n : forall S0 B M K L (x : dsc S0 n B M K L), cut n x = None <-> exists i, i < n /\ nthb i S0 = true.
Proof.
  induction n as [|n IH]; intros S0 B M K L x.
  - cbn; split; [discriminate|intros (i & Hi & _); lia].
  - change (cut (S n) x) with (cstep (first x) (cut n (second x))).
    rewrite (cstep_none (first x) (cut n (second x))), (IH (tl S0) _ _ _ _ (second x)).
    split.
    + intros [Hh|(i & Hi & Ht)]; [exists 0; split; [lia|exact Hh]|exists (S i); split; [lia|exact Ht]].
    + intros ([|i] & Hi & Ht); [left; exact Ht|right; exists i; split; [lia|exact Ht]].
Qed.

(** Equal scopes: a coercion along an equality of a vector with itself is
    the identity. *)
Fixpoint vec_eq_dec (n : nat) : forall x y : vec n, {x = y} + {x <> y}.
Proof.
  destruct n as [|n]; intros x y.
  - left; destruct x, y; reflexivity.
  - destruct x as [a x], y as [b y]. destruct (Nat.eq_dec a b) as [<-|Hab]; [|right; intros H; apply Hab; exact (f_equal first H)].
    destruct (vec_eq_dec n x y) as [<-|Hxy]; [left; reflexivity|right; intros H; apply Hxy; exact (f_equal second H)].
Defined.

Lemma rew_self {n} (P : vec n -> Type) (x : vec n) (E : x = x) (p : P x) : eq_rect x P p x E = p.
Proof. rewrite (UIP_dec (vec_eq_dec n) E eq_refl); reflexivity. Qed.

Lemma rew_trans {n} (P : vec n -> Type) {x y z : vec n} (E1 : x = y) (E2 : y = z) (E3 : x = z) (p : P x) :
  eq_rect y P (eq_rect x P p y E1) z E2 = eq_rect x P p z E3.
Proof. destruct E1, E2. rewrite (UIP_dec (vec_eq_dec n) E3 eq_refl); reflexivity. Qed.

(** A local bit is a global one. *)
Lemma restrS_bit t n : forall S0 i, i < cnt t n -> exists j, j < n /\ nthb j t = true /\ nthb i (restrS t n S0) = nthb j S0.
Proof.
  revert t; induction n as [|n IH]; intros t S0 i Hi; cbn in Hi |- *; [lia|].
  destruct (hd t) eqn:Ht.
  - destruct i as [|i].
    + exists 0; split; [lia|]; split; [exact Ht|reflexivity].
    + destruct (IH (tl t) (tl S0) i ltac:(lia)) as (j & Hj & Hjt & E). exists (S j); split; [lia|]; split; [exact Hjt|exact E].
  - destruct (IH (tl t) (tl S0) i Hi) as (j & Hj & Hjt & E). exists (S j); split; [lia|]; split; [exact Hjt|exact E].
Qed.

Lemma nthb_nil i : nthb i [] = false.
Proof. induction i; [reflexivity|exact IHi]. Qed.

Lemma restrS_or t n : forall Sh S1 S2, (forall j, nthb j Sh = orb (nthb j S1) (nthb j S2)) ->
  forall i, nthb i (restrS t n Sh) = orb (nthb i (restrS t n S1)) (nthb i (restrS t n S2)).
Proof.
  revert t; induction n as [|n IH]; intros t Sh S1 S2 H i; cbn [restrS]; [rewrite !nthb_nil; reflexivity|].
  assert (Ht : forall j, nthb j (tl Sh) = orb (nthb j (tl S1)) (nthb j (tl S2))) by (intros j; exact (H (S j))).
  destruct (hd t); [destruct i as [|i]; [exact (H 0)|exact (IH _ _ _ _ Ht i)]|exact (IH _ _ _ _ Ht i)].
Qed.

(** ** The laws *)
Section KLaws.
Context {n : nat} (sig : list (fam n)).

Definition klt (F : fam n) : Type := forall K L, sub sig F K L -> f_fam F @ K -> f_fam F @ L.

Fixpoint klts (l : list (fam n)) : Type := match l with [] => unit | F :: l => both (klt F) (klts l) end.

(** [h]'s part for sort [o] (family [F]): [f]'s, then [g] by [F]'s
    function [k]; [g]'s where [f] leaves the sort alone. *)
Definition partcomp (F : fam n) (o : nat) (k : klt F) {S1 B1 M1 S2 B2 M2 Sh Bh Mh} (pgall : morph sig S2 B2 M2)
    (pf : part F o S1 B1 M1 (lbit F o S1)) (pg : part F o S2 B2 M2 (lbit F o S2)) (ph : part F o Sh Bh Mh (lbit F o Sh)) : Prop :=
  forall Hh K' Lm' L' (xh : kdesc (f_mask F) Sh Bh Mh K' L') (xf : kdesc (f_mask F) S1 B1 M1 K' Lm')
         (xg : kdesc (f_mask F) S2 B2 M2 Lm' L') (v : var (get _ (cnt (f_mask F) o) K')),
  match dsel _ (cnt (f_mask F) o) xf with
  | is_act Hf => ph Hh K' L' xh v = k Lm' L' (mksub S2 B2 M2 pgall xg) (pf Hf K' Lm' xf v)
  | is_pas co => forall Hg, ph Hh K' L' xh v = pg Hg Lm' L' xg (co var v)
  end.

Fixpoint mcomp (l : list (fam n)) (o : nat) {S1 B1 M1 S2 B2 M2 Sh Bh Mh} (pgall : morph sig S2 B2 M2) :
    klts l -> morphs l o S1 B1 M1 -> morphs l o S2 B2 M2 -> morphs l o Sh Bh Mh -> Prop :=
  match l with
  | [] => fun _ _ _ _ => True
  | F :: l => fun ks pf pg ph =>
      partcomp F o (first ks) pgall (first pf) (first pg) (first ph) /\ mcomp l (S o) pgall (second ks) (second pf) (second pg) (second ph)
  end.

Context (ks : klts sig).

(** [h] is [f] then [g]. *)
Definition is_comp {F K Lm L} (f : sub sig F K Lm) (g : sub sig F Lm L) (h : sub sig F K L) : Prop :=
  (forall j, nthb j (sS h) = orb (nthb j (sS f)) (nthb j (sS g))) /\ mcomp sig 0 (sf g) ks (sf f) (sf g) (sf h).

(** [f] substitutes none of [F]'s sorts. *)
Definition inact {F K L} (f : sub sig F K L) : Prop :=
  forall j, j < n -> nthb j (f_mask F) = true -> nthb j (sS f) = false.

Record kl_laws (F : fam n) (k : klt F) : Prop := {
  kl_unit : forall K (f : sub sig F K K), inact f -> forall t, k K K f t = t;
  kl_comp : forall K Lm L (f : sub sig F K Lm) (g : sub sig F Lm L) (h : sub sig F K L),
    is_comp f g h -> forall t, k Lm L g (k K Lm f t) = k K L h t }.

(** No sort of the family active: no step entry active. *)
Lemma inact_cut {F K L} (f : sub sig F K L) : inact f -> exists c, cut _ (sx f) = Some c.
Proof.
  intros H. destruct (cut _ (sx f)) as [c|] eqn:E; [exists c; reflexivity|].
  apply cut_none in E as (i & Hi & Ht).
  destruct (restrS_bit (f_mask F) n (sS f) i Hi) as (j & Hj & Hjt & Ej).
  rewrite Ej, (H j Hj Hjt) in Ht; discriminate.
Qed.

Lemma cut_inact {F K L} (f : sub sig F K L) c : cut _ (sx f) = Some c -> inact f.
Proof.
  intros Hc j Hj Hjt. destruct (nthb j (sS f)) eqn:E; [exfalso|reflexivity].
  assert (Hn : cut _ (sx f) = None); [|congruence].
  apply cut_none. clear Hc.
  revert j Hj Hjt E. generalize (sS f). generalize (f_mask F). clear.
  induction n as [|m IH]; intros t S0 j Hj Hjt E; [lia|].
  destruct j as [|j]; cbn [cnt restrS nthb] in *.
  - rewrite Hjt. exists 0; split; [lia|exact E].
  - destruct (IH (tl t) (tl S0) j ltac:(lia) Hjt E) as (i & Hi & Hti).
    destruct (hd t); [exists (S i); split; [lia|exact Hti]|exists i; split; [exact Hi|exact Hti]].
Qed.

(** The unit law, between different scopes: along the coercion. *)
Lemma unit_het {F} {k : klt F} (H : kl_laws F k) {K L} (f : sub sig F K L) c :
  cut _ (sx f) = Some c -> forall t, k K L f t = c (f_fam F) t.
Proof.
  intros Hc t. pose proof (cut_inact f c Hc) as Hi.
  destruct (cut_rew _ _ _ _ _ _ (sx f) c Hc) as [E HE]. subst L.
  rewrite HE; cbn. exact (kl_unit _ _ H K f Hi t).
Qed.

(** [h] is active on a family's sorts exactly when [f] or [g] is. *)
Lemma inact_or {F K Lm L K' Lm' L'} (f : sub sig F K Lm) (g : sub sig F Lm L) (h : sub sig F K L)
    (f' : sub sig F K' Lm') (g' : sub sig F Lm' L') (h' : sub sig F K' L') :
  sS f' = sS f -> sS g' = sS g -> sS h' = sS h -> is_comp f g h -> (inact h' <-> inact f' /\ inact g').
Proof.
  intros E1 E2 E3 [Hb _]; unfold inact; rewrite E1, E2, E3.
  split.
  - intros H; split; intros j Hj Ht; specialize (H j Hj Ht); rewrite Hb in H; destruct (nthb j (sS f)), (nthb j (sS g)); try discriminate; reflexivity.
  - intros [H1 H2] j Hj Ht. rewrite Hb, (H1 j Hj Ht), (H2 j Hj Ht); reflexivity.
Qed.

Lemma subset_bit u t m : Is_true_s (subset u t m) -> forall j, j < m -> nthb j u = true -> nthb j t = true.
Proof.
  revert u t; induction m as [|m IH]; intros u t H j Hj Hu; [lia|].
  cbn [subset] in H. destruct j as [|j]; cbn [nthb] in *.
  - rewrite Hu in H. destruct (hd t); [reflexivity|destruct H].
  - destruct (implb (hd u) (hd t)); [exact (IH _ _ H j ltac:(lia) Hu)|destruct H].
Qed.

(** ** The variable case *)
Section AtVar.
Context {F : fam n} {o : nat}
  (c : forall K, var (get _ (cnt (f_mask F) o) K) -> f_fam F @ K) (Hi : cnt (f_mask F) o < cnt (f_mask F) n).

Lemma at_var_unit {K} (f : sub sig F K K) (H : inact f) (p : part F o (sS f) (sB f) (sM f) (lbit F o (sS f))) v :
  at_var_gen F o f p c v = c K v.
Proof.
  unfold at_var_gen.
  pose proof (dsel_spec _ (cnt (f_mask F) o) _ _ _ _ _ (sx f) Hi) as D.
  destruct (dsel _ _ (sx f)) as [Ha|co].
  - exfalso. destruct (restrS_bit (f_mask F) n (sS f) _ Hi) as (j & Hj & Hjt & Ej).
    rewrite Ej, (H j Hj Hjt) in D; discriminate.
  - f_equal; apply var_eq; exact (proj2 D v).
Qed.

Lemma at_var_comp (k : klt F) {K Lm L} (f : sub sig F K Lm) (g : sub sig F Lm L) (h : sub sig F K L) (Hc : is_comp f g h)
    (pf : part F o (sS f) (sB f) (sM f) (lbit F o (sS f))) (pg : part F o (sS g) (sB g) (sM g) (lbit F o (sS g)))
    (ph : part F o (sS h) (sB h) (sM h) (lbit F o (sS h)))
    (Hpc : partcomp F o k (sf g) pf pg ph)
    (Hk : forall v, k Lm L g (c Lm v) = at_var_gen F o g pg c v) v :
  k Lm L g (at_var_gen F o f pf c v) = at_var_gen F o h ph c v.
Proof.
  pose proof (restrS_or (f_mask F) n _ _ _ (proj1 Hc) (cnt (f_mask F) o)) as Hb.
  unfold at_var_gen at 1 2.
  pose proof (dsel_spec _ (cnt (f_mask F) o) _ _ _ _ _ (sx f) Hi) as Df.
  pose proof (dsel_spec _ (cnt (f_mask F) o) _ _ _ _ _ (sx h) Hi) as Dh.
  pose proof (dsel_spec _ (cnt (f_mask F) o) _ _ _ _ _ (sx g) Hi) as Dg.
  destruct (dsel _ _ (sx h)) as [Hh|coh].
  - specialize (Hpc Hh K Lm L (sx h) (sx f) (sx g) v).
    revert Hpc. destruct (dsel _ _ (sx f)) as [Hf|cof]; intros Hpc; [exact (eq_sym Hpc)|].
    rewrite Hk. unfold at_var_gen.
    destruct (dsel _ _ (sx g)) as [Hg|cog]; [exact (eq_sym (Hpc Hg))|].
    exfalso. rewrite Dh, (proj1 Df), (proj1 Dg) in Hb; discriminate.
  - destruct (dsel _ _ (sx f)) as [Hf|cof].
    + exfalso. rewrite (proj1 Dh), Df in Hb; discriminate.
    + rewrite Hk. unfold at_var_gen.
      destruct (dsel _ _ (sx g)) as [Hg|cog].
      * exfalso. rewrite (proj1 Dh), (proj1 Df), Dg in Hb; discriminate.
      * f_equal; apply var_eq. rewrite (proj2 Dg), (proj2 Df), (proj2 Dh); reflexivity.
Qed.

End AtVar.

(** ** A family inside *)
Section On.
Context {F F' : fam n} (kl : klt F') (HL : kl_laws F' kl).

Lemma on_unit {K} (f : sub sig F K K) (H : inact f) A Hs : on_gen f kl A Hs = A.
Proof.
  unfold on_gen.
  set (f' := mksub (sig := sig) (F := F') (sS f) (sB f) (sM f) (sf f) (nar n (f_mask F) (f_mask F') (sS f) (sB f) (sM f) K K Hs (sx f))).
  assert (H' : inact f').
  { intros j Hj Ht. exact (H j Hj (subset_bit _ _ _ Hs j Hj Ht)). }
  destruct (inact_cut f' H') as [c Hc]. change (cut _ (sx f')) with (cut _ (nar n (f_mask F) (f_mask F') (sS f) (sB f) (sM f) K K Hs (sx f))) in Hc.
  rewrite Hc. destruct (cut_rew _ _ _ _ _ _ _ c Hc) as [E HE]. rewrite (HE (f_fam F') A). exact (rew_self (fun V => f_fam F' @ V) _ E A).
Qed.

Lemma on_comp {K Lm L} (f : sub sig F K Lm) (g : sub sig F Lm L) (h : sub sig F K L) (Hc : is_comp f g h) A Hs :
  on_gen g kl (on_gen f kl A Hs) Hs = on_gen h kl A Hs.
Proof.
  unfold on_gen.
  set (xf := nar n (f_mask F) (f_mask F') (sS f) (sB f) (sM f) K Lm Hs (sx f)).
  set (xg := nar n (f_mask F) (f_mask F') (sS g) (sB g) (sM g) Lm L Hs (sx g)).
  set (xh := nar n (f_mask F) (f_mask F') (sS h) (sB h) (sM h) K L Hs (sx h)).
  set (f' := mksub (sig := sig) (F := F') (sS f) (sB f) (sM f) (sf f) xf).
  set (g' := mksub (sig := sig) (F := F') (sS g) (sB g) (sM g) (sf g) xg).
  set (h' := mksub (sig := sig) (F := F') (sS h) (sB h) (sM h) (sf h) xh).
  assert (Hc' : is_comp f' g' h') by exact Hc.
  pose proof (inact_or f' g' h' f' g' h' eq_refl eq_refl eq_refl Hc') as Hi.
  destruct (cut _ xf) as [cf|] eqn:Ef; destruct (cut _ xg) as [cg|] eqn:Eg; destruct (cut _ xh) as [ch|] eqn:Eh.
  - destruct (cut_rew _ _ _ _ _ _ _ _ Ef) as [E1 H1], (cut_rew _ _ _ _ _ _ _ _ Eg) as [E2 H2], (cut_rew _ _ _ _ _ _ _ _ Eh) as [E3 H3].
    rewrite (H1 (f_fam F') A), (H2 (f_fam F') _), (H3 (f_fam F') A).
    exact (rew_trans (fun V => f_fam F' @ V) E1 E2 E3 A).
  - exfalso. destruct (inact_cut h' (proj2 Hi (conj (cut_inact f' cf Ef) (cut_inact g' cg Eg)))) as [c Hx].
    change (cut _ xh = Some c) in Hx. congruence.
  - exfalso. destruct (inact_cut g' (proj2 (proj1 Hi (cut_inact h' ch Eh)))) as [c Hx].
    change (cut _ xg = Some c) in Hx. congruence.
  - rewrite <- (unit_het HL f' cf Ef A). exact (kl_comp _ _ HL _ _ _ f' g' h' Hc' A).
  - exfalso. destruct (inact_cut f' (proj1 (proj1 Hi (cut_inact h' ch Eh)))) as [c Hx].
    change (cut _ xf = Some c) in Hx. congruence.
  - rewrite <- (unit_het HL g' cg Eg (kl _ _ f' A)). exact (kl_comp _ _ HL _ _ _ f' g' h' Hc' A).
  - exfalso. destruct (inact_cut f' (proj1 (proj1 Hi (cut_inact h' ch Eh)))) as [c Hx].
    change (cut _ xf = Some c) in Hx. congruence.
  - exact (kl_comp _ _ HL _ _ _ f' g' h' Hc' A).
Qed.

End On.

End KLaws.

(** ** The laws of a family, by induction on the term

    [kleisli_laws] proves [kl_laws sig ks F k], the laws of the families
    inside [F] in the context: each case is the induction hypothesis, a
    lemma above, or the same on both sides. *)

(** The term's scopes, written out. *)
Ltac kl_scopes K :=
  let T := type of K in
  lazymatch T with
  | vec ?m =>
      let m' := eval compute in m in
      lazymatch m' with
      | 0 => change unit in K; destruct K
      | S ?k => change (both nat (vec k)) in K; let a := fresh "N" in let K' := fresh "K" in destruct K as [a K']; kl_scopes K'
      end
  end.

Ltac kl_close :=
  first
    [ reflexivity
    | lazymatch goal with
      | |- at_var_gen ?F ?o ?f ?p ?c ?v = _ =>
          lazymatch type of f with sub ?sig _ _ _ =>
            exact (at_var_unit sig (F := F) (o := o) c ltac:(cbn; lia) f ltac:(assumption) p v) end
      | Hc : is_comp ?sig ?ks ?f ?g ?h |- ?k _ _ ?g (at_var_gen ?F ?o ?f ?pf ?c ?v) = at_var_gen ?F ?o ?h ?ph ?c ?v =>
          refine (at_var_comp sig ks (F := F) (o := o) c ltac:(cbn; lia) k f g h Hc pf _ ph _ (fun v => eq_refl) v);
          let H := fresh in pose proof (proj2 Hc) as H;
          lazymatch type of H with mcomp _ ?sg _ _ _ _ _ _ => let sg0 := eval red in sg in change sg with sg0 in H end;
          cbn [mcomp first second] in H; decompose [and] H; eassumption
      | |- on_gen ?f ?kl ?A ?Hs = ?A => apply on_unit; assumption
      | |- on_gen ?g ?kl (on_gen ?f ?kl ?A ?Hs) ?Hs = on_gen ?h ?kl ?A ?Hs => eapply on_comp; eassumption
      end
    | match goal with IH : forall _, _ |- _ => eapply IH; eassumption end ].

Ltac kleisli_laws :=
  split;
  [ let K := fresh "K" in let f := fresh "f" in let Hi := fresh "Hi" in let t := fresh "t" in
    intros K f Hi t; kl_scopes K; cbn in t; revert f Hi; induction t; intros f Hi; cbn; repeat f_equal; kl_close
  | let K := fresh "K" in let Lm := fresh "Lm" in let L := fresh "L" in
    let f := fresh "f" in let g := fresh "g" in let h := fresh "h" in let Hc := fresh "Hc" in let t := fresh "t" in
    intros K Lm L f g h Hc t; kl_scopes K; cbn in t; revert Lm L f g h Hc; induction t; intros Lm L f g h Hc; cbn;
    repeat f_equal; kl_close ].
