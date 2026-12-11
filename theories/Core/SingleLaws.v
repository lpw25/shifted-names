(** * The laws of the Kleisli functions on one-sort substitutions

    Two laws per family, both by induction on the term ([kleisli_laws]):
    - [kl_id]: a substitution leaving all the family's sorts passive
      changes nothing;
    - [kl_sq]: two two-step paths agree on terms when they agree on every
      sort's variables (a commuting square).
    Composition, extensionality and commuting across sorts are instances
    of the square. *)
From Stdlib Require Import List StrictProp Lia Eqdep_dec PeanoNat.
From ShiftedNames.Core Require Import Strict Label Var Adjustment Scoped Indexed Syntax Single.
Import ListNotations.

(** ** What a step's entries say *)

Definition ispas (m : mode) : bool := match m with Pas => true | _ => false end.

Lemma nthm_nil i : nthm i [] = Pas.
Proof. induction i; [reflexivity|exact IHi]. Qed.

Lemma nthb_nil i : nthb i [] = false.
Proof. induction i; [reflexivity|exact IHi]. Qed.

Lemma csel_spec {md B0 M0 K0 L0} (c : sc md B0 M0 K0 L0) :
  match csel c with
  | is_act _ => md = Act
  | is_ren r => isact md = false /\ (md = Pas -> forall v, var_raw (r v) = var_raw v)
  end.
Proof. destruct c; cbn; [reflexivity|split; [reflexivity|auto]|split; [reflexivity|discriminate]]. Qed.

Lemma dsel_spec n : forall i S0 B M K L (x : dsc S0 n B M K L), i < n ->
  match dsel n i x with
  | is_act _ => nthm i S0 = Act
  | is_ren r => isact (nthm i S0) = false /\ (nthm i S0 = Pas -> forall v, var_raw (r v) = var_raw v)
  end.
Proof.
  induction n as [|n IH]; intros i S0 B M K L x Hi; [lia|].
  destruct i as [|i]; cbn [dsel nthm].
  - exact (csel_spec (first x)).
  - apply IH; lia.
Qed.

(** One entry's step of [cut]. *)
Lemma cstep_some {m md B0 M0 K0 L0} {K L : vec m} (c : sc md B0 M0 K0 L0) (r : option (forall P' : arity m, P' @ K -> P' @ L)) c' :
  cstep c r = Some c' ->
  exists c0, r = Some c0 /\ exists E0 : K0 = L0, forall P p, c' P p = eq_rect K0 (fun k => (P k) @ L) (c0 (P K0) p) L0 E0.
Proof.
  destruct c; cbn; [discriminate| |discriminate]. destruct r as [c0|]; [|discriminate].
  intros H; injection H as <-. exists c0; split; [reflexivity|]. exists eq_refl; reflexivity.
Qed.

Lemma cstep_none {m md B0 M0 K0 L0} {K L : vec m} (c : sc md B0 M0 K0 L0) (r : option (forall P' : arity m, P' @ K -> P' @ L)) :
  cstep c r = None <-> ispas md = false \/ r = None.
Proof.
  destruct c; cbn; [split; [intros _; left; reflexivity|reflexivity]| |split; [intros _; left; reflexivity|reflexivity]].
  destruct r; split; intros H; try discriminate; auto; destruct H; discriminate.
Qed.

(** Every entry passive: the step's scopes are the same on both sides, and
    the coercion is along that. *)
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

Lemma cut_none n : forall S0 B M K L (x : dsc S0 n B M K L), cut n x = None <-> exists i, i < n /\ ispas (nthm i S0) = false.
Proof.
  induction n as [|n IH]; intros S0 B M K L x.
  - cbn; split; [discriminate|intros (i & Hi & _); lia].
  - change (cut (S n) x) with (cstep (first x) (cut n (second x))).
    rewrite (cstep_none (first x) (cut n (second x))), (IH (tlm S0) _ _ _ _ (second x)).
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

(** ** A step between given scopes is unique *)

Definition pnat_dec : forall x y : nat * nat, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma ext_unique_gen {N M} : forall K L (e1 : ext N M K L) K' L' (e2 : ext N M K' L'),
  ext_depth e1 = ext_depth e2 ->
  existT (fun KL : nat * nat => ext N M (fst KL) (snd KL)) (K, L) e1 = existT _ (K', L') e2.
Proof.
  intros K L e1; induction e1 as [|K L e1 IH]; intros K' L' e2 Hd; destruct e2 as [|K0 L0 e2]; cbn in Hd;
    try discriminate; [reflexivity|].
  injection Hd as Hd; specialize (IH _ _ e2 Hd).
  exact (f_equal (fun p : {KL : nat * nat & ext N M (fst KL) (snd KL)} =>
                    existT (fun KL : nat * nat => ext N M (fst KL) (snd KL)) (S (fst (projT1 p)), S (snd (projT1 p))) (ext_under (projT2 p))) IH).
Qed.

Lemma ext_unique {N M K L} (e1 e2 : ext N M K L) : e1 = e2.
Proof.
  apply (inj_pair2_eq_dec _ pnat_dec (fun KL : nat * nat => ext N M (fst KL) (snd KL)) (K, L)).
  apply ext_unique_gen.
  pose proof (ext_depth_K e1); pose proof (ext_depth_K e2); lia.
Qed.

Definition mode_dec : forall x y : mode, {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition scix_dec : forall x y : mode * nat * nat * nat * nat, {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.

Definition scT (x : mode * nat * nat * nat * nat) : Type :=
  match x with (md, B, M, K, L) => sc md B M K L end.

Lemma sc_unique_gen {md B M K L} (c1 : sc md B M K L) {md' B' M' K' L'} (c2 : sc md' B' M' K' L') :
  (md, B, M, K, L) = (md', B', M', K', L') -> existT scT (md, B, M, K, L) c1 = existT scT (md', B', M', K', L') c2.
Proof.
  destruct c1 as [B M K L e1|B M K e1|B M K L e1 H1], c2 as [B' M' K' L' e2|B' M' K' e2|B' M' K' L' e2 H2];
    intros E; inversion E; subst; rewrite (ext_unique e1 e2); reflexivity.
Qed.

Lemma sc_unique {md B M K L} (c1 c2 : sc md B M K L) : c1 = c2.
Proof. exact (inj_pair2_eq_dec _ scix_dec scT (md, B, M, K, L) c1 c2 (sc_unique_gen c1 c2 eq_refl)). Qed.

Lemma dsc_unique m : forall S0 B M K L (x1 x2 : dsc S0 m B M K L), x1 = x2.
Proof.
  induction m as [|m IH]; intros S0 B M K L x1 x2; [destruct x1, x2; reflexivity|].
  destruct x1 as [c1 x1], x2 as [c2 x2]; cbn in *.
  rewrite (sc_unique c1 c2), (IH _ _ _ _ _ x1 x2); reflexivity.
Qed.

(** ** Masks *)

(** A local entry is a global one. *)
Lemma restrM_bit t n : forall S0 i, i < cnt t n -> exists j, j < n /\ nthb j t = true /\ nthm i (restrM t n S0) = nthm j S0.
Proof.
  revert t; induction n as [|n IH]; intros t S0 i Hi; cbn in Hi |- *; [lia|].
  destruct (hd t) eqn:Ht.
  - destruct i as [|i].
    + exists 0; split; [lia|]; split; [exact Ht|reflexivity].
    + destruct (IH (tl t) (tlm S0) i ltac:(lia)) as (j & Hj & Hjt & E). exists (S j); split; [lia|]; split; [exact Hjt|exact E].
  - destruct (IH (tl t) (tlm S0) i Hi) as (j & Hj & Hjt & E). exists (S j); split; [lia|]; split; [exact Hjt|exact E].
Qed.

Lemma nthm_restrM t n : forall p S0, p < n -> nthb p t = true -> nthm (cnt t p) (restrM t n S0) = nthm p S0.
Proof.
  revert t; induction n as [|n IH]; intros t p S0 Hp H; [lia|].
  destruct p as [|p]; cbn [nthb cnt restrM] in *; [rewrite H; reflexivity|].
  destruct (hd t); cbn [nthm tlm]; apply IH; first [lia|exact H].
Qed.

Lemma cnt_lt t n : forall p, p < n -> nthb p t = true -> cnt t p < cnt t n.
Proof.
  revert t; induction n as [|n IH]; intros t p Hp H; [lia|].
  destruct p as [|p]; cbn [nthb cnt] in *; [rewrite H; lia|].
  specialize (IH (tl t) p ltac:(lia) H). destruct (hd t); lia.
Qed.

Lemma mask_lt k m idx p : nthb p (mask_from k m idx) = true -> p < m.
Proof.
  revert k p; induction m as [|m IH]; intros k p H; [cbn in H; rewrite nthb_nil in H; discriminate|].
  destruct p as [|p]; [lia|]; cbn in H; apply IH in H; lia.
Qed.

Lemma subset_bit u t m : Is_true_s (subset u t m) -> forall j, j < m -> nthb j u = true -> nthb j t = true.
Proof.
  revert u t; induction m as [|m IH]; intros u t H j Hj Hu; [lia|].
  cbn [subset] in H. destruct j as [|j]; cbn [nthb] in *.
  - rewrite Hu in H. destruct (hd t); [reflexivity|destruct H].
  - destruct (implb (hd u) (hd t)); [exact (IH _ _ H j ltac:(lia) Hu)|destruct H].
Qed.

Fixpoint allT (n : nat) : list bool := match n with 0 => [] | S n => true :: allT n end.

Lemma nthb_allT n p : p < n -> nthb p (allT n) = true.
Proof. revert p; induction n as [|n IH]; intros [|p] H; cbn [allT nthb hd tl]; try lia; try reflexivity; apply IH; lia. Qed.

(** Sort numbers, and the equalities between them computing. *)
Fixpoint plus_r (o i : nat) : nat := match i with 0 => o | S i => plus_r (S o) i end.
Fixpoint add_0 (o : nat) : o = o + 0 := match o with 0 => eq_refl | S o => f_equal S (add_0 o) end.
Fixpoint add_S (o i : nat) : S (o + i) = o + S i := match o with 0 => eq_refl | S o => f_equal S (add_S o i) end.
Fixpoint pr_eq (o i : nat) : plus_r o i = o + i :=
  match i with 0 => add_0 o | S i => eq_trans (pr_eq (S o) i) (add_S o i) end.

Fixpoint const_val (m : nat) : forall K : vec m, uncurry m (const_ar m) K :=
  match m with 0 => fun _ => tt | S m => fun K => const_val m (second K) end.

(** ** A passive step, from scopes [0] *)
Fixpoint zeros (m : nat) : vec m := match m with 0 => tt | S m => pair 0 (zeros m) end.

Fixpoint ext0 (k : nat) : ext 0 0 k k := match k with 0 => ext_here | S k => ext_under (ext0 k) end.

Fixpoint pz (t : list bool) (m : nat) {struct m} :
  forall K : vec (cnt t m), dsc (restrM t m []) (cnt t m) (restr t m (zeros m)) (restr t m (zeros m)) K K.
Proof.
  destruct m as [|m]; [intros K; exact tt|].
  cbn [cnt restr restrM zeros hd hdm tlm first second]; destruct (hd t); intros K.
  - exact (pair (pas (ext0 (first K))) (pz (tl t) m (second K))).
  - exact (pz (tl t) m K).
Defined.

Lemma nthm_restrM_nil t m : forall i, nthm i (restrM t m []) = Pas.
Proof.
  revert t; induction m as [|m IH]; intros t i; cbn [restrM]; [apply nthm_nil|].
  destruct (hd t); [destruct i; [reflexivity|apply IH]|apply IH].
Qed.

Lemma pas_absurd t m i : Is_true_s (isact (nthm i (restrM t m []))) -> sEmpty.
Proof. rewrite nthm_restrM_nil; intros []. Qed.

Lemma only_nil g m : Is_true_s (only g [] m).
Proof.
  apply Is_true_s_intro; revert g; induction m as [|m IH]; intros g; [reflexivity|].
  assert (Hn : forall k, noact [] k = true) by (induction k; [reflexivity|exact IHk]).
  destruct g; [apply Hn|apply IH].
Qed.

(** ** Tuples, as Rocq writes them

    One entry [E o F] for each family [F] of a list, [o] counting from
    the first's: [(a, b, c)], that is [((a, b), c)]; a single entry
    alone.  [tacc X o l] is [X] then [l]'s entries. *)
Section Tup.
Context {n : nat} (E : nat -> fam n -> Type) (dv : forall o, E o dfam).

Fixpoint tacc (X : Type) (o : nat) (l : list (fam n)) : Type :=
  match l with [] => X | F :: l => tacc (prod X (E o F)) (S o) l end.

Definition tup (o : nat) (l : list (fam n)) : Type :=
  match l with [] => unit | F :: l => tacc (E o F) (S o) l end.

Fixpoint tfst (X : Type) (o : nat) (l : list (fam n)) : tacc X o l -> X :=
  match l as l0 return tacc X o l0 -> X with
  | [] => fun p => p
  | F :: l => fun p => fst (tfst (prod X (E o F)) (S o) l p)
  end.

Fixpoint tacc_get (X : Type) (o : nat) (l : list (fam n)) (i : nat) : tacc X o l -> E (plus_r o i) (fnth l i) :=
  match l as l0 return tacc X o l0 -> E (plus_r o i) (fnth l0 i) with
  | [] => fun _ => dv _
  | F :: l =>
      match i as i0 return tacc (prod X (E o F)) (S o) l -> E (plus_r o i0) (fnth (F :: l) i0) with
      | 0 => fun p => snd (tfst (prod X (E o F)) (S o) l p)
      | S i => fun p => tacc_get (prod X (E o F)) (S o) l i p
      end
  end.

(** Entry [i]: the default beyond the list. *)
Definition tget (o : nat) (l : list (fam n)) (i : nat) : tup o l -> E (plus_r o i) (fnth l i) :=
  match l as l0 return tup o l0 -> E (plus_r o i) (fnth l0 i) with
  | [] => fun _ => dv _
  | F :: l =>
      match i as i0 return tacc (E o F) (S o) l -> E (plus_r o i0) (fnth (F :: l) i0) with
      | 0 => fun p => tfst (E o F) (S o) l p
      | S i => fun p => tacc_get (E o F) (S o) l i p
      end
  end.

(** Beyond the list, a property of the default holds of the entry. *)
Lemma tacc_get_beyond (P : forall o F, E o F -> Prop) (Hd : forall o, P o dfam (dv o)) :
  forall l X o i p, length l <= i -> P (plus_r o i) (fnth l i) (tacc_get X o l i p).
Proof.
  induction l as [|F l IH]; intros X o i p Hl; [apply Hd|].
  destruct i as [|i]; [cbn in Hl; lia|]. exact (IH _ (S o) i p ltac:(cbn in Hl; lia)).
Qed.

Lemma tget_beyond (P : forall o F, E o F -> Prop) (Hd : forall o, P o dfam (dv o)) :
  forall l o i p, length l <= i -> P (plus_r o i) (fnth l i) (tget o l i p).
Proof.
  intros [|F l] o i p Hl; [apply Hd|].
  destruct i as [|i]; [cbn in Hl; lia|]. exact (tacc_get_beyond P Hd l _ (S o) i p ltac:(cbn in Hl; lia)).
Qed.

End Tup.

(** ** Constructors, as the user's: their scopes one at a time

    [cty m j a F]: over [m] scopes, the variable's the [j]th (when
    [Some j]; [a] once taken), of type [F] at them:
    [cty 2 (Some 1) 0 tm] is [forall N K, var K -> tm N K]. *)
Definition jnext (j : option nat) : option nat := match j with Some (S j) => Some j | _ => None end.
Definition jtake (j : option nat) (k a : nat) : nat := match j with Some 0 => k | _ => a end.

Fixpoint cty (m : nat) : option nat -> nat -> arity m -> Type :=
  match m with
  | 0 => fun _ a F => var a -> F
  | S m => fun j a F => forall k : nat, cty m (jnext j) (jtake j k a) (F k)
  end.

(** The variable's scope among [K]. *)
Fixpoint sel (m : nat) : option nat -> nat -> vec m -> nat :=
  match m with
  | 0 => fun _ a _ => a
  | S m => fun j a K => sel m (jnext j) (jtake j (first K) a) (second K)
  end.

Fixpoint capp (m : nat) : forall j a (F : arity m), cty m j a F -> forall K, var (sel m j a K) -> uncurry m F K :=
  match m with
  | 0 => fun _ _ _ c _ => c
  | S m => fun j a F c K => capp m (jnext j) (jtake j (first K) a) (F (first K)) (c (first K)) (second K)
  end.

Fixpoint cmk (m : nat) : forall j a (F : arity m), (forall K, var (sel m j a K) -> uncurry m F K) -> cty m j a F :=
  match m with
  | 0 => fun _ _ _ f => f tt
  | S m => fun j a F f k => cmk m (jnext j) (jtake j k a) (F k) (fun v => f (pair k v))
  end.

(** [sel] is [get]: by [eq_refl] at numerals. *)
Fixpoint sel_none (m : nat) (a : nat) : forall K, sel m None a K = a :=
  match m with 0 => fun _ => eq_refl | S m => fun K => sel_none m a (second K) end.

Fixpoint sel_get (m j : nat) : forall K, get m j K = sel m (Some j) 0 K :=
  match m with
  | 0 => fun _ => eq_refl
  | S m => fun K => match j with 0 => eq_sym (sel_none m (first K) (second K)) | S j => sel_get m j (second K) end
  end.

(** ** The laws *)
Section KLaws.
Context {n : nat} (sig : list (fam n)).

Definition klt (F : fam n) : Type := forall g K L, subf sig F g K L -> f_fam F @ K -> f_fam F @ L.

Definition kdflt (o : nat) : klt dfam := fun _ _ L _ _ => const_val _ L.

(** The families' functions, a tuple: [(kl_ty, kl_tm)]. *)
Definition klts (l : list (fam n)) : Type := tup (fun _ F => klt F) 0 l.

Definition kget (l : list (fam n)) (i : nat) : klts l -> klt (fnth l i) := tget (fun _ F => klt F) kdflt 0 l i.

(** A sort's variable constructor, as the user's, its scopes one at a
    time ([@tmvar : forall N K, var K -> tm N K]); and as a function of
    the family's scopes. *)
Definition ctor (s : fam n) (g : nat) : Type := cty (cnt (f_mask s) n) (Some (cnt (f_mask s) g)) 0 (f_fam s).

Definition vctor (s : fam n) (g : nat) : Type := forall K, var (get _ (cnt (f_mask s) g) K) -> f_fam s @ K.

Definition cdflt (o : nat) : ctor dfam o := cmk _ _ _ _ (fun K _ => const_val _ K).

(** The sorts' constructors, a tuple: [(@tyvar, @tmvar)]. *)
Definition ctors (l : list (fam n)) (o : nat) : Type := tup (fun o F => ctor F o) o l.

Definition cget (l : list (fam n)) (o i : nat) : ctors l o -> ctor (fnth l i) (plus_r o i) :=
  tget (fun o F => ctor F o) cdflt o l i.

(** A constructor as a function of the family's scopes. *)
Definition cvec {s : fam n} {g : nat} (c : ctor s g) : vctor s g :=
  fun K v => capp _ _ _ _ c K (match sel_get _ _ K in _ = x return var x with eq_refl => v end).

(** The constructor of sort [i]. *)
Definition cg (cs : ctors sig 0) (i : nat) : vctor (fnth sig i) i :=
  match pr_eq 0 i in _ = k return vctor (fnth sig i) k with eq_refl => cvec (cget sig 0 i cs) end.

(** The part of a passive substitution: the variable, renamed. *)
Definition idpart (cs : ctors sig 0) (g : nat) : part sig g [] (zeros n) (zeros n) :=
  fun K L x v =>
    match dsel _ (cnt (f_mask (fnth sig g)) g) x with
    | is_ren r => cg cs g L (r v)
    | is_act H => match pas_absurd _ _ _ H with end
    end.

(** A substitution without its descent. *)
Set Primitive Projections.
Record raw (g : nat) : Type := mkraw {
  rS : list mode; rB : vec n; rM : vec n; rp : part sig g rS rB rM; rok : Is_true_s (only g rS n) }.
Unset Primitive Projections.
Arguments mkraw {g} rS rB rM rp rok.
Arguments rS {g} _.
Arguments rB {g} _.
Arguments rM {g} _.
Arguments rp {g} _.
Arguments rok {g} _.

Definition rsub {g} (r : raw g) {t K L} (x : kdesc t (rS r) (rB r) (rM r) K L) : subm sig t g K L :=
  mksub (rS r) (rB r) (rM r) (rp r) x (rok r).

Definition sraw {t g K L} (f : subm sig t g K L) : raw g := mkraw (sS f) (sB f) (sM f) (sp f) (sok f).

Context (ks : klts sig) (cs : ctors sig 0).

(** The square on the variables of the sorts [u]: [f] then [g] is [f']
    then [g'], at every descent. *)
Definition sq_rel (u : list bool) {i j i' j'} (rf : raw i) (rg : raw j) (rf' : raw i') (rg' : raw j') : Prop :=
  forall o, nthb o u = true -> forall (Ho : Is_true_s (nthb o (f_mask (fnth sig o)))) K Lm Lm' L
    (xf : kdesc (f_mask (fnth sig o)) (rS rf) (rB rf) (rM rf) K Lm) (xg : kdesc (f_mask (fnth sig o)) (rS rg) (rB rg) (rM rg) Lm L)
    (xf' : kdesc (f_mask (fnth sig o)) (rS rf') (rB rf') (rM rf') K Lm') (xg' : kdesc (f_mask (fnth sig o)) (rS rg') (rB rg') (rM rg') Lm' L) v,
  kget sig o ks j Lm L (rsub rg xg) (@var_at _ _ o _ _ _ (rsub rf xf) Ho (cg cs o) v)
  = kget sig o ks j' Lm' L (rsub rg' xg') (@var_at _ _ o _ _ _ (rsub rf' xf') Ho (cg cs o) v).

(** All the sorts of [t] passive. *)
Definition allpas (t : list bool) (S0 : list mode) : Prop := forall j, j < n -> nthb j t = true -> nthm j S0 = Pas.

(** A passive substitution. *)
Definition praw (g : nat) : raw g := mkraw [] (zeros n) (zeros n) (idpart cs g) (only_nil g n).

Lemma praw_pas g : allpas (allT n) (rS (praw g)).
Proof. intros j _ _; apply nthm_nil. Qed.

Record kl_laws (F : fam n) (k : klt F) : Prop := {
  kl_id : forall g (r : raw g) K (x : kdesc (f_mask F) (rS r) (rB r) (rM r) K K),
    allpas (f_mask F) (rS r) -> forall t, k g K K (rsub r x) t = t;
  kl_sq : forall i j i' j' (rf : raw i) (rg : raw j) (rf' : raw i') (rg' : raw j'), sq_rel (f_mask F) rf rg rf' rg' ->
    forall K Lm Lm' L (xf : kdesc (f_mask F) (rS rf) (rB rf) (rM rf) K Lm) (xg : kdesc (f_mask F) (rS rg) (rB rg) (rM rg) Lm L)
      (xf' : kdesc (f_mask F) (rS rf') (rB rf') (rM rf') K Lm') (xg' : kdesc (f_mask F) (rS rg') (rB rg') (rM rg') Lm' L) t,
    k j Lm L (rsub rg xg) (k i K Lm (rsub rf xf) t) = k j' Lm' L (rsub rg' xg') (k i' K Lm' (rsub rf' xf') t) }.

(** A family's function on its variable constructor: the variable case. *)
Definition kl_var_at (i : nat) : Prop :=
  forall (Ho : Is_true_s (nthb i (f_mask (fnth sig i)))) g K L (f : sub sig i g K L) v,
  kget sig i ks g K L f (cg cs i K v) = @var_at _ _ i _ _ _ f Ho (cg cs i) v.

Definition kl_vars : Prop := forall i, i < length sig -> kl_var_at i.

Lemma nthb_length l p : nthb p l = true -> p < length l.
Proof.
  revert p; induction l as [|b l IH]; intros p H; [rewrite nthb_nil in H; discriminate|].
  destruct p as [|p]; cbn [length]; [lia|]; cbn in H; apply IH in H; lia.
Qed.

Lemma f_mask_lt (s : fam n) p : nthb p (f_mask s) = true -> p < n.
Proof. intros H; pose proof (Is_true_s_elim (f_len s)) as E; apply Nat.leb_le in E; apply nthb_length in H; lia. Qed.

Lemma sq_rel_sub (u u' : list bool) {i j i' j'} (rf : raw i) (rg : raw j) (rf' : raw i') (rg' : raw j') :
  (forall o, nthb o u' = true -> nthb o u = true) -> sq_rel u rf rg rf' rg' -> sq_rel u' rf rg rf' rg'.
Proof. intros Hs H o Ho; exact (H o (Hs o Ho)). Qed.

(** All passive: no step entry other than passive. *)
Lemma allpas_cut {t S0 B M K L} (x : dsc (restrM t n S0) (cnt t n) (restr t n B) (restr t n M) K L) :
  allpas t S0 -> exists c, cut _ x = Some c.
Proof.
  intros H. destruct (cut _ x) as [c|] eqn:E; [exists c; reflexivity|].
  apply cut_none in E as (i & Hi & Ht).
  destruct (restrM_bit t n S0 i Hi) as (j & Hj & Hjt & Ej).
  rewrite Ej, (H j Hj Hjt) in Ht; discriminate.
Qed.

Lemma cut_allpas {t S0 B M K L} (x : dsc (restrM t n S0) (cnt t n) (restr t n B) (restr t n M) K L) c :
  cut _ x = Some c -> allpas t S0.
Proof.
  intros Hc j Hj Hjt. destruct (nthm j S0) eqn:E; [exfalso|reflexivity|exfalso];
  (assert (Hn : cut _ x = None); [|congruence]);
  apply cut_none; exists (cnt t j); split; [apply cnt_lt; assumption| |apply cnt_lt; assumption|];
  rewrite nthm_restrM by assumption; rewrite E; reflexivity.
Qed.

(** ** The variable case, all passive *)
Lemma at_var_pas (o : nat) (Ho : Is_true_s (nthb o (f_mask (fnth sig o)))) {g K} (f : sub sig o g K K)
    (H : allpas (f_mask (fnth sig o)) (sS f)) c v :
  @var_at _ _ o _ _ _ f Ho c v = c K v.
Proof.
  pose proof (Is_true_s_elim Ho) as Hb. pose proof (f_mask_lt _ _ Hb) as Hlt.
  unfold var_at.
  pose proof (dsel_spec _ (cnt (f_mask (fnth sig o)) o) _ _ _ _ _ (sx f) (cnt_lt _ _ _ Hlt Hb)) as D.
  pose proof (nthm_restrM (f_mask (fnth sig o)) n o (sS f) Hlt Hb) as E. rewrite (H o Hlt Hb) in E.
  destruct (dsel _ _ (sx f)) as [Ha|r].
  - rewrite E in D; discriminate.
  - f_equal; apply var_eq; exact (proj2 D E v).
Qed.

(** ** A family inside *)
Section On.
Context {tF : list bool} {F' : fam n} (kl : klt F') (HL : kl_laws F' kl).

(** The unit law, between different scopes: along the coercion. *)
Lemma unit_het {g} (r : raw g) {K L} (x : kdesc (f_mask F') (rS r) (rB r) (rM r) K L) c :
  cut _ x = Some c -> forall t, kl g K L (rsub r x) t = c (f_fam F') t.
Proof.
  intros Hc t. pose proof (cut_allpas x c Hc) as Hi.
  destruct (cut_rew _ _ _ _ _ _ x c Hc) as [E HE]. subst L.
  rewrite HE; cbn. exact (kl_id _ _ HL g r K x Hi t).
Qed.

(** [on] is the function along the narrowed step, cut or not. *)
Lemma on_kl {g K L} (f : subm sig tF g K L) A Hs :
  on_gen f kl A Hs = kl g _ _ (rsub (sraw f) (nar n tF (f_mask F') (sS f) (sB f) (sM f) K L Hs (sx f))) A.
Proof.
  unfold on_gen.
  destruct (cut _ (nar n tF (f_mask F') (sS f) (sB f) (sM f) K L Hs (sx f))) as [c|] eqn:Hc; [|reflexivity].
  symmetry; exact (unit_het (sraw f) _ c Hc A).
Qed.

Lemma subset_mask (Hs : Is_true_s (subset (f_mask F') tF n)) :
  forall j, nthb j (f_mask F') = true -> nthb j tF = true.
Proof. intros j Hj; exact (subset_bit _ _ _ Hs j (f_mask_lt F' j Hj) Hj). Qed.

Lemma on_id {g K} (f : subm sig tF g K K) (H : allpas tF (sS f)) A Hs : on_gen f kl A Hs = A.
Proof.
  rewrite on_kl. apply (kl_id _ _ HL g (sraw f)).
  intros j Hj Ht; exact (H j Hj (subset_mask Hs j Ht)).
Qed.

Lemma on_sq {i j i' j'} (rf : raw i) (rg : raw j) (rf' : raw i') (rg' : raw j') (Hr : sq_rel tF rf rg rf' rg')
    {K Lm Lm' L} (xf : kdesc tF (rS rf) (rB rf) (rM rf) K Lm) (xg : kdesc tF (rS rg) (rB rg) (rM rg) Lm L)
    (xf' : kdesc tF (rS rf') (rB rf') (rM rf') K Lm') (xg' : kdesc tF (rS rg') (rB rg') (rM rg') Lm' L) A Hs :
  on_gen (rsub rg xg) kl (on_gen (rsub rf xf) kl A Hs) Hs = on_gen (rsub rg' xg') kl (on_gen (rsub rf' xf') kl A Hs) Hs.
Proof.
  rewrite !on_kl. apply (kl_sq _ _ HL).
  exact (sq_rel_sub _ _ rf rg rf' rg' (subset_mask Hs) Hr).
Qed.

End On.

(** ** Squares with a passive side *)

(** A step leaving all a family's sorts passive has the same scopes on
    both sides. *)
Lemma allpas_eq {t S0 B M K L} (x : dsc (restrM t n S0) (cnt t n) (restr t n B) (restr t n M) K L) :
  allpas t S0 -> K = L.
Proof. intros H; destruct (allpas_cut x H) as [c Hc]; destruct (cut_rew _ _ _ _ _ _ x c Hc) as [E _]; exact E. Qed.

(** The laws of every family. *)
Definition kl_all : Prop := forall o, o < length sig -> kl_laws (fnth sig o) (kget sig o ks).

Lemma const_val_eq m : forall (K : vec m) (t : uncurry m (const_ar m) K), t = const_val m K.
Proof. induction m as [|m IH]; intros K t; [destruct t; reflexivity|exact (IH (second K) t)]. Qed.

Lemma kl_beyond (l : list (fam n)) : forall o (kl : klts l), length l <= o -> kl_laws (fnth l o) (kget l o kl).
Proof.
  intros o kl Hl. apply (tget_beyond (fun _ F => klt F) kdflt (fun _ F k => kl_laws F k)); [|exact Hl].
  intros o0; constructor.
  - intros g r K x _ u; symmetry; apply const_val_eq.
  - intros; reflexivity.
Qed.

Lemma kl_all_get (H : kl_all) o : kl_laws (fnth sig o) (kget sig o ks).
Proof. destruct (Nat.lt_ge_cases o (length sig)) as [Ho|Ho]; [exact (H o Ho)|exact (kl_beyond sig o ks Ho)]. Qed.

(** [f] then a passive step is [f'] then a passive step, when [f] and
    [f'] agree on every variable. *)
Lemma sq_pas (HA : kl_all) (u : list bool) {i j i' j'} (rf : raw i) (rg : raw j) (rf' : raw i') (rg' : raw j')
    (Hg : allpas (allT n) (rS rg)) (Hg' : allpas (allT n) (rS rg'))
    (H : forall o, nthb o u = true -> forall Ho K Lm (xf : kdesc (f_mask (fnth sig o)) (rS rf) (rB rf) (rM rf) K Lm)
           (xf' : kdesc (f_mask (fnth sig o)) (rS rf') (rB rf') (rM rf') K Lm) v,
         @var_at _ _ o _ _ _ (rsub rf xf) Ho (cg cs o) v = @var_at _ _ o _ _ _ (rsub rf' xf') Ho (cg cs o) v) :
  sq_rel u rf rg rf' rg'.
Proof.
  intros o Hu Ho K Lm Lm' L xf xg xf' xg' v.
  assert (Hp : forall S0, allpas (allT n) S0 -> allpas (f_mask (fnth sig o)) S0)
    by (intros S0 HS q Hq _; apply HS; [exact Hq|apply nthb_allT; exact Hq]).

  pose proof (allpas_eq xg (Hp _ Hg)) as E1; pose proof (allpas_eq xg' (Hp _ Hg')) as E2. subst Lm Lm'.
  rewrite (kl_id _ _ (kl_all_get HA o) j rg L xg (Hp _ Hg)), (kl_id _ _ (kl_all_get HA o) j' rg' L xg' (Hp _ Hg')).
  exact (H o Hu Ho K L xf xf' v).
Qed.

(** [f] then [g] is [h] then a passive step. *)
Lemma sq_comp (HA : kl_all) (u : list bool) {i j i' j'} (rf : raw i) (rg : raw j) (rh : raw i') (rp : raw j')
    (Hp' : allpas (allT n) (rS rp))
    (H : forall o, nthb o u = true -> forall Ho K Lm L (xf : kdesc (f_mask (fnth sig o)) (rS rf) (rB rf) (rM rf) K Lm)
           (xg : kdesc (f_mask (fnth sig o)) (rS rg) (rB rg) (rM rg) Lm L) (xh : kdesc (f_mask (fnth sig o)) (rS rh) (rB rh) (rM rh) K L) v,
         kget sig o ks j Lm L (rsub rg xg) (@var_at _ _ o _ _ _ (rsub rf xf) Ho (cg cs o) v) = @var_at _ _ o _ _ _ (rsub rh xh) Ho (cg cs o) v) :
  sq_rel u rf rg rh rp.
Proof.
  intros o Hu Ho K Lm Lm' L xf xg xf' xg' v.
  assert (Hp : allpas (f_mask (fnth sig o)) (rS rp)) by (intros j0 Hj _; apply Hp'; [exact Hj|apply nthb_allT; exact Hj]).
  pose proof (allpas_eq xg' Hp) as E2. subst Lm'.
  rewrite (kl_id _ _ (kl_all_get HA o) j' rp L xg' Hp).
  exact (H o Hu Ho K Lm L xf xg xf' v).
Qed.

(** The square's corollaries: two substitutions agreeing on every
    variable agree on terms; [f] then [g] agreeing with [h] on every
    variable agrees on terms. *)
Section Cor.
Context (HA : kl_all) {F : fam n} {k : klt F} (HF : kl_laws F k).

Lemma kl_eq {i i'} (rf : raw i) (rf' : raw i') {K L} (xf : kdesc (f_mask F) (rS rf) (rB rf) (rM rf) K L)
    (xf' : kdesc (f_mask F) (rS rf') (rB rf') (rM rf') K L)
    (H : forall o, nthb o (f_mask F) = true -> forall Ho K Lm (xf : kdesc (f_mask (fnth sig o)) (rS rf) (rB rf) (rM rf) K Lm)
           (xf' : kdesc (f_mask (fnth sig o)) (rS rf') (rB rf') (rM rf') K Lm) v,
         @var_at _ _ o _ _ _ (rsub rf xf) Ho (cg cs o) v = @var_at _ _ o _ _ _ (rsub rf' xf') Ho (cg cs o) v) t :
  k i K L (rsub rf xf) t = k i' K L (rsub rf' xf') t.
Proof.
  pose proof (kl_sq _ _ HF i 0 i' 0 rf (praw 0) rf' (praw 0)
                (sq_pas HA _ rf (praw 0) rf' (praw 0) (praw_pas 0) (praw_pas 0) H) K L L L xf (pz _ n L) xf' (pz _ n L) t) as E.
  assert (Hp : allpas (f_mask F) (rS (praw 0))) by (intros j _ _; apply nthm_nil).
  rewrite !(kl_id _ _ HF 0 (praw 0) L (pz _ n L) Hp) in E; exact E.
Qed.

Lemma kl_comp {i j i'} (rf : raw i) (rg : raw j) (rh : raw i') {K Lm L} (xf : kdesc (f_mask F) (rS rf) (rB rf) (rM rf) K Lm)
    (xg : kdesc (f_mask F) (rS rg) (rB rg) (rM rg) Lm L) (xh : kdesc (f_mask F) (rS rh) (rB rh) (rM rh) K L)
    (H : forall o, nthb o (f_mask F) = true -> forall Ho K Lm L (xf : kdesc (f_mask (fnth sig o)) (rS rf) (rB rf) (rM rf) K Lm)
           (xg : kdesc (f_mask (fnth sig o)) (rS rg) (rB rg) (rM rg) Lm L) (xh : kdesc (f_mask (fnth sig o)) (rS rh) (rB rh) (rM rh) K L) v,
         kget sig o ks j Lm L (rsub rg xg) (@var_at _ _ o _ _ _ (rsub rf xf) Ho (cg cs o) v) = @var_at _ _ o _ _ _ (rsub rh xh) Ho (cg cs o) v) t :
  k j Lm L (rsub rg xg) (k i K Lm (rsub rf xf) t) = k i' K L (rsub rh xh) t.
Proof.
  pose proof (kl_sq _ _ HF i j i' 0 rf rg rh (praw 0)
                (sq_comp HA _ rf rg rh (praw 0) (praw_pas 0) H) K Lm L L xf xg xh (pz _ n L) t) as E.
  assert (Hp : allpas (f_mask F) (rS (praw 0))) by (intros j0 _ _; apply nthm_nil).
  rewrite (kl_id _ _ HF 0 (praw 0) L (pz _ n L) Hp) in E; exact E.
Qed.

End Cor.

End KLaws.

Arguments mkraw {n sig g} rS rB rM rp rok.
Arguments rS {n sig g} _.
Arguments rB {n sig g} _.
Arguments rM {n sig g} _.
Arguments rp {n sig g} _.
Arguments rok {n sig g} _.
Arguments rsub {n sig g} r {t K L} x.
Arguments sraw {n sig t g K L} f.

(** ** The laws of a family, by induction on the term

    [kleisli_laws] proves [kl_laws sig ks cs F k], given the laws of the
    families inside [F] in the context: each case is the induction
    hypothesis, a lemma above, or the same on both sides. *)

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
      | Hr : sq_rel _ _ _ _ _ _ _ _ |- _ = _ _ _ _ _ (@var_at _ _ ?o _ _ _ _ _ _ _) =>
          refine (Hr o eq_refl _ _ _ _ _ _ _ _ _ _)
      | |- @var_at _ ?sig ?o _ _ _ ?f ?Ho ?c ?v = _ => exact (at_var_pas sig o Ho f ltac:(assumption) c v)
      | |- on_gen ?f ?kl ?A ?Hs = ?A => eapply on_id; eassumption
      | |- on_gen _ ?kl (on_gen _ ?kl ?A ?Hs) ?Hs = on_gen _ ?kl (on_gen _ ?kl ?A ?Hs) ?Hs => eapply on_sq; eassumption
      end
    | match goal with IH : forall _, _ |- _ => eapply IH; eassumption end ].

Ltac kl_head t := lazymatch t with ?f _ => kl_head f | _ => t end.

(** One constructor on both sides, [C a₁ … aₙ = C b₁ … bₙ]: a goal
    [aᵢ = bᵢ] for each argument that differs, the arguments rewritten
    one at a time ([f_equal] on each).  Unlike the [f_equal] tactic, no
    [congruence] on what is left, and no goal for the arguments alike. *)
From Ltac2 Require Import Ltac2.
Ltac2 kl_congr_step () : unit :=
  lazy_match! goal with
  | [ |- @eq ?ty ?l ?r ] =>
      let spl c := match Constr.Unsafe.kind c with
                     | Constr.Unsafe.App h a => (h, a)
                     | _ => (c, Array.make 0 c)
                     end in
      let (hl, al) := spl l in
      let (hr, ar) := spl r in
      (match Constr.Unsafe.kind hl with Constr.Unsafe.Constructor _ _ => () | _ => Control.zero Not_found end);
      let n := Array.length al in
      (if (if Constr.equal hl hr then Int.equal n (Array.length ar) else false) then () else Control.zero Not_found);
      let rec diffs i := if Int.equal i n then [] else
        if Constr.equal (Array.get al i) (Array.get ar i) then diffs (Int.add i 1) else i :: diffs (Int.add i 1) in
      let ds := diffs 0 in
      (match ds with [] => Control.zero Not_found | _ => () end);
      let cur := Array.copy al in
      let mk () := Constr.Unsafe.make (Constr.Unsafe.App hl (Array.copy cur)) in
      let evs := { contents := [] } in
      let rec go ds :=
        match ds with
        | [] => Control.throw Not_found
        | d :: ds =>
            let (a, b) := (Array.get al d, Array.get ar d) in
            let ta := Constr.type a in
            let before := mk () in
            Array.set cur d (Constr.Unsafe.make (Constr.Unsafe.Rel 1));
            let body := mk () in
            Array.set cur d b;
            let after := mk () in
            let fn := Constr.Unsafe.make (Constr.Unsafe.Lambda (Constr.Binder.make None ta) body) in
            let et := Constr.Unsafe.make (Constr.Unsafe.App constr:(@eq) [| ta; a; b |]) in
            let h := open_constr:(_ : $et) in
            let h := match Constr.Unsafe.kind h with Constr.Unsafe.Cast c _ _ => c | _ => h end in
            (match Constr.Unsafe.kind h with Constr.Unsafe.Evar ev _ => evs.(contents) := ev :: evs.(contents) | _ => Control.throw Not_found end);
            let e := Constr.Unsafe.make (Constr.Unsafe.App constr:(@f_equal) [| ta; ty; fn; a; b; h |]) in
            match ds with
            | [] => e
            | _ => Constr.Unsafe.make (Constr.Unsafe.App constr:(@eq_trans) [| ty; before; after; r; e; go ds |])
            end
        end in
      let pf := go ds in
      Std.exact_no_check pf;
      List.iter Control.new_goal (List.rev (evs.(contents)))
  end.
Set Default Proof Mode "Classic".

(** Through the constructors on both sides, no further. *)
Ltac kl_congr := repeat (match goal with |- ?l = _ => let h := kl_head l in is_constructor h; first [ltac2:(kl_congr_step ()) | f_equal] end).

(** Each family's function on its variable constructor, by computation. *)
Ltac kleisli_vars :=
  let rec go :=
    first [ let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; exfalso; lia
          | let i := fresh "i" in let Hi := fresh "Hi" in
            intros [|i] Hi; [unfold kl_var_at; intros; reflexivity|apply PeanoNat.Nat.succ_lt_mono in Hi; revert i Hi; go] ] in
  let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; cbn in Hi; revert i Hi; go.

Ltac kleisli_laws :=
  constructor;
  [ let g := fresh "g" in let r := fresh "r" in let K := fresh "K" in let x := fresh "x" in
    let Hp := fresh "Hp" in let t := fresh "t" in
    intros g r K x Hp t; kl_scopes K; cbn in t; revert x Hp; induction t; intros x Hp; cbn; kl_congr; kl_close
  | let i := fresh "i" in let j := fresh "j" in let i' := fresh "i'" in let j' := fresh "j'" in
    let rf := fresh "rf" in let rg := fresh "rg" in let rf' := fresh "rf'" in let rg' := fresh "rg'" in
    let Hr := fresh "Hr" in let K := fresh "K" in let Lm := fresh "Lm" in let Lm' := fresh "Lm'" in let L := fresh "L" in
    let xf := fresh "xf" in let xg := fresh "xg" in let xf' := fresh "xf'" in let xg' := fresh "xg'" in let t := fresh "t" in
    intros i j i' j' rf rg rf' rg' Hr K Lm Lm' L xf xg xf' xg' t; kl_scopes K; cbn in t;
    revert Lm Lm' L xf xg xf' xg'; induction t; intros Lm Lm' L xf xg xf' xg'; cbn; kl_congr; kl_close ].
