(** * Maps over payloads, on the [Multi] core

    [pmap h a] is the adjustment [a] with every payload term [u] (at every
    depth) replaced by [h u], along a map [h] that keeps scopes. The map is
    structural on the representation: its action is the original's with
    the terms mapped ([napply_nmap]), and it commutes with the operations
    on adjustments. (The generic part of [PMap.v], over [MultiSubst].) *)

From Stdlib Require Import PArith NArith Arith Lia List Bool StrictProp.
From ShiftedNames.Core Require Import Normalise HShow Braun HShowB Trie Label Var Counts Based Skew ATrie Repr Point GApply
  Deep Adjustment Laws Scoped Indexed Syntax Multi MultiLaws MultiSubst.
Import ListNotations.

(** ** Maps over the containers *)

Section Maps.

Context {X Y : Type} (g : X -> Y).

Fixpoint ktmap (t : ktree X) : ktree Y :=
  match t with KLeaf x => KLeaf (g x) | KNode a x l r => KNode a (g x) (ktmap l) (ktmap r) end.

Fixpoint spmap (s : kspine X) : kspine Y :=
  match s with SNil => SNil | SCons w t s' => SCons w (ktmap t) (spmap s') end.

Definition kmap (s : kseq X) : kseq Y :=
  match s with KNil => KNil | KSeq a w t s' => KSeq a w (ktmap t) (spmap s') end.

Fixpoint amap (t : atrie X) : atrie Y :=
  match t with AEmpty => AEmpty | ANode a l o r => ANode a (amap l) (option_map g o) (amap r) end.

End Maps.

Section MapLaws.

Context {X Y : Type} {BX : Based X} {BY : Based Y} (g : X -> Y).
Hypothesis g_uses : forall x, uses (g x) = uses x.
Hypothesis g_unshift : forall d x, g (unshift d x) = unshift d (g x).

Lemma lminc_map l : lminc (map g l) = lminc l.
Proof. induction l as [|x l IH]; [reflexivity|]; unfold lminc in *; cbn [map fold_right]; rewrite g_uses, IH; reflexivity. Qed.

Lemma map_unshift_g a l : map (unshift a) (map g l) = map g (map (unshift a) l).
Proof. rewrite !map_map; apply map_ext; intros; symmetry; apply g_unshift. Qed.

Lemma option_map_unshift_g a o : option_map (unshift a) (option_map g o) = option_map g (option_map (unshift a) o).
Proof. destruct o; cbn; [rewrite g_unshift|]; reflexivity. Qed.

Lemma ktlist_map t : ktlist (ktmap g t) = map g (ktlist t).
Proof.
  induction t as [x|a x l IHl r IHr]; cbn [ktlist ktmap]; [reflexivity|].
  rewrite IHl, IHr, <- map_app.
  change (g x :: map g (ktlist l ++ ktlist r)) with (map g (x :: ktlist l ++ ktlist r)); apply map_unshift_g.
Qed.

Lemma splist_map s : splist (spmap g s) = map g (splist s).
Proof. induction s as [|w t s IH]; cbn [splist spmap]; [reflexivity|]; rewrite ktlist_map, IH, map_app; reflexivity. Qed.

Lemma klist_map s : klist (kmap g s) = map g (klist s).
Proof.
  destruct s as [|a w t s]; [reflexivity|]; cbn [klist kmap].
  change (SCons w (ktmap g t) (spmap g s)) with (spmap g (SCons w t s)); rewrite splist_map; apply map_unshift_g.
Qed.

Lemma aelems_map t : aelems (amap g t) = map g (aelems t).
Proof.
  induction t as [|a l IHl o r IHr]; cbn [aelems amap]; [reflexivity|].
  rewrite IHl, IHr; replace (oelems (option_map g o)) with (map g (oelems o)) by (destruct o; reflexivity).
  rewrite <- !map_app; apply map_unshift_g.
Qed.

Lemma ksann_map s : ksann (kmap g s) = ksann s.
Proof. destruct s; reflexivity. Qed.

Lemma aann_map t : aann (amap g t) = aann t.
Proof. destruct t; reflexivity. Qed.

Lemma ktnth_map t : forall w i, ktnth w (ktmap g t) i = option_map g (ktnth w t i).
Proof.
  induction t as [x|a x l IHl r IHr]; intros w i; cbn [ktnth ktmap]; [destruct i; reflexivity|].
  destruct i as [|j]; [cbn; rewrite g_unshift; reflexivity|].
  destruct (Nat.ltb j (Nat.div2 w)); [rewrite IHl|rewrite IHr]; apply option_map_unshift_g.
Qed.

Lemma spnth_map s : forall i, spnth (spmap g s) i = option_map g (spnth s i).
Proof.
  induction s as [|w t s IH]; intros i; cbn [spnth spmap]; [reflexivity|].
  destruct (Nat.ltb i w); [apply ktnth_map|apply IH].
Qed.

Lemma knth_map s i : knth (kmap g s) i = option_map g (knth s i).
Proof.
  destruct s as [|a w t s]; [reflexivity|]; cbn [knth kmap].
  change (SCons w (ktmap g t) (spmap g s)) with (spmap g (SCons w t s)); rewrite spnth_map; apply option_map_unshift_g.
Qed.

Lemma aget_map k t : aget k (amap g t) = option_map g (aget k t).
Proof.
  revert k; induction t as [|a l IHl o r IHr]; intros k; cbn [aget amap]; [reflexivity|].
  destruct k as [k|k|]; [rewrite IHr|rewrite IHl|]; apply option_map_unshift_g.
Qed.

Lemma klength_map s : klength (kmap g s) = klength s.
Proof.
  destruct s as [|a w t s]; [reflexivity|]; cbn [klength kmap]; f_equal.
  induction s as [|w' t' s IH]; cbn; [reflexivity|]; rewrite IH; reflexivity.
Qed.

Lemma kweights_map s : kweights (kmap g s) = kweights s.
Proof.
  destruct s as [|a w t s]; [reflexivity|]; cbn [kweights kmap]; f_equal.
  induction s as [|w' t' s IH]; cbn; [reflexivity|]; rewrite IH; reflexivity.
Qed.

Lemma ktinvb_map t : ktinvb (ktmap g t) = ktinvb t.
Proof.
  induction t as [x|a x l IHl r IHr]; [reflexivity|].
  cbn [ktmap]; cbn [ktinvb].
  change (KNode a (g x) (ktmap g l) (ktmap g r)) with (ktmap g (KNode a x l r)).
  rewrite ktlist_map, lminc_map, IHl, IHr; reflexivity.
Qed.

Lemma spinvb_map s : spinvb (spmap g s) = spinvb s.
Proof. induction s as [|w t s IH]; cbn [spinvb spmap]; [reflexivity|]; rewrite ktinvb_map, IH; reflexivity. Qed.

Lemma kinvb_map s : kinvb (kmap g s) = kinvb s.
Proof.
  destruct s as [|a w t s]; [reflexivity|].
  cbn [kmap]; cbn [kinvb].
  change (KSeq a w (ktmap g t) (spmap g s)) with (kmap g (KSeq a w t s)).
  rewrite klist_map, lminc_map, ktinvb_map, spinvb_map; reflexivity.
Qed.

Lemma ktshapeb_map t : forall w, ktshapeb w (ktmap g t) = ktshapeb w t.
Proof. induction t as [x|a x l IHl r IHr]; intros w; cbn [ktshapeb ktmap]; [reflexivity|]; rewrite IHl, IHr; reflexivity. Qed.

Lemma kshapeb_map s : kshapeb (kmap g s) = kshapeb s.
Proof.
  destruct s as [|a w t s]; [reflexivity|]; cbn [kshapeb kmap]; rewrite ktshapeb_map; f_equal.
  induction s as [|w' t' s IH]; cbn; [reflexivity|]; rewrite ktshapeb_map, IH; reflexivity.
Qed.

Lemma kgoodb_map s : kgoodb (kmap g s) = kgoodb s.
Proof. unfold kgoodb, kcanonb; rewrite kinvb_map, kshapeb_map, kweights_map, klength_map; reflexivity. Qed.

Lemma anonemptyb_map l o r : anonemptyb (amap g l) (option_map g o) (amap g r) = anonemptyb l o r.
Proof. destruct l, o, r; reflexivity. Qed.

Lemma ainvb_map t : ainvb (amap g t) = ainvb t.
Proof.
  induction t as [|a l IHl o r IHr]; [reflexivity|].
  cbn [amap]; cbn [ainvb].
  change (ANode a (amap g l) (option_map g o) (amap g r)) with (amap g (ANode a l o r)).
  rewrite aelems_map, lminc_map, anonemptyb_map, IHl, IHr; reflexivity.
Qed.

Lemma akeyed_map t : forall kf, akeyed kf (amap g t) = map (fun kx => (fst kx, g (snd kx))) (akeyed kf t).
Proof.
  induction t as [|a l IHl o r IHr]; intros kf; cbn [akeyed amap]; [reflexivity|].
  rewrite IHl, IHr.
  replace (match option_map g o with Some x => [(kf xH, x)] | None => [] end)
    with (map (fun kx => (fst kx, g (snd kx))) (match o with Some x => [(kf xH, x)] | None => [] end))
    by (destruct o; reflexivity).
  rewrite <- !map_app, !map_map; apply map_ext; intros [k x]; cbn; rewrite g_unshift; reflexivity.
Qed.

(** The folds of [Deep], over a map: transparent, so that a proof by
    recursion through payloads can call itself in [H]. *)
Section Folds.
Variables (F : counts -> X -> bool) (F' : counts -> Y -> bool).
Hypothesis H : forall B x, F' B (g x) = F B x.

Fixpoint ktallF_map (t : ktree X) : forall B, ktallF F' B (ktmap g t) = ktallF F B t.
Proof.
  destruct t as [x|a x l r]; intros B; cbn [ktallF ktmap]; [apply H|].
  rewrite H, (ktallF_map l), (ktallF_map r); reflexivity.
Defined.

Fixpoint spallF_map (s : kspine X) : forall B, spallF F' B (spmap g s) = spallF F B s.
Proof.
  destruct s as [|w t s]; intros B; cbn [spallF spmap]; [reflexivity|].
  rewrite ktallF_map, (spallF_map s); reflexivity.
Defined.

Definition kallF_map (s : kseq X) B : kallF F' B (kmap g s) = kallF F B s.
Proof. destruct s as [|a w t s]; cbn [kallF kmap]; [reflexivity|]; rewrite ktallF_map, spallF_map; reflexivity. Defined.

Fixpoint aallF_map (t : atrie X) : forall B, aallF F' B (amap g t) = aallF F B t.
Proof.
  destruct t as [|a l o r]; intros B; cbn [aallF amap]; [reflexivity|].
  rewrite (aallF_map l), (aallF_map r); destruct o; cbn [option_map]; [rewrite H|]; reflexivity.
Defined.

End Folds.

End MapLaws.

(** ** The map on the representation *)

Section NMap.

Context {A B : Type} (f : A -> B).

Fixpoint tmap (t : @Repr.target A) : @Repr.target B :=
  match t with TVar y j => TVar y j | TBind u rho => TBind (f u) (nmap rho) end
with nmap (a : @nadj A) : @nadj B :=
  match a with
  | NAdj r es => NAdj r (amap (fun e => match e with Entry h ts len p => Entry h (kmap tmap ts) len p end) es)
  end.

Definition emap (e : @entry A) : @entry B := match e with Entry h ts len p => Entry h (kmap tmap ts) len p end.

Lemma nmap_eq r es : nmap (NAdj r es) = NAdj r (amap emap es).
Proof. reflexivity. Qed.

Lemma tmap_uses t : uses (tmap t) = uses t.
Proof. destruct t as [y j|u [r es]]; reflexivity. Qed.

Lemma tmap_unshift d t : tmap (unshift d t) = unshift d (tmap t).
Proof. destruct t as [y j|u [r es]]; reflexivity. Qed.

Lemma kmap_klift d (s : kseq (@Repr.target A)) : kmap tmap (klift d s) = klift d (kmap tmap s).
Proof. destruct s; reflexivity. Qed.

Lemma emap_uses e : uses (emap e) = uses e.
Proof. destruct e as [h ts len p]; cbn [emap uses entry_based euses]; rewrite ksann_map; reflexivity. Qed.

Lemma emap_unshift d e : emap (unshift d e) = unshift d (emap e).
Proof. destruct e as [h ts len p]; cbn [emap unshift entry_based eunshift]; rewrite kmap_klift; reflexivity. Qed.

Definition resmap (r : @result A) : @result B :=
  match r with inl w => inl w | inr (u, rho) => inr (f u, nmap rho) end.

Lemma tresult_map t : tresult (tmap t) = resmap (tresult t).
Proof. destruct t; reflexivity. Qed.

Theorem napply_nmap a v : napply (nmap a) v = resmap (napply a v).
Proof.
  destruct a as [w es]; rewrite nmap_eq; cbn [napply].
  rewrite (aget_map emap emap_unshift); destruct (aget _ es) as [e|]; cbn [option_map]; [|reflexivity].
  destruct e as [h ts len p]; cbn [emap eapply].
  destruct (Nat.ltb _ _); [|reflexivity].
  rewrite (knth_map tmap tmap_unshift); destruct (knth ts _) as [t|]; cbn [option_map]; [|reflexivity].
  replace (tunshift w (tmap t)) with (tmap (tunshift w t)) by (destruct t as [y j|u [r0 es0]]; reflexivity).
  apply tresult_map.
Qed.

Lemma nroot_map a : nroot (nmap a) = nroot a.
Proof. destruct a; reflexivity. Qed.

Lemma strip_okb_map e : strip_okb (emap e) = strip_okb e.
Proof.
  destruct e as [h ts len p]; cbn [emap strip_okb].
  rewrite (knth_map tmap tmap_unshift); destruct (knth ts _) as [[y j|u rho]|]; reflexivity.
Qed.

Lemma entry_okb_map k e : entry_okb k (emap e) = entry_okb k e.
Proof.
  pose proof (strip_okb_map e) as Hs.
  destruct e as [h ts len p]; cbn [emap entry_okb] in *.
  rewrite (kgoodb_map tmap tmap_uses tmap_unshift), (klength_map tmap), Hs; reflexivity.
Qed.

Lemma forallb_map' {X0 Y0} (p : Y0 -> bool) (q : X0 -> Y0) l : List.forallb p (map q l) = List.forallb (fun x => p (q x)) l.
Proof. induction l as [|x l IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma nlocalb_map r es : nlocalb (NAdj r (amap emap es)) = nlocalb (NAdj r es).
Proof.
  cbn [nlocalb].
  rewrite (ainvb_map emap emap_uses emap_unshift), (akeyed_map emap emap_unshift), aann_map, forallb_map'.
  f_equal; f_equal; f_equal; induction (akeyed (fun k => k) es) as [|[k e] l IH]; [reflexivity|].
  cbn in IH |- *; rewrite entry_okb_map, IH; reflexivity.
Qed.

Theorem nwfc_nmap : forall a rt, nwfc rt (nmap a) = nwfc rt a.
Proof.
  fix IH 1; intros [r es] rt.
  rewrite nmap_eq, !nwfc_eq, nlocalb_map; f_equal.
  apply aallF_map; intros B0 [h ts len p]; cbn [emap].
  apply kallF_map; intros B1 [y j|u rho]; cbn [tmap]; [reflexivity|apply IH].
Qed.

Section Scoped.

Context {SA : TermScope A} {SB : TermScope B}.
Hypothesis f_scope : forall u, tscope (f u) = tscope u.

Lemma scoped_tail_nmap N M a : scoped_tail N M (nmap a) = scoped_tail N M a.
Proof.
  destruct a as [r es]; rewrite nmap_eq; cbn [scoped_tail].
  rewrite (aget_map emap emap_unshift); destruct (aget _ es) as [[h ts len p]|]; reflexivity.
Qed.

Theorem pscopedc_nmap : forall a M rt, pscopedc M rt (nmap a) = pscopedc M rt a.
Proof.
  fix IH 1; intros [r es] M rt.
  rewrite nmap_eq, !pscopedc_eq.
  apply aallF_map; intros B0 [h ts len p]; cbn [emap].
  apply kallF_map; intros B1 [[y|] j|u rho]; try reflexivity.
  change (tmap (TBind u rho)) with (TBind (f u) (nmap rho)).
  cbn [tscope_t]; rewrite f_scope, IH; f_equal.
  destruct rho as [r0 es0]; rewrite nmap_eq; cbn [scoped_tail].
  rewrite (aget_map emap emap_unshift); destruct (aget _ es0) as [[h0 ts0 len0 p0]|]; reflexivity.
Qed.

End Scoped.

End NMap.

(** ** On adjustments *)

Section RMap.

Context {A B : Type} (f : A -> B).

Definition rmap (a : radj A) : radj B :=
  mk_radj (nmap f (radj_n a)) (Is_true_s_intro (eq_trans (nwfc_nmap f _ _) (Is_true_s_elim (radj_ok a)))).

Definition rresmap (r : rresult A) : rresult B :=
  match r with inl w => inl w | inr (u, ρ) => inr (f u, rmap ρ) end.

Definition rtmap (t : rtarget A) : rtarget B :=
  match t with RRename w => RRename w | RBind u ρ => RBind (f u) (rmap ρ) end.

Lemma rto_adj_nmap x : rto_adj (nmap f x) = rmap (rto_adj x).
Proof. apply radj_eq; cbn [radj_n rmap rto_adj]; unfold asel; rewrite nwfc_nmap; destruct (nwfc _ x); reflexivity. Qed.

Theorem rapply_rmap a v : rapply (rmap a) v = rresmap (rapply a v).
Proof.
  unfold rapply; cbn [radj_n rmap]; rewrite napply_nmap.
  destruct (napply (radj_n a) v) as [w|[u x]]; cbn [resmap rpack rresmap]; [reflexivity|rewrite rto_adj_nmap; reflexivity].
Qed.

Theorem rmap_identity : rmap ridentity = ridentity.
Proof. apply radj_eq; reflexivity. Qed.

Lemma rmap_compose_depth a n : forall b, rdepth b < n -> rmap (rcompose a b) = rcompose (rmap a) (rmap b).
Proof.
  induction n as [|n IH]; intros b Hd; [lia|].
  apply rextensionality; intros v; rewrite rapply_rmap, !rapply_compose, rapply_rmap.
  destruct (rapply b v) as [w|[u ρ]] eqn:E; cbn [rresmap]; [rewrite rapply_rmap; reflexivity|].
  rewrite IH; [reflexivity|]; pose proof (rdepth_payload b v u ρ E); lia.
Qed.

Theorem rmap_compose a b : rmap (rcompose a b) = rcompose (rmap a) (rmap b).
Proof. apply (rmap_compose_depth a (S (rdepth b))); lia. Qed.

Lemma rmap_push_outer_depth h n : forall a, rdepth a < n -> rmap (rpush_outer h a) = rpush_outer h (rmap a).
Proof.
  induction n as [|n IH]; intros a Hd; [lia|].
  apply rextensionality; intros v; rewrite rapply_rmap, !rapply_push_outer, rapply_rmap.
  destruct (rapply a v) as [w|[u ρ]] eqn:E; cbn [rresmap]; [reflexivity|].
  rewrite IH; [reflexivity|]; pose proof (rdepth_payload a v u ρ E); lia.
Qed.

Theorem rmap_push_outer h a : rmap (rpush_outer h a) = rpush_outer h (rmap a).
Proof. apply (rmap_push_outer_depth h (S (rdepth a))); lia. Qed.

Theorem rmap_push_inner h t a : rmap (rpush_inner h t a) = rpush_inner h (rtmap t) (rmap a).
Proof.
  apply rextensionality; intros v; rewrite rapply_rmap, !rapply_push_inner.
  destruct (rvar_eqb v _); [destruct t; reflexivity|symmetry; apply rapply_rmap].
Qed.

Theorem rmap_lift h a : rmap (rlift h a) = rlift h (rmap a).
Proof. unfold rlift; rewrite rmap_push_inner, rmap_push_outer; reflexivity. Qed.

Theorem rtmap_shift h t : rtmap (rshift_target h t) = rshift_target h (rtmap t).
Proof. destruct t; cbn [rtmap rshift_target]; [reflexivity|rewrite rmap_push_outer; reflexivity]. Qed.

Theorem rtmap_apply_target a t : rtmap (rapply_target a t) = rapply_target (rmap a) (rtmap t).
Proof.
  destruct t as [w|u ρ]; cbn [rapply_target rtmap]; [|rewrite rmap_compose; reflexivity].
  rewrite rapply_rmap; destruct (rapply a w) as [x|[u ρ]]; reflexivity.
Qed.

End RMap.

(** ** The denotation of expressions, over a map

    [names] reads [pmap h a] as a shared definition: [a] reified on its
    own, its terms and atoms then put, mapped, at the end of the node's
    tables ([ashift] moves the expression's indices there).  The
    definition's equation is [aedenB_map], with the tables checked by
    the kernel. *)

Fixpoint ashift (ot oa : N) (e : aexpN) : aexpN :=
  match e with
  | NId => NId
  | NAtom n => NAtom (N.add n oa)
  | NCompose a b => NCompose (ashift ot oa a) (ashift ot oa b)
  | NOuter h a => NOuter h (ashift ot oa a)
  | NInner h t a => NInner h (tshiftN ot oa t) (ashift ot oa a)
  | NLift h a => NLift h (ashift ot oa a)
  end
with tshiftN (ot oa : N) (t : texpN) : texpN :=
  match t with
  | NVarE h i => NVarE h i
  | NBindE u p => NBindE (N.add u ot) (ashift ot oa p)
  | NShiftE h t => NShiftE h (tshiftN ot oa t)
  | NLookE h i a => NLookE h i (ashift ot oa a)
  end.

Fixpoint abound (nt na : N) (e : aexpN) : bool :=
  match e with
  | NId => true
  | NAtom n => N.ltb n na
  | NCompose a b => abound nt na a && abound nt na b
  | NOuter _ a => abound nt na a
  | NInner _ t a => tbound nt na t && abound nt na a
  | NLift _ a => abound nt na a
  end
with tbound (nt na : N) (t : texpN) : bool :=
  match t with
  | NVarE _ _ => true
  | NBindE u p => N.ltb u nt && abound nt na p
  | NShiftE _ t => tbound nt na t
  | NLookE _ _ a => abound nt na a
  end.

Lemma nth_error_skipn' {X} o : forall (l : list X) i, nth_error (skipn o l) i = nth_error l (o + i).
Proof. induction o as [|o IH]; intros [|x l] i; cbn; auto; destruct i; reflexivity. Qed.

Lemma nth_error_firstn' {X} n : forall (l : list X) i, i < n -> nth_error (firstn n l) i = nth_error l i.
Proof. induction n as [|n IH]; intros [|x l] [|i] H; cbn; auto; try lia; apply IH; lia. Qed.

Lemma nth_shift {X Y} (G : X -> Y) (l : list X) (l' : list Y) o i :
  firstn (length l) (skipn o l') = map G l -> i < length l -> nth_error l' (o + i) = option_map G (nth_error l i).
Proof.
  intros H Hi; rewrite <- nth_error_skipn', <- (nth_error_firstn' (length l)) by exact Hi.
  rewrite H, nth_error_map; reflexivity.
Qed.

Lemma bnth_shift {X Y} (G : X -> Y) (l : list X) (l' : list Y) o n :
  firstn (length l) (skipn (N.to_nat o) l') = map G l -> N.ltb n (N.of_nat (length l)) = true ->
  bnth (bof l') (N.add n o) = option_map G (bnth (bof l) n).
Proof.
  intros H Hn; rewrite !bnth_bof, N2Nat.inj_add, Nat.add_comm.
  apply nth_shift; [exact H|]; apply N.ltb_lt in Hn; lia.
Qed.

Section DenMap.

Context {A B : Type} (F : A -> B).

Theorem aedenB_map Le (la : list A) (aa : list (radj A)) (lb : list B) (ab : list (radj B)) ot oa :
  firstn (length la) (skipn (N.to_nat ot) lb) = map F la ->
  firstn (length aa) (skipn (N.to_nat oa) ab) = map (rmap F) aa ->
  (forall e, abound (N.of_nat (length la)) (N.of_nat (length aa)) e = true ->
     aedenB Le (bof lb) (bof ab) (ashift ot oa e) = rmap F (aedenB Le (bof la) (bof aa) e)) /\
  (forall t, tbound (N.of_nat (length la)) (N.of_nat (length aa)) t = true ->
     tedenB Le (bof lb) (bof ab) (tshiftN ot oa t) = rtmap F (tedenB Le (bof la) (bof aa) t)).
Proof.
  intros Ht Ha; apply expN_mind; intros; cbn [abound tbound] in *; simpl;
    repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end;
    repeat match goal with IH : _ = true -> ?l = _ |- context [?l] => rewrite IH by assumption; clear IH end.
  - symmetry; apply rmap_identity.
  - rewrite (bnth_shift (rmap F) aa ab oa n Ha) by assumption.
    destruct (bnth (bof aa) n); cbn [option_map]; [reflexivity|symmetry; apply rmap_identity].
  - symmetry; apply rmap_compose.
  - symmetry; apply rmap_push_outer.
  - symmetry; apply rmap_push_inner.
  - symmetry; apply rmap_lift.
  - reflexivity.
  - rewrite (bnth_shift F la lb ot u Ht) by assumption.
    destruct (bnth (bof la) u); reflexivity.
  - symmetry; apply rtmap_shift.
  - rewrite rapply_rmap; destruct (rapply _ _) as [x|[u ρ]]; reflexivity.
Qed.

End DenMap.

(** ** On scoped adjustments: [pmap] *)

Section PMap.

Context {T U : nat -> Type} (h : forall K, T K -> U K).

(** A payload term [u : T K] mapped, in the same scope. *)
Definition pmapf (x : {K & T K}) : {K & U K} := existT U (projT1 x) (h (projT1 x) (projT2 x)).

Lemma scoped_rmap N M (a : radj {K & T K}) : scoped N M (rmap pmapf a) = scoped N M a.
Proof.
  unfold scoped; cbn [radj_n rmap].
  rewrite scoped_tail_nmap, (pscopedc_nmap pmapf (fun u => eq_refl)); reflexivity.
Qed.

Definition pmap {N M} (a : adj T N M) : adj U N M :=
  mk_adj (rmap pmapf (adj_raw a)) (Is_true_s_intro (eq_trans (scoped_rmap N M _) (Is_true_s_elim (adj_ok a)))).
Arguments pmap : simpl never.
(** [cbn] would read [apply (pmap h a)] through the projection. *)
#[global] Opaque pmap.

Theorem pmap_identity {N} : pmap (@identity T N) = identity.
Proof. apply adj_eq; apply rmap_identity. Qed.

Theorem pmap_compose {N M K} (a : adj T M K) (b : adj T N M) : pmap (compose a b) = compose (pmap a) (pmap b).
Proof. apply adj_eq; apply rmap_compose. Qed.

Lemma aok_nmap K M x : aok K M (nmap pmapf x) = aok K M x.
Proof.
  unfold aok; rewrite nwfc_nmap, scoped_tail_nmap, (pscopedc_nmap pmapf (fun u => eq_refl)); reflexivity.
Qed.

End PMap.

(** The map on the representation, for pointwise equal maps. *)
Section NMapExt.

Context {A B : Type} (f f' : A -> B) (E : forall x, f x = f' x).

Fixpoint tmap_ext (t : @Repr.target A) : tmap f t = tmap f' t :=
  match t with
  | TVar y j => eq_refl
  | TBind u rho => f_equal2 TBind (E u) (nmap_ext rho)
  end
with nmap_ext (a : @nadj A) : nmap f a = nmap f' a :=
  match a with
  | NAdj r es =>
      f_equal (NAdj r)
        ((fix aext (t : atrie (@entry A)) : amap (emap f) t = amap (emap f') t :=
            match t as t0 return amap (emap f) t0 = amap (emap f') t0 with
            | AEmpty => eq_refl
            | ANode c l o r =>
                f_equal3 (ANode c) (aext l)
                  (match o as o0 return option_map (emap f) o0 = option_map (emap f') o0 with
                   | None => eq_refl
                   | Some e => f_equal Some (entry_ext e)
                   end)
                  (aext r)
            end) es)
  end
with entry_ext (e : @entry A) : emap f e = emap f' e :=
  match e with
  | Entry h ts len p =>
      f_equal (fun ts => Entry h ts len p)
        (let fix ktext (t : ktree (@Repr.target A)) : ktmap (tmap f) t = ktmap (tmap f') t :=
           match t as t0 return ktmap (tmap f) t0 = ktmap (tmap f') t0 with
           | KLeaf x => f_equal KLeaf (tmap_ext x)
           | KNode c x l r => f_equal3 (KNode c) (tmap_ext x) (ktext l) (ktext r)
           end in
         let fix spext (s : kspine (@Repr.target A)) : spmap (tmap f) s = spmap (tmap f') s :=
           match s as s0 return spmap (tmap f) s0 = spmap (tmap f') s0 with
           | SNil => eq_refl
           | SCons w t s' => f_equal2 (SCons w) (ktext t) (spext s')
           end in
         match ts as ts0 return kmap (tmap f) ts0 = kmap (tmap f') ts0 with
         | KNil => eq_refl
         | KSeq c w t s => f_equal2 (KSeq c w) (ktext t) (spext s)
         end)
  end.

End NMapExt.

(** The map on the representation, after another: their composite. *)
Section NMapComp.

Context {A B C : Type} (g : A -> B) (f : B -> C) (f' : A -> C) (E : forall x, f (g x) = f' x).

Fixpoint tmap_comp (t : @Repr.target A) : tmap f (tmap g t) = tmap f' t :=
  match t with
  | TVar y j => eq_refl
  | TBind u rho => f_equal2 TBind (E u) (nmap_comp rho)
  end
with nmap_comp (a : @nadj A) : nmap f (nmap g a) = nmap f' a :=
  match a with
  | NAdj r es =>
      f_equal (NAdj r)
        ((fix aext (t : atrie (@entry A)) : amap (emap f) (amap (emap g) t) = amap (emap f') t :=
            match t as t0 return amap (emap f) (amap (emap g) t0) = amap (emap f') t0 with
            | AEmpty => eq_refl
            | ANode c l o r =>
                f_equal3 (ANode c) (aext l)
                  (match o as o0 return option_map (emap f) (option_map (emap g) o0) = option_map (emap f') o0 with
                   | None => eq_refl
                   | Some e => f_equal Some (entry_comp e)
                   end)
                  (aext r)
            end) es)
  end
with entry_comp (e : @entry A) : emap f (emap g e) = emap f' e :=
  match e with
  | Entry h ts len p =>
      f_equal (fun ts => Entry h ts len p)
        (let fix ktext (t : ktree (@Repr.target A)) : ktmap (tmap f) (ktmap (tmap g) t) = ktmap (tmap f') t :=
           match t as t0 return ktmap (tmap f) (ktmap (tmap g) t0) = ktmap (tmap f') t0 with
           | KLeaf x => f_equal KLeaf (tmap_comp x)
           | KNode c x l r => f_equal3 (KNode c) (tmap_comp x) (ktext l) (ktext r)
           end in
         let fix spext (s : kspine (@Repr.target A)) : spmap (tmap f) (spmap (tmap g) s) = spmap (tmap f') s :=
           match s as s0 return spmap (tmap f) (spmap (tmap g) s0) = spmap (tmap f') s0 with
           | SNil => eq_refl
           | SCons w t s' => f_equal2 (SCons w) (ktext t) (spext s')
           end in
         match ts as ts0 return kmap (tmap f) (kmap (tmap g) ts0) = kmap (tmap f') ts0 with
         | KNil => eq_refl
         | KSeq c w t s => f_equal2 (KSeq c w) (ktext t) (spext s)
         end)
  end.

End NMapComp.

(** Two maps, one after the other: their composite. *)
Theorem pmap_pmap {T V U : nat -> Type} (h : forall K, V K -> U K) (g : forall K, T K -> V K)
    {N M} (a : adj T N M) : pmap h (pmap g a) = pmap (fun K u => h K (g K u)) a.
Proof.
  Transparent pmap.
  apply adj_eq; unfold pmap; cbn [adj_raw]; apply radj_eq; cbn [rmap radj_n].
  apply nmap_comp; intros [K u]; reflexivity.
Qed.
#[global] Opaque pmap.

(** Pointwise equal maps map an adjustment alike. *)
Theorem pmap_ext {T U : nat -> Type} (h h' : forall K, T K -> U K) (E : forall K u, h K u = h' K u)
    {N M} (a : adj T N M) : pmap h a = pmap h' a.
Proof.
  Transparent pmap.
  apply adj_eq; unfold pmap; cbn [adj_raw]; apply radj_eq; cbn [rmap radj_n].
  apply nmap_ext; intros [K u]; unfold pmapf; cbn [projT1 projT2]; rewrite E; reflexivity.
Qed.
#[global] Opaque pmap.

(** [pmap h a], written [h <$> a]: [h] on [a]'s payloads. *)
Notation "h <$> a" := (pmap h a) (at level 50, left associativity).

(** ** Under a binder of another sort: the payloads weakened *)

(** The root step shifting sort [j] by [c]. *)
Fixpoint wsh (t : list bool) (n j c : nat) {struct n} :
  forall V : vec n, dsc (restrS t n (single j)) (cnt t n) (restr t n V) (restr t n (upd n j (c + get n j V) V))
                        (restr t n V) (restr t n (upd n j (c + get n j V) V)).
Proof.
  destruct n as [|n]; intros V; [exact tt|].
  destruct j as [|j]; cbn [cnt restr restrS upd single hd tl first second get] in *; destruct (hd t).
  - exact (pair (act ext_here) (rhere0 (tl t) n (second V))).
  - exact (rhere0 (tl t) n (second V)).
  - exact (pair (pas ext_here) (wsh (tl t) n j c (second V))).
  - exact (wsh (tl t) n j c (second V)).
Defined.

(** The same, in a payload's scopes: [gi] at [k]. *)
Fixpoint rsh (t : list bool) (n gi j k c : nat) {struct n} :
  forall (Bo : vec n), j <> gi ->
  dsc (restrS t n (single j)) (cnt t n) (restr t n (upd n gi k Bo)) (restr t n (upd n gi k (upd n j (c + get n j Bo) Bo)))
      (restr t n (upd n gi k Bo)) (restr t n (upd n gi k (upd n j (c + get n j Bo) Bo))).
Proof.
  destruct n as [|n]; intros Bo H; [exact tt|].
  destruct gi as [|gi], j as [|j]; [exfalso; exact (H eq_refl)| | |];
    cbn [cnt restr restrS upd single hd tl first second get] in *; destruct (hd t).
  - exact (pair (pas ext_here) (wsh (tl t) n j c (second Bo))).
  - exact (wsh (tl t) n j c (second Bo)).
  - exact (pair (act ext_here) (rhere0 (tl t) n (upd n gi k (second Bo)))).
  - exact (rhere0 (tl t) n (upd n gi k (second Bo))).
  - exact (pair (pas ext_here) (rsh (tl t) n gi j k c (second Bo) (fun E => H (f_equal S E)))).
  - exact (rsh (tl t) n gi j k c (second Bo) (fun E => H (f_equal S E))).
Defined.

Section MOther.
Context {n : nat} (sig : list (fam n)) (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).
Context (i : nat) (Ht : Is_true_s (nthb (plus_r 0 i) (f_mask (fnth sig i)))).
Local Notation Fi := (fnth sig i).
Local Notation gi := (plus_r 0 i).
Local Notation t := (f_mask Fi).
Context (jp : nat) (Hj : Is_true_s (nthb (plus_r 0 jp) (f_mask (fnth sig jp))))
  (HneS : Is_true_s (negb (Nat.eqb (plus_r 0 jp) (plus_r 0 i)))).

Lemma Hne : plus_r 0 jp <> plus_r 0 i.
Proof. pose proof (Is_true_s_elim HneS) as H; apply Bool.negb_true_iff, Nat.eqb_neq in H; exact H. Qed.
Local Notation j := (plus_r 0 jp).
Context (c : nat) (Bo : vec n).

(** The other sorts' scopes, past [c] more binders of sort [j]. *)
Definition Bo' : vec n := upd n j (c + get n j Bo) Bo.

Lemma wE k : nthb j (single j) = true -> get n j (upd n gi k Bo') = c + get n j (upd n gi k Bo).
Proof.
  intros _; unfold Bo'; pose proof (f_mask_lt _ _ (Is_true_s_elim Hj)) as Hl.
  pose proof Hne as Hne'; apply Nat.eqb_neq in Hne'; rewrite !get_upd, Hne', Nat.eqb_refl; apply Nat.ltb_lt in Hl; rewrite Hl; reflexivity.
Qed.

(** A payload weakened: sort [j] shifted by [c], by the family's function. *)
Definition wsub (k : nat) : sub sig Fi (restr t n (upd n gi k Bo)) (restr t n (upd n gi k Bo')) :=
  mksub (single j) (upd n gi k Bo) (upd n gi k Bo')
    (aparts sig 0 jp (off_part j) eq_refl
       (shift_part (fnth sig jp) j (cget sig 0 jp cs) c (Is_true_s_elim Hj) (wE k)) cs Hw)
    (rsh t n gi j k c Bo Hne).

Definition wkp (k : nat) (u : pterm sig i Bo k) : pterm sig i Bo' k := kget sig sig i ks _ _ (wsub k) u.

End MOther.

Lemma cnt_lt t n g : nthb g t = true -> g < n -> cnt t g < cnt t n.
Proof.
  revert t g; induction n as [|n IH]; intros t g Hg Hl; [lia|].
  destruct g as [|g]; cbn [cnt nthb] in *; [rewrite Hg; lia|].
  destruct (hd t); specialize (IH (tl t) g Hg ltac:(lia)); lia.
Qed.

Ltac mp_ne Hq Hqi :=
  match goal with |- context [mpart ?l ?o ?q (aparts ?l ?o ?i ?f ?EG ?p ?cs ?hw)] =>
    let E := fresh in destruct (mpart_aparts_ne l o i q _ _ _ _ f EG p cs hw Hq Hqi) as (? & ? & E); rewrite E; clear E end.

Lemma wfs_nth {n} (l : list (fam n)) : forall o q, Is_true_s (wfs l o) -> q < length l -> nthb (plus_r o q) (f_mask (fnth l q)) = true.
Proof.
  induction l as [|s l IH]; intros o q H Hq; [cbn in Hq; lia|].
  destruct q as [|q]; [exact (wf_hd H)|exact (IH (S o) q (wf_tl H) ltac:(cbn in Hq; lia))].
Qed.

Lemma plus_r_inj q q' : plus_r 0 q = plus_r 0 q' -> q = q'.
Proof. rewrite !plus_r_spec; lia. Qed.

(** *** The law *)
Section MOther2.
Context {n : nat} (sig : list (fam n)) (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).
Context (i : nat) (Ht : Is_true_s (nthb (plus_r 0 i) (f_mask (fnth sig i)))).
Local Notation Fi := (fnth sig i).
Local Notation gi := (plus_r 0 i).
Local Notation t := (f_mask Fi).
Context (jp : nat) (Hj : Is_true_s (nthb (plus_r 0 jp) (f_mask (fnth sig jp))))
  (HneS : Is_true_s (negb (Nat.eqb (plus_r 0 jp) (plus_r 0 i)))).

Local Notation Hne := (Hne i jp HneS).
Local Notation j := (plus_r 0 jp).
Local Notation tj := (f_mask (fnth sig jp)).
Context (c : nat) (Bo : vec n).
Context (Hv : kl_vars sig ks cs).
Local Notation Bo' := (Bo' jp c Bo).
Local Notation wsub := (wsub sig Hw cs i jp Hj HneS c Bo).

Lemma B12 k g : g <> j -> get n g (upd n gi k Bo') = get n g (upd n gi k Bo).
Proof.
  intros Hg; unfold MultiPMap.Bo'; rewrite !get_upd.
  destruct (Nat.eqb g gi); [reflexivity|].
  apply Nat.eqb_neq in Hg; rewrite Hg; reflexivity.
Qed.

Lemma pc_j k L sh1 sh2 (Hs1 : Is_true_s (shb sig i Bo L k sh1)) (Hs2 : Is_true_s (shb sig i Bo' L k sh2)) m1 m2
    (E : get n j sh1 = c + get n j sh2) :
  partcomp sig (fnth sig jp) j (kget sig sig jp ks) (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2))
    (mpart sig 0 jp (sf (wsub k))) (mpart sig 0 jp (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2)))
    (mpart sig 0 jp (sf (nsub sig i Ht Bo Hw cs sh1 k Hs1 m1))).
Proof.
  pose proof (fnth_lt _ _ _ (Is_true_s_elim Hj)) as Hjl.
  pose proof (Is_true_s_elim Hj) as Hjm; pose proof (f_mask_lt _ _ Hjm) as Hjn.
  assert (Hji : jp <> i) by (intros Eji; apply Hne; rewrite Eji; reflexivity).
  unfold MultiPMap.wsub, nsub; cbn [sf sS sB sM sx].
  rewrite mpart_aparts_eq by exact Hjl.
  mp_ne Hjl Hji. mp_ne Hjl Hji.
  intros Hh K' Lm' L' xh xf xg v.
  pose proof (dsel_spec _ (cnt tj j) _ _ _ _ _ xf (cnt_lt _ _ _ Hjm Hjn)) as Df.
  destruct (dsel _ (cnt tj j) xf) as [Hf|co].
  2: { exfalso; rewrite nthb_restrS, nthb_single, Nat.eqb_refl in Df by assumption; destruct Df; discriminate. }
  pose proof (Hv jp Hjl) as HV; unfold kl_var_at in HV.
  cbv beta delta [shift_part]; rewrite HV; clear HV; cbn [sf sS sB sM sx].
  mp_ne Hjl Hji; cbv beta; unfold at_var_gen; cbn [sx sS sB sM sf].
  pose proof (dsel_spec _ (cnt tj j) _ _ _ _ _ xg (cnt_lt _ _ _ Hjm Hjn)) as Dg.
  destruct (dsel _ (cnt tj j) xg) as [Hg|co].
  2: { exfalso; rewrite nthb_restrS, nthb_allT in Dg by assumption; destruct Dg; discriminate. }
  cbv beta delta [shift_part]. f_equal; apply var_eq; cbn [var_raw].
  destruct (kd_eqs tj xh j Hjm Hjn) as [H1 _].
  destruct (kd_eqs tj xf j Hjm Hjn) as [H2 H3].
  destruct (kd_eqs tj xg j Hjm Hjn) as [H4 _].
  rewrite nthb_single, Nat.eqb_refl in H3.
  assert (Ed1 : dsc_depth _ (cnt tj j) xh = dsc_depth _ (cnt tj j) xf) by lia.
  assert (Ed2 : dsc_depth _ (cnt tj j) xg = dsc_depth _ (cnt tj j) xf) by lia.
  rewrite Ed1, Ed2, shc_shc, E, Nat.add_comm; reflexivity.
Qed.
Lemma pc_o k L sh1 sh2 (Hs1 : Is_true_s (shb sig i Bo L k sh1)) (Hs2 : Is_true_s (shb sig i Bo' L k sh2)) m1 m2
    q (Hq : q < length sig) (Hqi : q <> i) (Hqj : q <> jp) (E : get n (plus_r 0 q) sh1 = get n (plus_r 0 q) sh2) :
  partcomp sig (fnth sig q) (plus_r 0 q) (kget sig sig q ks) (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2))
    (mpart sig 0 q (sf (wsub k))) (mpart sig 0 q (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2)))
    (mpart sig 0 q (sf (nsub sig i Ht Bo Hw cs sh1 k Hs1 m1))).
Proof.
  pose proof (wfs_nth sig 0 q Hw Hq) as Hqm; pose proof (f_mask_lt _ _ Hqm) as Hqn.
  assert (Hgj : plus_r 0 q <> j) by (intros Eq; apply plus_r_inj in Eq; contradiction).
  unfold MultiPMap.wsub, nsub; cbn [sf sS sB sM sx].
  mp_ne Hq Hqj. mp_ne Hq Hqi. mp_ne Hq Hqi. cbv beta.
  intros Hh K' Lm' L' xh xf xg v.
  pose proof (dsel_spec _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) _ _ _ _ _ xf (cnt_lt _ _ _ Hqm Hqn)) as Df.
  apply Nat.eqb_neq in Hgj as Hgj'.
  destruct (dsel _ _ xf) as [Hf|co]; [rewrite nthb_restrS, nthb_single, Hgj' in Df by assumption; discriminate Df|].
  intros Hg'; cbv beta delta [shift_part]; f_equal; apply var_eq; cbn [var_raw].
  rewrite (proj2 Df v), E.
  destruct (kd_eqs _ xh _ Hqm Hqn) as [H1 _].
  destruct (kd_eqs _ xf _ Hqm Hqn) as [H2 H3].
  destruct (kd_eqs _ xg _ Hqm Hqn) as [H4 _].
  rewrite nthb_single, Hgj' in H3; rewrite (B12 k _ Hgj) in H4.
  assert (Ed : dsc_depth _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) xh = dsc_depth _ (cnt (f_mask (fnth sig q)) (plus_r 0 q)) xg) by lia.
  rewrite Ed; reflexivity.
Qed.

Definition cj : nat := if nthb j t then c else 0.

(** The shifts of two steps, those of the first past the second's by [c] in [j]. *)
Definition Rsh (sh1 sh2 : vec n) : Prop := forall g, g < n -> get n g sh1 = (if Nat.eqb g j then cj else 0) + get n g sh2.

Lemma pc_i k L sh1 sh2 (Hs1 : Is_true_s (shb sig i Bo L k sh1)) (Hs2 : Is_true_s (shb sig i Bo' L k sh2)) m1 m2
    (HR : Rsh sh1 sh2)
    (Hm : forall K1 K2 L' (d1 : dstep sig i Bo k (get _ (cnt t gi) L) K1 L') (d2 : dstep sig i Bo' k (get _ (cnt t gi) L) K2 L') v1 v2,
          var_raw v1 = var_raw v2 -> vd (dext sig i Ht Bo _ _ _ _ d1) = vd (dext sig i Ht Bo' _ _ _ _ d2) ->
          Rsh (sh_of sig i Bo d1) (sh_of sig i Bo' d2) -> m1 K1 L' d1 v1 = m2 K2 L' d2 v2) :
  partcomp sig Fi gi (kget sig sig i ks) (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2))
    (mpart sig 0 i (sf (wsub k))) (mpart sig 0 i (sf (nsub sig i Ht Bo' Hw cs sh2 k Hs2 m2)))
    (mpart sig 0 i (sf (nsub sig i Ht Bo Hw cs sh1 k Hs1 m1))).
Proof.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn.
  pose proof (fnth_lt _ _ _ Hgm) as Hil.
  assert (Hij : i <> jp) by (intros Eji; apply Hne; rewrite Eji; reflexivity).
  unfold MultiPMap.wsub, nsub; cbn [sf sS sB sM sx].
  mp_ne Hil Hij. rewrite !mpart_aparts_eq by exact Hil. cbv beta.
  intros Hh K' Lm' L' xh xf xg v.
  pose proof (dsel_spec _ (cnt t gi) _ _ _ _ _ xf (cnt_lt _ _ _ Hgm Hgn)) as Df.
  assert (Hgj : gi <> j) by (intros Eq; exact (Hne (eq_sym Eq))).
  apply Nat.eqb_neq in Hgj as Hgj'.
  destruct (dsel _ _ xf) as [Hf|co]; [rewrite nthb_restrS, nthb_single, Hgj' in Df by assumption; discriminate Df|].
  intros Hg'; apply Hm.
  - exact (eq_sym (proj2 Df v)).
  - cbn [dext vd dx dS dB dM dsh].
    destruct (kd_eqs _ xh _ Hgm Hgn) as [H1 _].
    destruct (kd_eqs _ xf _ Hgm Hgn) as [H2 H3].
    destruct (kd_eqs _ xg _ Hgm Hgn) as [H4 _].
    rewrite nthb_single, Hgj' in H3; rewrite !get_upd, Nat.eqb_refl in H1, H2, H3, H4; lia.
  - intros g Hg; unfold sh_of; rewrite !get_tabulate by exact Hg; cbn [dx dsh dS dB dM].
    destruct (Nat.eqb g gi) eqn:Eg.
    + apply Nat.eqb_eq in Eg; subst g; rewrite Hgj'; reflexivity.
    + destruct (nthb g t) eqn:Et.
      * destruct (kd_eqs _ xh _ Et Hg) as [H1 _].
        destruct (kd_eqs _ xf _ Et Hg) as [H2 H3].
        destruct (kd_eqs _ xg _ Et Hg) as [H4 _].
        rewrite nthb_single in H3; rewrite (HR g Hg).
        destruct (Nat.eqb g j) eqn:Ej.
        -- apply Nat.eqb_eq in Ej; subst g; lia.
        -- apply Nat.eqb_neq in Ej; rewrite (B12 k _ Ej) in H4; lia.
      * destruct (Nat.eqb g j) eqn:Ej; [|reflexivity].
        apply Nat.eqb_eq in Ej; subst g; unfold cj; rewrite Et; reflexivity.
Qed.

Context (HLi : kl_laws sig ks cs Fi (kget sig sig i ks)).
Local Notation kli := (kget sig sig i ks).
Local Notation ag Bx := (ag0 sig i Ht Bx Hw cs kli).
Local Notation wk := (wkp sig Hw cs ks i jp Hj HneS c Bo).


Lemma other_gen m : forall ρ, nnest ρ < m -> forall Kx Mx s L0 HL0 Hx Hx' K1 K2 L
    (d1 : dstep sig i Bo Kx L0 K1 L) (d2 : dstep sig i Bo' Kx L0 K2 L) v1 v2,
  var_raw v1 = var_raw v2 -> vd (dext sig i Ht Bo _ _ _ _ d1) = vd (dext sig i Ht Bo' _ _ _ _ d2) ->
  Rsh (sh_of sig i Bo d1) (sh_of sig i Bo' d2) ->
  ag Bo ρ Kx Mx s L0 HL0 Hx K1 L d1 v1 = ag Bo' (nmap (pmapf wk) ρ) Kx Mx s L0 HL0 Hx' K2 L d2 v2.
Proof.
  induction m as [|m IH]; intros ρ Hn Kx Mx s L0 HL0 Hx Hx' K1 K2 L d1 d2 v1 v2 Er Dd HR; [lia|].
  pose proof (Is_true_s_elim Hx) as Hx0.
  destruct (option_cases (v_label (var_raw v1))) as [[y El]|El];
    [|destruct (lt_dec (v_index (var_raw v1)) (vd (dext sig i Ht Bo _ _ _ _ d1))) as [Hi|Hi]].
  2: { pose proof (W_inner (dext sig i Ht Bo _ _ _ _ d1) _ El Hi) as H.
       assert (H' : Is_true_s (wf_var (get _ (cnt t gi) L) (var_raw v2))) by (rewrite <- Er; exact H).
       rewrite (ag0_inner sig i Ht Bo Hw cs kli _ _ _ _ _ _ _ d1 v1 H El Hi).
       assert (El2 : v_label (var_raw v2) = None) by (rewrite <- Er; exact El).
       assert (Hi2 : v_index (var_raw v2) < vd (dext sig i Ht Bo' _ _ _ _ d2)) by (rewrite <- Er, <- Dd; exact Hi).
       rewrite (ag0_inner sig i Ht Bo' Hw cs kli _ _ _ _ _ _ _ d2 v2 H' El2 Hi2).
       unfold vres; f_equal; apply var_eq; exact Er. }
  all: assert (Hr1 : outer (vd (dext sig i Ht Bo _ _ _ _ d1)) (var_raw v1)) by (unfold outer; intros; first [lia|congruence]).
  all: assert (Hr2 : outer (vd (dext sig i Ht Bo' _ _ _ _ d2)) (var_raw v2)) by (rewrite <- Er, <- Dd; exact Hr1).
  all: assert (Ed : rdown (vd (dext sig i Ht Bo' _ _ _ _ d2)) (var_raw v2) = rdown (vd (dext sig i Ht Bo _ _ _ _ d1)) (var_raw v1)) by (rewrite Er, Dd; reflexivity).
  all: pose proof (outer_down_wf (dext sig i Ht Bo _ _ _ _ d1) v1 Hr1) as Hv'.
  all: pose proof (napply_nmap (pmapf wk) ρ (rdown (vd (dext sig i Ht Bo' _ _ _ _ d2)) (var_raw v2))) as En; rewrite Ed in En.
  all: destruct (napply ρ (rdown (vd (dext sig i Ht Bo _ _ _ _ d1)) (var_raw v1))) as [w|[u ρ']] eqn:E; cbn [resmap] in En; rewrite <- Ed in En.
  1,3: assert (H : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (s + vd (dext sig i Ht Bo _ _ _ _ d1)) w)))
         by (apply Is_true_s_intro, (pay_var_wf ρ Kx Mx s L0 (dext sig i Ht Bo _ _ _ _ d1) (rdown (vd (dext sig i Ht Bo _ _ _ _ d1)) (var_raw v1)) w Hx0);
             [apply Nat.eqb_eq, Is_true_s_elim, HL0|exact Hv'|exact E]);
       assert (H' : Is_true_s (wf_var (get _ (cnt t gi) L) (rup (s + vd (dext sig i Ht Bo' _ _ _ _ d2)) w))) by (rewrite <- Dd; exact H);
       rewrite (ag0_var sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ d1 v1 w H Hr1 E);
       rewrite (ag0_var sig i Ht Bo' Hw cs kli ks HLi _ _ _ _ _ _ _ d2 v2 w H' Hr2 En);
       unfold vres; f_equal; apply var_eq; cbn [var_raw]; rewrite Dd; reflexivity.
  all: assert (Hρ : Is_true_s (aok (projT1 u) Mx ρ')) by (apply Is_true_s_intro, (pay_payload_ok ρ Kx Mx _ u ρ' Hx0 Hv' E)).
  all: assert (Hρ'' : Is_true_s (aok (projT1 u) Mx (nmap (pmapf wk) ρ')))
         by (apply Is_true_s_intro; rewrite aok_nmap; exact (Is_true_s_elim Hρ)).
  all: pose proof (W_HL Mx s (dext sig i Ht Bo' _ _ _ _ d2) HL0) as HL2.
  all: assert (HL1 : Is_true_s (Nat.eqb (get _ (cnt t gi) L) ((s + vd (dext sig i Ht Bo _ _ _ _ d1)) + Mx))) by (rewrite Dd; exact HL2).
  all: rewrite (ag0_pay sig i Ht Bo Hw cs kli ks HLi _ _ _ _ _ _ _ d1 v1 u ρ' HL1 Hρ Hr1 E).
  all: rewrite (ag0_pay sig i Ht Bo' Hw cs kli ks HLi _ _ _ _ _ _ _ d2 v2 (pmapf wk u) (nmap (pmapf wk) ρ') HL2 Hρ'' Hr2 En).
  all: assert (Es : ag Bo ρ' (projT1 u) Mx (s + vd (dext sig i Ht Bo _ _ _ _ d1)) (get _ (cnt t gi) L) HL1 Hρ
                    = ag Bo ρ' (projT1 u) Mx (s + vd (dext sig i Ht Bo' _ _ _ _ d2)) (get _ (cnt t gi) L) HL2 Hρ)
         by (generalize HL1; rewrite Dd; intros; reflexivity).
  all: rewrite Es; clear Es.
  all: pose proof (napply_depth_aok _ _ _ _ _ _ Hx0 E) as Hdep.
  all: unfold pres; cbn [projT1 projT2 pmapf]; symmetry; unfold wkp; apply (kl_comp _ _ _ _ _ HLi); split.
  1,3: intros g Hg; cbn [sS nsub MultiPMap.wsub]; rewrite nthb_allT by exact (f_mask_lt _ _ Hg); rewrite Bool.orb_true_r; reflexivity.
  all: apply mcomp_intro; intros q Hq Hu.
  all: destruct (Nat.eq_dec q i) as [->|Hqi];
         [ apply pc_i; [exact HR|];
           intros K1' K2' L' d1' d2' w1 w2 Ew Edw HRw; apply (IH ρ'); [lia|exact Ew|exact Edw|exact HRw]
         | destruct (Nat.eq_dec q jp) as [->|Hqj] ].
  1,3: apply pc_j; pose proof (f_mask_lt _ _ Hu) as Hjn; rewrite (HR _ Hjn), Nat.eqb_refl; unfold cj; rewrite Hu; reflexivity.
  all: apply pc_o; [exact Hq|exact Hqi|exact Hqj|].
  all: pose proof (f_mask_lt _ _ Hu) as Hgn; rewrite (HR _ Hgn).
  all: assert (Hgj : plus_r 0 q <> j) by (intros Eq; apply plus_r_inj in Eq; contradiction).
  all: apply Nat.eqb_neq in Hgj; rewrite Hgj; reflexivity.
Qed.

(** Under a binder of another sort: the payloads weakened. *)
Theorem asub_other {N M} (a : adj (pterm sig i Bo) N M) (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x1 : kdesc (f_mask F) (single gi) (upd n gi N Bo) (upd n gi M Bo) K L)
    (x2 : kdesc (f_mask F) (single gi) (upd n gi N Bo') (upd n gi M Bo') K L) tm :
  k K L (asub_at sig i Ht Bo Hw cs kli a F x1) tm = k K L (asub_at sig i Ht Bo' Hw cs kli (pmap wk a) F x2) tm.
Proof.
  apply (kl_ext _ _ _ _ _ HF); split; [reflexivity|]; cbn [asub_at sf].
  apply mext_aparts; [intros; apply off_ext|].
  intros _ H1 H2 K' L' y1 y2 v; rewrite !amorph_ag0.
  pose proof (Is_true_s_elim Ht) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn.
  apply (other_gen (S (nnest (radj_n (adj_raw a))))); [lia|reflexivity| |].
  - cbn [dext vd dx dS dB dM dsh].
    pose proof (step_K sig i Ht Bo y1 _ Hgm) as E1; pose proof (step_K sig i Ht Bo' y2 _ Hgm) as E2.
    rewrite Nat.eqb_refl in E1, E2; lia.
  - intros g Hg; unfold sh_of, zeros; rewrite !get_tabulate by exact Hg; cbn [dx dsh dS dB dM].
    rewrite !get_tabulate by exact Hg.
    assert (Hgj : gi <> j) by (intros Eq; exact (Hne (eq_sym Eq))).
    destruct (Nat.eqb g gi) eqn:Eg.
    + apply Nat.eqb_eq in Eg; subst g; apply Nat.eqb_neq in Hgj; rewrite Hgj; reflexivity.
    + destruct (nthb g t) eqn:Et.
      * pose proof (step_K sig i Ht Bo y1 _ Et) as E1; pose proof (step_K sig i Ht Bo' y2 _ Et) as E2.
        rewrite Eg in E1, E2; unfold MultiPMap.Bo' in E2 |- *; rewrite get_upd in E2.
        destruct (Nat.eqb g j) eqn:Ej.
        -- apply Nat.eqb_eq in Ej; subst g; unfold cj; rewrite Et.
           assert (Hl : Nat.ltb (plus_r 0 jp) n = true) by (apply Nat.ltb_lt; exact Hg); rewrite Hl in E2; lia.
        -- lia.
      * destruct (Nat.eqb g j) eqn:Ej; [|reflexivity].
        apply Nat.eqb_eq in Ej; subst g; unfold cj; rewrite Et; reflexivity.
Qed.

End MOther2.

(** *** Several sorts: under a binder of an inactive sort, every entry's payloads weakened *)
Section MOther3.
Context {n : nat} (sig : list (fam n)) (Hw : Is_true_s (wfs sig 0)) (cs : ctors sig 0) (ks : klts sig sig).
Context (S0 : list bool) (Hv : kl_vars sig ks cs)
  (HLs : forall q, q < length sig -> kl_laws sig ks cs (fnth sig q) (kget sig sig q ks)).
Context (jp : nat) (Hj : Is_true_s (nthb (plus_r 0 jp) (f_mask (fnth sig jp)))) (Hjoff : nthb (plus_r 0 jp) S0 = false) (c : nat).
Local Notation j := (plus_r 0 jp).

Lemma neS q b (Eb : nthb (plus_r 0 q) S0 = b) (Ebt : b = true) : Is_true_s (negb (Nat.eqb j (plus_r 0 q))).
Proof.
  rewrite Ebt in Eb; apply Is_true_s_intro, Bool.negb_true_iff, Nat.eqb_neq; intros E.
  rewrite <- E, Hjoff in Eb; discriminate.
Qed.

(** The shifts of steps from the payloads' scopes and from them past [c] more of [j]. *)
Lemma sh_rel q Bo {Kx L0 K1 K2 L} (d1 : dstep sig q Bo Kx L0 K1 L) (d2 : dstep sig q (Bo' jp c Bo) Kx L0 K2 L)
    g (Hg : g < n) (Eg : g <> plus_r 0 q) (Et : nthb g (f_mask (fnth sig q)) = true) :
  get n g (sh_of sig q Bo d1) = (if Nat.eqb g j then c else 0) + get n g (sh_of sig q (Bo' jp c Bo) d2).
Proof.
  pose proof (sh_of_L sig q Bo d1 g Hg Eg Et) as S1; pose proof (sh_of_L sig q (Bo' jp c Bo) d2 g Hg Eg Et) as S2.
  rewrite S1 in S2; unfold MultiPMap.Bo' in S2 |- *; rewrite get_upd in S2.
  destruct (Nat.eqb g j) eqn:Ej; cbv beta iota in S2 |- *; [|lia].
  apply Nat.eqb_eq in Ej; subst g; apply Nat.ltb_lt in Hg; rewrite Hg in S2; lia.
Qed.

(** An entry's payloads weakened past [c] binders of sort [j]. *)
Definition wkentb (q : nat) (b : bool) (Eb : nthb (plus_r 0 q) S0 = b) :
    ent b (fnth sig q) (plus_r 0 q) -> ent b (fnth sig q) (plus_r 0 q) :=
  match b as b0 return nthb (plus_r 0 q) S0 = b0 -> ent b0 (fnth sig q) (plus_r 0 q) -> ent b0 (fnth sig q) (plus_r 0 q) with
  | true => fun Eb e =>
      {| sd_Bo := Bo' jp c (sd_Bo _ _ e); sd_N := sd_N _ _ e; sd_M := sd_M _ _ e;
         sd_a := pmap (wkp sig Hw cs ks q jp Hj (neS q true Eb eq_refl) c (sd_Bo _ _ e)) (sd_a _ _ e) |}
  | false => fun _ e => e
  end Eb.

Definition wdata (d : mdata S0 sig 0) : mdata S0 sig 0 :=
  mfrom S0 sig 0 (fun q => wkentb q (nthb (plus_r 0 q) S0) eq_refl (mdget S0 sig 0 q d)).

Lemma ecast_wkentb q b Eb (E : true = b) e (Hn : Is_true_s (negb (Nat.eqb j (plus_r 0 q)))) :
  ecast E (wkentb q b Eb e)
  = {| sd_Bo := Bo' jp c (sd_Bo _ _ (ecast E e)); sd_N := sd_N _ _ (ecast E e); sd_M := sd_M _ _ (ecast E e);
       sd_a := pmap (wkp sig Hw cs ks q jp Hj Hn c (sd_Bo _ _ (ecast E e))) (sd_a _ _ (ecast E e)) |}.
Proof. destruct E; reflexivity. Qed.

Theorem msub_other V W d Hok Hok' (F : fam n) (k : klt sig F) (HF : kl_laws sig ks cs F k) {K L}
    (x1 : kdesc (f_mask F) S0 V W K L)
    (x2 : kdesc (f_mask F) S0 (upd n j (c + get n j V) V) (upd n j (c + get n j W) W) K L) t :
  k K L (msub_at sig Hw cs ks S0 V W d Hok F x1) t = k K L (msub_at sig Hw cs ks S0 _ _ (wdata d) Hok' F x2) t.
Proof.
  apply (kl_ext _ _ _ _ _ HF); split; [reflexivity|]; cbn [msub_at sf sS sB sM sx].
  apply mext_intro; intros q Hq _; rewrite !mpart_mbuild by exact Hq.
  intros H1 H2 K' L' y1 y2 v.
  destruct (nthb (plus_r 0 q) S0) eqn:Eb.
  2: { exfalso; exact (pof_off sig Hw S0 q Eb H1). }
  assert (Ebt : true = nthb (plus_r 0 q) S0) by (symmetry; exact Eb).
  rewrite (pof_act sig Hw cs ks S0 q _ _ _ _ H1 K' L' y1 v Ebt), (pof_act sig Hw cs ks S0 q _ _ _ _ H2 K' L' y2 v Ebt).
  repeat match goal with |- context [okb_cast ?a ?b ?c ?d ?e ?f ?g ?h ?i] =>
    let Hc := fresh "Hc" in generalize (okb_cast a b c d e f g h i); intros Hc end.
  pose proof (neS q _ Eb eq_refl) as Hn.
  revert Hc Hc0; unfold wdata; rewrite mdget_mfrom by exact Hq.
  rewrite (ecast_wkentb q _ eq_refl Ebt _ Hn); intros Hc Hc0.
  set (e := ecast Ebt (mdget S0 sig 0 q d)) in *.
  pose proof (Is_true_s_elim (Is_true_s_andl _ _ Hc)) as Hgm; pose proof (f_mask_lt _ _ Hgm) as Hgn.
  assert (Hqj : plus_r 0 q <> j) by (pose proof (Is_true_s_elim Hn) as X; apply Bool.negb_true_iff, Nat.eqb_neq in X; congruence).
  rewrite !amorph_ag0.
  apply (other_gen sig Hw cs ks q (Is_true_s_andl _ _ Hc) jp Hj Hn c (sd_Bo _ _ e) Hv (HLs q Hq) (S (nnest (radj_n (adj_raw (sd_a _ _ e))))));
    [apply Nat.lt_succ_diag_r|reflexivity| |].
  - cbn [dext vd dx dS dB dM dsh].
    destruct (kd_eqs _ y1 _ Hgm Hgn) as [E1 _]; destruct (kd_eqs _ y2 _ Hgm Hgn) as [E2 _].
    apply Nat.eqb_neq in Hqj; rewrite get_upd, Hqj in E2; lia.
  - intros g Hg; unfold Rsh, cj.
    destruct (Nat.eqb g (plus_r 0 q)) eqn:Eg.
    + apply Nat.eqb_eq in Eg; subst g; unfold sh_of; rewrite !get_tabulate by exact Hg; rewrite Nat.eqb_refl.
      apply Nat.eqb_neq in Hqj; rewrite Hqj; reflexivity.
    + apply Nat.eqb_neq in Eg.
      destruct (nthb g (f_mask (fnth sig q))) eqn:Et.
      * etransitivity; [eapply (sh_rel q _ _ _ g Hg Eg Et)|].
        destruct (Nat.eqb g j) eqn:Ej; [|reflexivity].
        apply Nat.eqb_eq in Ej; subst g; rewrite Et; reflexivity.
      * unfold sh_of; rewrite !get_tabulate by exact Hg.
        apply Nat.eqb_neq in Eg; rewrite Eg, Et.
        destruct (Nat.eqb g j) eqn:Ej; [|reflexivity].
        apply Nat.eqb_eq in Ej; subst g; rewrite Et; reflexivity.
Qed.
End MOther3.
