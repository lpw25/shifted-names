(** * The checks [names] makes, with binary indices and environments

    What the kernel checks for [names]: the expressions with binary
    indices ([aexpN]) and the environments as Braun trees ([bof] of the
    lists), so that following an index is logarithmic in it.  Each theorem
    here is one of [HShow] and [HConcrete], with the expressions decoded
    ([adec]) and the environments given as trees equal to [bof] of the
    lists. *)

From Stdlib Require Import String List Arith Lia NArith.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Normalise HConcrete HShow Braun.
Import ListNotations.

(** ** Decoding *)

Fixpoint adec (e : aexpN) : aexp :=
  match e with
  | NId => AId
  | NAtom n => AAtom (N.to_nat n)
  | NCompose a b => ACompose (adec a) (adec b)
  | NOuter h a => AOuter h (adec a)
  | NInner h t a => AInner h (tdec t) (adec a)
  | NLift h a => ALift h (adec a)
  end
with tdec (t : texpN) : texp :=
  match t with
  | NVarE h o i => TVarE h (option_map N.to_nat o) (N.to_nat i)
  | NBindE u p => TBindE (N.to_nat u) (adec p)
  | NShiftE h t => TShiftE h (tdec t)
  | NLookE h o i a => TLookE h (option_map N.to_nat o) (N.to_nat i) (adec a)
  end.

Scheme aexpN_mind := Induction for aexpN Sort Prop
with texpN_mind := Induction for texpN Sort Prop.
Combined Scheme expN_mind from aexpN_mind, texpN_mind.

Lemma odec_oenc o : option_map N.to_nat (option_map N.of_nat o) = o.
Proof. destruct o; cbn; rewrite ?Nat2N.id; reflexivity. Qed.

Lemma dec_enc : (forall e, adec (aenc e) = e) /\ (forall t, tdec (tenc t) = t).
Proof. apply exp_mind; intros; cbn [adec tdec aenc tenc]; rewrite ?Nat2N.id, ?odec_oenc; congruence. Qed.

Lemma adec_aenc e : adec (aenc e) = e.
Proof. apply dec_enc. Qed.

Lemma nth_error_nth' {A} (l : list A) k d : match nth_error l k with Some x => x | None => d end = nth k l d.
Proof. revert k; induction l as [|x l IH]; intros [|k]; cbn; auto. Qed.

Lemma Forall2_map_r {A B C} (P : A -> C -> Prop) (f : B -> C) xs ys :
  Forall2 (fun x y => P x (f y)) xs ys -> Forall2 P xs (map f ys).
Proof. induction 1; constructor; auto. Qed.

Lemma Forall2_map_l' {A B C} (P : A -> C -> Prop) (f : B -> C) xs ys :
  Forall2 P xs (map f ys) -> Forall2 (fun x y => P x (f y)) xs ys.
Proof. revert xs; induction ys as [|y ys IH]; intros xs H; inversion H; subst; constructor; auto. Qed.

(** ** Denotation *)

Definition ldenB (Le : braun label) (a : lexp) : option label :=
  match a with
  | LNone => None
  | LCon s => Some s
  | LAtom n => Some (match bnth Le n with Some x => x | None => EmptyString end)
  end.

Definition lfacts_okB (Le : braun label) (l : list (lexp * lexp)) : Prop :=
  Forall (fun '(x, y) => olabel_lt (ldenB Le x) (ldenB Le y)) l.

Lemma lfacts_nilB Le : lfacts_okB Le [].
Proof. constructor. Qed.

Lemma lfacts_consB Le x y l : olabel_lt (ldenB Le x) (ldenB Le y) -> lfacts_okB Le l -> lfacts_okB Le ((x, y) :: l).
Proof. intros H Hl; constructor; assumption. Qed.

Lemma ldenB_bof le h : ldenB (bof le) h = lden le h.
Proof. destruct h; cbn [ldenB lden]; [reflexivity|reflexivity|]; rewrite bnth_bof, nth_error_nth'; reflexivity. Qed.

Lemma lfacts_okB_bof le l : lfacts_okB (bof le) l -> lfacts_ok le l.
Proof.
  apply Forall_impl; intros [x y]; rewrite !ldenB_bof; exact (fun H => H).
Qed.

(** The index [o + i], the index atoms' numbers in [Ie]. *)
Definition idenB (Ie : braun nat) (o : option N) (i : nat) : nat :=
  match o with None => i | Some j => i + match bnth Ie j with Some x => x | None => 0 end end.

Lemma idenB_bof ie o i : idenB (bof ie) o i = iden ie (option_map N.to_nat o) i.
Proof. destruct o as [j|]; cbn [idenB iden option_map]; [rewrite bnth_bof, nth_error_nth'|]; reflexivity. Qed.

Section Denote.

Context {T : Type}.
Variables (Le : braun label) (Te : braun T) (Ae : braun (radj T)) (Ie : braun nat).

Local Abbreviation ldenB := (ldenB Le).

Fixpoint aedenB (e : aexpN) : radj T :=
  match e with
  | NId => ridentity
  | NAtom n => match bnth Ae n with Some x => x | None => ridentity end
  | NCompose a b => rcompose (aedenB a) (aedenB b)
  | NOuter h a => rpush_outer (ldenB h) (aedenB a)
  | NInner h t a => rpush_inner (ldenB h) (tedenB t) (aedenB a)
  | NLift h a => rlift (ldenB h) (aedenB a)
  end
with tedenB (t : texpN) : rtarget T :=
  match t with
  | NVarE h o i => RRename (mk_rvar (ldenB h) (idenB Ie o (N.to_nat i)))
  | NBindE u p => match bnth Te u with Some x => RBind x (aedenB p) | None => RRename (mk_rvar None 0) end
  | NShiftE h t => rshift_target (ldenB h) (tedenB t)
  | NLookE h o i a => rapply_target (aedenB a) (RRename (mk_rvar (ldenB h) (idenB Ie o (N.to_nat i))))
  end.

End Denote.

Section Bridge.

Context {T : Type}.
Variables (le : list label) (te : list T) (ae : list (radj T)) (ie : list nat).

Lemma edenB_bof :
  (forall e, aedenB (bof le) (bof te) (bof ae) (bof ie) e = aeden le te ae ie (adec e))
  /\ (forall t, tedenB (bof le) (bof te) (bof ae) (bof ie) t = teden le te ae ie (tdec t)).
Proof.
  apply expN_mind; intros; simpl;
    rewrite ?H, ?H0, ?ldenB_bof, ?idenB_bof; try reflexivity.
  all: unfold aden; rewrite ?bnth_bof, ?nth_error_nth'; reflexivity.
Qed.

Lemma aedenB_bof e : aedenB (bof le) (bof te) (bof ae) (bof ie) e = aeden le te ae ie (adec e).
Proof. apply edenB_bof. Qed.

End Bridge.

(** ** The checks *)

Definition hshowDN (F : order) (n base : nat) (defs : list (option aexpN)) (e : aexpN) : option (list aexpN * aexpN) :=
  option_map enc_show (HShow.hshowD F n base (map (option_map adec) defs) (adec e)).

Inductive vshowN : Type :=
| VSVarN (h : lexp) (o : option N) (j : N)
| VSTermN (u : N) (s : list aexpN * aexpN)
| VSLookN (g : lexp) (o : option N) (j : N) (s : list aexpN * aexpN).

Definition enc_vshow (v : vshow) : vshowN :=
  match v with
  | VSVar h o j => VSVarN h (option_map N.of_nat o) (N.of_nat j)
  | VSTerm u s => VSTermN (N.of_nat u) (enc_show s)
  | VSLook g o j s => VSLookN g (option_map N.of_nat o) (N.of_nat j) (enc_show s)
  end.

(** Where [h ^ (o + i)] goes. *)
Definition hlook_showN (F : order) (n base : nat) (e : aexpN) (h : lexp) (o : option N) (i : nat) : option vshowN :=
  option_map enc_vshow (hlook_show F n base (adec e) h (option_map N.to_nat o) i).

(** The same through the atoms' definitions [defs] ([hlook_showD]); with
    none, [[]], as [hlook_showN]. *)
Definition hlook_showDN (F : order) (n base : nat) (defs : list (option aexpN)) (e : aexpN) (h : lexp) (o : option N) (i : nat)
    : option vshowN :=
  match defs with
  | [] => hlook_showN F n base e h o i
  | _ :: _ => option_map enc_vshow (hlook_showD F n base (map (option_map adec) defs) (adec e) h (option_map N.to_nat o) i)
  end.

(** What [hlook_showDN] needs of the definitions: nothing with none. *)
Definition dfacts {T : Type} (Le : braun label) (Te : braun T) (Ae : braun (radj T)) (Ie : braun nat) (ae : list (radj T))
    (defs : list (option aexpN)) : Prop :=
  match defs with
  | [] => True
  | _ :: _ => Forall2 (fun x od => match od with Some d => x = aedenB Le Te Ae Ie d | None => True end) ae defs
  end.

Section Sound.

Context {T : Type}.
Variables (le : list label) (te : list T) (ae rs : list (radj T)) (ie : list nat).
Variables (Le : braun label) (Te : braun T) (Ae : braun (radj T)) (Ie : braun nat).
Hypotheses (HLe : Le = bof le) (HTe : Te = bof te) (HAe : Ae = bof (ae ++ rs)) (HIe : Ie = bof ie).

Local Abbreviation den := (aedenB Le Te Ae Ie).

Lemma den_dec e : den e = aeden le te (ae ++ rs) ie (adec e).
Proof. subst; apply aedenB_bof. Qed.

Lemma den_enc e : den (aenc e) = aeden le te (ae ++ rs) ie e.
Proof. rewrite den_dec, adec_aenc; reflexivity. Qed.

Lemma lfacts_den l : lfacts_okB Le l -> lfacts_ok le l.
Proof. subst; apply lfacts_okB_bof. Qed.

Lemma shares_den sh : Forall2 (fun x d => x = den d) rs (map aenc sh) ->
  Forall2 (fun x d => x = aeden le te (ae ++ rs) ie d) rs sh.
Proof.
  intros H; apply Forall2_map_l' in H; revert H; apply Forall2_impl; intros x d ->; apply den_enc.
Qed.

Theorem hshowDB_sound l defs e shN rN : lfacts_okB Le l ->
  hshowDN (order_of l) (List.length te) (List.length ae) defs e = Some (shN, rN) ->
  Forall2 (fun x od => match od with Some d => x = den d | None => True end) ae defs ->
  Forall2 (fun x d => x = den d) rs shN ->
  den e = den rN.
Proof.
  intros Hl E Hd Hs; unfold hshowDN in E.
  destruct (HShow.hshowD _ _ _ _ _) as [[sh r]|] eqn:E0; [|discriminate]; injection E as <- <-.
  rewrite den_dec, den_enc.
  apply (hshowD_sound le te ae rs ie l _ _ _ _ (lfacts_den l Hl) E0); [|apply shares_den, Hs].
  apply Forall2_map_r; revert Hd; apply Forall2_impl; intros x [d|]; cbn [option_map]; [|trivial].
  rewrite den_dec; exact (fun H => H).
Qed.

Theorem hlookB_var l e h o i h' o' j : lfacts_okB Le l ->
  hlook_showN (order_of l) (List.length te) (List.length ae) e h o i = Some (VSVarN h' o' j) ->
  rapply (den e) (mk_rvar (ldenB Le h) (idenB Ie o i)) = inl (mk_rvar (ldenB Le h') (idenB Ie o' (N.to_nat j))).
Proof.
  intros Hl E; unfold hlook_showN in E.
  destruct (hlook_show _ _ _ _ _ _ _) as [[h0 o0 j0|u0 [sh r]|g0 o0 j0 [sh r]]|] eqn:E0; try discriminate.
  injection E as <- <- <-; rewrite den_dec, HLe, HIe, !ldenB_bof, !idenB_bof, odec_oenc, Nat2N.id.
  apply (hlook_show_var le te ae rs ie l _ _ _ _ h0 o0 j0 (lfacts_den l Hl) E0).
Qed.

Theorem hlookB_term l e h o i u shN rN x : lfacts_okB Le l ->
  hlook_showN (order_of l) (List.length te) (List.length ae) e h o i = Some (VSTermN u (shN, rN)) ->
  Forall2 (fun y d => y = den d) rs shN -> bnth Te u = Some x ->
  rapply (den e) (mk_rvar (ldenB Le h) (idenB Ie o i)) = inr (x, den rN).
Proof.
  intros Hl E Hs Hx; unfold hlook_showN in E.
  destruct (hlook_show _ _ _ _ _ _ _) as [[h0 o0 j0|u0 [sh r]|g0 o0 j0 [sh r]]|] eqn:E0; try discriminate.
  injection E as <- <- <-.
  rewrite den_dec, den_enc, HLe, HIe, ldenB_bof, idenB_bof.
  apply (hlook_show_term le te ae rs ie l _ _ _ _ u0 sh r x (lfacts_den l Hl) E0 (shares_den _ Hs)).
  rewrite HTe, bnth_bof, Nat2N.id in Hx; exact Hx.
Qed.

Theorem hlookB_look l e h o i g og j shN rN : lfacts_okB Le l ->
  hlook_showN (order_of l) (List.length te) (List.length ae) e h o i = Some (VSLookN g og j (shN, rN)) ->
  Forall2 (fun y d => y = den d) rs shN ->
  rapply (den e) (mk_rvar (ldenB Le h) (idenB Ie o i)) = rapply (den rN) (mk_rvar (ldenB Le g) (idenB Ie og (N.to_nat j))).
Proof.
  intros Hl E Hs; unfold hlook_showN in E.
  destruct (hlook_show _ _ _ _ _ _ _) as [[h0 o0 j0|u0 [sh r]|g0 o0 j0 [sh r]]|] eqn:E0; try discriminate.
  injection E as <- <- <- <- <-.
  rewrite den_dec, den_enc, HLe, HIe, !ldenB_bof, !idenB_bof, odec_oenc, Nat2N.id.
  apply (hlook_show_look le te ae rs ie l _ _ _ _ g0 o0 j0 sh r (lfacts_den l Hl) E0 (shares_den _ Hs)).
Qed.

Lemma defs_den defs : Forall2 (fun x od => match od with Some d => x = den d | None => True end) ae defs ->
  Forall2 (fun x od => match od with Some d => x = aeden le te (ae ++ rs) ie d | None => True end) ae (map (option_map adec) defs).
Proof.
  intros Hd; apply Forall2_map_r; revert Hd; apply Forall2_impl; intros x [d|]; cbn [option_map]; [|trivial].
  rewrite den_dec; exact (fun H => H).
Qed.

Theorem hlookDB_var l defs e h o i h' o' j : lfacts_okB Le l ->
  hlook_showDN (order_of l) (List.length te) (List.length ae) defs e h o i = Some (VSVarN h' o' j) ->
  dfacts Le Te Ae Ie ae defs ->
  rapply (den e) (mk_rvar (ldenB Le h) (idenB Ie o i)) = inl (mk_rvar (ldenB Le h') (idenB Ie o' (N.to_nat j))).
Proof.
  intros Hl E Hd; destruct defs as [|od ds]; [exact (hlookB_var l e h o i h' o' j Hl E)|].
  unfold hlook_showDN in E.
  destruct (hlook_showD _ _ _ _ _ _ _ _) as [[h0 o0 j0|u0 [sh r]|g0 o0 j0 [sh r]]|] eqn:E0; try discriminate.
  injection E as <- <- <-; rewrite den_dec, HLe, HIe, !ldenB_bof, !idenB_bof, odec_oenc, Nat2N.id.
  apply (hlook_showD_var le te ae rs ie _ (defs_den _ Hd) l _ _ _ _ h0 o0 j0 (lfacts_den l Hl) E0).
Qed.

Theorem hlookDB_term l defs e h o i u shN rN x : lfacts_okB Le l ->
  hlook_showDN (order_of l) (List.length te) (List.length ae) defs e h o i = Some (VSTermN u (shN, rN)) ->
  dfacts Le Te Ae Ie ae defs ->
  Forall2 (fun y d => y = den d) rs shN -> bnth Te u = Some x ->
  rapply (den e) (mk_rvar (ldenB Le h) (idenB Ie o i)) = inr (x, den rN).
Proof.
  intros Hl E Hd Hs Hx; destruct defs as [|od ds]; [exact (hlookB_term l e h o i u shN rN x Hl E Hs Hx)|].
  unfold hlook_showDN in E.
  destruct (hlook_showD _ _ _ _ _ _ _ _) as [[h0 o0 j0|u0 [sh r]|g0 o0 j0 [sh r]]|] eqn:E0; try discriminate.
  injection E as <- <- <-.
  rewrite den_dec, den_enc, HLe, HIe, ldenB_bof, idenB_bof.
  apply (hlook_showD_term le te ae rs ie _ (defs_den _ Hd) l _ _ _ _ u0 sh r x (lfacts_den l Hl) E0 (shares_den _ Hs)).
  rewrite HTe, bnth_bof, Nat2N.id in Hx; exact Hx.
Qed.

Theorem hlookDB_look l defs e h o i g og j shN rN : lfacts_okB Le l ->
  hlook_showDN (order_of l) (List.length te) (List.length ae) defs e h o i = Some (VSLookN g og j (shN, rN)) ->
  dfacts Le Te Ae Ie ae defs ->
  Forall2 (fun y d => y = den d) rs shN ->
  rapply (den e) (mk_rvar (ldenB Le h) (idenB Ie o i)) = rapply (den rN) (mk_rvar (ldenB Le g) (idenB Ie og (N.to_nat j))).
Proof.
  intros Hl E Hd Hs; destruct defs as [|od ds]; [exact (hlookB_look l e h o i g og j shN rN Hl E Hs)|].
  unfold hlook_showDN in E.
  destruct (hlook_showD _ _ _ _ _ _ _ _) as [[h0 o0 j0|u0 [sh r]|g0 o0 j0 [sh r]]|] eqn:E0; try discriminate.
  injection E as <- <- <- <- <-.
  rewrite den_dec, den_enc, HLe, HIe, !ldenB_bof, !idenB_bof, odec_oenc, Nat2N.id.
  apply (hlook_showD_look le te ae rs ie _ (defs_den _ Hd) l _ _ _ _ g0 o0 j0 sh r (lfacts_den l Hl) E0 (shares_den _ Hs)).
Qed.

End Sound.


