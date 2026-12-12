(** * The normaliser is complete for scoped renamings

    [RenComplete.ren_complete] proves: two expressions equal however
    their atoms are read as raw renamings have the same normal word.  An
    atom [r : renaming N M] is not any raw renaming: it sends the bound
    variables [· ^ i], [i ≥ N], to [· ^ (i - N + M)], and the others into
    scope [M].  Here the same conclusion from the weaker hypothesis that
    the two are equal however their atoms are read as scoped renamings
    ([ren_complete_scoped]), for expressions typed by the scopes of
    their atoms ([aty], the types of the scoped primitives of
    [Indexed.v]).

    The proof is [RenComplete.probe_eq]'s, with the probing renamings
    made scoped: an atom of scope [N] moves only the bound variables
    below [N] (to a tag on a named label, as the other variables), and
    sends a tag back only to a variable in its output scope.  This is
    enough because of the shape of a normal word of a typed expression
    ([wsc], [norm_wsc]): reading a variable in scope, it meets each atom
    with a variable in that atom's scope ([wsc_in]), and the bound
    variables out of scope go to the next atom, or to the end, with
    their index shifted and nothing else ([wsc_tail]).  So the stretch
    after an atom is determined by what it does with the variables in
    scope, and the rest of the proof goes through.

    [ren_complete_scoped_decision] restates it for the decision [names]
    uses, and [ren_complete_renaming] for the family of [Renaming.v],
    where an atom [r : renaming N M] is read as [adj_raw r]: the raw
    adjustments [a] with [scoped N M a] are exactly those, so the
    hypothesis there is equality for every instantiation of the atoms
    by renamings of their types.  Not covered, as in [RenComplete.v]:
    label atoms, index atoms, term atoms and [TLookE] entries. *)

From Stdlib Require Import List Bool Arith Lia String Cantor.
From ShiftedNames.Core Require Import Label Var Adjustment Laws Normalise CNorm Comp CSound CComplete HConcrete HRefine KnownOrder Scoped RenComplete.
From ShiftedNames.Core Require Renaming Indexed.
Import ListNotations.

Section Scopes.

(** The scopes of the atoms: [nth n sc] is [(N, M)] for an atom
    [renaming N M]. *)
Variable sc : list (nat * nat).

Definition scn (n : nat) : nat * nat := nth n sc (0, 0).

(** ** Typed expressions *)

Inductive tty : texp -> nat -> Prop :=
| ty_var_b i M : i < M -> tty (TVarE LNone None i) M
| ty_var_n x i M : tty (TVarE (LCon x) None i) M
| ty_shift_b t M : tty t M -> tty (TShiftE LNone t) (S M)
| ty_shift_n x t M : tty t M -> tty (TShiftE (LCon x) t) M.

Inductive aty : aexp -> nat -> nat -> Prop :=
| ty_id N : aty AId N N
| ty_atom n : n < List.length sc -> aty (AAtom n) (fst (scn n)) (snd (scn n))
| ty_compose a b N K M : aty b N K -> aty a K M -> aty (ACompose a b) N M
| ty_outer_b a N M : aty a N M -> aty (AOuter LNone a) N (S M)
| ty_outer_n x a N M : aty a N M -> aty (AOuter (LCon x) a) N M
| ty_inner_b t a N M : tty t M -> aty a N M -> aty (AInner LNone t a) (S N) M
| ty_inner_n x t a N M : tty t M -> aty a N M -> aty (AInner (LCon x) t a) N M
| ty_lift_b a N M : aty a N M -> aty (ALift LNone a) (S N) (S M)
| ty_lift_n x a N M : aty a N M -> aty (ALift (LCon x) a) N M.

Lemma tty_tfrag t M : tty t M -> tfrag t = true.
Proof. induction 1; cbn; auto. Qed.

Lemma aty_afrag e N M : aty e N M -> afrag e = true.
Proof. induction 1; cbn [afrag conc]; rewrite ?andb_true_iff; repeat split; auto; eapply tty_tfrag; eassumption. Qed.

(** ** Words read within scopes

    [wsc N w]: read from scope [N], [w] meets each atom from that atom's
    input scope, ends in [Mf], and each value of an entry is in scope
    where it is read: a variable in [Mf], or in the input scope of the
    atom its suffix starts at. *)

Variable Mf : nat.

(** [(h, i)] is in scope [N]. *)
Definition bsc (h : lexp) (i N : nat) : Prop := h = LNone -> i < N.

Lemma bsc_named h i N : h <> LNone -> bsc h i N.
Proof. intros H E; contradiction. Qed.

Definition vsc (v : cval) : Prop :=
  match v with
  | VVar h _ i => bsc h i Mf
  | VLook h _ i (SA m :: _) => bsc h i (fst (scn m))
  | _ => False
  end.

Fixpoint wsc (N : nat) (w : cword) : Prop :=
  match w with
  | [] => N = Mf
  | SA m :: P => m < List.length sc /\ fst (scn m) = N /\ wsc (snd (scn m)) P
  | SW LNone :: w' => wsc (S N) w'
  | SW _ :: w' => wsc N w'
  | SE LNone v :: w' => vsc v /\ match N with 0 => False | S N' => wsc N' w' end
  | SE _ v :: w' => vsc v /\ wsc N w'
  end.

Section Look.

Variable F : order.

(** The bound variables out of scope go on to the next atom. *)
Definition tv (k : nat) (X : cword) : cval :=
  match X with
  | SA m :: _ => VLook LNone None (fst (scn m) + k) X
  | _ => VVar LNone None (Mf + k)
  end.

Lemma wsc_tail X k : tailok X -> forall s N, afree s -> good (s ++ X) -> wsc N (s ++ X) ->
  lookup F LNone None (N + k) (s ++ X) = tv k X.
Proof.
  intros HX s; induction s as [|t s IH]; intros N Hs Hg Hw.
  - destruct HX as [->|[m [X' ->]]]; cbn [app wsc] in Hw |- *.
    + rewrite look_nil, Hw; reflexivity.
    + rewrite look_SA; destruct Hw as [_ [E _]]; cbn [tv]; rewrite E; reflexivity.
  - inversion Hs as [|? ? Nt Hs']; subst.
    destruct t as [g x|g|m]; cbn [isatom] in Nt; try discriminate; cbn [app good] in Hg, Hw |- *.
    + destruct Hg as [Hgc [_ Hg]]; rewrite look_SE by (reflexivity || exact Hgc).
      destruct g as [|y|z]; cbn [wsc lexp_eqb app] in Hw |- *; try discriminate.
      * destruct Hw as [_ Hw]; destruct N as [|N]; [contradiction|]; cbn [Nat.add]; apply IH; assumption.
      * apply IH; tauto.
    + destruct Hg as [Hgc Hg]; rewrite look_SW by (reflexivity || exact Hgc).
      destruct g as [|y|z]; cbn [wsc lexp_eqb app] in Hw |- *; try discriminate.
      * rewrite <- Nat.add_succ_l; apply IH; assumption.
      * apply IH; assumption.
Qed.

(** A variable in scope is read within scopes. *)
Lemma wsc_in h w : conc h = true -> forall N i, good w -> wsc N w -> bsc h i N -> vsc (lookup F h None i w).
Proof.
  intros Hh; induction w as [|t w IH]; intros N i Hg Hw Hi.
  - rewrite look_nil; cbn [wsc] in Hw; subst; exact Hi.
  - destruct t as [g x|g|m]; cbn [good] in Hg.
    + destruct Hg as [Hgc [_ Hg]]; rewrite look_SE by assumption.
      destruct (lexp_eqb g h) eqn:E.
      * apply lexp_eqb_eq in E; subst g.
        destruct h as [|y|z]; cbn [wsc] in Hw; try discriminate.
        -- destruct Hw as [Hx Hw]; destruct N as [|N]; [contradiction|].
           destruct i as [|i]; [exact Hx|]; apply (IH N); auto; intros _; specialize (Hi eq_refl); lia.
        -- destruct Hw as [Hx Hw]; destruct i as [|i]; [exact Hx|]; apply (IH N); auto; apply bsc_named; discriminate.
      * apply lexp_eqb_false in E.
        destruct g as [|y|z]; cbn [wsc] in Hw; try discriminate.
        -- destruct Hw as [_ Hw]; destruct N as [|N]; [contradiction|].
           apply (IH N); auto; apply bsc_named; congruence.
        -- apply (IH N); tauto.
    + destruct Hg as [Hgc Hg]; rewrite look_SW by assumption.
      destruct g as [|y|z]; cbn [wsc] in Hw; try discriminate.
      * destruct (lexp_eqb LNone h) eqn:E.
        -- apply lexp_eqb_eq in E; subst h; apply (IH (S N)); auto; intros _; specialize (Hi eq_refl); lia.
        -- apply lexp_eqb_false in E; apply (IH (S N)); auto; apply bsc_named; congruence.
      * destruct h as [|h'|h']; cbn [lexp_eqb]; [apply (IH N); auto| |];
          [destruct (String.eqb y h')|]; (apply (IH N); [exact Hg|exact Hw|apply bsc_named; discriminate]).
    + rewrite look_SA; cbn [vsc]; cbn [wsc] in Hw; destruct Hw as [_ [-> _]]; exact Hi.
Qed.

(** *** The normaliser keeps words within scopes *)

Definition nbound (s : cstep) : Prop := slabel s <> Some LNone.

Lemma wsc_cons_imp s X Y : (forall N, wsc N X -> wsc N Y) -> forall N, wsc N (s :: X) -> wsc N (s :: Y).
Proof.
  intros H N; destruct s as [[|y|z] x|[|y|z]|m]; cbn [wsc]; try (intuition auto; fail).
  destruct N; intuition auto.
Qed.

Lemma wsc_app_imp p X Y : (forall N, wsc N X -> wsc N Y) -> forall N, wsc N (p ++ X) -> wsc N (p ++ Y).
Proof. intros H; induction p as [|s p IH]; [exact H|]; apply wsc_cons_imp, IH. Qed.

Lemma wsc_comm s t Y N : isatom s = false -> isatom t = false -> (nbound s \/ nbound t) ->
  wsc N (s :: t :: Y) <-> wsc N (t :: s :: Y).
Proof.
  unfold nbound; destruct s as [[|y|z] x|[|y|z]|m], t as [[|y'|z'] x'|[|y'|z']|m']; cbn [isatom slabel wsc];
    intros A1 A2 Hn; try discriminate; try (destruct Hn as [Hn|Hn]; contradiction Hn; reflexivity);
    destruct N as [|[|N]]; tauto.
Qed.

Lemma wsc_move s p r : isatom s = false -> Forall (fun t => isatom t = false /\ (nbound s \/ nbound t)) p ->
  forall N, wsc N (s :: p ++ r) <-> wsc N (p ++ s :: r).
Proof.
  intros Hs Hp; induction Hp as [|t p [Ht Hn] Hp IH]; intros N; [reflexivity|].
  cbn [app]; rewrite wsc_comm by assumption.
  split; apply wsc_cons_imp; intros N'; apply IH.
Qed.

Lemma sbefore_move h s p : slabel s = Some h -> isatom s = false -> Forall (sbefore F h) p ->
  Forall (fun t => isatom t = false /\ (nbound s \/ nbound t)) p.
Proof.
  intros Es As Hp; eapply Forall_impl; [|exact Hp]; intros t [l [Et B]].
  split; [destruct t; cbn in Et |- *; congruence|].
  unfold nbound; rewrite Es; destruct h; [right; rewrite Et; intros E; injection E as ->; rewrite before_irrefl in B; discriminate|left; discriminate|left; discriminate].
Qed.

Lemma pushW_wsc h K N : wsc N (SW h :: K) -> wsc N (pushW F h K).
Proof.
  destruct (stop F h K) as [p r] eqn:E; destruct (stop_parts F h K p r E) as [-> [Hp Hr]].
  rewrite pushW_at by assumption; intros Hw.
  apply (wsc_move (SW h) p r eq_refl (sbefore_move h (SW h) p eq_refl eq_refl Hp)) in Hw.
  revert N Hw; apply wsc_app_imp; intros N; unfold yW.
  destruct r as [|[g x|g|m] r']; auto.
  destruct (lexp_eqb g h) eqn:Eg; auto; apply lexp_eqb_eq in Eg; subst g.
  destruct h as [|y|z]; cbn [wsc]; tauto.
Qed.

Lemma pushE_at h v p r : Forall (sbefore F h) p -> stops F h r ->
  pushE F h v (p ++ r) = p ++ match r with
                              | SW g :: r' => if lexp_eqb g h && val_eqb v (lookup F h None 0 r') then r' else SE h v :: r
                              | _ => SE h v :: r
                              end.
Proof. intros Hp Hr; unfold pushE; rewrite stop_app by assumption; destruct r as [|[g x|g|m] r]; try reflexivity; destruct (_ && _); reflexivity. Qed.

Lemma pushE_wsc h v K N : wsc N (SE h v :: K) -> wsc N (pushE F h v K).
Proof.
  destruct (stop F h K) as [p r] eqn:E; destruct (stop_parts F h K p r E) as [-> [Hp Hr]].
  rewrite pushE_at by assumption; intros Hw.
  apply (wsc_move (SE h v) p r eq_refl (sbefore_move h (SE h v) p eq_refl eq_refl Hp)) in Hw.
  revert N Hw; apply wsc_app_imp; intros N.
  destruct r as [|[g x|g|m] r']; auto.
  destruct (lexp_eqb g h && _) eqn:Eg; auto; apply andb_true_iff in Eg as [Eg _]; apply lexp_eqb_eq in Eg; subst g.
  destruct h as [|y|z]; cbn [wsc]; [destruct N|..]; tauto.
Qed.

Lemma tval_wsc t M : tty t M -> forall K, good K -> wsc M K -> vsc (tval F t K).
Proof.
  induction 1 as [i M Li|x i M|t M Ht IH|x t M Ht IH]; intros K HK Hw; cbn [tval].
  - apply (wsc_in LNone K eq_refl M); auto; intros _; exact Li.
  - apply (wsc_in (LCon x) K eq_refl M); auto; apply bsc_named; discriminate.
  - apply IH; [apply (pushW_good F LNone K eq_refl HK)|apply pushW_wsc; exact Hw].
  - apply IH; [apply (pushW_good F (LCon x) K eq_refl HK)|apply pushW_wsc; exact Hw].
Qed.

Lemma norm_wsc e N M : aty e N M -> forall K, good K -> wsc M K -> wsc N (norm F e K).
Proof.
  induction 1 as [N|n Ln|a b N K M Hb IHb Ha IHa|a N M Ha IH|x a N M Ha IH|t a N M Ht Ha IH|x t a N M Ht Ha IH
                 |a N M Ha IH|x a N M Ha IH]; intros K0 HK Hw; cbn [norm].
  - exact Hw.
  - cbn [wsc]; auto.
  - apply IHb; [apply (norm_good_all F); [apply (aty_afrag _ _ _ Ha)|exact HK]|apply IHa; assumption].
  - apply IH; [apply (pushW_good F LNone K0 eq_refl HK)|apply pushW_wsc; exact Hw].
  - apply IH; [apply (pushW_good F (LCon x) K0 eq_refl HK)|apply pushW_wsc; exact Hw].
  - apply pushE_wsc; cbn [wsc]; split; [apply (tval_wsc t M Ht K0 HK Hw)|apply IH; assumption].
  - apply pushE_wsc; cbn [wsc]; split; [apply (tval_wsc t M Ht K0 HK Hw)|apply IH; assumption].
  - apply pushE_wsc; cbn [wsc]; split.
    + apply (wsc_in LNone K0 eq_refl (S M)); auto; intros _; lia.
    + apply IH; [apply (pushW_good F LNone K0 eq_refl HK)|apply pushW_wsc; exact Hw].
  - apply pushE_wsc; cbn [wsc]; split.
    + apply (wsc_in (LCon x) K0 eq_refl M); auto; apply bsc_named; discriminate.
    + apply IH; [apply (pushW_good F (LCon x) K0 eq_refl HK)|apply pushW_wsc; exact Hw].
Qed.

End Look.

(** The scope a word is read from after its [j]-th atom. *)
Definition sfrom (N : nat) (w : cword) (j : nat) : nat :=
  match j with 0 => N | S j' => snd (scn (nth j' (atoms w) 0)) end.

Lemma wsc_after w : forall j N, j <= List.length (atoms w) -> wsc N w -> wsc (sfrom N w j) (after j w).
Proof.
  induction w as [|s w IH]; intros j N Lj Hw.
  - destruct j; cbn in Lj |- *; [exact Hw|lia].
  - destruct j as [|j]; [rewrite after_0; exact Hw|].
    destruct s as [g x|g|m]; cbn [after atoms List.length] in Lj |- *.
    + destruct g as [|y|z]; cbn [wsc] in Hw.
      * destruct Hw as [_ Hw]; destruct N as [|N]; [contradiction|]; apply (IH (S j) N Lj Hw).
      * apply (IH (S j) N Lj), Hw.
      * apply (IH (S j) N Lj), Hw.
    + destruct g as [|y|z]; cbn [wsc] in Hw; [apply (IH (S j) (S N) Lj Hw)|apply (IH (S j) N Lj Hw)|apply (IH (S j) N Lj Hw)].
    + cbn [wsc] in Hw; destruct Hw as [_ [_ Hw]].
      destruct j as [|j]; [rewrite after_0; exact Hw|].
      apply (IH (S j) _ ltac:(lia) Hw).
Qed.

End Scopes.

(** ** Scoped renamings for the atoms

    As [RenComplete.rho], but scoped: the atom [n], of scope [(N, M)],
    sends the bound variable [· ^ c] to a tag only when [c < N], and to
    [· ^ (c - N + M)] otherwise; a tag [Pend [n]] is sent back to the
    variable it carries only when that variable is in scope [M]. *)

Definition isc (l : option label) (i M : nat) : bool := match l with None => i <? M | Some _ => true end.

Section SInst.

Context {T : Type} (Tempty : T -> False).
Variable lenv : list label.
Variable sc : list (nat * nat).
Variables (G : list (option label)) (zs : label) (A K B : nat).
Hypothesis Hzs : ~ In (Some zs) G.

Local Abbreviation Cb := (Cb G A K B).
Local Abbreviation scn := (scn sc).

Definition srho (n : nat) (v : rvar) : rvar :=
  match v with
  | mk_rvar l c =>
      if label_eqb l (Some zs) then
        if c <? Cb then
          match dec c with
          | (1, Some d, g, i) => mk_rvar (Some zs) (code 1 (n :: d) g i)
          | (0, Some (m :: p), g, i) =>
              if Nat.eqb m n then
                match p with
                | [] => if isc (nth g G None) i (snd (scn n)) then mk_rvar (nth g G None) i else v
                | _ => mk_rvar (Some zs) (code 0 p g i)
                end
              else v
          | _ => v
          end
        else v
      else match l with
           | None =>
               if c <? fst (scn n) then
                 match lpos None G with Some g => mk_rvar (Some zs) (code 1 [n] g c) | None => mk_rvar (Some zs) 0 end
               else mk_rvar None (c - fst (scn n) + snd (scn n))
           | Some _ => match lpos l G with Some g => if c <? B then mk_rvar (Some zs) (code 1 [n] g c) else v | None => v end
           end
  end.

(** The bound label: an entry for each index in scope, then the
    weakenings to the output scope. *)
Definition nblock (n : nat) : cword :=
  map (fun c => mkent LNone (srho n (mk_rvar None c))) (seq 0 (fst (scn n))) ++ repeat (SW LNone) (snd (scn n)).

Definition sblk (n : nat) (l : option label) : cword :=
  match l with None => [] | Some _ => rblock (unl l) B (fun i => srho n (mk_rvar l i)) end.

Definition suw (n : nat) : cword :=
  rblock (LCon zs) Cb (fun c => srho n (mk_rvar (Some zs) c)) ++ nblock n ++ List.concat (map (sblk n) G).

Section W.

Variable aenv : list (radj T).
Local Abbreviation Fw := (Fw Tempty lenv aenv).

Lemma Fw_sblks n G' v : v_label v <> None ->
  Fw (List.concat (map (sblk n) G')) v =
  if existsb (fun m => label_eqb m (v_label v)) G' && (v_index v <? B) then srho n v else v.
Proof.
  intros Hv; induction G' as [|l G' IH]; [cbn [map List.concat existsb andb]; apply (Fw_nil Tempty)|].
  cbn [map List.concat existsb]; destruct v as [l' i]; cbn [v_label v_index] in *; destruct l as [s|].
  - change (sblk n (Some s)) with (rblock (unl (Some s)) B (fun i => srho n (mk_rvar (Some s) i))).
    rewrite Fw_block by apply conc_unl; rewrite cden_unl, IH; cbn [v_label v_index].
    destruct (label_eqb_spec l' (Some s)) as [->|N]; [rewrite label_eqb_refl; cbn [orb andb]; destruct (i <? B); rewrite ?andb_false_r; reflexivity|].
    rewrite (proj2 (label_eqb_neq (Some s) l')) by congruence; reflexivity.
  - cbn [sblk app]; rewrite IH; cbn [v_label v_index].
    rewrite (proj2 (label_eqb_neq None l')) by congruence; reflexivity.
Qed.

Lemma Fw_sblks_none n G' i : Fw (List.concat (map (sblk n) G')) (mk_rvar None i) = mk_rvar None i.
Proof.
  induction G' as [|l G' IH]; [apply (Fw_nil Tempty)|].
  cbn [map List.concat]; destruct l as [s|]; [|exact IH].
  change (sblk n (Some s)) with (rblock (unl (Some s)) B (fun i => srho n (mk_rvar (Some s) i))).
  rewrite Fw_block by apply conc_unl; rewrite cden_unl; exact IH.
Qed.

Lemma Fw_nblock n X i :
  Fw (nblock n ++ X) (mk_rvar None i) =
  if i <? fst (scn n) then srho n (mk_rvar None i) else Fw X (mk_rvar None (i - fst (scn n) + snd (scn n))).
Proof.
  unfold nblock; rewrite <- app_assoc.
  rewrite (Fw_ents Tempty lenv aenv LNone (fun c => srho n (mk_rvar None c)) _ eq_refl).
  destruct (i <? _); [reflexivity|].
  rewrite (Fw_weaks Tempty lenv aenv LNone X _ eq_refl); reflexivity.
Qed.

Lemma Fw_nblock_other n X v : v_label v <> None -> Fw (nblock n ++ X) v = Fw X v.
Proof.
  intros N; unfold nblock; rewrite <- app_assoc.
  rewrite (Fw_ents_other Tempty lenv aenv LNone _ _ _ _ _ eq_refl N).
  exact (Fw_weaks_other Tempty lenv aenv LNone X _ v eq_refl N).
Qed.

Lemma Fw_suw n v : Fw (suw n) v = srho n v.
Proof.
  unfold suw; rewrite Fw_block by reflexivity; cbn [cden].
  destruct v as [l c]; cbn [v_label v_index].
  destruct (label_eqb_spec l (Some zs)) as [->|Nz]; cbn [andb].
  - destruct (c <? Cb) eqn:Lc; [reflexivity|].
    rewrite Fw_nblock_other by discriminate; rewrite Fw_sblks by discriminate; cbn [v_label v_index].
    rewrite existsb_not_in by exact Hzs; cbn [andb].
    unfold srho; rewrite label_eqb_refl, Lc; reflexivity.
  - destruct l as [s|].
    + rewrite Fw_nblock_other by discriminate; rewrite Fw_sblks by discriminate; cbn [v_label v_index].
      destruct (existsb _ G && (c <? B)) eqn:E; [reflexivity|].
      unfold srho; rewrite (proj2 (label_eqb_neq _ _) Nz).
      destruct (lpos (Some s) G) as [g|] eqn:P; [|reflexivity].
      destruct (c <? B) eqn:Lc; [|reflexivity].
      exfalso; rewrite andb_true_r in E.
      destruct (lpos_some _ G g P) as [Eg Lg]; rewrite <- Eg in E.
      assert (I : In (nth g G None) G) by (apply nth_In; exact Lg).
      rewrite existsb_in in E by exact I; discriminate.
    + rewrite Fw_nblock, Fw_sblks_none; unfold srho; cbn [label_eqb].
      destruct (c <? fst (scn n)); reflexivity.
Qed.

End W.

Definition saenv : list (radj T) := map (fun n => @wden (kmodel lenv [] [] []) (suw n) ridentity) (seq 0 A).

Lemma saden n v : n < A -> rr Tempty (rapply (aden saenv n) v) = srho n v.
Proof.
  intros Ln; unfold aden, saenv.
  rewrite nth_map_seq by exact Ln; exact (Fw_suw [] n v).
Qed.

Lemma srho_wf n v : wf_var (fst (scn n)) v = true -> wf_var (snd (scn n)) (srho n v) = true.
Proof.
  destruct v as [[s|] c]; intros Hv; unfold srho.
  - destruct (label_eqb (Some s) (Some zs)); [|destruct (lpos (Some s) G); [destruct (c <? B)|]; reflexivity].
    destruct (c <? Cb); [|reflexivity].
    destruct (dec c) as [[[k [[|m p]|]] g] i]; destruct k as [|[|k]]; try reflexivity.
    destruct (Nat.eqb m n); [|reflexivity]; destruct p; [|reflexivity].
    destruct (isc (nth g G None) i _) eqn:E; [|reflexivity].
    unfold wf_var; cbn [v_label v_index]; destruct (nth g G None); [reflexivity|exact E].
  - cbn [wf_var v_label v_index label_eqb] in Hv |- *; rewrite Hv; destruct (lpos None G); reflexivity.
Qed.

Lemma srho_tail n i : fst (scn n) <= i -> srho n (mk_rvar None i) = mk_rvar None (i - fst (scn n) + snd (scn n)).
Proof. intros L; unfold srho; cbn [label_eqb]; rewrite (proj2 (Nat.ltb_ge _ _) L); reflexivity. Qed.

Context `{TS : TermScope T}.

Lemma suw_scoped n : n < A -> scoped (fst (scn n)) (snd (scn n)) (aden saenv n) = true.
Proof.
  intros Ln; apply scoped_spec; split.
  - intros i Li; rewrite (rr_inl Tempty (rapply (aden saenv n) _)), saden, srho_tail by assumption; reflexivity.
  - intros v Hv; rewrite (rr_inl Tempty (rapply (aden saenv n) v)), saden, result_wf_inl by exact Ln; apply srho_wf, Hv.
Qed.

Lemma saenv_scoped : A = List.length sc -> Forall2 (fun s a => scoped (fst s) (snd s) a = true) sc saenv.
Proof.
  intros EA.
  assert (Gen : forall l k, (forall n, n < List.length l -> scoped (fst (nth n l (0, 0))) (snd (nth n l (0, 0))) (aden saenv (k + n)) = true) ->
    Forall2 (fun s a => scoped (fst s) (snd s) a = true) l (map (fun n => aden saenv n) (seq k (List.length l)))).
  { induction l as [|s l IH]; intros k H; constructor.
    - specialize (H 0 ltac:(cbn; lia)); rewrite Nat.add_0_r in H; exact H.
    - apply IH; intros n Ln; specialize (H (S n) ltac:(cbn; lia)); rewrite Nat.add_succ_r in H; exact H. }
  assert (E : saenv = map (fun n => aden saenv n) (seq 0 (List.length sc))).
  { apply (nth_ext _ _ ridentity ridentity); [unfold saenv; rewrite !length_map, !length_seq; exact EA|].
    intros n Ln; unfold saenv at 1 in Ln; rewrite length_map, length_seq in Ln.
    rewrite (nth_map_seq (fun n => aden saenv n)) by lia; reflexivity. }
  rewrite E; apply Gen; intros n Ln; apply suw_scoped; lia.
Qed.

End SInst.

(** ** Probing two words within scopes *)

Lemma last_firstn {X} (l : list X) d j : j < List.length l -> last (firstn (S j) l) d = nth j l d.
Proof.
  revert j; induction l as [|a l IH]; intros j L; [cbn in L; lia|].
  destruct j as [|j]; [reflexivity|].
  cbn [firstn nth]; rewrite <- IH by (cbn in L; lia).
  destruct l; [cbn in L; lia|reflexivity].
Qed.

Section SProbe.

Context {T : Type} (Tempty : T -> False).
Variable lenv : list label.
Variable sc : list (nat * nat).
Variables (Gl : list lexp) (zs : label) (A K B : nat).
Hypothesis GC : Forall (fun g => conc g = true) Gl.
Hypothesis Hzs : ~ In (Some zs) (map cden Gl).

Local Abbreviation G := (map cden Gl).
Local Abbreviation NG := (List.length (map cden Gl)).
Local Abbreviation aenv := (@saenv T lenv sc (map cden Gl) zs A K B).
Local Abbreviation Fw' := (Fw Tempty lenv aenv).
Local Abbreviation srho := (srho sc (map cden Gl) zs A K B).
Local Abbreviation Cb := (Cb (map cden Gl) A K B).
Local Abbreviation scn := (scn sc).
Local Abbreviation wok := (wok Gl A).
Local Abbreviation vlab := (vlab Gl).
Local Abbreviation dv := (dv Gl zs).

Lemma Gconc' h : In h Gl -> conc h = true.
Proof. intros I; exact (proj1 (Forall_forall _ _) GC h I). Qed.

Lemma zfresh' h : In h Gl -> cden h <> Some zs.
Proof. intros I E; apply Hzs; rewrite <- E; apply in_map, I. Qed.

Lemma Fw_SA_s n w v : n < A -> Fw' (SA n :: w) v = Fw' w (srho n v).
Proof. intros L; rewrite Fw_SA, (saden Tempty lenv sc _ zs A K B Hzs) by exact L; reflexivity. Qed.

Lemma spass_z s w c : stepok Gl A s -> isatom s = false -> Fw' (s :: w) (mk_rvar (Some zs) c) = Fw' w (mk_rvar (Some zs) c).
Proof.
  destruct s as [h x|h|n]; cbn [stepok isatom]; intros Hs Na; try discriminate.
  - destruct Hs as [I _]; apply Fw_other_SE; [apply Gconc', I|cbn; intros E; apply (zfresh' h I); symmetry; exact E].
  - apply Fw_other_SW; [apply Gconc', Hs|cbn; intros E; apply (zfresh' h Hs); symmetry; exact E].
Qed.

Lemma srho_done n d g i : code 1 d g i < Cb -> srho n (mk_rvar (Some zs) (code 1 d g i)) = mk_rvar (Some zs) (code 1 (n :: d) g i).
Proof.
  intros L; unfold RenScoped.srho; cbv beta iota; rewrite label_eqb_refl.
  rewrite (proj2 (Nat.ltb_lt _ _) L), dec_code; reflexivity.
Qed.

Lemma srho_pend1 n g i : code 0 [n] g i < Cb -> isc (nth g G None) i (snd (scn n)) = true ->
  srho n (mk_rvar (Some zs) (code 0 [n] g i)) = mk_rvar (nth g G None) i.
Proof.
  intros L H; unfold RenScoped.srho; cbv beta iota; rewrite label_eqb_refl.
  rewrite (proj2 (Nat.ltb_lt _ _) L), dec_code, Nat.eqb_refl, H; reflexivity.
Qed.

Lemma srho_pend n m p g i : code 0 (n :: m :: p) g i < Cb ->
  srho n (mk_rvar (Some zs) (code 0 (n :: m :: p) g i)) = mk_rvar (Some zs) (code 0 (m :: p) g i).
Proof.
  intros L; unfold RenScoped.srho; cbv beta iota; rewrite label_eqb_refl.
  rewrite (proj2 (Nat.ltb_lt _ _) L), dec_code, Nat.eqb_refl; reflexivity.
Qed.

Lemma srho_goal n h g i : In h Gl -> lpos (cden h) G = Some g -> i < B -> bsc h i (fst (scn n)) ->
  srho n (mk_rvar (cden h) i) = mk_rvar (Some zs) (code 1 [n] g i).
Proof.
  intros I P L Hs; pose proof (Gconc' h I) as Hh; unfold RenScoped.srho; cbv beta iota.
  rewrite (proj2 (label_eqb_neq _ _) (zfresh' h I)).
  destruct h as [|s|z]; cbn [cden] in P |- *; [|rewrite P, (proj2 (Nat.ltb_lt _ _) L); reflexivity|discriminate].
  rewrite (proj2 (Nat.ltb_lt _ _) (Hs eq_refl)), P; reflexivity.
Qed.

Lemma sdone_pass D : forall d g i, wok D -> List.length d + List.length (atoms D) <= K -> Forall (fun a => a <= A) d -> g <= NG -> i <= B ->
  Fw' D (mk_rvar (Some zs) (code 1 d g i)) = mk_rvar (Some zs) (code 1 (rev (atoms D) ++ d) g i).
Proof.
  induction D as [|s D IH]; intros d g i HD Hl Hd Hg Hi; [apply Fw_nil|].
  inversion HD as [|? ? Hs HD']; subst.
  destruct s as [h x|h|n].
  - rewrite spass_z by (exact Hs || reflexivity); apply IH; auto.
  - rewrite spass_z by (exact Hs || reflexivity); apply IH; auto.
  - cbn [stepok] in Hs; cbn [atoms List.length rev] in Hl |- *.
    rewrite Fw_SA_s, srho_done by (exact Hs || (apply code_lt; auto; lia)).
    rewrite IH; [rewrite <- app_assoc; reflexivity|exact HD'|cbn; lia|constructor; [lia|exact Hd]|exact Hg|exact Hi].
Qed.

(** A tag [Pend p] reads what [w] does after the atoms [p], when the
    variable it carries is in the output scope of the last of them. *)
Lemma spend_pass w : forall p g i, wok w -> p <> [] -> (exists r, atoms w = p ++ r) -> List.length p <= K -> g < NG -> i <= B ->
  isc (nth g G None) i (snd (scn (last p 0))) = true ->
  Fw' w (mk_rvar (Some zs) (code 0 p g i)) = Fw' (after (List.length p) w) (mk_rvar (nth g G None) i).
Proof.
  induction w as [|s w IH]; intros p g i Hw Hp [r Er] Hl Hg Hi Hs.
  - destruct p; [contradiction|discriminate].
  - inversion Hw as [|? ? Hst Hw']; subst.
    destruct p as [|n' p']; [contradiction|].
    destruct s as [h x|h|n].
    + rewrite spass_z by (exact Hst || reflexivity); cbn [List.length after]; rewrite <- (IH (n' :: p')); auto; eauto.
    + rewrite spass_z by (exact Hst || reflexivity); cbn [List.length after]; rewrite <- (IH (n' :: p')); auto; eauto.
    + cbn [atoms app] in Er; injection Er as <- Er; cbn [stepok] in Hst.
      assert (HA : Forall (fun a => a <= A) (n :: p')).
      { constructor; [lia|]. clear -Hw' Er; apply Forall_forall; intros a Ia.
        assert (Iw : In a (atoms w)) by (rewrite Er; apply in_or_app; auto).
        clear -Hw' Iw; induction w as [|[] w IHw]; cbn in Iw; inversion Hw'; subst; try tauto.
        destruct Iw as [<-|Iw]; [cbn in *; lia|auto]. }
      destruct p' as [|n'' p''].
      * rewrite Fw_SA_s, srho_pend1 by (exact Hst || exact Hs || (apply code_lt; auto; lia)).
        cbn [List.length after]; rewrite after_0; reflexivity.
      * rewrite Fw_SA_s, srho_pend by (exact Hst || (apply code_lt; auto; lia)).
        rewrite IH; [reflexivity|exact Hw'|discriminate|eauto|cbn in Hl |- *; lia|exact Hg|exact Hi|exact Hs].
Qed.

Lemma sVv_dv Mf x D : vgood x D -> wok D -> vlab x -> vidx x < B -> List.length (atoms D) <= K -> vsc sc Mf x ->
  Vv Tempty lenv aenv x = dv x.
Proof.
  intros Hx HD Hl Hi HK Hs; destruct x as [h o i|u p|h o i P]; cbn [vgood vlab vidx] in *; try tauto.
  - destruct Hx as [Hh ->]; rewrite Vv_var, lden_conc by exact Hh; reflexivity.
  - destruct Hx as [Hh [-> HP]]; rewrite Vv_look, lden_conc by exact Hh; cbn [dv].
    destruct (lpos_in (cden h) G (in_map _ _ _ Hl)) as [g P']; rewrite P'.
    pose proof (asuf_wok Gl A P D HP HD) as WP.
    destruct HP as [[n [P'' ->]] [q ->]].
    inversion WP as [|? ? Hn WP']; subst; cbn [stepok] in Hn; cbn [vsc] in Hs.
    rewrite Fw_SA_s, (srho_goal n h g i Hl P' Hi Hs) by exact Hn.
    assert (Latoms : List.length (atoms (q ++ SA n :: P'')) = List.length (atoms q) + S (List.length (atoms P''))).
    { clear; induction q as [|[] q IH]; cbn [app atoms List.length]; lia. }
    destruct (lpos_some _ _ _ P') as [_ Lg].
    rewrite sdone_pass; [cbn [atoms rev]; reflexivity|exact WP'|cbn; lia|constructor; [lia|constructor]|lia|lia].
Qed.

(** *** Two words with the same meaning under scoped renamings *)

Variable F : order.
Hypothesis Hirr : forall a, lt_known F a a = false.
Hypothesis Htrans : forall a b c, lt_known F a b = true -> lt_known F b c = true -> lt_known F a c = true.

Variables (w1 w2 : cword) (N0 Mf : nat).
Hypotheses (N1 : nfb F w1 = true) (N2 : nfb F w2 = true) (G1 : good w1) (G2 : good w2) (W1 : wok w1) (W2 : wok w2).
Hypotheses (S1 : wsc sc Mf N0 w1) (S2 : wsc sc Mf N0 w2).
Hypotheses (K1 : List.length (atoms w1) <= K) (K2 : List.length (atoms w2) <= K).
Hypothesis HB : 2 * (List.length w1 + List.length w2) + maxidx w1 + maxidx w2 < B.
Hypothesis Same : forall v, Fw' w1 v = Fw' w2 v.

Lemma ssame_atoms : atoms w1 = atoms w2.
Proof.
  pose proof (Same (mk_rvar (Some zs) (code 1 [] 0 0))) as E.
  rewrite !sdone_pass in E by (auto; cbn; lia).
  injection E as E; apply code_inj in E as [_ [E _]]; rewrite !app_nil_r in E.
  rewrite <- (rev_involutive (atoms w1)), E, rev_involutive; reflexivity.
Qed.

Section Step.

Variable j : nat.
Hypothesis IH : forall m, j < m -> after m w1 = after m w2.

Lemma ssuffix_props w : nfb F w = true -> good w -> wok w ->
  nfb F (after j w) = true /\ good (after j w) /\ wok (after j w) /\ maxidx (after j w) <= maxidx w /\ List.length (after j w) <= List.length w.
Proof.
  intros Hn Hg Hw; destruct (after_suffix j w) as [q Eq].
  rewrite Eq in Hn, Hg, Hw; split; [exact (nfb_app_r F _ _ Hn)|split; [exact (good_app_r _ _ Hg)|split; [exact (wok_app _ _ _ _ Hw)|]]].
  rewrite Eq at 2 4; split; [apply maxidx_app|rewrite length_app; lia].
Qed.

Lemma sdv_inj x1 x2 : vgood x1 (after j w1) -> vgood x2 (after j w2) -> vlab x1 -> vlab x2 -> dv x1 = dv x2 -> x1 = x2.
Proof.
  pose proof ssame_atoms as Esa.
  intros V1 V2 L1 L2 E.
  destruct x1 as [h1 o1 i1|u1 p1|h1 o1 i1 P1], x2 as [h2 o2 i2|u2 p2|h2 o2 i2 P2]; cbn [vgood vlab RenComplete.dv] in *; try tauto.
  - destruct V1 as [_ ->], V2 as [_ ->]; injection E as E ->; rewrite (cden_inj h1 h2 (Gconc' h1 L1) (Gconc' h2 L2) E); reflexivity.
  - destruct (lpos_in (cden h2) G (in_map _ _ _ L2)) as [g P]; rewrite P in E.
    injection E as E _; exfalso; exact (zfresh' h1 L1 E).
  - destruct (lpos_in (cden h1) G (in_map _ _ _ L1)) as [g P]; rewrite P in E.
    injection E as E _; exfalso; exact (zfresh' h2 L2 (eq_sym E)).
  - destruct V1 as [_ [-> A1]], V2 as [_ [-> A2]].
    destruct (lpos_in (cden h1) G (in_map _ _ _ L1)) as [g1 P1g], (lpos_in (cden h2) G (in_map _ _ _ L2)) as [g2 P2g].
    rewrite P1g, P2g in E; injection E as E; apply code_inj in E as [_ [El [Eg Ei]]]; subst g2 i2.
    destruct (lpos_some _ _ _ P1g) as [Eh1 _], (lpos_some _ _ _ P2g) as [Eh2 _].
    assert (Eh : h1 = h2) by (apply cden_inj; try apply Gconc'; auto; congruence); subst h2.
    apply asuf_at in A1 as [m1 [Lm1 ->]], A2 as [m2 [Lm2 ->]].
    rewrite !atoms_after in *; rewrite !after_after in *; rewrite <- Esa in *.
    assert (Lr : List.length (atoms (after (S m1 + j) w1)) = List.length (atoms (after (S m2 + j) w2))).
    { cbn [atoms rev] in El; apply (f_equal (@List.length nat)) in El; rewrite !length_app, !length_rev in El; cbn [List.length] in El; lia. }
    rewrite !atoms_after, <- Esa, !length_skipn in Lr; rewrite length_skipn in Lm1, Lm2.
    assert (Em : m1 = m2) by lia; subst m2.
    rewrite (IH (S m1 + j)) by lia; reflexivity.
Qed.

Lemma bsc_dec h i N : bsc h i N \/ (h = LNone /\ N <= i).
Proof. unfold bsc; destruct h; [destruct (Nat.lt_ge_cases i N); [left; auto|right; auto]|left; discriminate|left; discriminate]. Qed.

Lemma isc_bsc h i N : conc h = true -> bsc h i N -> isc (cden h) i N = true.
Proof. destruct h; cbn; try discriminate; intros _ H; [apply Nat.ltb_lt, H; reflexivity|reflexivity]. Qed.

Lemma sstep : after j w1 = after j w2.
Proof.
  pose proof ssame_atoms as Esa.
  destruct (Nat.lt_ge_cases (List.length (atoms w1)) j) as [Big|Small].
  { rewrite !after_big by (rewrite <- ?Esa; exact Big); reflexivity. }
  destruct (ssuffix_props w1 N1 G1 W1) as [Nd1 [Gd1 [Wd1 [M1 L1]]]].
  destruct (ssuffix_props w2 N2 G2 W2) as [Nd2 [Gd2 [Wd2 [M2 L2]]]].
  set (Sj := sfrom sc N0 w1 j).
  assert (Sc1 : wsc sc Mf Sj (after j w1)) by (apply wsc_after; assumption).
  assert (Sc2 : wsc sc Mf Sj (after j w2)).
  { unfold Sj; replace (sfrom sc N0 w1 j) with (sfrom sc N0 w2 j) by (unfold sfrom; rewrite Esa; reflexivity).
    apply wsc_after; [rewrite <- Esa; exact Small|exact S2]. }
  destruct (after_split j w1) as [s1 [Af1 E1]], (after_split j w2) as [s2 [Af2 E2]].
  set (X := match nth_error (atoms w1) j with Some n => SA n :: after (S j) w1 | None => [] end).
  assert (E2' : after j w2 = s2 ++ X).
  { rewrite E2; unfold X; rewrite <- Esa; destruct (nth_error (atoms w1) j); [rewrite (IH (S j)) by lia|]; reflexivity. }
  fold X in E1.
  assert (HX : tailok X) by (unfold X; destruct (nth_error _ _); [right; eauto|left; reflexivity]).
  assert (I1 : inG Gl s1).
  { rewrite E1 in Wd1; apply Forall_app in Wd1 as [Ws _]; apply Forall_forall; intros t It.
    pose proof (proj1 (Forall_forall _ _) Ws t It) as St; pose proof (proj1 (Forall_forall _ _) Af1 t It) as At.
    destruct t as [g x|g|n]; cbn in St, At; [exists g; split; [reflexivity|tauto]|exists g; auto|discriminate]. }
  assert (I2 : inG Gl s2).
  { rewrite E2' in Wd2; apply Forall_app in Wd2 as [Ws _]; apply Forall_forall; intros t It.
    pose proof (proj1 (Forall_forall _ _) Ws t It) as St; pose proof (proj1 (Forall_forall _ _) Af2 t It) as At.
    destruct t as [g x|g|n]; cbn in St, At; [exists g; split; [reflexivity|tauto]|exists g; auto|discriminate]. }
  assert (Ent : forall s q, ent s <= List.length (s ++ q)) by (intros s q; rewrite length_app; induction s as [|[] s IHs]; cbn; lia).
  rewrite E1, E2'; f_equal.
  apply (seg_ext F Hirr Htrans Gl GC X HX (List.length w1 + List.length w2)); auto.
  - pose proof (Ent s1 X); pose proof (Ent s2 X); rewrite <- E1 in *; rewrite <- E2' in *; lia.
  - rewrite <- E1; exact Nd1.
  - rewrite <- E2'; exact Nd2.
  - intros h Ih i Li.
    destruct (bsc_dec h i Sj) as [In|[-> Out]].
    2:{ (* a bound variable out of scope goes on to the next atom *)
      replace i with (Sj + (i - Sj)) by lia.
      rewrite E1 in Gd1, Sc1; rewrite E2' in Gd2, Sc2.
      rewrite !(wsc_tail sc Mf F X (i - Sj) HX) by assumption; reflexivity. }
    rewrite <- E1, <- E2'.
    destruct (lpos_in (cden h) G (in_map _ _ _ Ih)) as [g P]; destruct (lpos_some _ _ _ P) as [Eg Lg].
    (* the probe for what follows the [j]-th atom *)
    assert (Probe : forall w, wok w -> atoms w = atoms w1 -> List.length (atoms w) <= K ->
      Fw' w (match j with 0 => mk_rvar (cden h) i | _ => mk_rvar (Some zs) (code 0 (firstn j (atoms w1)) g i) end)
      = Fw' (after j w) (mk_rvar (cden h) i)).
    { intros w Hw Ea Kw; destruct j as [|j']; [rewrite after_0; reflexivity|].
      rewrite spend_pass; [rewrite length_firstn, Nat.min_l, Eg by lia; reflexivity|exact Hw|
        destruct (atoms w1); cbn in Small; [lia|discriminate]|exists (skipn (S j') (atoms w1)); rewrite Ea, firstn_skipn; reflexivity|
        rewrite length_firstn; lia|exact Lg|lia|].
      rewrite last_firstn by lia; rewrite Eg; apply isc_bsc; [apply Gconc', Ih|exact In]. }
    pose proof (Same (match j with 0 => mk_rvar (cden h) i | _ => mk_rvar (Some zs) (code 0 (firstn j (atoms w1)) g i) end)) as S0.
    rewrite (Probe w1 W1 eq_refl K1), (Probe w2 W2 (eq_sym Esa) K2) in S0.
    rewrite !(Fw_lookup Tempty lenv aenv F) in S0 by (exact (Gconc' h Ih) || assumption).
    destruct (lookup_lab_idx Gl A GC F h i (after j w1) Ih Wd1) as [La1 Li1].
    destruct (lookup_lab_idx Gl A GC F h i (after j w2) Ih Wd2) as [La2 Li2].
    rewrite (sVv_dv Mf _ (after j w1)), (sVv_dv Mf _ (after j w2)) in S0; try assumption;
      try (apply lookup_good; [exact (Gconc' h Ih)|assumption]);
      try (apply (wsc_in sc Mf F h _ (Gconc' h Ih) Sj); assumption);
      try lia; try (rewrite atoms_after, length_skipn; lia).
    apply sdv_inj; try assumption; apply lookup_good; (exact (Gconc' h Ih) || assumption).
Qed.

End Step.

Theorem sprobe_eq : w1 = w2.
Proof.
  assert (All : forall d j, List.length (atoms w1) <= j + d -> after j w1 = after j w2).
  { induction d as [|d IHd]; intros j L; apply sstep; intros m Lm.
    - rewrite !after_big by (rewrite <- ?ssame_atoms; lia); reflexivity.
    - destruct (Nat.lt_ge_cases (List.length (atoms w1)) m) as [Big|Sm].
      + rewrite !after_big by (rewrite <- ?ssame_atoms; lia); reflexivity.
      + apply IHd; lia. }
  rewrite <- (after_0 w1), <- (after_0 w2); apply (All (List.length (atoms w1)) 0); lia.
Qed.

End SProbe.

(** ** The theorem *)

Lemma wsc_wok sc Mf Gl w : forall N, good w -> incl (labs w) Gl -> wsc sc Mf N w -> wok Gl (List.length sc) w.
Proof.
  induction w as [|[h x|h|n] w IH]; intros N Hw I Hs; constructor; cbn [good labs wsc] in Hw, I, Hs.
  - cbn [stepok]; split; [apply I; left; reflexivity|].
    destruct Hw as [_ [Hx _]]; destruct x; cbn in Hx |- *; try tauto; apply I; right; left; reflexivity.
  - destruct h as [|s|z]; destruct Hs as [_ Hs]; [destruct N as [|N]; [contradiction|]| |];
      (apply (IH N); [tauto|intros a Ia; apply I; right; apply in_or_app; right; exact Ia|exact Hs]).
  - cbn [stepok]; apply I; left; reflexivity.
  - destruct h as [|s|z]; [apply (IH (S N))|apply (IH N)|apply (IH N)]; try tauto; intros a Ia; apply I; right; exact Ia.
  - cbn [stepok]; tauto.
  - apply (IH (snd (scn sc n))); tauto.
Qed.

Section Main.

Context {T : Type} (Tempty : T -> False) `{TS : TermScope T}.
Variables (lenv : list label) (l : list (lexp * lexp)).
Hypothesis Hl : lfacts_ok lenv l.
Variable sc : list (nat * nat).

Local Abbreviation F := (order_of l).

Let Hirr := order_of_irrefl l lenv Hl.
Let Htrans := order_of_trans l lenv Hl.

(** Two expressions typed from [N] to [M], equal however their atoms
    are read as scoped renamings, have the same normal form. *)
Theorem ren_complete_scoped e1 e2 N M : aty sc e1 N M -> aty sc e2 N M ->
  (forall aenv : list (radj T), Forall2 (fun s a => scoped (fst s) (snd s) a = true) sc aenv ->
     aeden lenv [] aenv [] e1 = aeden lenv [] aenv [] e2) ->
  norm F e1 [] = norm F e2 [].
Proof.
  intros H1 H2 E.
  pose proof (aty_afrag sc _ _ _ H1) as F1; pose proof (aty_afrag sc _ _ _ H2) as F2.
  pose proof (norm_good F e1 F1) as G1; pose proof (norm_good F e2 F2) as G2.
  pose proof (norm_wsc sc M F e1 N M H1 [] I eq_refl) as S1.
  pose proof (norm_wsc sc M F e2 N M H2 [] I eq_refl) as S2.
  set (w1 := norm F e1 []) in *; set (w2 := norm F e2 []) in *.
  set (Gl := labs w1 ++ labs w2).
  assert (GC : Forall (fun g => conc g = true) Gl) by (apply Forall_app; split; apply labs_conc; assumption).
  set (B := S (2 * (List.length w1 + List.length w2) + maxidx w1 + maxidx w2)).
  set (K := List.length (atoms w1) + List.length (atoms w2)).
  apply (sprobe_eq Tempty lenv sc Gl (biglab Gl) (List.length sc) K B GC (biglab_fresh Gl) F Hirr Htrans w1 w2 N M);
    try apply (norm_nfb lenv l Hl); try assumption; try (unfold K, B; lia).
  - apply (wsc_wok sc M Gl w1 N G1); [intros a Ia; apply in_or_app; left; exact Ia|exact S1].
  - apply (wsc_wok sc M Gl w2 N G2); [intros a Ia; apply in_or_app; right; exact Ia|exact S2].
  - intros v; unfold w1, w2; rewrite !(word_meaning Tempty lenv l Hl) by assumption.
    rewrite E; [reflexivity|apply saenv_scoped; [exact Tempty|exact (biglab_fresh Gl)|reflexivity]].
Qed.

(** So the decision of [names] proves every such equation. *)
Corollary ren_complete_scoped_decision e1 e2 N M : aty sc e1 N M -> aty sc e2 N M ->
  (forall aenv : list (radj T), Forall2 (fun s a => scoped (fst s) (snd s) a = true) sc aenv ->
     aeden lenv [] aenv [] e1 = aeden lenv [] aenv [] e2) ->
  hn_eq_t F 0 e1 e2 = true.
Proof.
  intros H1 H2 E.
  pose proof (aty_afrag sc _ _ _ H1) as F1; pose proof (aty_afrag sc _ _ _ H2) as F2.
  unfold hn_eq_t; rewrite (proj1 (afrag_aok_all) e1 F1), (proj1 (afrag_aok_all) e2 F2); cbn [andb].
  rewrite (hn_eq_cn F Hirr Htrans); apply cn_eq_iff; exact (ren_complete_scoped e1 e2 N M H1 H2 E).
Qed.

End Main.

(** For the renamings of [Renaming.v]: [names] reads an atom
    [r : renaming N M] as [adj_raw r], a raw adjustment of the family
    [{K & noterm K}] that is [scoped N M] ([Indexed.adj_scoped]).  So
    the hypothesis is that the two sides are equal however their atoms
    are read as renamings of their types. *)
Corollary ren_complete_renaming lenv l sc e1 e2 N M : lfacts_ok lenv l -> aty sc e1 N M -> aty sc e2 N M ->
  (forall aenv : list (radj {K & RenamingBase.noterm K}),
     Forall2 (fun s a => @scoped _ Indexed.sig_scope (fst s) (snd s) a = true) sc aenv ->
     aeden lenv [] aenv [] e1 = aeden lenv [] aenv [] e2) ->
  hn_eq_t (order_of l) 0 e1 e2 = true.
Proof. intros Hl; exact (@ren_complete_scoped_decision _ noterm_empty Indexed.sig_scope lenv l Hl sc e1 e2 N M). Qed.
