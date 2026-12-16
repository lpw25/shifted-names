(** * [names] on contexts

    Exchange (at concrete labels, and at label variables the context
    orders), look-ups of every form, maps pushed into the entries, and
    [names in H]. *)
From Stdlib Require Import String.
From ShiftedNames.Core Require Import Label Var Indexed VMap RenamingBase Context Names NamesTac.
Open Scope string_scope.

Section T.
Context {V : Type} (P : ctx V -> Prop).

(** Exchange: entries sorted by label, the greatest outermost. *)
Goal forall (G : ctx V) A B, P (G & "b" ~ A & "a" ~ B)%ctx -> P (G & "a" ~ B & "b" ~ A)%ctx.
Proof. intros G A B H. names in H. names. lazymatch goal with |- P (G & "a" ~ B & "b" ~ A)%ctx => idtac end. exact H. Qed.

Goal forall (G : ctx V) A B x y, label_lt x y -> P (G & y ~ A & x ~ B)%ctx = P (G & x ~ B & y ~ A)%ctx.
Proof. intros. names. reflexivity. Qed.

(** Unordered label variables stay as they are. *)
Goal forall (G : ctx V) A B x y, P (G & y ~ A & x ~ B)%ctx.
Proof. intros. names. lazymatch goal with |- P (G & y ~ A & x ~ B)%ctx => idtac end. Abort.

(** Look-ups. *)
Goal forall (G : ctx V) A B, has (N := 0) (G & "x" ~ A & "y" ~ B)%ctx (fvar "x" 0) A.
Proof. intros. names. Qed.

Goal forall (G : ctx V) A B, has (N := 0) (G & "x" ~ A & "y" ~ B)%ctx (fvar "x" 1) A.
Proof. intros. names. lazymatch goal with |- has G (fvar "x" 0) A => idtac end. Abort.

Goal forall (G : ctx V) A B (v : var 0), has (G & "x" ~ A & "y" ~ B)%ctx (rn_var ⟦ \ "x" as _ ⟧ v) A.
Proof. intros. names. lazymatch goal with |- has (G & "y" ~ B)%ctx v A => idtac end. Abort.

Goal forall A B, ~ has (N := 0) (∅ & "x" ~ A & "y" ~ B : ctx V)%ctx (fvar "z" 0) A.
Proof. intros A B H. names in H. Qed.

Goal forall (G : ctx V) A B C, has (N := 0) (G & "x" ~ A & "y" ~ B)%ctx (fvar "y" 0) C -> C = B.
Proof. intros G A B C H. names in H. lazymatch type of H with B = C => idtac end. symmetry; exact H. Qed.

Goal forall (G : ctx V) A B x y, label_lt x y -> vat (N := 0) (G & x ~ A & y ~ B)%ctx (fvar x 0) = Some A.
Proof. intros. names. reflexivity. Qed.

Goal forall (G : ctx V) A B, vget (G & "x" ~ A & "y" ~ B)%ctx "x" 1 = vget G "x" 0.
Proof. intros. names. reflexivity. Qed.

(** Empty bindings: sorted with the entries, and a variable they hold
    has no value. *)
Goal forall (G : ctx V) A, P (G & "b" & "a" ~ A)%ctx -> P (G & "a" ~ A & "b")%ctx.
Proof. intros G A H. names in H. names. exact H. Qed.

Goal forall (G : ctx V) A, ~ has (N := 0) (G & "x" ~ A & "x")%ctx (fvar "x" 0) A.
Proof. intros G A H. names in H. Qed.

Goal forall (G : ctx V) A, has (N := 0) (G & "x" ~ A & "x" & "y")%ctx (fvar "x" 1) A.
Proof. intros. names. Qed.


End T.

Section M.
Context {V W : Type} (g : V -> W) (Q : ctx W -> Prop).

(** Maps pushed into the entries, and fused. *)
Goal forall (G : ctx V) A B, Q (cmap g (G & "y" ~ A & "x" ~ B))%ctx.
Proof. intros. names. lazymatch goal with |- Q (cmap g G & "x" ~ g B & "y" ~ g A)%ctx => idtac end. Abort.

Goal forall (G : ctx V) A, Q (cmap (fun a => g a) (cmap (fun b => b) (G & "y" ~ A)))%ctx.
Proof. intros. names. lazymatch goal with |- Q (cmap g G & "y" ~ g A)%ctx => idtac end. Abort.

Goal forall (G : ctx V) A, has (N := 0) (cmap g (G & "y" ~ A))%ctx (fvar "y" 0) (g A).
Proof. intros. names. Qed.

End M.

(** A look-up whose type is an evar: filled from the entry found. *)
Goal forall {V} (A B : V), exists C, has (N := 0) (ctx_empty & "f" ~ A & "a" ~ B)%ctx (fvar "f" 0) C.
Proof. intros. eexists. names. Qed.
