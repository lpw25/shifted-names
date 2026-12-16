(** * Checking the form [names] leaves

    The tests close an equation after [names] with [same_form] rather
    than [reflexivity] (the examples use [reflexivity]; their showcase
    equations are checked so in [ExampleForms.v]): [reflexivity] also accepts a
    form [names] should have rewritten, since the two sides are
    convertible. *)

From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

(** [same_form]: [x = y] closed when [x] and [y] print the same, not
    only when they are convertible: after [names], a test sees the form
    [names] leaves, as the user sees it (the scopes [names] leaves are
    computed, [first (restr …)], and a name [x] is [fvar x 0]: both print
    as written). *)
Ltac2 same_form_tac () : unit :=
  Control.enter (fun () =>
  lazy_match! goal with
  | [ |- ?x = ?y ] =>
      if String.equal (Message.to_string (Message.of_constr x)) (Message.to_string (Message.of_constr y))
      then Std.reflexivity ()
      else Control.zero (Tactic_failure (Some (Message.concat (Message.of_string "not the same form: ")
             (Message.concat (Message.of_constr x) (Message.concat (Message.of_string " and ") (Message.of_constr y))))))
  end).

Ltac2 Notation "same_form" := same_form_tac ().

Ltac same_form := ltac2:(same_form_tac ()).

(** [cbn] on the left of an equation [l = r] alone: a test states [r] in
    the form [names] leaves, which [cbn] would unfold where [names] does
    not read it back (under the binders of a payload map). *)
Ltac2 cbn_lhs_tac () : unit :=
  Control.enter (fun () =>
  lazy_match! goal with
  | [ |- ?l = ?r ] => let l' := Std.eval_cbn RedFlags.all l in change ($l' = $r)
  end).

Ltac2 Notation "cbn_lhs" := cbn_lhs_tac ().

Ltac cbn_lhs := ltac2:(cbn_lhs_tac ()).

(** [shows t]: the goal prints as [t], for a goal that is not an
    equation (a weakening [names] leaves, [⟦ \ x as _ ⟧] with its class
    methods unfolded, prints as written, and is not syntactically the
    written one). *)
Ltac2 shows_tac (t : constr) : unit :=
  Control.enter (fun () =>
    let g := Control.goal () in
    if String.equal (Message.to_string (Message.of_constr g)) (Message.to_string (Message.of_constr t)) then ()
    else Control.zero (Tactic_failure (Some (Message.concat (Message.of_string "the goal does not show as ")
           (Message.of_constr t))))).

Ltac shows t := let f := ltac2:(t |- shows_tac (Option.get (Ltac1.to_constr t))) in f t.
