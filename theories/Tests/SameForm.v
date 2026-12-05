(** * Checking the form [names] leaves

    The examples and tests close an equation after [names] with
    [same_form] rather than [reflexivity]: [reflexivity] also accepts a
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
