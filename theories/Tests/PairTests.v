(** The pair law ([Pair.v]) at two shapes: types past terms in System F
    (the second sort next to the first), and in [tm3] (a region sort
    between). *)
From ShiftedNames.Core Require Import Label Var Adjustment Laws Scoped Indexed Syntax Sorts Subst PMap.
From ShiftedNames.Examples Require SystemF.
From ShiftedNames.Tests Require SortsTests.
From ShiftedNames.Core Require Import Pair.

Module F.
Import SystemF.

#[local] Instance tmty_ikl : IKl (a := 0) (b := 0) 0 (cons true nil) ty tm :=
  fun B mx g K L x t => @kl_tmty (zi 0 B) mx g _ _ x t.

Example tm_commute : Pair.Commute (a := 0) (b := 0) 0 tm (fun K v => (tmvar v : tm @ K)).
Proof. commute_proof. Qed.
End F.

Module R.
Import SystemF SortsTests.

#[local] Instance tm3_kl : SortKleisli 2 0 tm3 := @kl_tm3.
#[local] Instance tm3ty_ikl : IKl (a := 0) (b := 1) 1 (cons true (cons false nil)) ty tm3 :=
  fun B mx g K L x t => @kl_tm3ty (zi 1 B) mx g _ _ x t.

Example tm3_commute : Pair.Commute (a := 0) (b := 1) 1 tm3 (fun K v => (var3 v : tm3 @ K)).
Proof. commute_proof. Qed.
End R.
