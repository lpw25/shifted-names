(** * A syntax

    [Syn sig ks cs]: the families [sig] with the Kleisli functions [ks]
    and the variable constructors [cs] (each a tuple, in the sorts'
    order), defined once by the user as a constant
    ([Definition sysF := Syn sysF_sig (kl_ty, kl_tm) (@tyvar, @tmvar)]).
    Terms name the tuples through it ([sy_ks sysF], [sy_cs sysF]), not
    written out: they are then typed once, with the constant, and not
    at each copy, by the kernel or by [names].  [cbn] leaves [sy_cs]
    alone (nothing it computes takes a constructor from it), so that
    what it leaves of a substitution names the constructors; [sy_ks] it
    reduces, to reach the user's function.

    It comes before [Names], which reads the tuples through it. *)
From ShiftedNames.Core Require Import Single SingleLaws.

Record syn {n} (sig : list (fam n)) : Type := Syn { sy_ks : klts sig sig; sy_cs : ctors sig 0 }.
Arguments Syn {n} sig sy_ks sy_cs.
Arguments sy_ks {n sig} _.
Arguments sy_cs {n sig} _ : simpl never.
