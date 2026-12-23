/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Dehornoy.Statements
import Canon.Braid.Dehornoy.Proofs.Trichotomy

example : type_of% @Braid.BraidGroup.sigma_trichotomy := @Braid.BraidGroup.sigma_trichotomy_proved
#print axioms Braid.BraidGroup.sigma_trichotomy_proved
