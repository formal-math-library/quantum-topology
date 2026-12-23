/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Vassiliev.Statements
import Canon.Braid.Vassiliev.Proofs

example : type_of% @Braid.vassiliev_invariants_separate_braids := @Braid.vassiliev_invariants_separate_braids_proved
#print axioms Braid.vassiliev_invariants_separate_braids_proved
