/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lyubashenko.SurgeryInvariant.Statements
import Canon.Lyubashenko.SurgeryInvariant.Proofs

example : type_of% @Lyubashenko.surgery_invariant := @Lyubashenko.surgery_invariant_proved
#print axioms Lyubashenko.surgery_invariant_proved
