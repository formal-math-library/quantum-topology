/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kuperberg.FramedObject.Statements
import Canon.Kuperberg.FramedObject.Proofs

example : type_of% @Kuperberg.Integrals.isFramedValue_invariant := @Kuperberg.Integrals.isFramedValue_invariant_proved
#print axioms Kuperberg.Integrals.isFramedValue_invariant_proved
