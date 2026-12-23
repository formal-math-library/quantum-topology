/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CobordismLurie.FibrewiseBounded.Statements
import Canon.CobordismLurie.FibrewiseBounded.Proofs

example : type_of% @CobordismLurie.isWeakEquivalence_toFib := @CobordismLurie.isWeakEquivalence_toFib_proved
#print axioms CobordismLurie.isWeakEquivalence_toFib_proved
