/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.ChordSubstitution.Statements
import Canon.Jacobi.ChordSubstitution.Proofs.OneTerm

example : type_of% @Jacobi.anomalyCorrectedSeries_eq_chordSubstitution := @Jacobi.anomalyCorrectedSeries_eq_chordSubstitution_proved
#print axioms Jacobi.anomalyCorrectedSeries_eq_chordSubstitution_proved
