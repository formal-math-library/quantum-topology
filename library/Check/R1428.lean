/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Jacobi.ChordSubstitution.Statements
import Canon.Jacobi.ChordSubstitution.Proofs.Substitution

example : type_of% @Jacobi.exists_chordSubstitution_anomalyCorrectedSeries := @Jacobi.exists_chordSubstitution_anomalyCorrectedSeries_proved
#print axioms Jacobi.exists_chordSubstitution_anomalyCorrectedSeries_proved
