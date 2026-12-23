/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherNotions.NormalEfficiency.Statements
import Canon.FurtherNotions.NormalEfficiency.Proofs

example : type_of% @ComparisonTheorems.NormalEfficiency.isOneEfficient_iff := @ComparisonTheorems.NormalEfficiency.isOneEfficient_iff_proved
#print axioms ComparisonTheorems.NormalEfficiency.isOneEfficient_iff_proved
