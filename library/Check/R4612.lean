/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherNotions.IdealTriangulation.Statements
import Canon.FurtherNotions.IdealTriangulation.Proofs

example : type_of% @ComparisonTheorems.isIdeal_iff_exists_idealTriangulation := @ComparisonTheorems.isIdeal_iff_exists_idealTriangulation_proved
#print axioms ComparisonTheorems.isIdeal_iff_exists_idealTriangulation_proved
