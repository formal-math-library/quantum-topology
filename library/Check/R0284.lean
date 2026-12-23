/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Morita.FrobStarBicategory.Statements
import Canon.Morita.FrobStarBicategory.Proofs

example : type_of% @Morita.exists_equivalence_symBicat_frobStar := @Morita.exists_equivalence_symBicat_frobStar_proved
#print axioms Morita.exists_equivalence_symBicat_frobStar_proved
