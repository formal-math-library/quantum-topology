/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Algebra.Lie.YangBaxter.Trichotomy.Statements
import Canon.Algebra.Lie.YangBaxter.Trichotomy.Proofs.Trichotomy

example : type_of% @LieAlgebra.belavinDrinfeld_trichotomy := @LieAlgebra.belavinDrinfeld_trichotomy_proved
#print axioms LieAlgebra.belavinDrinfeld_trichotomy_proved
