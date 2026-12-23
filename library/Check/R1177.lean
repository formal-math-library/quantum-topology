/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Algebra.Lie.YangBaxter.Trichotomy.Statements
import Canon.Algebra.Lie.YangBaxter.Trichotomy.Proofs.Elliptic

example : type_of% @LieAlgebra.exists_equiv_sl_of_elliptic := @LieAlgebra.exists_equiv_sl_of_elliptic_proved
#print axioms LieAlgebra.exists_equiv_sl_of_elliptic_proved
