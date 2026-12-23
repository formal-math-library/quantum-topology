/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.UnicityB.Statements
import Canon.Skein.UnicityB.Proofs.DomainCenter

example : type_of% @Skein.SkeinAlgebra.isDomain_and_finite_center := @Skein.SkeinAlgebra.isDomain_and_finite_center_proved
#print axioms Skein.SkeinAlgebra.isDomain_and_finite_center_proved
