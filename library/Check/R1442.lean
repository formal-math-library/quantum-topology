/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lasagna.SphereProduct.Statements
import Canon.Lasagna.SphereProduct.Proofs.HopfNull

example : type_of% @Lasagna.hopfLink_cablingSystem_null := @Lasagna.hopfLink_cablingSystem_null_proved
#print axioms Lasagna.hopfLink_cablingSystem_null_proved
