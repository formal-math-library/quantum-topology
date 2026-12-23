/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lasagna.SphereProduct.Statements
import Canon.Lasagna.SphereProduct.Proofs

example : type_of% @Lasagna.skeinModule_sphereProduct_eq_zero := @Lasagna.skeinModule_sphereProduct_eq_zero_proved
#print axioms Lasagna.skeinModule_sphereProduct_eq_zero_proved
