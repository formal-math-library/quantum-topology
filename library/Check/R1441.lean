/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lasagna.SphereProduct.Statements
import Canon.Lasagna.SphereProduct.Proofs.CabledColimit

example : type_of% @Lasagna.skeinModule_classPiece_cabledKhovanov := @Lasagna.skeinModule_classPiece_cabledKhovanov_proved
#print axioms Lasagna.skeinModule_classPiece_cabledKhovanov_proved
