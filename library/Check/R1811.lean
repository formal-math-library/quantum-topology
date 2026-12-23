/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InfinityCat.PresentableTensor.Statements
import Canon.InfinityCat.PresentableTensor.Proofs

example : type_of% @InfinityCat.presentableCategories_tensorProduct := @InfinityCat.presentableCategories_tensorProduct_proved
#print axioms InfinityCat.presentableCategories_tensorProduct_proved
