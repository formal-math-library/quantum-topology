/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Surface.MeyerCocycle.Statements
import Canon.Surface.MeyerCocycle.Proofs.Class

example : type_of% @Surface.meyerCocycle_class := @Surface.meyerCocycle_class_proved
#print axioms Surface.meyerCocycle_class_proved
