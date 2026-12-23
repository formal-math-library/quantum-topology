/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.GappedBoundary.Statements
import Canon.TensorCat.GappedBoundary.Proofs.WallCategoryCentre

example : type_of% @TensorCat.wallCategory_drinfeldCenter_isDeligneProduct := @TensorCat.wallCategory_drinfeldCenter_isDeligneProduct_proved
#print axioms TensorCat.wallCategory_drinfeldCenter_isDeligneProduct_proved
