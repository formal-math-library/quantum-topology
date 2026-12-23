/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.PrTensor.Presentation.Statements
import Canon.PrTensor.Presentation.Proofs.InvertibleFusion

example : type_of% @PrTensor.isInvertibleObj_iff_hasTrivialMugerCenter := @PrTensor.isInvertibleObj_iff_hasTrivialMugerCenter_proved
#print axioms PrTensor.isInvertibleObj_iff_hasTrivialMugerCenter_proved
