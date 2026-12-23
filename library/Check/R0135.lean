/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Diagram.Unknotted.Statements
import Canon.Diagram.Unknotted.Proofs.UnknotRecognition

example : type_of% @Diagram.unknotRecognition_inNP_and_inCoNP := @Diagram.unknotRecognition_inNP_and_inCoNP_proved
#print axioms Diagram.unknotRecognition_inNP_and_inCoNP_proved
