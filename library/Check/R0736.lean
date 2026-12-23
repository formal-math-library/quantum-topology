/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.QuantumDModule.Statements
import Canon.QuantumGroup.QuantumDModule.Proofs.BraidGroupAction

example : type_of% @Hopf.RibbonCompletion.ellipticBraidGroup_action := @Hopf.RibbonCompletion.ellipticBraidGroup_action_proved
#print axioms Hopf.RibbonCompletion.ellipticBraidGroup_action_proved
