/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Teichmuller.Decorated.Statements
import Canon.Teichmuller.Decorated.Proofs.Ptolemy

example : type_of% @Teichmuller.DecoratedSpace.lambdaLength_ptolemy := @Teichmuller.DecoratedSpace.lambdaLength_ptolemy_proved
#print axioms Teichmuller.DecoratedSpace.lambdaLength_ptolemy_proved
