/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Teichmuller.Decorated.Statements
import Canon.Teichmuller.Decorated.Proofs

example : type_of% @Teichmuller.DecoratedSpace.exists_homeomorph_lambdaLength := @Teichmuller.DecoratedSpace.exists_homeomorph_lambdaLength_proved
#print axioms Teichmuller.DecoratedSpace.exists_homeomorph_lambdaLength_proved
