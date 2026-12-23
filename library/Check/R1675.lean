/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.VirtualProperties.Statements
import Canon.Hyperbolic.VirtualProperties.Proofs.Large

example : type_of% @Hyperbolic.isLarge_fundamentalGroup := @Hyperbolic.isLarge_fundamentalGroup_proved
#print axioms Hyperbolic.isLarge_fundamentalGroup_proved
