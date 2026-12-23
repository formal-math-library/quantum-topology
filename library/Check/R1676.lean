/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.VirtualProperties.Statements
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf

example : type_of% @Hyperbolic.isLERF_fundamentalGroup := @Hyperbolic.isLERF_fundamentalGroup_proved
#print axioms Hyperbolic.isLERF_fundamentalGroup_proved
