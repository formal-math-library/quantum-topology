/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hopf.DrinfeldDoubleInclusion.Statements
import Canon.Hopf.DrinfeldDoubleInclusion.Proofs

example : type_of% @Hopf.DrinfeldDouble.centralHopfMonad_iso_doubleMonad := @Hopf.DrinfeldDouble.centralHopfMonad_iso_doubleMonad_proved
#print axioms Hopf.DrinfeldDouble.centralHopfMonad_iso_doubleMonad_proved
