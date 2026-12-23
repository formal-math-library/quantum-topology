/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TwicePuncturedDisc.Loops.Statements
import Canon.Skein.TwicePuncturedDisc.Loops.Proofs

example : type_of% @Skein.TwicePuncturedDisc.chebyshev_eightLoop := @Skein.TwicePuncturedDisc.chebyshev_eightLoop_proved
#print axioms Skein.TwicePuncturedDisc.chebyshev_eightLoop_proved
