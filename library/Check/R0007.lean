/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Garside.BandCancellation.Statements
import Canon.Garside.BandCancellation.Proofs

example : type_of% @Braid.BandMonoid.left_cancellation := @Braid.BandMonoid.left_cancellation_proved
#print axioms Braid.BandMonoid.left_cancellation_proved
