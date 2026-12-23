/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Homfly.SUNTQFT.Statements
import Canon.Homfly.SUNTQFT.Proofs

example : type_of% @Homfly.sunSkein_tqft_eq_wrt := @Homfly.sunSkein_tqft_eq_wrt_proved
#print axioms Homfly.sunSkein_tqft_eq_wrt_proved
