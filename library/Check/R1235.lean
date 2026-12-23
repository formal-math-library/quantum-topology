/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumGroup.SmallSlTwoInvariant.Statements
import Canon.QuantumGroup.SmallSlTwoInvariant.Proofs.CardMulWRT

example : type_of% @QuantumGroup.SmallSlTwo.hennings_eq_card_mul_wrt := @QuantumGroup.SmallSlTwo.hennings_eq_card_mul_wrt_proved
#print axioms QuantumGroup.SmallSlTwo.hennings_eq_card_mul_wrt_proved
