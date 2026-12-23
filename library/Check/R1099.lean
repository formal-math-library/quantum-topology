/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.LevineTristram.Statements
import Canon.Knot.LevineTristram.Proofs.Signatures

example : type_of% @Knot.abs_levineTristram_signature_le_two_mul_sliceGenus := @Knot.abs_levineTristram_signature_le_two_mul_sliceGenus_proved
#print axioms Knot.abs_levineTristram_signature_le_two_mul_sliceGenus_proved
