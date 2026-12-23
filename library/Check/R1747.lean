/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InfinityCat.CompactlyGeneratedDualisable.Statements
import Canon.InfinityCat.CompactlyGeneratedDualisable.Proofs

example : type_of% @InfinityCat.compactlyGenerated_isDualisable := @InfinityCat.compactlyGenerated_isDualisable_proved
#print axioms InfinityCat.compactlyGenerated_isDualisable_proved
