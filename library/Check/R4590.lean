/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FurtherNotions.GoldmanBracket.Statements
import Canon.FurtherNotions.GoldmanBracket.Proofs

example : type_of% @ComparisonTheorems.GoldmanBracket.isGoldmanBracket_iff_isBracketAt := @ComparisonTheorems.GoldmanBracket.isGoldmanBracket_iff_isBracketAt_proved
#print axioms ComparisonTheorems.GoldmanBracket.isGoldmanBracket_iff_isBracketAt_proved
