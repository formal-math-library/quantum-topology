/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.Solvable.Statements
import Canon.Knot.Solvable.Proofs.InfiniteRank

example : type_of% @Knot.exists_solvable_quotient_infinite_rank := @Knot.exists_solvable_quotient_infinite_rank_proved
#print axioms Knot.exists_solvable_quotient_infinite_rank_proved
