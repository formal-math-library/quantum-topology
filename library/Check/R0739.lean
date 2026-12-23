/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.RankTwoFrobenius.Statements
import Canon.Khovanov.RankTwoFrobenius.Proofs

example : type_of% @KhovanovB.exists_baseChange_twist_universalRankTwo := @KhovanovB.exists_baseChange_twist_universalRankTwo_proved
#print axioms KhovanovB.exists_baseChange_twist_universalRankTwo_proved
