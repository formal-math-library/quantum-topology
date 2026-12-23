/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.SmallIndex.Statements
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Ten

example : type_of% @Subfactor.ten_standardInvariants_index_between_four_five := @Subfactor.ten_standardInvariants_index_between_four_five_proved
#print axioms Subfactor.ten_standardInvariants_index_between_four_five_proved
