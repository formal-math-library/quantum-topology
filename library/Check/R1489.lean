/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.SmallIndex.Statements
import Canon.Subfactor.SmallIndex.Proofs.IndexFive.Theorem

example : type_of% @Subfactor.seven_standardInvariants_index_five := @Subfactor.seven_standardInvariants_index_five_proved
#print axioms Subfactor.seven_standardInvariants_index_five_proved
