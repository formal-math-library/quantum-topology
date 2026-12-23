/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Grid.HatTau.Statements
import Canon.Grid.HatTau.Proofs

example : type_of% @Grid.Diagram.exists_isHatTau_and_isTau_iff := @Grid.Diagram.exists_isHatTau_and_isTau_iff_proved
#print axioms Grid.Diagram.exists_isHatTau_and_isTau_iff_proved
