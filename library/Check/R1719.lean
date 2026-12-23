/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.BasepointAction.Statements
import Canon.Khovanov.BasepointAction.Proofs.SplitLink

example : type_of% @KhovanovB.isSplitLink_iff_exists_free_basepointModule := @KhovanovB.isSplitLink_iff_exists_free_basepointModule_proved
#print axioms KhovanovB.isSplitLink_iff_exists_free_basepointModule_proved
