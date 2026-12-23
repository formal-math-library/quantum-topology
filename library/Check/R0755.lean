/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Subfactor.ADE.Statements
import Canon.Subfactor.ADE.Proofs.UniquenessAD

example : type_of% @Subfactor.existsUnique_subfactor_dynkinTypeA_dynkinTypeD := @Subfactor.existsUnique_subfactor_dynkinTypeA_dynkinTypeD_proved
#print axioms Subfactor.existsUnique_subfactor_dynkinTypeA_dynkinTypeD_proved
