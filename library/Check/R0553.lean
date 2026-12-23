/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.QuantumInvariant.LinkValue.Statements
import Canon.QuantumInvariant.LinkValue.Proofs

example : type_of% @QuantumInvariant.existsUnique_isLinkValue_mem_closure := @QuantumInvariant.existsUnique_isLinkValue_mem_closure_proved
#print axioms QuantumInvariant.existsUnique_isLinkValue_mem_closure_proved
