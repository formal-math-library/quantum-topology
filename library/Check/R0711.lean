/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Bordism.OpenClosed.Statements
import Canon.Bordism.OpenClosed.Proofs

example : type_of% @OpenClosedTQFT.nonempty_equivalence_knowledgeableFrobenius := @OpenClosedTQFT.nonempty_equivalence_knowledgeableFrobenius_proved
#print axioms OpenClosedTQFT.nonempty_equivalence_knowledgeableFrobenius_proved
