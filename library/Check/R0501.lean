/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ModifiedTrace.Statements
import Canon.ModifiedTrace.Proofs

example : type_of% @ModifiedTrace.exists_trace_of_isAmbidextrous := @ModifiedTrace.exists_trace_of_isAmbidextrous_proved
#print axioms ModifiedTrace.exists_trace_of_isAmbidextrous_proved
