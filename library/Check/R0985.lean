/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Braid.Arnold.Statements
import Canon.Braid.Arnold.Proofs

example : type_of% @Braid.free_cohomology_configurationSpace := @Braid.free_cohomology_configurationSpace_proved
#print axioms Braid.free_cohomology_configurationSpace_proved
