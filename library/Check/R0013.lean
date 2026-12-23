/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Garside.Lattice.Statements
import Canon.Garside.Lattice.Proofs

example : type_of% @Braid.positiveSubmonoid_lattice := @Braid.positiveSubmonoid_lattice_proved
#print axioms Braid.positiveSubmonoid_lattice_proved
