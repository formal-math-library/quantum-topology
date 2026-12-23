/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kirby.Statements
import Canon.Kirby.Proofs.Invariants

example : type_of% @Kirby.exists_invariants_equiv_link_invariants := @Kirby.exists_invariants_equiv_link_invariants_proved
#print axioms Kirby.exists_invariants_equiv_link_invariants_proved
