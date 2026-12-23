/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Statements
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Functor

example : type_of% @FiniteTypeFoundations.exists_lmoFunctor := @FiniteTypeFoundations.exists_lmoFunctor_proved
#print axioms FiniteTypeFoundations.exists_lmoFunctor_proved
