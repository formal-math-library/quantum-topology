/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InfinityCat.Rigid.Statements
import Canon.InfinityCat.Rigid.Proofs

example : type_of% @InfinityCat.rigidSymmetricMonoidalCategories := @InfinityCat.rigidSymmetricMonoidalCategories_proved
#print axioms InfinityCat.rigidSymmetricMonoidalCategories_proved
