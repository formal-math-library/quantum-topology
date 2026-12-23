/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.InfinityCat.BarrBeckLurie.Statements
import Canon.InfinityCat.BarrBeckLurie.Proofs

example : type_of% @InfinityCat.barrBeckLurie := @InfinityCat.barrBeckLurie_proved
#print axioms InfinityCat.barrBeckLurie_proved
