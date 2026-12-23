/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.MelvinMorton.Statements
import Canon.MelvinMorton.Proofs

example : type_of% @MelvinMorton.exists_tendstoUniformlyOn_normalized := @MelvinMorton.exists_tendstoUniformlyOn_normalized_proved
#print axioms MelvinMorton.exists_tendstoUniformlyOn_normalized_proved
