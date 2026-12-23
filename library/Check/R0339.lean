/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.Kauffman.Statements
import Canon.Skein.Kauffman.Proofs

example : type_of% @Skein.kauffmanSkeinModule_sphere := @Skein.kauffmanSkeinModule_sphere_proved
#print axioms Skein.kauffmanSkeinModule_sphere_proved
