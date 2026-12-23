/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ClassicalLanglands.ExponentialDModule.Statements
import Canon.ClassicalLanglands.ExponentialDModule.Proofs

example : type_of% @AffineDModule.exponential_holonomic_simple_character := @AffineDModule.exponential_holonomic_simple_character_proved
#print axioms AffineDModule.exponential_holonomic_simple_character_proved
