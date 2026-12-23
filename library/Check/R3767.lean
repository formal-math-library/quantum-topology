/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Export.Waldhausen.ThurstonComplexityBound.Statements
import Canon.Export.Waldhausen.ThurstonComplexityBound.Proofs

example : type_of% @Export.le_of_hasThurstonComplexity := @Export.le_of_hasThurstonComplexity_proved
#print axioms Export.le_of_hasThurstonComplexity_proved
