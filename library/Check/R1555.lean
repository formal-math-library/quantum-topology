/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Soergel.Singular.Hochschild.Statements
import Canon.Soergel.Singular.Hochschild.Proofs.ColoursOne

example : type_of% @Soergel.Singular.colouredHomology_one_equiv_tripleHomology := @Soergel.Singular.colouredHomology_one_equiv_tripleHomology_proved
#print axioms Soergel.Singular.colouredHomology_one_equiv_tripleHomology_proved
