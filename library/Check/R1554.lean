/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Soergel.Singular.Hochschild.Statements
import Canon.Soergel.Singular.Hochschild.Proofs.EulerCharacteristic

example : type_of% @Soergel.Singular.exists_substitution_colouredEulerSeries_eq_colouredHomfly := @Soergel.Singular.exists_substitution_colouredEulerSeries_eq_colouredHomfly_proved
#print axioms Soergel.Singular.exists_substitution_colouredEulerSeries_eq_colouredHomfly_proved
