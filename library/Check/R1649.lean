/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotContact.APolynomialDivides.Statements
import Canon.KnotContact.APolynomialDivides.Proofs

example : type_of% @KnotContact.aPolynomial_dvd_augmentationPolynomial := @KnotContact.aPolynomial_dvd_augmentationPolynomial_proved
#print axioms KnotContact.aPolynomial_dvd_augmentationPolynomial_proved
