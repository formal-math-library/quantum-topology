/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChainFactorization.CharacterVariety.Statements
import Canon.ChainFactorization.CharacterVariety.Proofs.AzumayaProperty

example : type_of% @ChainFactorization.exists_frobenius_isAzumaya_good_locus := @ChainFactorization.exists_frobenius_isAzumaya_good_locus_proved
#print axioms ChainFactorization.exists_frobenius_isAzumaya_good_locus_proved
