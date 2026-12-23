/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChainFactorization.TCFT.Statements
import Canon.ChainFactorization.TCFT.Proofs.OpenClosedExtension

example : type_of% @ChainFactorization.exists_homotopyUniversal_openClosedTCFT := @ChainFactorization.exists_homotopyUniversal_openClosedTCFT_proved
#print axioms ChainFactorization.exists_homotopyUniversal_openClosedTCFT_proved
