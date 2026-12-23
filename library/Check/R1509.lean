/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChainFactorization.TCFT.Statements
import Canon.ChainFactorization.TCFT.Proofs.ClosedSector

example : type_of% @ChainFactorization.closedSector_iso_hochschild := @ChainFactorization.closedSector_iso_hochschild_proved
#print axioms ChainFactorization.closedSector_iso_hochschild_proved
