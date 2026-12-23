/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.BlobComplex.Circle.Statements
import Canon.BlobComplex.Circle.Proofs

example : type_of% @BlobComplex.Circle.exists_quasiIso_hochschildComplex := @BlobComplex.Circle.exists_quasiIso_hochschildComplex_proved
#print axioms BlobComplex.Circle.exists_quasiIso_hochschildComplex_proved
