/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ChernSimons.UnitaryMatrixModel.Statements
import Canon.ChernSimons.UnitaryMatrixModel.Proofs

example : type_of% @ChernSimons.unitaryPartitionFunctionS3_eq_sinhGaussianIntegral := @ChernSimons.unitaryPartitionFunctionS3_eq_sinhGaussianIntegral_proved
#print axioms ChernSimons.unitaryPartitionFunctionS3_eq_sinhGaussianIntegral_proved
