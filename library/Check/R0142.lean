/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery.Statements
import Canon.Hyperbolic.GeneralizedDehnSurgery.Proofs

example : type_of% @Hyperbolic.exists_hasDehnSurgeryCoefficient_nhds_infty := @Hyperbolic.exists_hasDehnSurgeryCoefficient_nhds_infty_proved
#print axioms Hyperbolic.exists_hasDehnSurgeryCoefficient_nhds_infty_proved
