/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Trisection.Statements
import Canon.Trisection.Proofs.CraneYetter

example : type_of% @Trisection.invariantValue_quasitriangularTriplet_eq_craneYetter := @Trisection.invariantValue_quasitriangularTriplet_eq_craneYetter_proved
#print axioms Trisection.invariantValue_quasitriangularTriplet_eq_craneYetter_proved
