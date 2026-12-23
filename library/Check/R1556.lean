/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Knot.WhiteheadDouble.Statements
import Canon.Knot.WhiteheadDouble.Proofs.Tau

example : type_of% @Knot.isHatTau_whiteheadDouble_trefoil := @Knot.isHatTau_whiteheadDouble_trefoil_proved
#print axioms Knot.isHatTau_whiteheadDouble_trefoil_proved
