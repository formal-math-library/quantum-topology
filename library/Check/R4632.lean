/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.TensorCat.CStarModule.UnitaryModule.Statements
import Canon.TensorCat.CStarModule.UnitaryModule.Proofs

example : type_of% @ComparisonTheorems.CStarModule.isCStarModuleCategory_iff_isUnitaryModuleCategory := @ComparisonTheorems.CStarModule.isCStarModuleCategory_iff_isUnitaryModuleCategory_proved
#print axioms ComparisonTheorems.CStarModule.isCStarModuleCategory_iff_isUnitaryModuleCategory_proved
