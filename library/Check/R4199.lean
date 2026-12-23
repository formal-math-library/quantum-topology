/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.CobordismLurie.FunctorCategory.Statements
import Canon.CobordismLurie.FunctorCategory.Proofs.Universal

example : type_of% @CobordismLurie.symmMonoidalFun_universalProperty := @CobordismLurie.symmMonoidalFun_universalProperty_proved
#print axioms CobordismLurie.symmMonoidalFun_universalProperty_proved
