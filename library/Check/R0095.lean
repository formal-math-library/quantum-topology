/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.RibbonGraph.Statements
import Canon.RibbonGraph.Proofs

example : type_of% @RibbonGraphB.exists_full_ribbon_functor_eval := @RibbonGraphB.exists_full_ribbon_functor_eval_proved
#print axioms RibbonGraphB.exists_full_ribbon_functor_eval_proved
