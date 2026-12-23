/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Lasagna.CabledHomology.Statements
import Canon.Lasagna.CabledHomology.Proofs.WholeModule

example : type_of% @Lasagna.skeinModule_equiv_cabledHomology := @Lasagna.skeinModule_equiv_cabledHomology_proved
#print axioms Lasagna.skeinModule_equiv_cabledHomology_proved
