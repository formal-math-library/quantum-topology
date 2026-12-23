/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Hecke.Wenzl.Statements
import Canon.Hecke.Wenzl.Proofs.SimpleModules

example : type_of% @HeckeAlgebraB.simple_modules_labelled_by_wenzlDiagrams := @HeckeAlgebraB.simple_modules_labelled_by_wenzlDiagrams_proved
#print axioms HeckeAlgebraB.simple_modules_labelled_by_wenzlDiagrams_proved
