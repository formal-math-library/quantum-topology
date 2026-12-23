/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.HomologyCylinder.Statements
import Canon.HomologyCylinder.Proofs.JohnsonSurjective

example : type_of% @HomologyCylinder.exists_johnsonHom_surjective_bracketKernel := @HomologyCylinder.exists_johnsonHom_surjective_bracketKernel_proved
#print axioms HomologyCylinder.exists_johnsonHom_surjective_bracketKernel_proved
