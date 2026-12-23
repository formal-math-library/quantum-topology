/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.AffineSl2.ModularInvariant.Statements
import Canon.AffineSl2.ModularInvariant.Proofs.Classification

example : type_of% @AffineSl2.isModularInvariant_classification := @AffineSl2.isModularInvariant_classification_proved
#print axioms AffineSl2.isModularInvariant_classification_proved
