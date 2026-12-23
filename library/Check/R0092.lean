/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Skein.TraceMap.Statements
import Canon.Skein.TraceMap.Proofs

example : type_of% @Skein.bijective_traceMap_thickenedSurface := @Skein.bijective_traceMap_thickenedSurface_proved
#print axioms Skein.bijective_traceMap_thickenedSurface_proved
