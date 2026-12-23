/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Kontsevich.MilnorMap.Statements
import Canon.Kontsevich.MilnorMap.Proofs

example : type_of% @Kontsevich.treeMap_log_stringLinkIntegral := @Kontsevich.treeMap_log_stringLinkIntegral_proved
#print axioms Kontsevich.treeMap_log_stringLinkIntegral_proved
