/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.ToricCode.NoisyMemory.Statements
import Canon.ToricCode.NoisyMemory.Proofs

example : type_of% @ToricCode.exists_threshold_noisyMemory := @ToricCode.exists_threshold_noisyMemory_proved
#print axioms ToricCode.exists_threshold_noisyMemory_proved
