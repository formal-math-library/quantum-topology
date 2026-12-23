/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.KnotFloer.KhovanovSpectralSequence.Statements
import Canon.KnotFloer.KhovanovSpectralSequence.Proofs.RankInequality

example : type_of% @KnotFloer.finrank_hatHomology_le_finrank_reducedKhovanov := @KnotFloer.finrank_hatHomology_le_finrank_reducedKhovanov_proved
#print axioms KnotFloer.finrank_hatHomology_le_finrank_reducedKhovanov_proved
