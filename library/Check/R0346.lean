/-
The proof has the type of its statement; its axioms are printed.
-/
import Canon.Khovanov.Spectrum.Statements
import Canon.Khovanov.Spectrum.Proofs

example : type_of% @KhovanovB.isSpectrum_reducedCohomology_and_stablyEquivalent := @KhovanovB.isSpectrum_reducedCohomology_and_stablyEquivalent_proved
#print axioms KhovanovB.isSpectrum_reducedCohomology_and_stablyEquivalent_proved
