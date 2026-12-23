import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Knot.Sphere
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Code
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MinimalDiagram
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Prime

/-!
# The shadow of a least word of a prime knot is prime

* `VolumeConjecture.Expansion.SignedWord.IsCodeOf.isPrimeShadow`: a word of a prime knot with as
  many crossings as the crossing number has a prime shadow.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion

open Knot

namespace SignedWord

/-- **A least word of a prime knot has a prime shadow.** -/
theorem IsCodeOf.isPrimeShadow {W : SignedWord}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : W.IsCodeOf K)
    (h₀ : K₀.toSphere.IsotopicB K) (hmin : W.size = crossingNumber K₀) (hK : K.IsPrime) :
    IsPrimeShadow W.pairing W.senses := by
  obtain ⟨hv, L, hL, hor⟩ := h
  have hLK : L.toSphere.UnorientedEquivalent K := by
    rcases hor with hKL | hKL
    · exact hKL.equivalent.unorientedEquivalent
    · exact (Link.unorientedEquivalent_reverse _).trans hKL.equivalent.unorientedEquivalent
  have hu : L.UnorientedEquivalent K₀ :=
    Link.unorientedEquivalent_toSphere_iff.1 (hLK.trans h₀.symm.equivalent.unorientedEquivalent)
  have hc : crossingNumber L = crossingNumber K₀ :=
    le_antisymm (crossingNumber_le_of_unorientedEquivalent hu.symm)
      (crossingNumber_le_of_unorientedEquivalent hu)
  obtain ⟨P, o, hiso⟩ := Diagram.PD.exists_toLinkDiagram_isIso_of_represents hL
  have hn : P.numCrossings = W.size := by
    obtain ⟨-, e, -⟩ := hiso
    exact Fin.equiv_iff_eq.1 ⟨e⟩
  exact isPrimeShadow_of_isIso hv hiso (isPrime_of_minimal
    (isPrime_of_unorientedEquivalent hLK.symm hK)
    (Diagram.PD.isDiagramOf_iff_represents.2 (hL.of_isIso hiso.symm))
    (hn.trans (hmin.trans hc.symm)))

end SignedWord

end VolumeConjecture.Expansion
