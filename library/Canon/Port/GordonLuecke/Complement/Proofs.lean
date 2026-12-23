/-
Knots in the 3-sphere are determined by their complements: proof.
-/
import Canon.Port.GordonLuecke.Complement.Statements
import Canon.Lemmas.Knot.OpenCore
import Canon.Lemmas.Port.Notions.Knot.GordonLuecke.Proofs

/-!
# Proof of the knot complement theorem

A tube of a tame knot thins to an open embedding of `S¹ × ℂ` with the same core, for which the
theorem is proved by thin position and the graphs of intersection of planar surfaces.
-/

open Metric

namespace Knot

/-- A tame subset of the sphere is the core of a tube that extends to an open embedding. -/
theorem isTameKnot_of_isTame {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsTame K) : Port.IsTameKnot K := by
  obtain ⟨ν, hν⟩ := h
  obtain ⟨f, hf, hK⟩ := hν.exists_isOpenEmbedding_core
  exact ⟨fun p => f (p.1, p.2), ⟨f, hf, fun _ => rfl⟩, hK⟩

/-- Tame knots in the 3-sphere with homeomorphic complements are coarsely equivalent.

Route: a tube of a tame knot is thinned by `Knot.IsTube.exists_isOpenEmbedding_core`; the
published reduction to the surgery theorem, through meridians sent to meridians, is
`Port.areHomeoEquivalent_of_homeomorph_compl_proved`, which takes the surgery theorem from
`Port.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved`. Departures: the
cyclic surgery theorem is not used, and topological tame knots stand for smooth ones. -/
theorem coarseEquivalent_of_nonempty_homeomorph_compl_proved
    (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h₁ : IsTame K₁) (h₂ : IsTame K₂) (h : Nonempty (↥K₁ᶜ ≃ₜ ↥K₂ᶜ)) :
    CoarseEquivalent K₁ K₂ :=
  h.elim fun e => Port.areHomeoEquivalent_of_homeomorph_compl_proved
    (isTameKnot_of_isTame h₁) (isTameKnot_of_isTame h₂) e

end Knot
