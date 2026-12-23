import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanDegree

/-!
# The degree at a regular zero

A map with an isolated zero at a point where its derivative has positive determinant keeps the
degree of chains at that point.
-/

noncomputable section

open Filter
open scoped Topology

namespace Canon

variable {m : ℕ}

/-- A map with only one zero in an open set, differentiable there with positive Jacobian, takes a
cycle away from the zero to one with the same degree at the origin. -/
theorem degreeAt_pushChain_eq_of_hasFDerivAt {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : IsOpen U) {a : EuclideanSpace ℝ (Fin (m + 1))} (ha : a ∈ U)
    (f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (h : C(U, EuclideanSpace ℝ (Fin (m + 1)))) (hf : ∀ p : U, h p = f p) (hfa : f a = 0)
    (hzero : ∀ p ∈ U, f p = 0 → p = a)
    {D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    (hD : HasFDerivAt f D a) (hdet : 0 < D.det) {z : singularChains U (m + 1)}
    (hz : IsCycleAway (Subtype.val ⁻¹' {a}) z) :
    degreeAt 0 (pushChain h (m + 1) z) =
      degreeAt a (pushChain (subtypeInclusion U) (m + 1) z) := by
  have hcont : ∀ᶠ x in 𝓝 a, ContinuousAt f x := by
    filter_upwards [hU.mem_nhds ha] with x hx
    have hc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2
      ((funext fun p ↦ hf p : ⇑h = U.domRestrict f) ▸ h.continuous)
    exact hc.continuousAt (hU.mem_nhds hx)
  have hor : IsOrientationPreservingAt f a :=
    (isOrientationPreservingAt_iff_det_pos (L := D.toContinuousLinearEquivOfDetNeZero hdet.ne')
      (by simpa using hD) hcont).2 (by simpa using hdet)
  have hiso : ∀ p : U, h p = h ⟨a, ha⟩ → p = ⟨a, ha⟩ := fun p hp ↦
    Subtype.ext (hzero p p.2 (by rw [← hf, hp, hf]; exact hfa))
  have := degreeAt_map_eq_of_isolated hU ha h hiso hf hor hz
  rwa [hfa] at this

end Canon

end
