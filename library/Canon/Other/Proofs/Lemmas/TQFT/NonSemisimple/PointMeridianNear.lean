import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SegmentMeridian
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Meridians of points near their points

A meridian of a point on a surface has the class of a meridian drawn in a given neighbourhood of
that point.

## Main results

* `Canon.IsPointMeridian.exists_near`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology unitInterval

namespace Canon

open SegmentMeridian

/-- A meridian of a point has the class of a meridian whose plane lies in a given neighbourhood of
that point. -/
theorem IsPointMeridian.exists_near {X : ClosedOrientedManifold 2} {P : Set X.carrier}
    {p : X.carrier} {γ : C(Circle, ↥Pᶜ)} (hγ : IsPointMeridian X P p γ) {U : Set X.carrier}
    (hU : U ∈ 𝓝 p) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → X.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧
      Injective φ ∧ IsOrientationPreserving (standardOrientation 2) X.orientation φ ∧
      (∀ x, φ x ∈ P ↔ x = 0) ∧ φ 0 = p ∧ range φ ⊆ U ∧
      ∃ γ' : C(Circle, ↥Pᶜ), (∀ w, (γ' w : X.carrier) = φ (circleVector w)) ∧
        loopHomologyClass γ = loopHomologyClass γ' := by
  obtain ⟨φ, hφ, hinj, hor, hP, h0, hw⟩ := hγ
  have hc : Continuous φ := IsLocalDiffeomorph.contMDiff hφ |>.continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (show U ∈ 𝓝 (φ 0) from h0 ▸ hU))
  have hψP : ∀ x, φ (squeeze δ x) ∈ P ↔ x = 0 := fun x ↦
    (hP _).trans (squeeze_eq_zero_iff hδ.ne')
  let γ' : C(Circle, ↥Pᶜ) :=
    ⟨fun w ↦ ⟨φ (squeeze δ (circleVector w)), fun h ↦ circleVector_ne_zero w ((hψP _).1 h)⟩,
      ((hc.comp (isLocalDiffeomorph_squeeze hδ.ne').contMDiff.continuous).comp
        continuous_circleVector).subtype_mk _⟩
  refine ⟨φ ∘ squeeze δ, fun x ↦ (isLocalDiffeomorph_squeeze hδ.ne' x).comp (K := 𝓡 2)
      (P := X.carrier) (hφ _), hinj.comp (injective_squeeze hδ.ne'), fun x ↦
      PreservesOrientationAt.comp (hor _) (isOrientationPreserving_squeeze hδ x)
        ((hφ _).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_squeeze hδ.ne' x).mdifferentiableAt (by simp)), hψP,
    by rw [comp_apply, (squeeze_eq_zero_iff hδ.ne').2 rfl, h0],
    range_subset_iff.2 fun x ↦ hball (squeeze_mem_ball hδ x), γ', fun w ↦ rfl, ?_⟩
  set c : ℝ := δ * (√(1 + 1 ^ 2))⁻¹ with hc'
  have hne : ∀ (t : I) (w : Circle), ((1 - (t : ℝ)) + t * c) • circleVector w ≠ 0 := fun t w ↦ by
    refine smul_ne_zero (ne_of_gt ?_) (circleVector_ne_zero w)
    rcases t.2.1.eq_or_lt with e | e
    · simp [← e]
    · nlinarith [t.2.2, mul_pos e (show 0 < c by positivity)]
  exact loopHomologyClass_eq_of_homotopic ⟨{
    toFun := fun z ↦ ⟨φ (((1 - (z.1 : ℝ)) + z.1 * c) • circleVector z.2),
      fun h ↦ hne z.1 z.2 ((hP _).1 h)⟩
    continuous_toFun := (hc.comp (by
      have := continuous_circleVector
      fun_prop)).subtype_mk _
    map_zero_left := fun w ↦ Subtype.ext (by simp [hw w, circleVector])
    map_one_left := fun w ↦ Subtype.ext (by
      show φ _ = φ (squeeze δ (circleVector w))
      rw [squeeze_apply, norm_circleVector]
      simp [hc']) }⟩

end Canon

end
