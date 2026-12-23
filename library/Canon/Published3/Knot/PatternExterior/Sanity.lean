/-
Tests for thickened patterns and their exteriors.
-/
import Canon.Knot.Satellite
import Canon.Lemmas.Links3.Knot.PatternTubes
import Canon.Published3.Knot.PatternExterior
import Canon.Published3.Knot.SatelliteConstruction

/-!
# Tests for thickened patterns

* An injective local diffeomorphism into the interior of the solid torus is a thickened pattern.
* Examples: a tube around the core, and one around the `(2, 1)`-cable of the core.
* What fails: the identity, whose image is not in the solid torus; a map that runs twice around the
  solid torus; a homeomorphism onto a tube whose differentials vanish along the core.
* The knot in a thickened pattern is a pattern in the sense of `Knot.IsPattern` if it is essential.
* The exterior is compact; its frontier consists of the boundary tori of the solid torus and of the
  tube; together with the open tube it is the solid torus.
* Value: the exterior of the core is a thickened torus.
-/

namespace Published3
namespace PatternExteriorSanity

open OpenPartialHomeomorph Set
open scoped Manifold ContDiff Topology

variable {e : Circle × ℂ → Circle × ℂ}

/-- Property: an injective local diffeomorphism into the interior of the solid torus is a thickened
pattern. -/
theorem isPatternTube_of_isLocalDiffeomorph
    (h : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ e)
    (h' : Function.Injective e) (h'' : ∀ p, ‖(e p).2‖ < 1) : IsPatternTube e where
  contMDiff := h.contMDiff
  isOpenEmbedding := h.isLocalHomeomorph.isOpenEmbedding_of_injective h'
  injective_mfderiv p := by
    rw [← (h p).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((h p).mfderivToContinuousLinearEquiv (by simp)).injective
  norm_lt_one := h''

/-- Example: the tube around the core of the solid torus. -/
theorem isPatternTube_coreTube : IsPatternTube coreTube :=
  isPatternTube_of_isLocalDiffeomorph isLocalDiffeomorph_coreTube injective_coreTube
    norm_coreTube_lt

/-- Example: a tube around the `(2, 1)`-cable of the core. -/
theorem isPatternTube_doubleTube : IsPatternTube doubleTube ∧
    {p | (p.1, (p.2 : ℂ)) ∈ doubleTube '' {p | p.2 = 0}} = cablePattern 1 2 := by
  refine ⟨isPatternTube_of_isLocalDiffeomorph isLocalDiffeomorph_doubleTube injective_doubleTube
    norm_doubleTube_lt, ?_⟩
  have h0 : ∀ z : Circle, doubleTube (z, 0) = (z ^ 2, (z : ℂ) / 2) := fun z => by
    simp [doubleTube, div_eq_mul_inv]
  ext p
  constructor
  · rintro ⟨⟨z, w⟩, rfl, h⟩
    rw [h0] at h
    exact ⟨z, by simpa using (congrArg Prod.fst h).symm, by simpa using (congrArg Prod.snd h).symm⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨(z, 0), rfl, by rw [h0, h1, h2]; simp⟩

/-- Comparison: the knot in a thickened pattern is a pattern in the sense of `Knot.IsPattern` if it
lies in no ball of the solid torus and is not isotopic to the core. -/
theorem isPattern_iff (h : IsPatternTube e) {P : Set (Circle × Metric.closedBall (0 : ℂ) 1)}
    (hP : P = {p | (p.1, (p.2 : ℂ)) ∈ e '' {p | p.2 = 0}}) :
    Knot.IsPattern P ↔ ¬ Knot.LiesInBall P ∧ ¬ Knot.AmbientIsotopic P {p | (p.2 : ℂ) = 0} := by
  subst hP
  let i : Circle × Metric.closedBall (0 : ℂ) 1 → Circle × ℂ := fun p => (p.1, p.2)
  have hi : Topology.IsEmbedding i := .prodMap .id .subtypeVal
  let ν : Circle × Metric.closedBall (0 : ℂ) 1 → Circle × Metric.closedBall (0 : ℂ) 1 := fun p =>
    ((e (i p)).1, ⟨(e (i p)).2, mem_closedBall_zero_iff.2 (h.norm_lt_one _).le⟩)
  have hν : i ∘ ν = e ∘ i := rfl
  refine and_iff_right ⟨ν, ?_, ?_, ?_⟩
  · exact hi.of_comp_iff.1 (hν ▸ h.isOpenEmbedding.isEmbedding.comp hi)
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨i q, hq, rfl⟩
    · rintro ⟨q, hq, hqp⟩
      have hq0 : i (q.1, ⟨0, by simp⟩) = q := Prod.ext rfl hq.symm
      exact ⟨(q.1, ⟨0, by simp⟩), rfl, hi.injective ((congrArg e hq0).trans hqp)⟩
  · refine mem_nhdsSet_iff_exists.2 ⟨i ⁻¹' (e '' {p | ‖p.2‖ < 1}), ?_, ?_, ?_⟩
    · exact (h.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) (by fun_prop))).preimage
        hi.continuous
    · rintro p ⟨q, hq, hqp⟩
      exact ⟨q, by simp [hq.out], hqp⟩
    · rintro p ⟨q, hq, hqp⟩
      exact ⟨(q.1, ⟨q.2, mem_closedBall_zero_iff.2 hq.out.le⟩), hi.injective hqp⟩

/-- Non-example: the identity, whose image does not lie in the solid torus. -/
theorem not_isPatternTube_id : ¬ IsPatternTube id := fun h => by
  simpa using h.norm_lt_one (1, 1)

/-- Non-example: a map that covers the tube around the core twice. -/
theorem not_isPatternTube_cover : ¬ IsPatternTube fun p => (p.1 ^ 2, (coreTube p).2) := fun h => by
  have h1 : Circle.exp Real.pi = 1 := congrArg Prod.fst (h.isOpenEmbedding.injective
    (a₁ := (Circle.exp Real.pi, (0 : ℂ))) (a₂ := (1, 0)) (Prod.ext (Circle.ext (by simp)) rfl))
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp at h2
  norm_num at h2

/-- Non-example: a smooth homeomorphism onto a tube whose differentials are not injective along the
core. -/
theorem not_isPatternTube_flatTube : ¬ IsPatternTube flatTube := fun h => by
  have h1 := h.injective_mfderiv (1, 0)
    (mfderiv_flatTube.trans (ContinuousLinearMap.map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h1 : (1 : ℂ) = 0)

/-- Property: the exterior of a pattern is compact. -/
theorem isCompact_patternExterior (h : IsPatternTube e) : IsCompact (patternExterior e) := by
  have h1 : {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ Metric.closedBall 0 1 := by
    ext p
    simp
  refine IsCompact.diff ?_ (h.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) (by fun_prop)))
  rw [h1]
  exact isCompact_univ.prod (isCompact_closedBall 0 1)

/-- Property: the exterior and the open tube make up the solid torus, and they are disjoint. -/
theorem patternExterior_union (h : IsPatternTube e) :
    patternExterior e ∪ e '' {p | ‖p.2‖ < 1} = {p | ‖p.2‖ ≤ 1} ∧
      Disjoint (patternExterior e) (e '' {p | ‖p.2‖ < 1}) :=
  ⟨sdiff_union_of_subset (by rintro _ ⟨p, -, rfl⟩; exact (h.norm_lt_one p).le), disjoint_sdiff_left⟩

/-- Value: the frontier of the exterior consists of the boundary torus of the solid torus and the
boundary torus of the tube. -/
theorem frontier_patternExterior (h : IsPatternTube e) :
    frontier (patternExterior e) = {p | ‖p.2‖ = 1} ∪ e '' {p | ‖p.2‖ = 1} := by
  have hA : {p : Circle × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ Metric.closedBall 0 1 := by
    ext p
    simp
  have hB : {p : Circle × ℂ | ‖p.2‖ < 1} = univ ×ˢ Metric.ball 0 1 := by
    ext p
    simp
  have hBc : closure {p : Circle × ℂ | ‖p.2‖ < 1} = {p | ‖p.2‖ ≤ 1} := by
    rw [hA, hB, closure_prod_eq, closure_univ, closure_ball (0 : ℂ) one_ne_zero]
  have hi : interior {p : Circle × ℂ | ‖p.2‖ ≤ 1} = {p | ‖p.2‖ < 1} := by
    rw [hA, hB, interior_prod_eq, interior_univ, interior_closedBall (0 : ℂ) one_ne_zero]
  have hc : closure (e '' {p | ‖p.2‖ < 1}) = e '' {p | ‖p.2‖ ≤ 1} := by
    refine (closure_minimal (image_mono fun p hp => hp.out.le) ?_).antisymm ?_
    · rw [hA]
      exact ((isCompact_univ.prod (isCompact_closedBall 0 1)).image
        h.isOpenEmbedding.continuous).isClosed
    · rw [← hBc]
      exact image_closure_subset_closure_image h.isOpenEmbedding.continuous
  have hI : interior (patternExterior e) = {p | ‖p.2‖ < 1} \ e '' {p | ‖p.2‖ ≤ 1} := by
    rw [patternExterior, sdiff_eq, interior_inter, interior_compl, hi, hc, ← sdiff_eq]
  rw [frontier, (isCompact_patternExterior h).isClosed.closure_eq, hI, patternExterior]
  ext p
  constructor
  · rintro ⟨⟨hp, hpe⟩, hp'⟩
    rcases hp.out.lt_or_eq with hlt | heq
    · obtain ⟨q, hq, rfl⟩ := not_not.1 fun hn => hp' ⟨hlt, hn⟩
      exact Or.inr ⟨q, hq.out.eq_of_not_lt fun hq' => hpe ⟨q, hq', rfl⟩, rfl⟩
    · exact Or.inl heq
  · rintro (hp | ⟨q, hq, rfl⟩)
    · refine ⟨⟨hp.out.le, ?_⟩, fun hp' => hp'.1.out.ne hp⟩
      rintro ⟨q, -, rfl⟩
      exact (h.norm_lt_one q).ne hp
    · refine ⟨⟨(h.norm_lt_one q).le, ?_⟩, fun hp' => hp'.2 ⟨q, hq.out.le, rfl⟩⟩
      rintro ⟨q', hq', he⟩
      exact hq'.out.ne (h.isOpenEmbedding.injective he ▸ hq)

/-- Value: the exterior of the core is a thickened torus, the product of the circle and an annulus.
-/
theorem patternExterior_coreTube :
    patternExterior coreTube = {p | 1 / 2 ≤ ‖p.2‖ ^ 2 ∧ ‖p.2‖ ≤ 1} := by
  have hn : ∀ w : ℂ, ‖w‖ < 1 ↔ ‖univBall (0 : ℂ) 1 w‖ ^ 2 < 1 / 2 := fun w => by
    rw [norm_sq_univBall, div_lt_iff₀ (by positivity)]
    constructor
    · intro h
      nlinarith [norm_nonneg w]
    · intro h
      nlinarith [norm_nonneg w]
  ext p
  constructor
  · rintro ⟨hp, hpe⟩
    refine ⟨not_lt.1 fun hlt => hpe ?_, hp⟩
    have hm : p.2 ∈ (univBall (0 : ℂ) 1).target := by
      rw [univBall_target _ one_pos, mem_ball_zero_iff]
      nlinarith [norm_nonneg p.2]
    refine ⟨(p.1, (univBall (0 : ℂ) 1).symm p.2), ?_, Prod.ext rfl ((univBall 0 1).right_inv hm)⟩
    refine (hn _).2 ?_
    rwa [(univBall (0 : ℂ) 1).right_inv hm]
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact h1.not_gt ((hn q.2).1 hq)

end PatternExteriorSanity
end Published3
