/-
Tests for the lower sides of a Morse function.
-/
import Canon.Export.Manifold.PseudoGradient.Sanity
import Canon.Published2.MorseSplitting.LowerSide

/-!
# Tests for lower sides of a Morse function

A sublevel set between the critical points of low and of high index is a lower side, for example
the closed unit ball for the squared norm and a half space for the height. A lower side is closed,
holds exactly the critical points of index at most one, none of them on its frontier, and is left by
an orbit at most once.
-/

namespace Published2.MorseSplitting.Sanity

open scoped Manifold ContDiff Topology
open Export.Manifold Export.Manifold.DiagQuadratic Manifold Set Filter

/-- Example. The closed unit ball is a lower side of the squared norm. -/
theorem isLowerSide_ball :
    IsLowerSide (quad fun _ : Fin 3 => (1 : ℝ)) (Metric.closedBall 0 1) :=
  ⟨_, _, isSplitting_sphere, by
    ext x
    simp [quad_apply, EuclideanSpace.norm_eq, Real.sqrt_le_one]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} {U : Set M}

/-- Example. If a number `c` lies above the values at the critical points of index at most one and
below those at the others, as `3 / 2` does for a self-indexing function, then the points with
`f ≤ c` form a lower side. -/
theorem isLowerSide_sublevel {X : ∀ x : M, TangentSpace (𝓡 3) x} (hX : IsPseudoGradient 3 f X)
    {c : ℝ} (hlow : ∀ p, IsCriticalPoint (𝓡 3) f p → morseIndexB (𝓡 3) f p ≤ 1 → f p < c)
    (hhigh : ∀ p, IsCriticalPoint (𝓡 3) f p → 2 ≤ morseIndexB (𝓡 3) f p → c < f p) :
    IsLowerSide f {x | f x ≤ c} :=
  ⟨X, _, hX.isSplitting_sub_const hlow hhigh, by simp⟩

/-- Property. A lower side is closed. -/
theorem isClosed (hU : IsLowerSide f U) : IsClosed U := by
  obtain ⟨X, h, hh, rfl⟩ := hU
  exact isClosed_le hh.contMDiff.continuous continuous_const

/-- Property. A lower side holds exactly the critical points of index at most one. -/
theorem mem_iff (hU : IsLowerSide f U) {p : M} (hp : IsCriticalPoint (𝓡 3) f p) :
    p ∈ U ↔ morseIndexB (𝓡 3) f p ≤ 1 := by
  obtain ⟨X, h, hh, rfl⟩ := hU
  exact ⟨fun h0 => (hh.neg_iff hp).1 (lt_of_le_of_ne h0 (hh.ne_zero_of_isCriticalPoint hp)),
    fun hi => (hh.neg_of_index_le_one p hp hi).le⟩

/-- Property. No critical point lies on the frontier of a lower side. -/
theorem notMem_frontier (hU : IsLowerSide f U) {p : M} (hp : IsCriticalPoint (𝓡 3) f p) :
    p ∉ frontier U := by
  obtain ⟨X, h, hh, rfl⟩ := hU
  intro hf
  exact hh.ne_zero_of_isCriticalPoint hp
    (frontier_le_subset_eq hh.contMDiff.continuous continuous_const hf)

/-- Property. Some gradient-like field of the function enters the complement of a lower side along
its frontier: an orbit that is in the lower side at some time was in its interior before. -/
theorem exists_field (hU : IsLowerSide f U) :
    ∃ X : ∀ x : M, TangentSpace (𝓡 3) x, IsPseudoGradient 3 f X ∧
      ∀ γ : ℝ → M, IsMIntegralCurve γ X → ∀ s t, s < t → γ t ∈ U → γ s ∈ interior U := by
  obtain ⟨X, h, hh, rfl⟩ := hU
  refine ⟨X, hh.isPseudoGradient, fun γ hγ s t hst ht => ?_⟩
  have hc : Continuous (h ∘ γ) := hh.contMDiff.continuous.comp hγ.continuous
  have hs : h (γ s) < 0 := by
    by_contra hs
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hst.le hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨ht, not_lt.1 hs⟩)
    have hsign := hh.sign_along_integralCurve hγ hr0
    rcases hr.1.lt_or_eq with hlt | rfl
    · exact hs (hsign.2 s hlt)
    · exact not_lt.2 ht (hsign.1 t hst)
  exact interior_maximal (fun x (hx : h x < 0) => hx.le)
    (isOpen_lt hh.contMDiff.continuous continuous_const) hs

/-- Non-example. The empty set is no lower side of the squared norm: the minimum is missing. -/
theorem not_isLowerSide_empty : ¬IsLowerSide (quad fun _ : Fin 3 => (1 : ℝ)) ∅ := fun h =>
  (mem_iff h ((isCriticalPoint_quad_iff _ (fun _ => one_ne_zero) 0).2 rfl)).2 (by
    simp [morseIndexB_quad, not_lt.2 zero_le_one])

/-- Non-example. The whole space is no lower side of `-x² - y² + z²`: the saddle has index two. -/
theorem not_isLowerSide_univ : ¬IsLowerSide (quad ![-1, -1, 1]) univ := fun h => by
  have hw : ∀ i, (![-1, -1, 1] : Fin 3 → ℝ) i ≠ 0 := fun i => by fin_cases i <;> simp
  have hi := (mem_iff h ((isCriticalPoint_quad_iff _ hw 0).2 rfl)).1 (mem_univ 0)
  rw [morseIndexB_quad, ncard_le_one] at hi
  have := hi 0 (by norm_num) 1 (by norm_num)
  exact absurd this (by decide)

/-- The height of space increases along the vector `v` by the height of `v`. -/
theorem mfderiv_height (x v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x : EuclideanSpace ℝ (Fin 3) => x 0) x v : ℝ) = v 0 := by
  rw [mfderiv_eq_fderiv]
  exact congrArg (· v) (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).fderiv

/-- The height of space has no critical point. -/
theorem not_isCriticalPoint_height (x : EuclideanSpace ℝ (Fin 3)) :
    ¬IsCriticalPoint (𝓡 3) (fun x : EuclideanSpace ℝ (Fin 3) => x 0) x := fun h => by
  have := mfderiv_height x (EuclideanSpace.single 0 1)
  rw [h.2] at this
  exact zero_ne_one (α := ℝ) this

/-- Example. The closed lower half space is a lower side of the height, which has no critical
point. -/
theorem isLowerSide_halfSpace :
    IsLowerSide (fun x : EuclideanSpace ℝ (Fin 3) => x 0) {x | x 0 ≤ 0} := by
  have hpos (x : EuclideanSpace ℝ (Fin 3)) : (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => x 0) x
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) :=
    (zero_lt_one (α := ℝ)).trans_eq (mfderiv_height x (EuclideanSpace.single 0 1)).symm
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  have hc := not_isCriticalPoint_height
  exact ⟨fun _ => EuclideanSpace.single 0 1, fun x => x 0, ⟨⟨⟨hs, fun p hp => (hc p hp).elim⟩,
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const, fun x _ => hpos x,
    fun p hp => (hc p hp).elim⟩, hs, fun x _ => hpos x, fun p hp => (hc p hp).elim,
    fun p hp => (hc p hp).elim⟩, rfl⟩

/-- Non-example. The closed upper half space is no lower side of the height. -/
theorem not_isLowerSide_halfSpace :
    ¬IsLowerSide (fun x : EuclideanSpace ℝ (Fin 3) => x 0) {x | 0 ≤ x 0} := by
  rintro ⟨X, h, hh, hU⟩
  have hU' (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ x 0 ↔ h x ≤ 0 := Set.ext_iff.1 hU x
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v = X 0 := ⟨_, rfl⟩
  have hX : 0 < v 0 := (hh.isPseudoGradient.pos 0 (not_isCriticalPoint_height 0)).trans_eq
    (hv ▸ mfderiv_height 0 _)
  have h0 : h 0 = 0 := by
    refine le_antisymm ((hU' 0).1 le_rfl) (ge_of_tendsto (x := 𝓝[<] (0 : ℝ)) (f := fun t =>
      h (t • v)) ?_ (eventually_mem_nhdsWithin.mono fun t ht => ?_))
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      exact (hh.contMDiff.continuous.comp (by fun_prop)).tendsto' 0 _ (by simp)
    · exact (not_le.1 (mt (hU' _).2 (not_le.2 (mul_neg_of_neg_of_pos ht hX)))).le
  have hd : 0 < fderiv ℝ h 0 v := by
    have := hh.pos 0 h0
    rwa [mfderiv_eq_fderiv, ← hv] at this
  refine hd.not_ge (IsLocalMaxOn.hasFDerivWithinAt_nonpos
    (s := {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0})
    (eventually_mem_nhdsWithin.mono fun x hx => ((hU' x).1 hx).trans_eq h0.symm)
    ((hh.contMDiff.contDiff.differentiable (by simp)) 0).hasFDerivAt.hasFDerivWithinAt
    (mem_posTangentConeAt_of_frequently_mem (Eventually.frequently
      (eventually_mem_nhdsWithin.mono fun t ht => ?_))))
  rw [zero_add]
  exact mul_nonneg (le_of_lt ht) hX.le

end Published2.MorseSplitting.Sanity
