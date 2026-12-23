/-
Tests for regular sublevel sets.
-/
import Canon.Lemmas.Links2.RegularDomain.NormSq
import Canon.Lemmas.Manifold.OddFunction
import Canon.Published2.RegularDomain.DefiningFunction

/-!
# Tests for regular sublevel sets

* Example: the closed unit ball of `ℝ³`, with the defining function `‖x‖²`.
* Non-examples: a point, as the sublevel set of `‖x‖²` at its minimum; the open ball; the norm
  itself, which is not smooth.
* Properties: superlevel sets; on a manifold without boundary the frontier of the domain is the
  level `b`, and the domain is the closure of its interior; a domain has at most one level.
-/

namespace Published2.RegularDomain.Sanity

open Set Topology
open scoped ContDiff Manifold

/-- Example.  The closed unit ball of `ℝ³` is a regular sublevel set of the square of the norm. -/
theorem isRegularSublevelSet_closedBall :
    IsRegularSublevelSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2) 1 (Metric.closedBall 0 1) := by
  refine ⟨(contDiff_norm_sq ℝ).contMDiff, isRegularValue_norm_sq one_ne_zero, ?_⟩
  ext x
  simp

/-- Non-example.  The origin is the sublevel set of the square of the norm at the level `0`, which
is no regular value. -/
theorem not_isRegularSublevelSet_singleton :
    ¬ IsRegularSublevelSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2) 0 {0} := by
  rintro ⟨-, h, -⟩
  have h0 := (h 0 (by simp)).2
  rw [mfderiv_eq_fderiv] at h0
  replace h0 : Function.Surjective
    (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2) 0) := h0
  rw [fderiv_norm_sq_apply, map_zero, smul_zero] at h0
  obtain ⟨w, hw⟩ := h0 1
  exact zero_ne_one hw

/-- Non-example.  The open unit ball lacks the points of the level `1`. -/
theorem not_isRegularSublevelSet_ball :
    ¬ IsRegularSublevelSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ 2) 1 (Metric.ball 0 1) := by
  rintro ⟨-, -, h⟩
  have : EuclideanSpace.single 0 1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [h]
    simp
  simp at this

/-- Non-example.  The norm is not smooth at the origin, so it does not define the unit ball, though
`1` is a regular value of it. -/
theorem not_isRegularSublevelSet_norm :
    ¬ IsRegularSublevelSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) 1 (Metric.closedBall 0 1) := fun h =>
  not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin 3))
    (h.1.contDiff.differentiable (by simp) 0)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f h : M → ℝ} {b : ℝ} {D : Set M}

/-- Property.  A regular domain is closed. -/
theorem isClosed (hD : IsRegularSublevelSet I f b D) : IsClosed D :=
  hD.2.2 ▸ isClosed_Iic.preimage hD.1.continuous

/-- Property.  The set on which a function `h` is non-negative is the regular sublevel set of `-h`
at the level `0` exactly when `h` is smooth and `0` is a regular value of it. -/
theorem isRegularSublevelSet_neg_iff :
    IsRegularSublevelSet I (-h) 0 {x | 0 ≤ h x} ↔
      ContMDiff I 𝓘(ℝ, ℝ) ∞ h ∧ Manifold.IsRegularValue I 𝓘(ℝ, ℝ) h 0 := by
  have hD : {x | 0 ≤ h x} = (-h) ⁻¹' Iic 0 := by
    ext x
    simp
  have hr : ∀ {g : M → ℝ}, Manifold.IsRegularValue I 𝓘(ℝ, ℝ) g 0 →
      Manifold.IsRegularValue I 𝓘(ℝ, ℝ) (-g) 0 := fun {g} hg x hx => by
    obtain ⟨hd, hs⟩ := hg x (neg_eq_zero.1 hx)
    refine ⟨hd.neg, fun t => ?_⟩
    obtain ⟨v, hv⟩ := hs (show TangentSpace 𝓘(ℝ, ℝ) (g x) from -(show ℝ from t))
    refine ⟨v, ?_⟩
    rw [mfderiv_neg]
    exact (congrArg (fun s : ℝ => -s) hv).trans (neg_neg (show ℝ from t))
  exact ⟨fun hh => ⟨neg_neg h ▸ hh.1.neg, neg_neg h ▸ hr hh.2.1⟩,
    fun hh => ⟨hh.1.neg, hr hh.2, hD⟩⟩

/-- On a manifold without boundary, a defining function has no local extremum on the boundary of
the domain. -/
theorem not_isLocalExtr [BoundarylessManifold I M] (hD : IsRegularSublevelSet I f b D) {x : M}
    (hx : f x = b) : ¬ IsLocalExtr f x := fun he => by
  have hd := Manifold.mfderiv_eq_zero_of_fderiv_comp_extChartAt_symm hD.1
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) (IsLocalExtr.fderiv_eq_zero
      (IsLocalExtr.comp_continuous ((extChartAt_to_inv (I := I) x).symm ▸ he)
        (continuousAt_extChartAt_symm x)))
  obtain ⟨v, hv⟩ := (hD.2.1 x hx).2 (show TangentSpace 𝓘(ℝ, ℝ) (f x) from (1 : ℝ))
  rw [hd] at hv
  exact zero_ne_one (α := ℝ) hv

/-- Property.  On a manifold without boundary the frontier of a regular domain is the level `b` of
its defining function. -/
theorem frontier_eq [BoundarylessManifold I M] (hD : IsRegularSublevelSet I f b D) :
    frontier D = f ⁻¹' {b} := by
  rw [hD.2.2]
  refine Subset.antisymm (frontier_le_subset_eq hD.1.continuous continuous_const) fun x hx =>
    ⟨subset_closure (le_of_eq hx), fun hi => not_isLocalExtr hD hx (Or.inr ?_)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hi] with y hy
  exact hy.trans_eq hx.symm

/-- Property.  On a manifold without boundary a regular domain is the closure of its interior. -/
theorem closure_interior_eq [BoundarylessManifold I M] (hD : IsRegularSublevelSet I f b D) :
    closure (interior D) = D := by
  refine Subset.antisymm (isClosed hD).closure_interior_subset fun x hx => ?_
  by_contra hn
  have hb : f x = b := by
    have : x ∈ frontier D := ⟨subset_closure hx, fun hi => hn (subset_closure hi)⟩
    rwa [frontier_eq hD] at this
  have hlt : f ⁻¹' Iio b ⊆ interior D := (isOpen_Iio.preimage hD.1.continuous).subset_interior_iff.2
    (hD.2.2.symm ▸ preimage_mono Iio_subset_Iic_self)
  refine not_isLocalExtr hD hb (Or.inl ?_)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
  exact hb.le.trans (not_lt.1 fun h => hy (subset_closure (hlt h)))

/-- Property.  A regular domain with a boundary point has one level for each defining function. -/
theorem level_unique [BoundarylessManifold I M] {b' : ℝ} (hD : IsRegularSublevelSet I f b D)
    (hD' : IsRegularSublevelSet I f b' D) (hne : (frontier D).Nonempty) : b = b' := by
  obtain ⟨x, hx⟩ := hne
  exact ((frontier_eq hD).subset hx).symm.trans ((frontier_eq hD').subset hx)

end Published2.RegularDomain.Sanity
