/-
Tests for regular holomorphic rectangles.
-/
import Canon.Lemmas.Published5.StraightRectangle.Moving
import Canon.Published5.RegularRectangle

/-!
# Tests for regular holomorphic rectangles

Regularity does not depend on the frame and the cut-off with which it is read.  A conformal map onto
a rectangle in the plane is regular, although the equation linearised in the map alone is not onto;
in two entries at once it is not.  For a family of structures that moves this rectangle through all
heights it is not regular, although the family is the complex structure at its own height.
-/

noncomputable section

namespace Published5.RegularRectangleSanity

open scoped Manifold ContDiff Topology
open Complex Filter Metric Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence

section Laws

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Tα Tβ Tγ Tδ : Set X} {x y v w : X} {φ : RectangleClass Tα Tβ Tγ Tδ x y v w} {h : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **No choices.**  For a smooth family of almost complex structures a holomorphic rectangle with a
frame is regular exactly when the linearised equation is onto in every frame and for every map that
moves the fourth vertex. -/
theorem isRegularRectangle_iff_forall {H : Set ℝ} (hJ : IsSmoothOverRectangles H J) (hH : H ∈ 𝓝 h)
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ q v, J h z q (J h z q v) = -v) :
    IsRegularRectangle J φ h u ↔ (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) J φ ∧
      (∃ r, IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u) ∧
      ∀ r χ, IsRectangleFrame r (J h) h Tα Tβ Tγ Tδ x y v w u → IsVertexCutoff h χ →
        ∀ f ∈ rectangleTargets d h, ∃ c : ℝ, ∃ ξ ∈ rectangleSections d h,
          rectangleOperator r (J h) h ξ + c • heightDerivative r J h χ = f :=
  Published5.isRegularRectangle_iff_forall hJ hH hsq

/-- The right-hand sides are continuous on the closed strip, with the value zero at the two vertices
on its edge, and they vanish at infinity. -/
theorem continuousOn_of_mem_rectangleTargets (hh : 0 < h) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ rectangleTargets d h) :
    ContinuousOn f strip ∧ f (0, 0) = 0 ∧ f (0, h) = 0 ∧
      Tendsto f (cocompact (ℝ × ℝ) ⊓ 𝓟 strip) (𝓝 0) := by
  obtain ⟨h1, h2⟩ := StraightRectangle.endLimits_of_mem_rectangleTargets hh hf
  have h0 : ∀ k, k = 0 ∨ k = h → f (0, k) = 0 := by
    rintro k (rfl | rfl)
    exacts [hf.1 _ fun h => h.2 (Or.inl rfl), hf.1 _ fun h => h.2 (Or.inr rfl)]
  refine ⟨fun p hp => ?_, h0 0 (Or.inl rfl), h0 h (Or.inr rfl),
    Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  · by_cases hpS : p ∈ rectangleStrip h
    · exact (hf.2.1.continuousOn p hpS).mono_of_mem_nhdsWithin (rectangleStrip_mem_nhdsWithin hpS)
    · obtain ⟨k, hk, rfl⟩ : ∃ k, (k = 0 ∨ k = h) ∧ p = (0, k) := by
        by_contra hn
        exact hpS ⟨hp, fun e => hn (e.elim (fun e => ⟨0, Or.inl rfl, e⟩)
          fun e => ⟨h, Or.inr rfl, e⟩)⟩
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, h0 k hk]
      exact StraightRectangle.tendsto_corner (fun _ => (h2 k hk).exists_norm_sub_le) subset_rfl
  · obtain ⟨T, hT⟩ := (h1 1).exists_norm_sub_le (half_pos hε)
    obtain ⟨T', hT'⟩ := (h1 (-1)).exists_norm_sub_le (half_pos hε)
    filter_upwards [mem_inf_of_left ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := -T') (b := T))).compl_mem_cocompact, mem_inf_of_right
        (mem_principal_self _)] with p hp hps
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [dist_eq_norm]
    by_contra hn
    refine hp ⟨hps.1, ?_, ?_⟩
    · by_contra h'
      exact hn (hT' p hps (by simp; linarith))
    · by_contra h'
      exact hn (hT p hps (by simp; linarith))

end Laws

section Straight

variable {h : ℝ}

/-- **Example.**  For every height there is a conformal map onto a rectangle in the plane with
straight edges.  The map to `ℂ^d` with all entries equal to it is a holomorphic rectangle, and it is
regular exactly when `d` is at most one. -/
theorem exists_isRegularRectangle_iff (hh : 0 < h) (d : ℕ) : ∃ (A B : ℝ)
    (φ : RectangleClass {z : Fin d → ℂ | ∀ k, (z k).im = 0} {z | ∀ k, (z k).re = 0}
      {z | ∀ k, (z k).im = A} {z | ∀ k, (z k).re = B} 0 (fun _ => A * I) (fun _ => B + A * I)
        fun _ => B)
    (u : C(closedBall (0 : ℂ) 1, Fin d → ℂ)), 0 < A ∧ 0 < B ∧
    (h, u) ∈ rectangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ _ _ => Gauge.mulI d) φ ∧
    (IsRegularRectangle (fun _ _ _ => Gauge.mulI d) φ h u ↔ d ≤ 1) :=
  StraightRectangle.exists_isRegularRectangle_iff hh d

/-- **The dependence on the height matters.**  There is a smooth family of almost complex structures
on the plane over the rectangles that is the complex structure at the height `h`, and for which the
conformal map onto a rectangle in the plane is not regular; for the complex structure, as a constant
family, it is. -/
theorem exists_not_isRegularRectangle (hh : 0 < h) : ∃ (A B : ℝ)
    (φ : RectangleClass {z : Fin 1 → ℂ | ∀ k, (z k).im = 0} {z | ∀ k, (z k).re = 0}
      {z | ∀ k, (z k).im = A} {z | ∀ k, (z k).re = B} 0 (fun _ => A * I) (fun _ => B + A * I)
        fun _ => B)
    (u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ))
    (J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)), IsSmoothOverRectangles univ J ∧
    (∀ k z q v, J k z q (J k z q v) = -v) ∧ (J h = fun _ _ => Gauge.mulI 1) ∧
    IsRegularRectangle (fun _ _ _ => Gauge.mulI 1) φ h u ∧ ¬ IsRegularRectangle J φ h u :=
  StraightRectangle.exists_not_isRegularRectangle hh

end Straight

end Published5.RegularRectangleSanity

end
