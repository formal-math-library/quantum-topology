/-
Tests for smooth families of framings of flow categories.
-/
import Canon.Lemmas.Links3.Khovanov.CubeCover
import Canon.Lemmas.Links3.Khovanov.FlowCover
import Canon.Published3.Khovanov.FlowImmersion.Sanity
import Canon.Published3.Khovanov.FramingFamily

/-!
# Tests for smooth families of framings of flow categories

* At every time the family is a neat immersion with a coherent framing.  A framing that does not
  move is a family, so every flow category has one.
* The points and the vectors of the frames move continuously.  The points of an arc for the flow
  category of the square can be stretched in this way, but they cannot jump.
* The family can be run through backwards, and a family for the cube flow category can be pulled
  back.
-/

namespace Published3.FramingFamilySanity

open CategoryTheory StatementNotions StatementNotions.FlowCategory unitInterval
open scoped ContDiff

universe u

variable {n N b : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}

/-- A framing that does not move. -/
theorem isFramingFamily_const_iff {ι : PointMap F d} {φ : FrameMap F d} :
    IsFramingFamily b (fun _ => ι) (fun _ => φ) ↔
      IsNeatImmersion b ι ∧ IsCoherentFraming b ι φ :=
  FlowImmersionSanity.isFramedFamily_iff

/-- **At every time there is a framed neat immersion.** -/
theorem isCoherentFraming_apply {ι : I → PointMap F d} {φ : I → FrameMap F d}
    (h : IsFramingFamily b ι φ) (t : I) :
    IsNeatImmersion b (ι t) ∧ IsCoherentFraming b (ι t) (φ t) := by
  refine isFramingFamily_const_iff.1 ⟨fun _ => h.1 t, fun x y s => ?_⟩
  obtain ⟨U, v, w, hU, hv, hw, h1⟩ := h.2 s
  have hm : ContDiff ℝ ∞ fun p : ℝ × (Fin n → ℝ) => ((t : ℝ), p.2) := by fun_prop
  exact ⟨(fun p => ((t : ℝ), p.2)) ⁻¹' U, fun p => v (t, p.2), fun k p => w k (t, p.2),
    hU.preimage hm.continuous, hv.comp hm.contDiffOn fun _ h => h,
    fun k => (hw k).comp hm.contDiffOn fun _ h => h, fun _ p => h1 t p⟩

/-- **Every flow category has a family of framings.** -/
theorem exists_isFramingFamily
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}) :
    ∃ (d : Fin n → ℕ) (ι : I → PointMap F d) (φ : I → FrameMap F d), IsFramingFamily 0 ι φ := by
  obtain ⟨d, ι, φ, h⟩ := FlowImmersionSanity.exists_isCoherentFraming F
  exact ⟨d, fun _ => ι, fun _ => φ, isFramingFamily_const_iff.2 h⟩

/-- **The points and the vectors move continuously.** -/
theorem continuous_apply {ι : I → PointMap F d} {φ : I → FrameMap F d}
    (h : IsFramingFamily b ι φ) {x y : FlowCategory F} (f : x ⟶ y) :
    (Continuous fun t => ι t f) ∧ ∀ k, Continuous fun t => φ t f k := by
  obtain ⟨U, v, w, hU, hv, hw, h1⟩ := h.2 f.1
  have hm : Continuous fun t : I => ((t : ℝ), (f.2 : Fin n → ℝ)) := by fun_prop
  refine ⟨(hv.continuousOn.comp_continuous hm fun t => (h1 t f.2).1).congr
    fun t => (h1 t f.2).2.1, fun k => ((hw k).continuousOn.comp_continuous hm fun t =>
      (h1 t f.2).1).congr fun t => (h1 t f.2).2.2.1 k⟩

/-- **A family that moves**: the points of a framed neat immersion can be stretched to their
doubles, with the same frames. -/
theorem isFramingFamily_stretch {ι : PointMap F d} {φ : FrameMap F d} (h1 : IsNeatImmersion b ι)
    (h2 : IsCoherentFraming b ι φ) :
    IsFramingFamily b (fun t _ _ f => (1 + t : ℝ) • ι f) fun _ => φ := by
  obtain ⟨h3, h4⟩ := isFramingFamily_const_iff.2 ⟨h1, h2⟩
  have ht (t : I) : (0 : ℝ) < 1 + t := by linarith [t.2.1]
  refine ⟨fun t x y f => ?_, fun x y s => ?_⟩
  · obtain ⟨h5, h6, h7, h8, h9, h10⟩ := h3 t f
    refine ⟨⟨fun i hi => ?_, fun k hk => ?_⟩, h6, h7, fun z g => ⟨?_, (h8 g).2⟩, fun i =>
      mul_nonneg (ht t).le (h9 i), fun i hi hi' => (h10 i hi hi').symm.trans ?_ |>.symm⟩
    · exact (congrArg _ (h5.1 i hi)).trans (mul_zero _)
    · exact (congrArg _ (h5.2 k hk)).trans (mul_zero _)
    · exact (congrArg _ (h8 g).1).trans (smul_add _ _ _)
    · exact (smul_eq_zero_iff_right (ht t).ne').symm
  · obtain ⟨U, v, w, hU, hv, hw, h5⟩ := h4 s
    refine ⟨U, fun p => (1 + p.1) • v p, w, hU, ?_, hw, fun t p => ?_⟩
    · exact (contDiff_const.add contDiff_fst).contDiffOn.smul hv
    · obtain ⟨h6, h7, h8, h9, h10, h11⟩ := h5 t p
      have hd : (fderiv ℝ (fun q => (1 + t : ℝ) • v (t, q)) p).toLinearMap =
          (1 + t : ℝ) • (fderiv ℝ (fun q => v (t, q)) p).toLinearMap :=
        congrArg ContinuousLinearMap.toLinearMap
          (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun q => v (t, q)) (1 + t : ℝ)) p)
      have hm := Submodule.map_smul (fderiv ℝ (fun q => v (t, q)) p).toLinearMap
        (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))) (1 + t : ℝ) (ht t).ne'
      rw [← hd] at hm
      refine ⟨h6, congrArg _ h7, h8, fun τ hτ h => h9 τ hτ ?_, fun i hi hi' h => ?_, ?_⟩
      · exact (smul_eq_zero_iff_right (ht t).ne').1 ((LinearMap.congr_fun hd τ).symm.trans h)
      · rw [hm]
        exact h10 i hi hi' ((smul_eq_zero_iff_right (ht t).ne').1 h)
      · rw [hm]
        exact h11

/-- **A family that jumps** is no family of framings, although there may be one at every time: here
the points are doubled as soon as the time is positive. -/
theorem not_isFramingFamily_jump {ι : PointMap F d} (φ : I → FrameMap F d) {x y : FlowCategory F}
    {f : x ⟶ y} (hf : ι f ≠ 0) :
    ¬ IsFramingFamily b (fun t _ _ f => if t = 0 then ι f else (2 : ℝ) • ι f) φ := fun h => by
  have h1 : IsClosed {t : I | (if t = 0 then ι f else (2 : ℝ) • ι f) = (2 : ℝ) • ι f} :=
    isClosed_eq (continuous_apply h f).1 continuous_const
  have h2 : (if (0 : I) = 0 then ι f else (2 : ℝ) • ι f) = (2 : ℝ) • ι f :=
    closure_minimal (fun t (ht : t ≠ 0) => if_neg ht) h1 (dense_compl_singleton 0 0)
  rw [if_pos rfl, two_smul, right_eq_add] at h2
  exact hf h2

/-- The points of the arc `(3t - t³, 1 - t²)` in the half-plane, as points for the square, are
stretched by a family of framings, but if they jump to their doubles there is none. -/
theorem isFramingFamily_arc :
    IsFramingFamily 0 (fun t _ _ f => (1 + t : ℝ) •
        SquareFlow.curve (fun t => 3 * t - t ^ 3) (fun t => 1 - t ^ 2) f)
      (fun _ _ _ f _ => SquareFlow.curve (fun t => 2 * t) (fun t => 3 - 3 * t ^ 2) f) ∧
    ∀ φ, ¬ IsFramingFamily 0 (fun t _ _ f =>
      if t = 0 then SquareFlow.curve (fun t => 3 * t - t ^ 3) (fun t => 1 - t ^ 2) f
      else (2 : ℝ) • SquareFlow.curve (fun t => 3 * t - t ^ 3) (fun t => 1 - t ^ 2) f) φ := by
  refine ⟨isFramingFamily_stretch FlowImmersionSanity.isNeatImmersion_arc
    FlowImmersionSanity.isCoherentFraming_arc, fun φ => ?_⟩
  obtain ⟨x, y, f, hx, hy, hf⟩ := SquareFlow.exists_time_eq (t := 0) (by simp)
  refine not_isFramingFamily_jump φ (f := f) fun h => ?_
  rw [SquareFlow.curve_eq f hx hy, hf, SquareFlow.vec_eq_zero_iff] at h
  norm_num at h

/-- The family can be run through backwards. -/
theorem isFramingFamily_symm {ι : I → PointMap F d} {φ : I → FrameMap F d}
    (h : IsFramingFamily b ι φ) : IsFramingFamily b (fun t => ι (σ t)) fun t => φ (σ t) := by
  refine ⟨fun t => h.1 (σ t), fun x y s => ?_⟩
  obtain ⟨U, v, w, hU, hv, hw, h1⟩ := h.2 s
  have hm : ContDiff ℝ ∞ fun p : ℝ × (Fin n → ℝ) => (1 - p.1, p.2) := by fun_prop
  exact ⟨(fun p => (1 - p.1, p.2)) ⁻¹' U, fun p => v (1 - p.1, p.2), fun k p => w k (1 - p.1, p.2),
    hU.preimage hm.continuous, hv.comp hm.contDiffOn fun _ h => h,
    fun k => (hw k).comp hm.contDiffOn fun _ h => h, fun t p => h1 (σ t) p⟩

/-- A family for the cube flow category can be pulled back to the flow category of a diagram. -/
theorem isFramingFamily_pullback {ι : I → PointMap (pointDiagram.{u} n) d}
    {φ : I → FrameMap (pointDiagram.{u} n) d} (h : IsFramingFamily b ι φ) :
    IsFramingFamily b (fun t _ _ f => ι t ((toCube F).map f))
      fun t _ _ f => φ t ((toCube F).map f) :=
  ⟨fun t => (isFramingFamily_const_iff.2
      ⟨(isFlowCover_toCube F).isNeatImmersion (isCoherentFraming_apply h t).1,
        (isFlowCover_toCube F).isCoherentFraming (isCoherentFraming_apply h t).2⟩).1 t,
    fun x y s => h.2 (x := (toCube F).obj x) (y := (toCube F).obj y) (pointSheet s.1)⟩

end Published3.FramingFamilySanity
