/-
Orbits that must reach a level.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# Reaching levels along a flow

An orbit that stays in a closed set of a compact manifold, where a function rises along the field
between its value at the start and a higher level, reaches that level, since the rate has a
positive minimum there.  A level crossed upwards is never crossed back.

## Main results

* `HandleCalculus.exists_flow_eq_of_pos`.
* `HandleCalculus.le_flow_of_le`.
-/

open Set Filter Topology
open Canon (IsFlowOf differential continuous_differential_apply)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- A function of the time which rises where it takes the value `b` does not fall below it. -/
theorem le_of_deriv_pos_of_eq {g d : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (d t) t) {b T : ℝ}
    (h0 : b ≤ g 0) (hT : 0 ≤ T) (hpos : ∀ t ∈ Icc 0 T, g t = b → 0 < d t) : b ≤ g T := by
  have hc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  refine (IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
    ((isClosed_le continuous_const hc).inter isClosed_Icc) h0 fun u hu hsub => ?_)
    (right_mem_Icc.2 hT)
  rcases (show b ≤ g u from hsub (right_mem_Icc.2 hu.1)).eq_or_lt with he | hlt
  · filter_upwards [((hasDerivAt_iff_tendsto_slope.1 (hg u)).mono_left
      (nhdsWithin_mono u fun v (hv : u < v) => (hv.ne' : v ≠ u))).eventually
      (eventually_gt_nhds (hpos u ⟨hu.1, hu.2.le⟩ he.symm)), self_mem_nhdsWithin]
      with v hv (huv : u < v)
    rw [slope_def_field, ← he] at hv
    exact (sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 huv)).1 hv)).le
  · exact mem_nhdsWithin_of_mem_nhds ((hc.tendsto u).eventually (eventually_ge_nhds hlt))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {w : M → ℝ}

/-- **A level crossed upwards is not crossed back.** -/
theorem le_flow_of_le (hφ : IsFlowOf φ X) (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) {a : ℝ}
    (hpos : ∀ x, w x = a → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) w x (X x)) {y : M} (hy : a ≤ w y)
    {t : ℝ} (ht : 0 ≤ t) : a ≤ w (φ t y) :=
  le_of_deriv_pos_of_eq (g := fun s => w (φ s y))
    (hφ.hasDerivAt_comp (hw.mdifferentiable (by simp)) y)
    (by rw [hφ.map_zero]; exact hy) ht fun s _ hs => hpos _ hs

/-- **An orbit reaches the levels up to which the function rises.** -/
theorem exists_flow_eq_of_pos [CompactSpace M] (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) {R : Set M} (hR : IsClosed R) {y : M}
    (hy : ∀ t, 0 ≤ t → φ t y ∈ R) {a : ℝ} (ha : w y ≤ a)
    (hpos : ∀ x ∈ R, w y ≤ w x → w x ≤ a → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) w x (X x)) :
    ∃ t, 0 ≤ t ∧ w (φ t y) = a := by
  by_contra hno
  push Not at hno
  set g : ℝ → ℝ := fun t => w (φ t y) with hg
  have hd := hφ.hasDerivAt_comp (hw.mdifferentiable (by simp)) y
  have hc : Continuous g := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hg0 : g 0 = w y := by simp [hg, hφ.map_zero]
  have hlt : ∀ t, 0 ≤ t → g t < a := fun t ht => by
    by_contra hge
    obtain ⟨s, hs, hsa⟩ := intermediate_value_Icc ht hc.continuousOn
      ⟨hg0 ▸ ha, not_lt.1 hge⟩
    exact hno s hs.1 hsa
  have hge : ∀ t, 0 ≤ t → w y ≤ g t := fun t ht =>
    le_of_deriv_pos_of_eq hd hg0.ge ht fun s hs he => hpos _ (hy s hs.1) he.ge (he.le.trans ha)
  have hK : IsCompact (R ∩ w ⁻¹' Icc (w y) a) :=
    (hR.inter (isClosed_Icc.preimage hw.continuous)).isCompact
  obtain ⟨δ, hδ, hmin⟩ := hK.exists_forall_le'
    (f := fun x => differential (𝓡 n) 𝓘(ℝ, ℝ) w x (X x)) (a := 0)
    (continuous_differential_apply hX hw).continuousOn fun x hx => hpos x hx.1 hx.2.1 hx.2.2
  have hgrow : ∀ t, 0 ≤ t → δ * (t - 0) ≤ g t - g 0 := fun t ht =>
    (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hc.continuousOn
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Ici] at hs
        rw [(hd s).deriv]
        exact hmin _ ⟨hy s hs.le, hge s hs.le, (hlt s hs.le).le⟩)
      0 self_mem_Ici t ht ht
  have hT : 0 ≤ (a - w y) / δ + 1 := by
    have := sub_nonneg.2 ha
    positivity
  have h1 := hgrow _ hT
  rw [sub_zero, mul_add, mul_div_cancel₀ _ hδ.ne', hg0] at h1
  linarith [hlt _ hT]

end HandleCalculus

end
