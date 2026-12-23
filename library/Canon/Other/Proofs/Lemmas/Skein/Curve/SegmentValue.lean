import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Topology.SegmentHomotopy
import Canon.Other.Proofs.Skein.Curves

/-!
# The values of simple closed curves in the fundamental group

A simple closed curve that bounds a disc has trivial value over a period, and isotopic curves have
values that are conjugate to each other or to the inverses.

## Main results

* `Canon.SimpleClosedCurve.segmentValue_eq_one_of_boundsDisc`;
* `Canon.SimpleClosedCurve.isConj_segmentValue_of_isIsotopic`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [PathConnectedSpace F] {γ δ : SimpleClosedCurve I F} {y₀ : (univ : Set F)}

private lemma runsIn_univ_of_continuousOn {f : ℝ → F} {s : Set ℝ} (hf : ContinuousOn f s) :
    RunsIn y₀ f s := by
  have : PathConnectedSpace (univ : Set F) :=
    (Homeomorph.Set.univ F).symm.surjective.pathConnectedSpace
      (Homeomorph.Set.univ F).symm.continuous
  exact ⟨hf, fun _ _ => ⟨trivial, PathConnectedSpace.joined _ _⟩⟩

/-- A curve that bounds a disc has trivial value over a period. -/
theorem segmentValue_eq_one_of_boundsDisc (h : γ.BoundsDisc) :
    segmentValue y₀ γ.toFun 1 0 = 1 := by
  obtain ⟨f, hf, hrim⟩ := h
  have hrange : ∀ t, γ t ∈ Set.range f := fun t => by
    have : γ t ∈ γ.range := ⟨t, rfl⟩
    rw [← hrim] at this
    exact image_subset_range _ _ this
  set G : ℝ → closedBall (0 : ℂ) 1 := fun t => hf.toHomeomorph.symm ⟨γ t, hrange t⟩
  have hfG : ∀ t, f (G t) = γ t := fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)
  have hG : Continuous G :=
    hf.toHomeomorph.symm.continuous.comp (γ.contMDiff_toFun.continuous.subtype_mk _)
  have hG1 : G 1 = G 0 := hf.injective (by
    rw [hfG, hfG]; simpa using γ.periodic 0)
  have hmem : ∀ u t : ℝ, (1 - (projIcc 0 1 zero_le_one u : ℝ)) • (G t : ℂ) +
      (projIcc 0 1 zero_le_one u : ℝ) • (G 0 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u t =>
    convex_closedBall _ _ (G t).2 (G 0).2 (sub_nonneg.2 (projIcc 0 1 zero_le_one u).2.2)
      (projIcc 0 1 zero_le_one u).2.1 (by ring)
  let K : ℝ → ℝ → F := fun u t => f ⟨_, hmem u t⟩
  have hK : Continuous fun p : ℝ × ℝ => K p.1 p.2 := hf.continuous.comp
    (Continuous.subtype_mk (by fun_prop) _)
  have h0 : K 0 = γ.toFun := funext fun t => by
    simp only [K, projIcc_left, sub_zero, one_smul, zero_smul, add_zero]
    exact hfG t
  have h1 : ∀ t, K 1 t = K 1 1 := fun t => by
    simp [K]
  have hrun : ∀ u s, RunsIn y₀ (K u) s := fun u s =>
    runsIn_univ_of_continuousOn (hK.comp (continuous_const.prodMk continuous_id)).continuousOn
  have e := isConj_segmentValue_of_homotopy (x₀ := y₀) (H := K) (a := 1) (b := 0) hK.continuousOn
    (fun _ _ _ _ => trivial) (hrun _ _) fun u _ => by simp [K, hG1]
  rw [h0, segmentValue_of_const (hrun 1 _) fun t _ => h1 t] at e
  exact isConj_one_left.1 e

/-- Isotopic curves have values over a period conjugate to each other or to the inverses. -/
theorem isConj_segmentValue_of_isIsotopic [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F]
    (h : γ.IsIsotopic δ) :
    IsConj (segmentValue y₀ γ.toFun 1 0) (segmentValue y₀ δ.toFun 1 0) ∨
      IsConj (segmentValue y₀ γ.toFun 1 0) (segmentValue y₀ δ.toFun 1 0)⁻¹ := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  have hd := δ.contMDiff_toFun.continuous
  have hrun : ∀ s, RunsIn y₀ δ.toFun s := fun s => runsIn_univ_of_continuousOn hd.continuousOn
  have e := isConj_segmentValue_of_homotopy (x₀ := y₀) (H := fun u t => Φ u t) (a := 1) (b := 0)
    hΦ.continuous.continuousOn (fun _ _ _ _ => trivial)
    (runsIn_univ_of_continuousOn (Φ 0).contMDiff_toFun.continuous.continuousOn)
    fun u _ => by simpa using (Φ u).periodic 0
  rw [h0] at e
  obtain ⟨u, d, hu, hus, hdeg, hup⟩ := exists_reparam_of_range_subset (Φ 1).contMDiff_toFun
    δ.contMDiff_toFun (Φ 1).periodic δ.periodic (Φ 1).immersion δ.immersion (Φ 1).injective_mod
    δ.injective_mod (subset_of_eq h1)
  have e1 : segmentValue y₀ (Φ 1).toFun 1 0 = segmentValue y₀ δ.toFun (u 0 + d) (u 0) := by
    rw [show (Φ 1).toFun = δ.toFun ∘ u from funext fun t => (hu t).symm,
      ← hup 0, zero_add]
    obtain ⟨l, hl⟩ := (isCompact_uIcc.image hus.continuous).bddBelow (s := u '' uIcc 1 0)
    obtain ⟨r, hr⟩ := (isCompact_uIcc.image hus.continuous).bddAbove (s := u '' uIcc 1 0)
    exact segmentValue_comp ((hl (mem_image_of_mem u left_mem_uIcc)).trans
        (hr (mem_image_of_mem u left_mem_uIcc))) (hrun _) hus.continuous.continuousOn
      fun t ht => ⟨hl (mem_image_of_mem u ht), hr (mem_image_of_mem u ht)⟩
  have shift : ∀ x, IsConj (segmentValue y₀ δ.toFun 1 0) (segmentValue y₀ δ.toFun (x + 1) x) := by
    intro x
    have hmul : ∀ a b c, segmentValue y₀ δ.toFun a b * segmentValue y₀ δ.toFun b c =
        segmentValue y₀ δ.toFun a c := fun a b c =>
      segmentValue_mul (l := min a (min b c)) (u := max a (max b c))
        ⟨min_le_left _ _, le_max_left _ _⟩
        ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
        ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
        (hrun _)
    have hper : segmentValue y₀ δ.toFun (x + 1) 1 = segmentValue y₀ δ.toFun x 0 := by
      have hc : δ.toFun ∘ (fun t => t + 1) = δ.toFun := funext fun t => δ.periodic t
      have := segmentValue_comp (x₀ := y₀) (f := δ.toFun) (φ := fun t => t + 1) (a := x) (b := 0)
        (l := min x 0 + 1) (u := max x 0 + 1) (by linarith [min_le_max (a := x) (b := (0 : ℝ))])
        (hrun _) (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hc, zero_add] at this
      exact this.symm
    refine isConj_iff.2 ⟨segmentValue y₀ δ.toFun x 0, ?_⟩
    nth_rewrite 1 [← hper]
    rw [hmul, ← segmentValue_swap (hrun _), hmul]
  rcases hdeg with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact .inl (e.trans (e1 ▸ (shift _).symm))
  · refine .inr (e.trans ?_)
    rw [e1, segmentValue_swap (hrun _)]
    obtain ⟨c, hc⟩ := isConj_iff.1 (shift (u 0 + -1))
    rw [neg_add_cancel_right] at hc
    exact (isConj_iff.2 ⟨c, by rw [← hc, conj_inv]⟩).symm

end Canon.SimpleClosedCurve

end
