import Canon.Other.Proofs.Lemmas.Manifold.Inward.Reflect
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Skein.ThreadedDiagram
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Threaded diagrams in the interior

An inward family carries a curve to an isotopic one. The pushed curve bounds a disc only if the
curve does, and two pushed curves cobound an annulus only if the curves do, as the disc or the
annulus lies in the image of the push. So every threaded diagram is isotopic to one in the
interior.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

namespace SimpleClosedCurve

variable [T2Space F] {g : ℝ → F → F}

/-- A pushed curve bounds a disc only if the curve does. -/
theorem boundsDisc_of_map_inward (hE : finrank ℝ E = 2) (hg : IsInwardFamily I g) (s : ℝ)
    {γ : SimpleClosedCurve I F}
    (h : (γ.map (hg.contMDiff_apply s) (hg.injective s) (hg.immersed s)).BoundsDisc) :
    γ.BoundsDisc := by
  classical
  obtain ⟨f, hf, hfS⟩ := h
  rw [range_map] at hfS
  have hball : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => by
    simpa using mem_closedBall_zero_iff.1 z.2
  let S : Set (Metric.closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}
  let f₁ : ℂ → F := fun z =>
    if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then f ⟨z, hz⟩ else f ⟨0, by simp⟩
  have hval : ∀ z (hz : z ∈ Metric.closedBall (0 : ℂ) 1), f₁ z = f ⟨z, hz⟩ := fun z hz => dif_pos hz
  have hcl : ContinuousOn f₁ (Metric.closedBall (0 : ℂ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 (hf.continuous.congr fun z => (hval z.1 z.2).symm)
  have hsub := Metric.ball_subset_closedBall (x := (0 : ℂ)) (ε := 1)
  obtain ⟨hopen, hint⟩ := isOpen_image_and_interior_of_injOn (I := I) (P := ℂ)
    (by rw [hE]; exact Complex.finrank_real_complex) Metric.isOpen_ball (hcl.mono hsub)
    fun a ha b hb hab => by
      rw [hval a (hsub ha), hval b (hsub hb)] at hab
      exact congrArg Subtype.val (hf.injective hab)
  have himg : f '' Sᶜ = f₁ '' Metric.ball (0 : ℂ) 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_ball_zero_iff.2 ((hball z).lt_of_ne hz), hval z.1 z.2⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hsub hz⟩, (mem_ball_zero_iff.1 hz).ne, (hval z (hsub hz)).symm⟩
  obtain ⟨f', hf', hgf'⟩ := hg.exists_comp_eq s hf
    (S := S) (hfS.trans_subset (image_subset_range _ _)) (himg ▸ hopen) fun z hz => by
      have := hint z.1 (mem_ball_zero_iff.2 ((hball z).lt_of_ne hz))
      rwa [hval z.1 z.2] at this
  refine ⟨f', hf', (hg.injective s).image_injective ?_⟩
  rw [← image_comp]
  exact (image_congr fun z _ => hgf' z).trans hfS

/-- Two pushed curves cobound an annulus only if the curves do. -/
theorem coboundAnnulus_of_map_inward (hE : finrank ℝ E = 2) (hg : IsInwardFamily I g) (s : ℝ)
    {γ δ : SimpleClosedCurve I F}
    (h : (γ.map (hg.contMDiff_apply s) (hg.injective s) (hg.immersed s)).CoboundAnnulus
      (δ.map (hg.contMDiff_apply s) (hg.injective s) (hg.immersed s))) :
    γ.CoboundAnnulus δ := by
  classical
  obtain ⟨f, hf, hf0, hf1⟩ := h
  rw [range_map] at hf0 hf1
  let S : Set (Circle × unitInterval) := {p | p.2 = 0} ∪ {p | p.2 = 1}
  -- the open annulus in the plane parametrises the open part
  let U : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hne : ∀ z : U, (z : ℂ) ≠ 0 := fun z hz => by
    have := z.2.1; rw [hz, norm_zero] at this; linarith
  let q : U → Circle × unitInterval := fun z =>
    (⟨(z : ℂ) / (‖(z : ℂ)‖ : ℝ), by
      rw [Submonoid.unitSphere, ← SetLike.mem_coe]
      simp [norm_ne_zero_iff.2 (hne z)]⟩,
      ⟨‖(z : ℂ)‖ - 1, by linarith [z.2.1], by linarith [z.2.2]⟩)
  have hq : Continuous q := by
    refine (Continuous.subtype_mk (continuous_subtype_val.div
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)) ?_) _).prodMk
      (((continuous_norm.comp continuous_subtype_val).sub continuous_const).subtype_mk _)
    exact fun z => by simpa using hne z
  have hqinj : Injective q := fun z w hzw => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hzw
    have hn : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
      have := congrArg Subtype.val h2
      simpa [q] using this
    have := congrArg Subtype.val h1
    simp only [q, hn] at this
    exact Subtype.ext ((div_left_inj' (by simpa using norm_ne_zero_iff.2 (hne w))).1 this)
  have hqrange : Set.range q = Sᶜ := by
    ext ⟨c, u⟩
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz.symm
      rintro (h | h) <;> have := congrArg Subtype.val (h : (q z).2 = _) <;> simp [q] at this <;>
        linarith [z.2.1, z.2.2]
    · intro hu
      have h0 : (0 : ℝ) < u := lt_of_le_of_ne u.2.1 fun e => hu (.inl (Subtype.ext e.symm))
      have h1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun e => hu (.inr (Subtype.ext e))
      have hn : ‖(c : ℂ) * ((1 + u : ℝ) : ℂ)‖ = 1 + u := by
        rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      refine ⟨⟨(c : ℂ) * ((1 + u : ℝ) : ℂ), by rw [hn]; linarith, by rw [hn]; linarith⟩,
        Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · simp only [q, hn]
        exact mul_div_cancel_right₀ _ (by exact_mod_cast (by linarith : (1 + (u : ℝ)) ≠ 0))
      · show ‖(c : ℂ) * ((1 + u : ℝ) : ℂ)‖ - 1 = (u : ℝ)
        rw [hn]; ring
  let f₁ : ℂ → F := fun z => if hz : z ∈ U then f (q ⟨z, hz⟩) else f (1, 0)
  have hval : ∀ z : U, f₁ z = f (q z) := fun z => dif_pos z.2
  obtain ⟨hopen, hint⟩ := isOpen_image_and_interior_of_injOn (I := I) (P := ℂ)
    (by rw [hE]; exact Complex.finrank_real_complex) hU (f := f₁)
    (continuousOn_iff_continuous_domRestrict.2
      ((hf.continuous.comp hq).congr fun z => (hval z).symm))
    fun a ha b hb hab => by
      rw [hval ⟨a, ha⟩, hval ⟨b, hb⟩] at hab
      exact congrArg Subtype.val (hqinj (hf.injective hab))
  have himg : f '' Sᶜ = f₁ '' U := by
    rw [← hqrange, ← range_comp, image_eq_range]
    exact congrArg Set.range (funext fun z => (hval z).symm)
  obtain ⟨f', hf', hgf'⟩ := hg.exists_comp_eq s hf (S := S)
    (by rw [image_union, hf0, hf1]
        exact union_subset (image_subset_range _ _) (image_subset_range _ _))
    (himg ▸ hopen) fun p hp => by
      obtain ⟨z, rfl⟩ := (hqrange ▸ hp : p ∈ Set.range q)
      exact hval z ▸ hint z.1 z.2
  refine ⟨f', hf', (hg.injective s).image_injective ?_, (hg.injective s).image_injective ?_⟩
  · rw [← image_comp]
    exact (image_congr fun p _ => hgf' p).trans hf0
  · rw [← image_comp]
    exact (image_congr fun p _ => hgf' p).trans hf1

end SimpleClosedCurve

variable [T2Space F]

/-- Every threaded diagram is isotopic to one in the interior. -/
theorem ThreadedDiagram.exists_isIsotopic_interior (hE : finrank ℝ E = 2)
    (D : ThreadedDiagram I F) :
    ∃ D' : ThreadedDiagram I F, D.IsIsotopic D' ∧ ((∀ i, 0 < D.degree i) → ∀ i, 0 < D'.degree i) ∧
      ∀ i t, I.IsInteriorPoint (D'.diagram.component i t) := by
  have hK : IsCompact D.diagram.support := isCompact_iUnion fun i => by
    have hp : Periodic (D.diagram.component i).toFun 1 := (D.diagram.component i).periodic
    exact hp.compact_of_continuous one_ne_zero (D.diagram.component i).contMDiff_toFun.continuous
  obtain ⟨g, hg, hgK⟩ := exists_inward_family (I := I) hK
  let push : ℝ → SimpleClosedCurve I F → SimpleClosedCurve I F := fun s γ =>
    γ.map (hg.contMDiff_apply s) (hg.injective s) (hg.immersed s)
  have hdisj : ∀ s, Pairwise fun i j => Disjoint (push s (D.diagram.component i)).range
      (push s (D.diagram.component j)).range := fun s i j hij => by
    simp only [push, SimpleClosedCurve.range_map]
    exact (disjoint_image_iff (hg.injective s)).2 (D.diagram.disjoint hij)
  refine ⟨⟨⟨D.diagram.numComponents, fun i => push 1 (D.diagram.component i), hdisj 1,
      fun i h => D.diagram.not_boundsDisc i (SimpleClosedCurve.boundsDisc_of_map_inward hE hg 1 h)⟩,
      fun i j hij h => D.isPrimitive hij (SimpleClosedCurve.coboundAnnulus_of_map_inward hE hg 1 h),
      D.degree⟩,
    ⟨fun i s => push s (D.diagram.component i), fun i => ?_, hdisj, fun i => ?_, rfl,
      fun i => ⟨i, rfl, rfl⟩⟩, fun h => h, fun i t => ?_⟩
  · exact hg.contMDiff.comp (contMDiff_fst.prodMk
      ((D.diagram.component i).contMDiff_toFun.comp contMDiff_snd))
  · funext t
    exact hg.map_zero _
  · exact hgK 1 one_ne_zero _ (mem_iUnion.2 ⟨i, t, rfl⟩)

end Canon
