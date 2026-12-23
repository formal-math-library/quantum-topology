/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.MarkedSurface.Lamination

/-!
# Laminations without marked points

The curves of an integer lamination of a surface without marked points are described by topological
discs and isotopies. For smooth curves, smooth discs and isotopies give the same notion: a smooth
curve is freely homotopic to its image under an ambient isotopy, and freely homotopic smooth curves
that bound no disc are smoothly isotopic.

## Main results

* `FurtherProofs.MullerBracelet.boundsSmoothDisk_of_boundsDisk`: discs.
* `FurtherProofs.MullerBracelet.ambientIsotopic_iff_smoothIsotopic`: isotopies.
* `FurtherProofs.MullerBracelet.isIntegerLamination_iff_of_smooth`: laminations.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MullerBracelet

open _root_.Surface _root_.MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {C C' : Set S}

/-- Near each of its points a smooth simple closed curve is a line in a planar chart. -/
theorem planarAt_of_isSmoothSimpleClosedCurve (hC : IsSmoothSimpleClosedCurve C) {p : S}
    (hp : p ∈ C) : PlanarAt C p {z | z.im = 0} := by
  obtain ⟨e, -, hpe, he, himg⟩ := hC.isArcAt hp
  let L : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  refine ⟨e.transHomeomorph L, hpe, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, he]
    exact map_zero Complex.orthonormalBasisOneI.repr.symm
  · rw [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.transHomeomorph_apply,
      image_comp, himg, OpenPartialHomeomorph.transHomeomorph_target, L.image_eq_preimage_symm,
      preimage_inter]
    congr 1

/-- A smooth simple closed curve is the image of a curve system of one curve. -/
theorem exists_isCurveSystem (hC : IsSmoothSimpleClosedCurve C) :
    ∃ γ : ℝ → S, IsCurveSystem (fun _ : Fin 1 => γ) ∧ range γ = C := by
  obtain ⟨γ, h1, h2, h3, h4, h5, h6⟩ := hC
  refine ⟨γ, ⟨fun _ => h1, fun _ => h2, fun _ t h => ?_, fun i j t t' h =>
    ⟨Subsingleton.elim i j, h4 t t' h⟩, fun _ => h5⟩, h6⟩
  exact one_ne_zero (α := ℝ) (h3 t (by rw [h]; rfl))

omit [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A continuous family of closed curves with parameters in the unit interval is a homotopy. -/
theorem loopHomotopic_of_unitInterval {K : unitInterval × ℝ → S} (hK : Continuous K)
    (hp : ∀ u, Function.Periodic (fun t => K (u, t)) 1) :
    LoopHomotopic (fun t => K (0, t)) fun t => K (1, t) :=
  ⟨fun q => K (projIcc 0 1 zero_le_one q.1, q.2), hK.comp
    (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk continuous_snd),
    fun t => congrArg (fun u => K (u, t)) (projIcc_left zero_le_one),
    fun t => congrArg (fun u => K (u, t)) (projIcc_right zero_le_one), fun _ t => hp _ t⟩

/-- A smooth simple closed curve of an oriented surface bounds a smooth disc when a part of it
bounds a topological disc. -/
theorem boundsSmoothDisk_of_boundsDisk (o : _root_.Manifold.Orientation (𝓡∂ 2) S)
    (hC : IsSmoothSimpleClosedCurve C) (h : BoundsDisk C') (hs : C' ⊆ C) : BoundsSmoothDisk C := by
  obtain ⟨f, hf, hfC⟩ := h
  obtain ⟨γ, hγ, rfl⟩ := exists_isCurveSystem hC
  refine (hγ.boundsSmoothDisk_range_iff o 0).2 ?_
  -- the boundary circle of the disc and its radial contraction
  have hmem : ∀ q : unitInterval × ℝ, ((1 - q.1 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * q.2) ∈
      closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [q.1.2.1, q.1.2.2]
  set G : unitInterval × ℝ → S := fun q => f ⟨_, hmem q⟩ with hG
  have hGc : Continuous G := by
    refine hf.continuous.comp (Continuous.subtype_mk (Continuous.mul (by fun_prop) ?_) _)
    exact continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))
  have hp : ∀ u, Function.Periodic (fun t => G (u, t)) 1 := fun u t => by
    simp only [hG, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  have h1 : (fun t => G (1, t)) = fun _ => G (1, 0) :=
    funext fun t => congrArg f (Subtype.ext (by simp))
  have h0 : ∀ t, G (0, t) =
      f ⟨Circle.exp (2 * Real.pi * t), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ :=
    fun t => congrArg f (Subtype.ext (by simp))
  obtain ⟨ε, hε, h⟩ := LoopHomotopic.of_range_subset_range (α := fun t => G (0, t))
    (hGc.comp (by fun_prop)) (hp 0) (fun t t' h => by
      rw [h0, h0] at h
      have e : (Circle.exp (2 * Real.pi * t) : ℂ) = Circle.exp (2 * Real.pi * t') :=
        congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) (hf.injective h)
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext e)
      refine ⟨-m, ?_⟩
      have := Real.two_pi_pos.ne'
      field_simp at hm
      push_cast
      linarith) (hγ.contMDiff 0).continuous (hγ.periodic 0)
    (fun t t' h => (hγ.eq_imp 0 0 t t' h).2) (by
      refine Subset.trans ?_ hs
      rw [← hfC]
      rintro _ ⟨t, rfl⟩
      exact ⟨_, Circle.norm_coe _, (h0 t).symm⟩)
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hnull := (h.symm.trans (h1 ▸ loopHomotopic_of_unitInterval hGc hp)).comp_mul hε
  simp only [← mul_assoc, hεε, one_mul] at hnull
  exact ⟨_, hnull⟩

/-- Smooth simple closed curves of an oriented surface, the first of which bounds no disc, are
ambient isotopic exactly when they are smoothly isotopic. -/
theorem ambientIsotopic_iff_smoothIsotopic (o : _root_.Manifold.Orientation (𝓡∂ 2) S)
    (hC : IsSmoothSimpleClosedCurve C) (hC' : IsSmoothSimpleClosedCurve C')
    (hd : ¬ BoundsSmoothDisk C) : AmbientIsotopic ∅ C C' ↔ SmoothIsotopic C C' := by
  constructor
  · rintro ⟨g, hg, hg0, -, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := exists_isCurveSystem hC
    obtain ⟨γ', hγ', hr⟩ := exists_isCurveSystem hC'
    have hγc : Continuous γ := (hγ.contMDiff 0).continuous
    have hγp : Function.Periodic γ 1 := hγ.periodic 0
    have h1 := loopHomotopic_of_unitInterval (K := fun q => g q.1 (γ q.2))
      (hg.comp (continuous_fst.prodMk (hγc.comp continuous_snd))) fun u t => congrArg _ (hγp t)
    simp only [hg0] at h1
    obtain ⟨ε, hε, h2⟩ := LoopHomotopic.of_range_subset_range ((g 1).continuous.comp hγc)
      (fun t => congrArg (g 1) (hγp t))
      (fun t t' h => (hγ.eq_imp 0 0 t t' ((g 1).injective h)).2) (hγ'.contMDiff 0).continuous
      (hγ'.periodic 0) (fun t t' h => (hγ'.eq_imp 0 0 t t' h).2)
      (by rw [range_comp, hr])
    obtain ⟨hγ'', hr'⟩ := hγ'.comp_equiv_mul (Equiv.refl (Fin 1)) (ε := fun _ => ε) fun _ => hε
    have h := (hγ.smoothIsotopic_of_forall_not_loopHomotopic o hγ''
      (fun i x hx => hd ((hγ.boundsSmoothDisk_range_iff o 0).2 ⟨x, hx⟩)) fun _ => h1.trans h2).2
    rw [hr', iUnion_const, iUnion_const, hr] at h
    exact h
  · rintro ⟨Φ, h1, h0, him⟩
    refine ⟨fun t => Skein.SurfaceDiagram.timeMap Φ.toHomeomorph h1 (t : ℝ), ?_, ?_,
      fun t x hx => hx.elim, ?_⟩
    · exact continuous_snd.comp (Φ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    · refine Homeomorph.ext fun p => ?_
      change (Φ (((0 : unitInterval) : ℝ), p)).2 = p
      rw [Icc.coe_zero, h0]
    · change (fun p => (Φ (((1 : unitInterval) : ℝ), p)).2) '' C = C'
      rw [Icc.coe_one]
      exact him

/-- A weighted collection of smooth simple closed curves of an oriented surface is an integer
lamination without marked points exactly when the curves bound no discs, are disjoint and are not
isotopic to each other. -/
theorem isIntegerLamination_iff_of_smooth (o : _root_.Manifold.Orientation (𝓡∂ 2) S)
    {μ : Set S →₀ ℕ} (hμ : ∀ C ∈ μ.support, IsSmoothSimpleClosedCurve C) :
    IsIntegerLamination ∅ μ ↔ (∀ C ∈ μ.support, ¬ BoundsSmoothDisk C) ∧
      ∀ C ∈ μ.support, ∀ C' ∈ μ.support, C ≠ C' → Disjoint C C' ∧ ¬ SmoothIsotopic C C' := by
  have hirr : (∀ C ∈ μ.support, IsIrreducible ∅ C ∧ IsConnected (C \ ∅)) ↔
      ∀ C ∈ μ.support, ¬ BoundsSmoothDisk C := forall₂_congr fun C hC => by
    constructor
    · rintro ⟨h, -⟩ hd
      obtain ⟨f, hf, hfC⟩ := hd.boundsDisk
      exact h.2.2.1 ∅ ⟨range f, C, ⟨f, hf, rfl, hfC⟩, by simp, by simp, by simp, by simp⟩
    · refine fun hd => ⟨⟨⟨(hμ C hC).isCompact, fun p hp _ =>
        Or.inl (planarAt_of_isSmoothSimpleClosedCurve (hμ C hC) hp), fun p _ hp => hp.elim,
        by simp⟩, fun p hp _ => planarAt_of_isSmoothSimpleClosedCurve (hμ C hC) hp, ?_, ?_, ?_⟩, ?_⟩
      · rintro K' ⟨B, C', ⟨f, hf, -, hfC⟩, h, -⟩
        exact hd (boundsSmoothDisk_of_boundsDisk o (hμ C hC) ⟨f, hf, hfC⟩
          (h ▸ subset_union_right))
      · rintro K' p ⟨B, C', -, -, -, h, -⟩
        simp at h
      · rintro ⟨B, C', K', p, -, -, -, -, h, -⟩
        simp at h
      · rw [sdiff_empty]
        exact (hμ C hC).isConnected
  rw [IsIntegerLamination, hirr]
  refine and_congr_right fun hd => forall₂_congr fun C hC => forall₂_congr fun C' hC' =>
    imp_congr_right fun _ => and_congr (by rw [subset_empty_iff, disjoint_iff_inter_eq_empty])
      (not_congr (ambientIsotopic_iff_smoothIsotopic o (hμ C hC) (hμ C' hC') (hd C hC)))

end FurtherProofs.MullerBracelet
