import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimpleLoopRoot
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Canon.Other.Proofs.Lemmas.Topology.SegmentValue

/-!
# An essential simple loop of a diagram is no proper power

A loop of a curve diagram without self-crossings lies in the free points of the marked surface,
which form an oriented surface without boundary. So, if it is not null-homotopic there, it is no
proper power in their fundamental group.

## Main results

* `Canon.MarkedSurface.CurveDiagram.eq_one_or_neg_one_of_zpow_eq`
-/

noncomputable section

open Set TopologicalSpace Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A simple loop of a diagram that is not null-homotopic in the free points is no proper power
in their fundamental group. -/
theorem CurveDiagram.eq_one_or_neg_one_of_zpow_eq (D : CurveDiagram S) (i : Fin D.numCurves)
    (hi : D.isArc i = false)
    (hsimple : ∀ s t, D.curve i s = D.curve i t → ∃ k : ℤ, t = s + k) (x₀ : S.freePoints)
    (hrun : RunsIn x₀ (D.curve i) univ) (hne : segmentValue x₀ (D.curve i) 0 1 ≠ 1)
    (r : FundamentalGroup S.freePoints x₀) (n : ℤ)
    (h : r ^ n = segmentValue x₀ (D.curve i) 0 1) : n = 1 ∨ n = -1 := by
  set f := D.curve i
  have hf : Continuous f := continuousOn_univ.1 hrun.1
  let F : C(ℝ, S.freePoints) :=
    ⟨fun t => ⟨f t, (hrun.2 t trivial).1⟩, hf.subtype_mk _⟩
  have hJ : ∀ t, Joined x₀ (F t) := fun t => (hrun.2 t trivial).2
  have hper : Periodic f 1 := D.isTransverse.1 i hi
  let q : Path (F 0) (F 0) :=
    ⟨⟨fun t => F t, by fun_prop⟩, rfl, Subtype.ext (by simpa [F] using hper 0)⟩
  have hval : segmentValue x₀ f 1 0 = throughLoop (hJ 0) (hJ 0) q := by
    rw [segmentValue_eq (hrun.mono (subset_univ _)) F hJ fun t _ => rfl, continuousSegmentValue]
    refine throughLoop_congr fun t => ?_
    simp [q, AffineMap.lineMap_apply_module]
  set Ψ := FundamentalGroup.fundamentalGroupMulEquivOfPath (hJ 0).somePath.symm
  have hΨ : Ψ (FundamentalGroup.fromPath (.mk q)) = throughLoop (hJ 0) (hJ 0) q := by
    show (Path.Homotopic.Quotient.mk (hJ 0).somePath.symm).symm.trans
      ((Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk (hJ 0).somePath.symm)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
    rfl
  have hswap : segmentValue x₀ f 0 1 = (throughLoop (hJ 0) (hJ 0) q)⁻¹ := by
    rw [← hval]; exact segmentValue_swap (hrun.mono (subset_univ _))
  have hne' : FundamentalGroup.fromPath (.mk q) ≠ 1 := fun h1 => hne (by
    rw [hswap, ← hΨ, h1, map_one, inv_one])
  have hr : Ψ.symm r ^ (-n) = FundamentalGroup.fromPath (.mk q) := by
    rw [← map_zpow, zpow_neg, h, hswap, inv_inv, ← hΨ, MulEquiv.symm_apply_apply]
  -- the component of the loop
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S.carrier
  have := isOpen_freePoints (S := S) |>.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  set C : Set S.freePoints := connectedComponent (F 0)
  let U : Opens S.carrier := ⟨Subtype.val '' C,
    isOpen_freePoints.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_connectedComponent⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1
    (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
  have hint : ∀ y : U, (𝓡∂ 2).IsInteriorPoint y := fun y =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (by
      obtain ⟨z, -, hz⟩ := y.2
      rw [← hz]
      exact z.2.1)
  let L := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U := rechartedSpace (Homeomorph.refl U) hint L
  have : IsManifold (𝓡 2) ∞ U := isManifold_rechartedSpace (Homeomorph.refl U) hint L
  obtain ⟨hto, hfrom⟩ := contMDiff_rechartedSpace (Homeomorph.refl U) hint L
  let Φ : U ≃ₘ⟮𝓡 2, 𝓡∂ 2⟯ U := ⟨(Homeomorph.refl U).toEquiv, hto, hfrom⟩
  let o : ManifoldOrientation (𝓡 2) U := (S.orientation.restrict U).comap Φ
    (Φ.contMDiff.of_le (by simp)) fun y => (Φ.mfderivToContinuousLinearEquiv (by simp) y).bijective
  have hmem : ∀ t, F t ∈ C := fun t =>
    (isConnected_range F.continuous).subset_connectedComponent (mem_range_self 0) (mem_range_self t)
  let g : ℝ → U := fun t => ⟨f t, ⟨F t, hmem t, rfl⟩⟩
  have hfs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f := by
    have := D.isTransverse.2.1 i
    rwa [hi, paramDomain, cond_false, contMDiffOn_univ] at this
  have hgs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ g := fun t =>
    (ContMDiffAt.subtypeVal_comp_iff U g t).1 (hfs t)
  have hg2 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ g := hfrom.comp hgs
  let γ : SimpleClosedCurve (𝓡 2) U :=
    { toFun := g
      contMDiff_toFun := hg2
      periodic := fun t => Subtype.ext (hper t)
      injective_mod := fun s t hst => hsimple s t (congrArg Subtype.val hst)
      immersion := fun t h0 => by
        have hv := D.isTransverse.2.2.1 i t (by rw [hi]; trivial)
        refine hv ?_
        have hmd : MDifferentiable (𝓡 2) (𝓡∂ 2) (fun y : U => (y : S.carrier)) :=
          ((contMDiff_subtype_val (U := U) (n := ∞)).comp hto).mdifferentiable (by simp)
        show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (paramDomain (D.isArc i)) t (1 : ℝ) = 0
        rw [hi, paramDomain, cond_false, mfderivWithin_univ,
          show f = (fun y : U => (y : S.carrier)) ∘ g from rfl,
          mfderiv_comp t (hmd _) ((hg2 t).mdifferentiableAt (by simp))]
        exact (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) (fun y : U => (y : S.carrier)) (g t)) h0).trans
          (map_zero _) }
  let qC : Path (⟨F 0, hmem 0⟩ : C) ⟨F 0, hmem 0⟩ :=
    ⟨⟨fun t => ⟨F t, hmem t⟩, by fun_prop⟩, rfl, Subtype.ext q.target⟩
  let j : C(C, U) := ⟨fun y => ⟨(y : S.freePoints), y, y.2, rfl⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨d, hd⟩ := (bijective_map_val_of_connectedComponent_subset (hmem 0)
    (subset_refl C)).2 (Ψ.symm r)
  have hdC : d ^ (-n) = FundamentalGroup.fromPath (.mk qC) := by
    refine (bijective_map_val_of_connectedComponent_subset (hmem 0) (subset_refl C)).1 ?_
    rw [map_zpow, hd, hr]
    exact congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext rfl)
  have hj := congrArg (FundamentalGroup.map j ⟨F 0, hmem 0⟩) hdC
  rw [map_zpow] at hj
  have hkU : ∀ y : U, y.1 ∈ S.freePoints := fun y => by
    obtain ⟨z, -, hz⟩ := y.2
    rw [← hz]
    exact z.2
  let k : C(U, S.freePoints) := ⟨fun y => ⟨y.1, hkU y⟩, continuous_subtype_val.subtype_mk _⟩
  have hnU : (FundamentalGroup.map j ⟨F 0, hmem 0⟩ (FundamentalGroup.fromPath (.mk qC))) ≠ 1 :=
    fun h1 => hne' ((congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext rfl : q = (qC.map j.continuous).map k.continuous)).trans
        ((congrArg (FundamentalGroup.map k _) h1).trans (map_one _)))
  have := γ.natAbs_eq_one_of_zpow_eq o (qC.map j.continuous) (fun t => rfl) hnU hj
  omega

end Canon.MarkedSurface
