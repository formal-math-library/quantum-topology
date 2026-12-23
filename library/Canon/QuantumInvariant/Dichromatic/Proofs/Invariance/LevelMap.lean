/-
Levels of nodes carried by maps of the four-manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.IsotopyDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelCopy

/-!
# Levels carried by maps

An injective orientation preserving smooth map that carries the lower side and the level of one
regular node onto those of another carries a copy of the level to a copy of the other, with the
orientation of the boundary of the lower side; so a copy does not depend on the function that cuts,
and it follows the flow maps.

## Main results

* `HandleCalculus.IsLevelCopy.map`: the image of a copy.
* `HandleCalculus.IsLevelCopy.of_low_eq`: a copy for one cut is one for every cut of that side.
* `HandleCalculus.Cerf.IsFlowMap.preserves`: flow maps preserve every orientation.
-/

noncomputable section

open Set Function Module Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

namespace Cerf.IsFlowMap

variable {ψ : M → M}

/-- Flow maps preserve every orientation. -/
theorem preserves (h : IsFlowMap ψ) (o : Manifold.Orientation (𝓡 4) M) : o.Preserves o ψ := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := h
  exact fun x => (Manifold.Orientation.preservesAt_iff_other o o _ _).2
    (Canon.Manifold.preservesOrientation_slice (I := 𝓡 4) o.toOther
      (G := fun q : ℝ × M => Φ q.1 q.2) (S := univ) isOpen_univ hΦ.contMDiffOn (fun y _ => h0 y)
      (fun s y _ => Canon.bijective_differential (I := 𝓡 4) (J := 𝓡 4)
        ((Φ s).isLocalDiffeomorph y) (by simp)) 1 (mem_univ x))

end Cerf.IsFlowMap

omit [IsManifold (𝓡 4) ∞ M] in
/-- If the negative set of `f` lies in that of `g` and both vanish at a point, a direction that
decreases `f` does not increase `g`. -/
theorem mfderiv_nonpos_of_neg_subset {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g x)
    (hsub : ∀ y, f y < 0 → g y < 0) (hfx : f x = 0) (hgx : g x = 0)
    {v : E4} (hv : (show E4 →L[ℝ] ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f x) v < 0) :
    (show E4 →L[ℝ] ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g x) v ≤ 0 := by
  set p := extChartAt (𝓡 4) x x
  set c : ℝ → M := fun t => (extChartAt (𝓡 4) x).symm (p + t • v)
  have hline : ∀ h : M → ℝ, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) h x →
      HasDerivAt (h ∘ c) (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x v) 0 := fun h hh => by
    have hd : HasFDerivAt (h ∘ (extChartAt (𝓡 4) x).symm)
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x : E4 →L[ℝ] ℝ) p := by
      have := hh.hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        id_comp, modelWithCornersSelf_coe, range_id] at this
      exact this.hasFDerivAt univ_mem
    have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd hl (by simp)
  have h0 : c 0 = x := by simp [c, p]
  have hfc : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (f ∘ c) 0 t < 0 :=
    ((hline f hf).tendsto_slope.mono_left (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)).eventually
      (gt_mem_nhds hv)
  refine le_of_tendsto
    ((hline g hg).tendsto_slope.mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)) ?_
  filter_upwards [hfc, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, sub_zero, comp_apply, comp_apply, h0] at ht ⊢
  rw [hfx, sub_zero] at ht
  rw [hgx, sub_zero]
  refine (div_neg_of_neg_of_pos (hsub _ ?_) ht0).le
  by_contra hle
  exact absurd ht (not_lt.2 (div_nonneg (not_lt.1 hle) ht0.le))

variable [T2Space M]

/-- An injective orientation preserving smooth map that carries the lower side and the level of
one regular node onto those of another carries copies of the level to copies. -/
theorem IsLevelCopy.map {N N' : Cerf.Node M} (hN : N.IsRegular) (hN' : N'.IsRegular)
    {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (h : IsLevelCopy N o Y j) {ψ : M → M} (hψ : ContMDiff (𝓡 4) (𝓡 4) ∞ ψ)
    (hinj : Injective ψ) (hpres : o.Preserves o ψ) (hlow : ψ '' N.low = N'.low)
    (hlevel : ψ '' N.level = N'.level) : IsLevelCopy N' o Y (ψ ∘ j) := by
  obtain ⟨hj, hemb, hran, hjinj, hrk, hor⟩ := h
  refine ⟨hψ.comp hj,
    ((hψ.continuous.comp hj.continuous).isClosedEmbedding (hinj.comp hemb.injective)).isEmbedding,
    by rw [range_comp, hran, hlevel], fun y => ?_, hrk, fun y b c hc0 hcs => ?_⟩
  · obtain ⟨A, hA, -⟩ := hpres (j y)
    intro a a' e
    rw [mfderiv_comp y (hψ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))] at e
    exact hjinj y (A.injective ((hA _).trans (e.trans (hA _).symm)))
  obtain ⟨A, hA, hAo⟩ := hpres (j y)
  let A' : E4 ≃ₗ[ℝ] E4 := A
  let Dj : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j y
  let Df : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y)
  let Dg : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (N'.cut ∘ ψ) (j y)
  let c₀ : Basis (Fin (finrank ℝ E4)) ℝ E4 := (c : Basis _ ℝ E4).map A'.symm
  have hfy : N.cut (j y) = 0 := (hran ▸ mem_range_self y : j y ∈ N.level)
  have hgy : N'.cut (ψ (j y)) = 0 :=
    (hlevel ▸ mem_image_of_mem ψ (hran ▸ mem_range_self y : j y ∈ N.level) : _ ∈ N'.level)
  have hsub : ∀ x, N.cut x < 0 → N'.cut (ψ x) < 0 := fun x hx =>
    (hlow ▸ mem_image_of_mem ψ (hx : x ∈ N.low) : ψ x ∈ N'.low)
  have hDg : ∀ v, Dg v = mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N'.cut (ψ (j y)) (A' v) := fun v => by
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (N'.cut ∘ ψ) (j y) v = _
    rw [mfderiv_comp (j y) (hN'.contMDiff_cut.mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N'.cut (ψ (j y))) (hA v).symm
  have hcs₀ : ∀ i, c₀ (Fin.cast hrk i.succ) = Dj (b i) := fun i => by
    have h1 := mfderiv_comp y (hψ.mdifferentiableAt (by simp) (x := j y))
      (hj.mdifferentiableAt (by simp))
    have h2 : c (Fin.cast hrk i.succ) = A' (Dj (b i)) := by
      rw [hcs i, h1]
      exact (hA _).symm
    exact (congrArg A'.symm h2).trans (A'.symm_apply_apply _)
  have hgpos : 0 < Dg (c₀ (Fin.cast hrk 0)) := by
    rw [hDg, show A' (c₀ (Fin.cast hrk 0)) = c (Fin.cast hrk 0) from A'.apply_symm_apply _]
    exact hc0
  have hpos : 0 < Df (c₀ (Fin.cast hrk 0)) := by
    rcases lt_trichotomy (Df (c₀ (Fin.cast hrk 0))) 0 with hlt | heq | hgt
    · exact absurd (mfderiv_nonpos_of_neg_subset (g := N'.cut ∘ ψ)
        (hN.contMDiff_cut.mdifferentiableAt (by simp))
        ((hN'.contMDiff_cut.comp hψ).mdifferentiableAt (by simp)) hsub hfy hgy hlt)
        (not_le.2 hgpos)
    · refine absurd ?_ (hN.mfderiv_ne_zero (j y) hfy)
      refine ContinuousLinearMap.coe_inj.1 (c₀.ext (f₁ := Df.toLinearMap) (f₂ := 0) fun i => ?_)
      obtain ⟨l, rfl⟩ : ∃ l, i = Fin.cast hrk l := ⟨Fin.cast hrk.symm i, Fin.ext rfl⟩
      induction l using Fin.cases with
      | zero => exact heq
      | succ i' =>
        show Df _ = 0
        rw [hcs₀]
        have h1 := mfderiv_comp y (hN.contMDiff_cut.mdifferentiableAt (by simp) (x := j y))
          (hj.mdifferentiableAt (by simp))
        rw [show N.cut ∘ j = fun _ => (0 : ℝ) from
          funext fun z => (hran ▸ mem_range_self z : j z ∈ N.level), mfderiv_const] at h1
        exact (congrArg (fun L : E3 →L[ℝ] ℝ => L (b i')) h1).symm
    · exact hgt
  rw [hor y b c₀ hpos hcs₀]
  let oj : _root_.Orientation ℝ E4 (Fin (finrank ℝ E4)) := o.toFun (j y)
  let oψ : _root_.Orientation ℝ E4 (Fin (finrank ℝ E4)) := o.toFun (ψ (j y))
  have hAo' : _root_.Orientation.map _ A' oj = oψ := by
    refine Eq.trans ?_ hAo
    show _root_.Orientation.map _ A' oj =
      _root_.Orientation.reindex ℝ E4 (finCongr (rfl : finrank ℝ E4 = finrank ℝ E4))
        (_root_.Orientation.map _ A' oj)
    simp
  show c₀.orientation = oj ↔ (c : Basis _ ℝ E4).orientation = oψ
  have hc : (c₀.map A' : Basis _ ℝ E4) = c := Basis.eq_of_apply_eq fun i => by
    show A' (A'.symm (c i)) = c i
    exact A'.apply_symm_apply _
  have key : _root_.Orientation.map _ A' c₀.orientation = (c : Basis _ ℝ E4).orientation :=
    (Basis.orientation_map c₀ A').symm.trans (congrArg Basis.orientation hc)
  rw [← hAo', ← key]
  exact (_root_.Orientation.map (Fin (finrank ℝ E4)) A').injective.eq_iff.symm

/-- A copy of the level for one cut is one for every cut with the same sides. -/
theorem IsLevelCopy.of_low_eq {N N' : Cerf.Node M} (hN : N.IsRegular) (hN' : N'.IsRegular)
    {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (h : IsLevelCopy N o Y j) (hlow : N'.low = N.low) (hlevel : N'.level = N.level) :
    IsLevelCopy N' o Y j :=
  h.map hN hN' contMDiff_id injective_id (fun x => Manifold.Orientation.preservesAt_id o x)
    (by rw [image_id, hlow]) (by rw [image_id, hlevel])

end HandleCalculus

end
