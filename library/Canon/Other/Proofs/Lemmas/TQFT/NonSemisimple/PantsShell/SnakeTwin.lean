import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.TubeCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.SnakePicture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SumThroughEmpty
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.TransportInSpace

/-!
# The straight twin of the snake

The cylinder of a grading sphere, an empty sphere beside its top, is carried onto the bordism of
a snake picture: it fills the region of the snake with straight lanes. Its collars stay adapted:
lanes over the whole height climb at both ends faster than those of the outer cylinders.

## Main results

* `Canon.PantsShell.exists_straightTwin`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.PantsShell

open RoundPants (leftCentre step)
open DecoratedSurface (gradingSphere Relabelling)
open DecoratedCobordism (transportAlong)
open Canon.Manifold
open Skein (RibbonPicture SpacePicture)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {l : ℤ}

/-- A height that ends higher is higher. -/
private theorem shellHeight_le_of_le {a b b' : ℝ} (h : b ≤ b') (t : ℝ) :
    shellHeight a b t ≤ shellHeight a b' t := by
  have := mul_le_mul_of_nonneg_left (show b - a - 1 / 16 ≤ b' - a - 1 / 16 by linarith)
    (Real.smoothTransition.nonneg (5 / 2 * (t - 3 / 10)))
  simp only [shellHeight, step]
  linarith

/-- A height that starts lower is lower. -/
private theorem shellHeight_le_of_le' {a a' b : ℝ} (h : a' ≤ a) (t : ℝ) :
    shellHeight a' b t ≤ shellHeight a b t := by
  have := mul_le_mul_of_nonneg_left h
    (sub_nonneg.2 (Real.smoothTransition.le_one (5 / 2 * (t - 3 / 10))))
  simp only [shellHeight, step]
  linarith

/-- Points over the left sphere at the height of the coordinate of a collar. -/
private def lanes {Y : Type} (σ : Y → UnitSphere 2) (f : ℝ → ℝ)
    (p : Y × EuclideanHalfSpace 1) : E3 :=
  leftShell (f (halfLineCoord p.2)) (σ p.1)

/-- Lanes that pass one height with velocities of one sign differ there only in speed. -/
private theorem exists_speed {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {σ : Y → UnitSphere 2}
    (hσ : ContMDiff (𝓡 2) (𝓡 2) ∞ σ) {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (y : Y) {z z' : EuclideanHalfSpace 1}
    (he : f (halfLineCoord z) = g (halfLineCoord z'))
    (hs : 0 < deriv f (halfLineCoord z) / deriv g (halfLineCoord z')) :
    ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
      differential (collarModel 2) (𝓡 3) (lanes σ f) (y, z) (v, w) =
        differential (collarModel 2) (𝓡 3) (lanes σ g) (y, z') (v, a • w) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let Φ : UnitSphere 2 × ℝ → E3 := fun p ↦ leftShell p.2 p.1
  have hleft : ContMDiff (𝓡 2) (𝓡 3) ∞
      fun x : UnitSphere 2 ↦ toShell (leftCentre + (x : E3)) := fun x ↦
    ContMDiffAt.comp (g := fun v : E3 ↦ toShell (leftCentre + v)) x
      ((contDiffAt_toShell (left_add_ne_focus (norm_eq_of_mem_sphere x))).comp (x : E3)
        (contDiffAt_const.add contDiffAt_id)).contMDiffAt (contMDiff_coe_sphere x)
  have hΦ : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ Φ :=
    ((Real.contDiff_exp.comp (contDiff_id.add contDiff_const)).contMDiff.comp
      contMDiff_snd).smul (hleft.comp contMDiff_fst)
  have key : ∀ {h : ℝ → ℝ}, Differentiable ℝ h → ∀ (u : EuclideanHalfSpace 1) v w,
      differential (collarModel 2) (𝓡 3) (lanes σ h) (y, u) (v, w) =
        differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) Φ (σ y, h (halfLineCoord u))
          (differential (𝓡 2) (𝓡 2) σ y v, deriv h (halfLineCoord u) * w 0) := by
    intro h hh u v w
    have hc := ((hh (halfLineCoord u)).hasDerivAt.comp_hasFDerivAt (u.1)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      ).hasMFDerivAt.comp u ((𝓡∂ 1).hasMFDerivAt (x := u))
    have hP := mfderiv_prodMap (p := (y, u)) (f := σ)
      ((hσ y).mdifferentiableAt (by simp)) hc.mdifferentiableAt
    have h1 := mfderiv_comp (y, u) ((hΦ _).mdifferentiableAt (by simp))
      (((hσ y).mdifferentiableAt (by simp)).prodMap hc.mdifferentiableAt)
    rw [hP, hc.mfderiv] at h1
    exact DFunLike.congr_fun h1 (v, w)
  refine ⟨_, hs, fun v w ↦ ?_⟩
  rw [key hf, key hg, he, PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ (fun e ↦ by simp [e] at hs)]

/-- A snake picture of weight zero has a straight twin on its bordism: the cylinder, an empty
sphere beside its top, carried onto it, with the straight lanes over the whole height as
picture. -/
theorem exists_straightTwin
    {S : DecoratedCobordism (gradingSphere r l)
      ((DecoratedSurface.empty r).disjointUnion (gradingSphere r l))}
    {ι : S.Carrier → E3} (h : IsSnakePicture S ι) (hw : S.weight = 0) :
    ∃ (M' : DecoratedCobordism (gradingSphere r l)
        ((DecoratedSurface.empty r).disjointUnion (gradingSphere r l)))
      (ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.Carrier),
      M'.IsDiffeomorphic ((gradingSphere r l).identityCylinder.relabel
        (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (gradingSphere r l))) ∧
      M'.HasAdaptedCollar ∧ M'.HasAdaptedInCollar ∧ M'.weight = S.weight ∧
      IsOrientationPreserving M'.bordism.orientation S.bordism.orientation ψ ∧
      (∀ p, ψ (M'.bordism.inCollar p) = S.bordism.inCollar p) ∧
      (∀ p, ψ (M'.bordism.outCollar p) = S.bordism.outCollar p) ∧
      ((RibbonPicture.ofGraph M'.graph).map (ι ∘ ψ) : SpacePicture _ _) =
        ((RibbonPicture.ofGraph (gradingSphere r l).identityCylinder.graph).map
          fun q : (gradingSphere r l).identityCylinder.Carrier ↦
            cylinderMap snakeLow snakeHigh q) ∧
      M'.IsPlanarIn snakeRegion.closed (ι ∘ ψ) := by
  have hH := sphereHeight_pos
  have hA : snakeLow + 1 / 16 ≤ -sphereHeight := by linarith [snakeLow_lt]
  have hZ : 3 * sphereHeight + 1 / 16 ≤ snakeHigh := by linarith [lt_snakeHigh]
  have hT : snakeLow + 1 / 16 ≤ snakeHigh := by linarith
  let M := (gradingSphere r l).identityCylinder.relabel
    (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (gradingSphere r l))
  let g : M.Carrier → E3 := cylinderMap snakeLow snakeHigh
  obtain ⟨hι, hιi, hιd, hιo, hιr, -⟩ := h.isPlanarIn
  have hM : M.IsPlanarIn {y : E3 | ‖y‖ ∈ Icc (Real.exp snakeLow) (Real.exp snakeHigh)} g :=
    (isPlanarIn_cylinderMap hT l).relabel _
  obtain ⟨hg, hgi, hgd, hgo, hgr, -⟩ := id hM
  have hregion : snakeRegion.closed =
      {y : E3 | ‖y‖ ∈ Icc (Real.exp snakeLow) (Real.exp snakeHigh)} := by
    ext y
    rw [RoundRegion.mem_closed]
    simp [snakeRegion, and_comm]
  let σ : ((DecoratedSurface.empty r).disjointUnion (gradingSphere r l)).surface.carrier →
      UnitSphere 2 := (Relabelling.ofEmptyLeft (DecoratedSurface.empty r)
        (gradingSphere r l)).toDiffeomorph.symm
  have hσ : ContMDiff (𝓡 2) (𝓡 2) ∞ σ :=
    (Relabelling.ofEmptyLeft (DecoratedSurface.empty r)
      (gradingSphere r l)).toDiffeomorph.symm.contMDiff
  -- the collars in space
  have eI : g ∘ M.bordism.inCollar =
      lanes id fun s ↦ shellHeight snakeLow snakeHigh (collarProfile s) := rfl
  have eO : g ∘ M.bordism.outCollar =
      lanes σ fun s ↦ shellHeight snakeLow snakeHigh (1 - collarProfile s) := rfl
  have fI : ι ∘ S.bordism.inCollar =
      lanes id fun s ↦ shellHeight snakeLow (-sphereHeight) (collarProfile s) :=
    funext fun p ↦ h.inCollar_eq p.1 p.2
  have fO : ι ∘ S.bordism.outCollar =
      lanes σ fun s ↦ shellHeight (3 * sphereHeight) snakeHigh (1 - collarProfile s) := by
    funext ⟨y, z⟩
    rcases y with y | y
    · exact isEmptyElim y
    · exact h.outCollar_eq y z
  obtain ⟨φ, ho, hin, hout, hφ⟩ := M.exists_diffeomorph_inSpace S.bordism hg hgi hgd hgo hι hιi
    hιd hιo (hgr.trans (hregion.symm.trans hιr.symm))
    (fun x ↦ (congrFun eI (x, 0)).trans (Eq.trans
      (by simp [lanes, collarProfile_zero, shellHeight_zero])
      (congrFun fI (x, 0)).symm))
    fun y ↦ (congrFun eO (y, 0)).trans (Eq.trans
      (by simp [lanes, collarProfile_zero, shellHeight_one])
      (congrFun fO (y, 0)).symm)
  -- a point of the outer collar is on the total one, no later
  have speed : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
      {cM : Y × EuclideanHalfSpace 1 → M.Carrier} {cS : Y × EuclideanHalfSpace 1 → S.Carrier}
      {ρ : Y → UnitSphere 2} {f f' : ℝ → ℝ},
      IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ cM →
      IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ cS →
      g ∘ cM = lanes ρ f → ι ∘ cS = lanes ρ f' → ContMDiff (𝓡 2) (𝓡 2) ∞ ρ →
      Differentiable ℝ f → Differentiable ℝ f' →
      (∀ s s', 0 < deriv f s / deriv f' s') →
      (∀ s, f' s ∈ uIcc (f 0) (f s)) →
      ∀ y z', ∃ z, g (cM (y, z)) = ι (cS (y, z')) ∧ ∃ a : ℝ, 0 < a ∧ ∀ v w,
        differential (collarModel 2) (𝓡 3) g (cM (y, z))
            (differential (collarModel 2) (collarModel 2) cM (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) ι (cS (y, z'))
            (differential (collarModel 2) (collarModel 2) cS (y, z') (v, a • w)) := by
    intro Y _ _ cM cS ρ f f' hcM hcS e e' hρ hf hf' hpos hbtw y z'
    obtain ⟨s, hs, hse⟩ := intermediate_value_uIcc (a := 0) (b := halfLineCoord z')
      hf.continuous.continuousOn (hbtw _)
    have hs0 : 0 ≤ s := (uIcc_of_le (halfLineCoord_nonneg z') ▸ hs).1
    have hz : f (halfLineCoord (halfLineMk s)) = f' (halfLineCoord z') := by
      rw [halfLineCoord_mk, max_eq_left hs0, hse]
    obtain ⟨a, ha, hd⟩ := exists_speed hρ hf hf' y hz (hpos _ _)
    refine ⟨halfLineMk s, ?_, a, ha, fun v w ↦ ?_⟩
    · refine (congrFun e _).trans (Eq.trans ?_ (congrFun e' _).symm)
      simp only [lanes, hz]
    · have h1 := mfderiv_comp (y, halfLineMk s) ((hg _).mdifferentiableAt (by simp))
        ((hcM _).mdifferentiableAt (by simp))
      have h2 := mfderiv_comp (y, z') ((hι _).mdifferentiableAt (by simp))
        ((hcS _).mdifferentiableAt (by simp))
      erw [e] at h1
      erw [e'] at h2
      exact (DFunLike.congr_fun h1 (v, w)).symm.trans
        ((hd v w).trans (DFunLike.congr_fun h2 (v, a • w)))
  have hcp := differentiable_collarProfile
  have hdh : ∀ a b : ℝ, Differentiable ℝ (shellHeight a b) := fun a b ↦
    (contDiff_shellHeight a b).differentiable (by simp)
  have hd : ∀ a b s : ℝ, HasDerivAt (fun u ↦ shellHeight a b (collarProfile u))
      (deriv (shellHeight a b) (collarProfile s) * deriv collarProfile s) s := fun a b s ↦
    (hdh a b _).hasDerivAt.comp s (hcp s).hasDerivAt
  have hd' : ∀ a b s : ℝ, HasDerivAt (fun u ↦ shellHeight a b (1 - collarProfile u))
      (deriv (shellHeight a b) (1 - collarProfile s) * -deriv collarProfile s) s := fun a b s ↦
    (hdh a b _).hasDerivAt.comp s ((hcp s).hasDerivAt.const_sub 1)
  have hmono := (strictMono_shellHeight hA).monotone
  have hmono' := (strictMono_shellHeight hZ).monotone
  have hcI := speed (f := fun s ↦ shellHeight snakeLow snakeHigh (collarProfile s))
    (f' := fun s ↦ shellHeight snakeLow (-sphereHeight) (collarProfile s))
    M.bordism.isLocalDiffeomorph_inCollar S.bordism.isLocalDiffeomorph_inCollar eI fI
    contMDiff_id (fun s ↦ (hd _ _ s).differentiableAt) (fun s ↦ (hd _ _ s).differentiableAt)
    (fun s s' ↦ by
      rw [(hd _ _ s).deriv, (hd _ _ s').deriv]
      exact div_pos (mul_pos (deriv_shellHeight_pos hT _) (deriv_collarProfile_pos _))
        (mul_pos (deriv_shellHeight_pos hA _) (deriv_collarProfile_pos _)))
    fun s ↦ by
      rw [mem_uIcc, collarProfile_zero, shellHeight_zero]
      rcases le_total 0 (collarProfile s) with hs | hs
      · exact .inl ⟨(shellHeight_zero _ _).symm.trans_le (hmono hs),
          shellHeight_le_of_le (by linarith) _⟩
      · refine .inr ⟨le_of_eq ?_, (hmono hs).trans_eq (shellHeight_zero _ _)⟩
        rw [shellHeight_of_le _ _ (hs.trans (by norm_num)),
          shellHeight_of_le _ _ (hs.trans (by norm_num))]
  have hcO := speed (f := fun s ↦ shellHeight snakeLow snakeHigh (1 - collarProfile s))
    (f' := fun s ↦ shellHeight (3 * sphereHeight) snakeHigh (1 - collarProfile s))
    M.bordism.isLocalDiffeomorph_outCollar S.bordism.isLocalDiffeomorph_outCollar eO fO
    hσ (fun s ↦ (hd' _ _ s).differentiableAt) (fun s ↦ (hd' _ _ s).differentiableAt)
    (fun s s' ↦ by
      rw [(hd' _ _ s).deriv, (hd' _ _ s').deriv, mul_neg, mul_neg, neg_div_neg_eq]
      exact div_pos (mul_pos (deriv_shellHeight_pos hT _) (deriv_collarProfile_pos _))
        (mul_pos (deriv_shellHeight_pos hZ _) (deriv_collarProfile_pos _)))
    fun s ↦ by
      rw [mem_uIcc, collarProfile_zero, sub_zero, shellHeight_one]
      rcases le_total 0 (collarProfile s) with hs | hs
      · exact .inr ⟨shellHeight_le_of_le' (by linarith) _,
          (hmono' (by linarith)).trans_eq (shellHeight_one _ _)⟩
      · refine .inl ⟨(shellHeight_one _ _).symm.trans_le (hmono' (by linarith)), le_of_eq ?_⟩
        rw [shellHeight_of_ge _ _ (by linarith), shellHeight_of_ge _ _ (by linarith)]
  refine ⟨transportAlong φ ho hin hout, Diffeomorph.refl (collarModel 2) S.Carrier ∞,
    (DecoratedCobordism.isDiffeomorphic_transportAlong φ ho hin hout).symm,
    DecoratedCobordism.hasAdaptedCollar_transportAlong φ ho hin hout
      ((gradingSphere r l).hasAdaptedCollar_identityCylinder.relabel _)
      (hι.mdifferentiable (by simp)) hιi hιd hφ hcO,
    DecoratedCobordism.hasAdaptedInCollar_transportAlong φ ho hin hout
      ((gradingSphere r l).hasAdaptedInCollar_identityCylinder.relabel _)
      (hι.mdifferentiable (by simp)) hιi hιd hφ hcI,
    hw.symm, isOrientationPreserving_id _, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · refine (congrArg (RibbonPicture.map ι)
      (DecoratedCobordism.ofGraph_transportAlong φ ho hin hout)).trans ?_
    refine (RibbonPicture.map_map _ (φ.mdifferentiable (by simp))
      (hι.mdifferentiable (by simp))).trans ?_
    rw [show ι ∘ φ = g from funext hφ]
    rfl
  · rw [hregion]
    exact hM.transportAlong φ ho hin hout hι hιi hιd hιo hφ

end Canon.PantsShell

end
