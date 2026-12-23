import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Code
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Coordinates of a curve in a band

In a band about a curve a point has an angle in a chosen period and a height. For a curve read in
these coordinates the sign of a crossing with the core is the sign of the derivative of its height,
turned by one sign of the band.

## Main results

* `CodeValue.bandAngle`, `CodeValue.contMDiffAt_bandAngle`: the angle and its smoothness;
* `CodeValue.exists_bandSign`: the sign of a crossing with the core.
-/

noncomputable section

open Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.CodeValue

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {f : ℝ × ℝ → F}

/-- The first variable of a band in the period starting at `c`, as a function on the surface. -/
def bandAngle (f : ℝ × ℝ → F) (c : ℝ) : F → ℝ :=
  extend f (fun q => toIcoMod one_pos c q.1) 0

/-- The angle of a point of the band is its first variable, moved into the period. -/
theorem bandAngle_apply (hf : IsAnnularBand (𝓡 2) f) (c : ℝ) (q : ℝ × ℝ) :
    bandAngle f c (f q) = toIcoMod one_pos c q.1 :=
  (hf.factorsThrough (g := fun q : ℝ × ℝ => toIcoMod one_pos c q.1) fun x _ m => by
    simpa using toIcoMod_add_zsmul (one_pos : (0 : ℝ) < 1) c x m).extend_apply _ q

/-- Angle and height give back the point. -/
theorem apply_bandAngle_bandHeight (hf : IsAnnularBand (𝓡 2) f) (c : ℝ) {x : F}
    (hx : x ∈ range f) : f (bandAngle f c x, bandHeight f x) = x := by
  obtain ⟨⟨u, s⟩, rfl⟩ := hx
  rw [bandAngle_apply hf, hf.bandHeight_apply]
  conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) c u]
  simpa using (hf.apply_add_int (toIcoMod one_pos c u) s (toIcoDiv one_pos c u)).symm

/-- Off the ends of its period the angle is smooth. -/
theorem contMDiffAt_bandAngle (hf : IsAnnularBand (𝓡 2) f) {c : ℝ} {x : F} (hx : x ∈ range f)
    (hc : bandAngle f c x ≠ c) : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (bandAngle f c) x := by
  obtain ⟨q, rfl⟩ := hx
  rw [bandAngle_apply hf] at hc
  set z : ℤ := toIcoDiv one_pos c q.1 with hz
  have hq : q.1 - z ∈ Ioo c (c + 1) := by
    have h₁ := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) c q.1
    have h₂ : toIcoMod one_pos c q.1 = q.1 - z := by simp [toIcoMod, hz]
    rw [h₂] at h₁ hc
    exact ⟨h₁.1.lt_of_ne' hc, h₁.2⟩
  have hl := hf.isLocalDiffeomorph q
  have hsm : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun y => (hl.localInverse y).1 - (z : ℝ)) (f q) :=
    ((contDiff_fst.sub contDiff_const).contMDiff.contMDiffAt).comp _
      hl.localInverse_contMDiffAt
  refine hsm.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun y => (hl.localInverse y).1 - (z : ℝ)) (f q) := hsm.continuousAt
  have hq0 : (hl.localInverse (f q)).1 - (z : ℝ) = q.1 - z := by
    rw [hl.localInverse_left_inv hl.localInverse_mem_target]
  filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
    hcont.eventually (isOpen_Ioo.mem_nhds (show _ ∈ Ioo c (c + 1) by
      show (hl.localInverse (f q)).1 - (z : ℝ) ∈ _
      rw [hq0]
      exact hq))] with y hy hI
  conv_lhs => rw [← hl.localInverse_right_inv hy]
  rw [bandAngle_apply hf, toIcoMod_eq_iff]
  exact ⟨Ioo_subset_Ico_self hI, z, by simp⟩

section Family

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : Q → F} {z : Q}

/-- The height along a smooth family of points is smooth. -/
theorem contDiffAt_bandHeight_comp (hf : IsAnnularBand (𝓡 2) f)
    (hg : ContMDiffAt 𝓘(ℝ, Q) (𝓡 2) ∞ g z) (hz : g z ∈ range f) :
    ContDiffAt ℝ ∞ (fun w => bandHeight f (g w)) z := by
  obtain ⟨q, hq⟩ := hz
  exact contMDiffAt_iff_contDiffAt.1 ((hq ▸ hf.contMDiffAt_bandHeight q).comp z hg)

/-- The angle along a smooth family of points is smooth off the ends of its period. -/
theorem contDiffAt_bandAngle_comp (hf : IsAnnularBand (𝓡 2) f) {c : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, Q) (𝓡 2) ∞ g z) (hz : g z ∈ range f) (hc : bandAngle f c (g z) ≠ c) :
    ContDiffAt ℝ ∞ (fun w => bandAngle f c (g w)) z :=
  contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_bandAngle hf hz hc).comp z hg)

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The derivative in the last variable of a smooth function is continuous. -/
theorem continuousAt_deriv_snd {φ : Q × ℝ → ℝ} {w : Q × ℝ} (hφ : ContDiffAt ℝ ∞ φ w) :
    ContinuousAt (fun v : Q × ℝ => deriv (fun t => φ (v.1, t)) v.2) w := by
  have hc : ContinuousAt (fun v : Q × ℝ => fderiv ℝ φ v ((0 : Q), (1 : ℝ))) w :=
    ((hφ.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const
  refine hc.congr ?_
  filter_upwards [(hφ.of_le (m := 1) (by simp)).eventually (by simp)] with v hv
  have hd : HasDerivAt (fun t => φ (v.1, t)) (fderiv ℝ φ v (0, 1)) v.2 :=
    (hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v.2
      ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2))
  exact hd.deriv.symm

end Family

variable [IsManifold (𝓡 2) ∞ F]

/-- Shearing the second vector along the first keeps the sign of a frame, stretching it multiplies
the sign. -/
theorem isPositiveFrame_shear {o : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))}
    (h2 : finrank ℝ (ℝ × ℝ) = 2) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    IsPositiveFrame o (![((1 : ℝ), (0 : ℝ)), (x, y)] ∘ Fin.cast h2) ↔
      (0 < y ↔ IsPositiveFrame o (![((1 : ℝ), (0 : ℝ)), (0, 1)] ∘ Fin.cast h2)) := by
  let B := (Basis.finTwoProd ℝ).reindex (finCongr h2.symm)
  obtain ho | ho := o.eq_or_eq_neg B.orientation (Fintype.card_fin _)
  all_goals
    have hdet : ∀ v : ℝ × ℝ,
        B.det (![((1 : ℝ), (0 : ℝ)), v] ∘ Fin.cast h2) = v.2 := fun v => by
      rw [Basis.det_reindex]
      simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, Function.comp_def]
    subst ho
  · rw [Basis.isPositiveFrame_orientation, Basis.isPositiveFrame_orientation, hdet, hdet]
    simp
  · unfold Basis.orientation
    rw [isPositiveFrame_neg_rayOfNeZero, isPositiveFrame_neg_rayOfNeZero, hdet, hdet]
    simp only [show ¬((1 : ℝ) < 0) by norm_num, iff_false]
    exact ⟨fun h => h.not_gt, fun h => hy.lt_or_gt.resolve_right h⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of a curve read in a band. -/
theorem velocity_eq_of_lift (hf : IsAnnularBand (𝓡 2) f) {g : SimpleClosedCurve (𝓡 2) F} {t : ℝ}
    {ξ η : ℝ → ℝ} (h : ∀ᶠ s in 𝓝 t, f (ξ s, η s) = g s) (hξ : DifferentiableAt ℝ ξ t)
    (hη : DifferentiableAt ℝ η t) :
    g.velocity t = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (ξ t, η t) (deriv ξ t, deriv η t) := by
  have hd : HasFDerivAt (fun s => (ξ s, η s))
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv ξ t, deriv η t)) t :=
    (hξ.hasDerivAt.prodMk hη.hasDerivAt).hasFDerivAt
  have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) t (g := f) (f := fun s => (ξ s, η s))
    (hf.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at hc
  have he : g.toFun =ᶠ[𝓝 t] f ∘ fun s => (ξ s, η s) := h.mono fun s hs => hs.symm
  refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
    (he.mfderiv_eq.trans hc) : g.velocity t = _).trans ?_
  exact congrArg (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (ξ t, η t))
    (one_smul ℝ _)

/-- The sign of a crossing of a curve with the core of a band is the sign of the derivative of its
height, or in every case the opposite one. -/
theorem exists_bandSign (o : ManifoldOrientation (𝓡 2) F) (hf : IsAnnularBand (𝓡 2) f) :
    ∃ P : Prop, ∀ (g : SimpleClosedCurve (𝓡 2) F) (t : ℝ) (ξ : ℝ → ℝ) (θ : ℝ),
      (∀ᶠ s in 𝓝 t, f (ξ s, bandHeight f (g s)) = g s) → DifferentiableAt ℝ ξ t →
      hf.parallel 0 θ = g t → deriv (fun s => bandHeight f (g s)) t ≠ 0 →
      (IsPositiveFrame (o.orient (hf.parallel 0 θ))
          (![(hf.parallel 0).velocity θ, g.velocity t] ∘ Fin.cast finrank_euclideanSpace_fin) ↔
        (0 < deriv (fun s => bandHeight f (g s)) t ↔ P)) := by
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hb : ∀ q, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q) := hf.bijective_mfderiv
  let ρ := ManifoldOrientation.ofVectorSpace (pushOrientation
    (LinearEquiv.ofBijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f 0).toLinearMap (hb 0)).symm
    (o.orient (f 0)))
  have hρ : ∀ q, PreservesOrientationAt ρ o f q := fun q =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hf.contMDiff y).of_le (by simp)) (fun y _ => hb y) (mem_univ 0)
      (show PreservesOrientationAt ρ o f 0 from (preservesOrientation_push
        (LinearEquiv.ofBijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f 0).toLinearMap (hb 0)).symm
          (o.orient (f 0))).symm fun v => LinearEquiv.symm_apply_apply _ v) (mem_univ q)
  refine ⟨IsPositiveFrame (ρ.orient 0) (![((1 : ℝ), (0 : ℝ)), (0, 1)] ∘ Fin.cast h2),
    fun g t ξ θ hev hξ hθ hne => ?_⟩
  set η := fun s => bandHeight f (g s)
  have hgt : g t = f (θ, 0) := hθ.symm
  have hη : DifferentiableAt ℝ η t := differentiableAt_of_deriv_ne_zero hne
  have hη0 : η t = 0 := by
    show bandHeight f (g t) = 0
    rw [hgt, hf.bandHeight_apply]
  obtain ⟨-, z, hz⟩ := hf.injective_mod (θ, 0) (ξ t, η t) (by
    rw [← hgt]
    exact hev.self_of_nhds.symm)
  have hpt : hf.parallel 0 (ξ t) = hf.parallel 0 θ := by
    rw [show ξ t = θ + z from hz]
    exact hf.apply_add_int θ 0 z
  have hvel : (hf.parallel 0).velocity θ = (hf.parallel 0).velocity (ξ t) := by
    rw [show ξ t = θ + z from hz]
    exact (SimpleClosedCurve.velocity_add_int _ θ z).symm
  have hcore : (hf.parallel 0).velocity (ξ t) =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (ξ t, 0) ((1 : ℝ), (0 : ℝ)) := by
    have := velocity_eq_of_lift hf (g := hf.parallel 0) (t := ξ t) (ξ := id) (η := fun _ => 0)
      (.of_forall fun s => rfl) differentiableAt_id (differentiableAt_const _)
    simpa using this
  obtain ⟨e, he⟩ := hρ (ξ t, 0)
  rw [← hpt, hvel, hcore, velocity_eq_of_lift hf hev hξ hη,
    show bandHeight f (g t) = 0 from hη0,
    ← isPositiveFrame_shear h2 (deriv ξ t) hne, show ρ.orient 0 = ρ.orient (ξ t, 0) from rfl, he]
  refine iff_of_eq (congrArg₂ _ rfl (funext fun r => ?_))
  simp only [frameMap, comp_apply]
  rw [show Fin.cast h2 (Fin.cast e r) = Fin.cast finrank_euclideanSpace_fin r from Fin.ext rfl]
  generalize Fin.cast finrank_euclideanSpace_fin r = u
  fin_cases u <;> rfl

end Canon.CodeValue

end
