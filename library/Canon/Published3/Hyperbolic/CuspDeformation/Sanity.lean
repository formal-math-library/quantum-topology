import Canon.Published3.Hyperbolic.CuspDeformation
import Canon.Published3.Hyperbolic.ScrewMotion
import Canon.Hyperbolic.DevelopingPair.Sanity
import Canon.Lemmas.Hyperbolic.DevelopingPairFamilies

/-!
# Tests for the deformations of a cusp

* The structure with parameter `0` is the complete structure with its developing pair.
* For `w ≠ 0` the holonomy of the translation by `a` is the screw motion with parameter `w * a`
  about the vertical geodesic over `-1 / w`.
* For `w ≠ 0` the image of the developing map is the complement of this geodesic, and two points
  have the same image exactly when they differ by a translation by a multiple of `2 π i / w`. So the
  structure is not complete.
* The holonomy depends analytically on the parameter, and the developing maps converge to the
  identity as the parameter goes to zero.
-/

namespace Published3.Hyperbolic.CuspDeformationSanity

open _root_.Hyperbolic Complex Topology

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
  (hS : ∀ γ ∈ S.Γ, ∃ a : ℂ, ∀ p, γ p = Hyperbolic.UpperHalfSpace.shift a p) (w : ℂ)

/-- The holonomy of the translation by `a` is the affine map `z ↦ exp (w * a) * z + f a` of the
boundary plane. -/
theorem hol_apply {γ : S.Γ} {a : ℂ} (hγ : ∀ p, γ.1 p = Hyperbolic.UpperHalfSpace.shift a p) :
    (cuspDeformation S hS w).hol γ = cuspHol w a := by
  change cuspHol w (γ.1 (.mk 0 1 one_pos)).z = _
  simp [hγ, Hyperbolic.UpperHalfSpace.shift]

/-- The structure with parameter zero is the complete structure. -/
theorem cuspDeformation_zero : cuspDeformation S hS 0 = S.developingPair := by
  have hdev : cuspDev 0 = id := funext fun p => Hyperbolic.UpperHalfSpace.ext
    (by simp [cuspDev, expPrimitive]) (by simp [cuspDev])
  refine DevelopingPair.eq_of_atlas_eq_of_dev_eq_of_hol_eq (congrArg (devCharts _) hdev) hdev ?_
  refine MonoidHom.ext fun γ => ?_
  obtain ⟨a, ha⟩ := hS γ γ.2
  refine (hol_apply S hS 0 ha).trans (IsometryEquiv.ext fun p => ?_)
  refine Eq.trans ?_ (ha p).symm
  exact Hyperbolic.UpperHalfSpace.ext ((affineMatrix_smul_z _ _ _).trans
    (by simp [expPrimitive, Hyperbolic.UpperHalfSpace.shift])) ((affineMatrix_smul_t _ _ _).trans
    (by simp [Hyperbolic.UpperHalfSpace.shift]))

/-- For `w ≠ 0` the holonomy of the translation by `a` is a screw motion about the vertical geodesic
over `-1 / w`, with complex length `w * a`. -/
theorem hol_eq_screwMotion {w : ℂ} (hw : w ≠ 0) {γ : S.Γ} {a : ℂ}
    (hγ : ∀ p, γ.1 p = Hyperbolic.UpperHalfSpace.shift a p) :
    (cuspDeformation S hS w).hol γ = screwMotion (translation (-1 / w)) (.ofAdd (w * a)) := by
  rw [hol_apply S hS w hγ]
  refine IsometryEquiv.ext fun q => ?_
  obtain ⟨p, rfl⟩ := (translation (-1 / w)).surjective q
  refine Eq.trans ?_ (congrArg
    (fun q => translation (-1 / w) (Hyperbolic.UpperHalfSpace.axial (w * a) q))
    ((translation (-1 / w)).symm_apply_apply p)).symm
  refine Hyperbolic.UpperHalfSpace.ext ((affineMatrix_smul_z _ _ _).trans ?_)
    ((affineMatrix_smul_t _ _ _).trans ?_)
  · simp only [expPrimitive, hw, if_false, translation_apply_z, Hyperbolic.UpperHalfSpace.axial,
      Hyperbolic.UpperHalfSpace.mk_z]
    field_simp
    ring
  · simp [Hyperbolic.UpperHalfSpace.axial]

/-- For `w ≠ 0` the image of the developing map is the complement of the vertical geodesic over
`-1 / w`. -/
theorem range_dev {w : ℂ} (hw : w ≠ 0) :
    Set.range (cuspDeformation S hS w).dev = {p | p.z ≠ -1 / w} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩ hp
    have h : (exp (w * p.z) - 1) / w = -1 / w := by
      have h' : (cuspDev w p).z = -1 / w := hp
      rwa [cuspDev, Hyperbolic.UpperHalfSpace.mk_z, expPrimitive, if_neg hw] at h'
    rw [div_left_inj' hw, sub_eq_iff_eq_add, neg_add_cancel] at h
    exact exp_ne_zero _ h
  · intro hq
    have h1 : 1 + w * q.z ≠ 0 := fun h => hq (by
      rw [eq_div_iff hw]
      linear_combination h)
    have h2 : exp (w * (log (1 + w * q.z) / w)) = 1 + w * q.z := by
      rw [mul_div_cancel₀ _ hw, exp_log h1]
    refine ⟨.mk (log (1 + w * q.z) / w) (q.t / ‖1 + w * q.z‖)
      (div_pos q.t_pos (norm_pos_iff.2 h1)), Hyperbolic.UpperHalfSpace.ext ?_ ?_⟩
    · change expPrimitive w _ = _
      rw [expPrimitive, if_neg hw, Hyperbolic.UpperHalfSpace.mk_z, h2, add_sub_cancel_left,
        mul_div_cancel_left₀ _ hw]
    · change ‖exp (w * (log (1 + w * q.z) / w))‖ * _ = _
      rw [h2, Hyperbolic.UpperHalfSpace.mk_t, mul_div_cancel₀ _ (norm_ne_zero_iff.2 h1)]

/-- For `w ≠ 0` two points have the same image under the developing map exactly when they differ by
a translation by a multiple of `2 π i / w`. -/
theorem dev_eq_dev_iff {w : ℂ} (hw : w ≠ 0) (p q : Hyperbolic.UpperHalfSpace) :
    (cuspDeformation S hS w).dev p = (cuspDeformation S hS w).dev q ↔
      ∃ n : ℤ, p = Hyperbolic.UpperHalfSpace.shift (n * (2 * Real.pi * I) / w) q := by
  have hz : (cuspDev w p).z = (cuspDev w q).z ↔ exp (w * p.z) = exp (w * q.z) := by
    simp [cuspDev, expPrimitive, hw]
  constructor
  · intro h
    have h1 := hz.1 (congrArg Hyperbolic.UpperHalfSpace.z h)
    have h2 : ‖exp (w * p.z)‖ * p.t = ‖exp (w * q.z)‖ * q.t :=
      congrArg Hyperbolic.UpperHalfSpace.t h
    rw [h1] at h2
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    refine ⟨n, Hyperbolic.UpperHalfSpace.ext ?_
      (mul_left_cancel₀ (norm_ne_zero_iff.2 (exp_ne_zero _)) h2)⟩
    change p.z = q.z + _
    field_simp
    linear_combination hn
  · rintro ⟨n, rfl⟩
    have h1 : exp (w * (Hyperbolic.UpperHalfSpace.shift (n * (2 * Real.pi * I) / w) q).z) =
        exp (w * q.z) :=
      exp_eq_exp_iff_exists_int.2 ⟨n, by
        change w * (q.z + _) = _
        field_simp⟩
    refine Hyperbolic.UpperHalfSpace.ext (hz.2 h1) ?_
    change ‖exp (w * _)‖ * q.t = ‖exp (w * q.z)‖ * q.t
    rw [h1]

/-- Only the structure with parameter zero is complete. -/
theorem isComplete_iff : (cuspDeformation S hS w).IsComplete ↔ w = 0 := by
  refine ⟨fun h => by_contra fun hw => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := h.bijective_dev.surjective (.mk (-1 / w) 1 one_pos)
    exact (range_dev S hS hw).le ⟨p, hp⟩ rfl
  · rintro rfl
    rw [cuspDeformation_zero]
    exact DevelopingPair.isComplete_developingPair S

/-- The function `w ↦ (exp (w * z) - 1) / w`, with the value `z` at `0`, is analytic. -/
theorem analyticAt_expPrimitive (z w : ℂ) : AnalyticAt ℂ (fun w => expPrimitive w z) w := by
  have h : (fun w => expPrimitive w z) = dslope (fun w => exp (w * z)) 0 := funext fun w => by
    by_cases hw : w = 0
    · have hd : HasDerivAt (fun w => exp (w * z)) (exp (0 * z) * (1 * z)) 0 :=
        ((hasDerivAt_id (0 : ℂ)).mul_const z).cexp
      simp [hw, expPrimitive, hd.deriv]
    · simp [dslope_of_ne _ hw, slope, expPrimitive, hw, div_eq_inv_mul]
  rw [h]
  have hd : Differentiable ℂ fun w : ℂ => exp (w * z) := by fun_prop
  exact DifferentiableOn.analyticAt
    ((differentiableOn_dslope Filter.univ_mem).2 hd.differentiableOn) Filter.univ_mem

/-- The holonomy depends analytically on the parameter. -/
theorem holonomyAnalyticAt :
    HolonomyAnalyticAt ℂ (fun w => (cuspDeformation S hS w).hol) w := by
  intro γ
  obtain ⟨a, ha⟩ := hS γ γ.2
  refine ⟨fun w => affineMatrix (w * a) (expPrimitive w a), ?_,
    .of_forall fun w => hol_apply S hS w ha⟩
  have h := analyticAt_expPrimitive a w
  have h1 : AnalyticAt ℂ (fun w => exp (w * a / 2)) w := by fun_prop
  have h2 : AnalyticAt ℂ (fun w => exp (-(w * a / 2))) w := by fun_prop
  intro i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h.mul h2
  · exact analyticAt_const
  · exact h2

/-- The developing maps converge to the identity as the parameter goes to zero. -/
theorem tendsto_dev (p : Hyperbolic.UpperHalfSpace) :
    Filter.Tendsto (fun w => (cuspDeformation S hS w).dev p) (𝓝 0) (𝓝 p) := by
  rw [Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isInducing.tendsto_nhds_iff]
  have h1 := (analyticAt_expPrimitive p.z 0).continuousAt.tendsto
  have h2 : Continuous fun w : ℂ => ‖exp (w * p.z)‖ * p.t := by fun_prop
  have h3 := h2.tendsto 0
  have h4 : (expPrimitive 0 p.z, ‖exp (0 * p.z)‖ * p.t) = Hyperbolic.UpperHalfSpace.coords p := by
    simp [expPrimitive, Hyperbolic.UpperHalfSpace.coords]
  exact h4 ▸ h1.prodMk_nhds h3

end Published3.Hyperbolic.CuspDeformationSanity
