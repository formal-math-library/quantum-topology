/-
The integral of the pullback of the volume form of the three-sphere over a fundamental domain.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SphereCap

/-!
# The integer of an invariant map to the three-sphere

Let a discrete group of orientation preserving isometries move a map `u` of hyperbolic space to
the unit sphere of `ℝ⁴` up to sign, and let `u` take its values in the circle of the first two
coordinates off the translates of a compact set.  Then the integral of the pullback of the volume
form over a fundamental domain is an integer multiple of `π²`: for a regular pole `v` it is the
integral of a cut-off supported near `± v`, which is a finite sum over the sheets above the pole.

## Main results

* `VolumeConjecture.Expansion.exists_regular_pole`
* `VolumeConjecture.Expansion.SphereMap.exists_int_setIntegral`
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric ContinuousAlternatingMap
open scoped RealInnerProductSpace Real MatrixGroups

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsUnfolding tangentBasis contDiffAt_coordinateMap
  isCompact_preimage_coords)

/-- A map of class two to the unit sphere of `ℝ⁴` that the group moves up to sign and that lies in
the circle of the first two coordinates off the translates of a compact set. -/
structure SphereMap (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (K : Set UpperHalfSpace)
    (u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)) : Prop where
  /-- The map is of class two. -/
  contDiffOn : ContDiffOn ℝ 2 u {y | 0 < y.2}
  /-- Its values are unit vectors. -/
  norm_eq : ∀ y : ℂ × ℝ, 0 < y.2 → ‖u y‖ = 1
  /-- The group moves it up to sign. -/
  eq_or_eq_neg : ∀ (γ : Γ) p, u (coords (γ • p)) = u (coords p) ∨ u (coords (γ • p)) = -u (coords p)
  /-- Off the translates of the compact set it lies in the circle. -/
  mem_circle : ∀ p, (∀ γ : Γ, γ • p ∉ K) → u (coords p) 2 = 0 ∧ u (coords p) 3 = 0

/-- The density of a map of class one is continuous on the half-space. -/
theorem continuous_sphereDensity_coords {u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : ContDiffOn ℝ 1 u {y | 0 < y.2}) :
    Continuous fun q : UpperHalfSpace => sphereDensity u (coords q) := by
  have hc : ∀ a (i : Fin 4), Continuous fun q : UpperHalfSpace => fderiv ℝ u (coords q) a i :=
    fun a i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (((hu.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl).comp_continuous
        continuous_coords fun q => q.t_pos).clm_apply continuous_const)
  have h₀ : ∀ i : Fin 4, Continuous fun q : UpperHalfSpace => u (coords q) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (hu.continuousOn.comp_continuous continuous_coords fun q => q.t_pos)
  have hp : ∀ i j, Continuous fun q : UpperHalfSpace =>
      wedgePlucker (u (coords q)) (fderiv ℝ u (coords q) (1, 0)) i j := fun i j =>
    ((h₀ i).mul (hc _ j)).sub ((h₀ j).mul (hc _ i))
  have hq : ∀ i j, Continuous fun q : UpperHalfSpace =>
      wedgePlucker (fderiv ℝ u (coords q) (Complex.I, 0)) (fderiv ℝ u (coords q) (0, 1)) i j :=
    fun i j => ((hc _ i).mul (hc _ j)).sub ((hc _ j).mul (hc _ i))
  exact ((((((hp 0 1).mul (hq 2 3)).sub ((hp 0 2).mul (hq 1 3))).add
    ((hp 0 3).mul (hq 1 2))).add ((hp 1 2).mul (hq 0 3))).sub ((hp 1 3).mul (hq 0 2))).add
    ((hp 2 3).mul (hq 0 1))

/-- Some unit vector is a regular value of the map and so is its antipode. -/
theorem exists_regular_pole {u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)}
    (hd : DifferentiableOn ℝ u {y | 0 < y.2}) :
    ∃ v : EuclideanSpace ℝ (Fin 4), ‖v‖ = 1 ∧
      ∀ y : ℂ × ℝ, 0 < y.2 → (u y = v ∨ u y = -v) → sphereDensity u y ≠ 0 := by
  set C := {q : EuclideanSpace ℝ (Fin 4) |
    0 < (tailPoint q).2 ∧ sphereDensity u (tailPoint q) = 0}
  have hnull : volume (coneMap u '' C) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := coneDeriv u) (fun q hq => ?_) fun q hq => by rw [det_coneDeriv, hq.2, mul_zero]
    exact (hasFDerivAt_coneMap
      (hd.differentiableAt (isOpen_upperHalf.mem_nhds hq.1))).hasFDerivWithinAt
  obtain ⟨z, hz, hzC⟩ : ∃ z ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      z ∉ coneMap u '' C ∪ {0} := by
    by_contra hall
    push Not at hall
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 4)) one_pos).ne'
      (measure_mono_null hall (measure_union_null hnull (measure_singleton 0)))
  simp only [mem_union, mem_singleton_iff, not_or] at hzC
  refine ⟨‖z‖⁻¹ • z, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hzC.2)],
    fun y hy hu h0 => hzC.1 ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ • u y = z := by
    rcases hu with e | e
    · exact ⟨‖z‖, by rw [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hzC.2), one_smul]⟩
    · exact ⟨-‖z‖, by
        rw [e, smul_neg, neg_smul, neg_neg, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hzC.2), one_smul]⟩
  have htail : tailPoint !₂[σ, y.1.re, y.1.im, y.2] = y := by
    simp [tailPoint, Complex.re_add_im]
  refine ⟨!₂[σ, y.1.re, y.1.im, y.2], ⟨by rw [htail]; exact hy, by rw [htail]; exact h0⟩, ?_⟩
  rw [coneMap, htail]
  simpa using hσ

/-- Near a point where the density does not vanish the map is injective and covers a cap. -/
theorem exists_sheet {u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)}
    (hcd : ContDiffOn ℝ 2 u {y | 0 < y.2}) (h1 : ∀ y : ℂ × ℝ, 0 < y.2 → ‖u y‖ = 1)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {p : UpperHalfSpace} (hp : u (coords p) = σ • v) (hD : sphereDensity u (coords p) ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), InjOn (fun q => u (coords q)) (closedBall p r) ∧
      (∀ q ∈ closedBall p r, 0 < σ * ⟪v, u (coords q)⟫ ∧
        SignType.sign (sphereDensity u (coords q)) = SignType.sign (sphereDensity u (coords p)) ∧
        (q ≠ p → |⟪v, u (coords q)⟫| < 1)) ∧
      ∀ᶠ a in 𝓝[<] (1 : ℝ), ∀ w, ‖w‖ = 1 → a < σ * ⟪v, w⟫ →
        w ∈ (fun q => u (coords q)) '' ball p (r / 2) := by
  set x := coords p
  set q₀ : EuclideanSpace ℝ (Fin 4) := !₂[1, x.1.re, x.1.im, x.2]
  have htail : tailPoint q₀ = x := by simp [q₀, tailPoint, Complex.re_add_im]
  have hcone : ContDiffAt ℝ 1 (coneMap u) q₀ := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt).smul ?_
    refine ContDiffAt.comp q₀ ?_ tailPoint.contDiff.contDiffAt
    rw [htail]
    exact (hcd.contDiffAt (isOpen_upperHalf.mem_nhds p.t_pos)).of_le one_le_two
  have hdiff : ∀ y : ℂ × ℝ, 0 < y.2 → DifferentiableAt ℝ u y := fun y hy =>
    (hcd.contDiffAt (isOpen_upperHalf.mem_nhds hy)).differentiableAt two_ne_zero
  have hF := hasFDerivAt_coneMap (q := q₀) (by rw [htail]; exact hdiff x p.t_pos)
  have hdet : (coneDeriv u q₀).det ≠ 0 := by
    rw [det_coneDeriv, htail]
    simpa [q₀] using hD
  have hs : HasStrictFDerivAt (coneMap u)
      ((coneDeriv u q₀).toContinuousLinearEquivOfDetNeZero hdet :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) q₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, ← hF.fderiv]
    exact hcone.hasStrictFDerivAt one_ne_zero
  set e := hs.toOpenPartialHomeomorph (coneMap u)
  set j : UpperHalfSpace → EuclideanSpace ℝ (Fin 4) := fun q =>
    !₂[1, (coords q).1.re, (coords q).1.im, (coords q).2]
  have hj : Continuous j := by
    have hc : Continuous (coords : UpperHalfSpace → ℂ × ℝ) := continuous_coords
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_const, Complex.continuous_re.comp (continuous_fst.comp hc),
      Complex.continuous_im.comp (continuous_fst.comp hc), continuous_snd.comp hc]
  have hjtail : ∀ q, tailPoint (j q) = coords q := fun q => by
    simp [j, tailPoint, Complex.re_add_im, coords]
  have hval : ∀ q, coneMap u (j q) = u (coords q) := fun q => by
    rw [coneMap, hjtail]
    simp [j]
  have hinj : ∀ᶠ q in 𝓝 p, j q ∈ e.source :=
    hj.continuousAt.eventually (e.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source)
  have hu : Continuous fun q : UpperHalfSpace => u (coords q) :=
    hcd.continuousOn.comp_continuous continuous_coords fun q => q.t_pos
  have hDc := continuous_sphereDensity_coords (hcd.of_le one_le_two)
  have hside : ∀ᶠ q in 𝓝 p, 0 < σ * ⟪v, u (coords q)⟫ := by
    refine (continuous_const.mul (continuous_const.inner hu)).continuousAt.eventually
      (lt_mem_nhds ?_)
    show 0 < σ * ⟪v, u x⟫
    rw [hp, inner_smul_right, real_inner_self_eq_norm_sq, hv]
    rcases hσ with rfl | rfl <;> norm_num
  have hsign : ∀ᶠ q in 𝓝 p, SignType.sign (sphereDensity u (coords q)) =
      SignType.sign (sphereDensity u (coords p)) := by
    rcases hD.lt_or_gt with h | h
    · filter_upwards [hDc.continuousAt.eventually (gt_mem_nhds h)] with q hq
      rw [sign_neg hq, sign_neg h]
    · filter_upwards [hDc.continuousAt.eventually (lt_mem_nhds h)] with q hq
      rw [sign_pos hq, sign_pos h]
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.nhds_basis_closedBall.eventually_iff.1 (hinj.and (hside.and hsign))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hsub : closedBall p r ⊆ closedBall p r₀ := closedBall_subset_closedBall hr.2.le
  have hI : InjOn (fun q => u (coords q)) (closedBall p r) := fun q hq q' hq' he => by
    have he' := e.injOn (hball (hsub hq)).1 (hball (hsub hq')).1
      (show coneMap u (j q) = coneMap u (j q') by rw [hval, hval]; exact he)
    exact coords_injective (by rw [← hjtail, ← hjtail, he'])
  refine ⟨hI, fun q hq => ⟨(hball (hsub hq)).2.1, (hball (hsub hq)).2.2, fun hne => ?_⟩, ?_⟩
  · refine lt_of_le_of_ne ?_ fun heq => hne (hI hq (mem_closedBall_self hr.1.le) ?_)
    · exact (abs_real_inner_le_norm v _).trans (by rw [hv, h1 (coords q) q.t_pos, one_mul])
    · have hpos := (hball (hsub hq)).2.1
      have hone : ⟪σ • v, u (coords q)⟫ = 1 := by
        rw [inner_smul_left, conj_trivial]
        rcases hσ with rfl | rfl <;> rcases (abs_eq zero_le_one).1 heq with e | e <;>
          rw [e] at hpos ⊢ <;> linarith
      have := (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ)
        (by rw [norm_smul, hv]; rcases hσ with rfl | rfl <;> norm_num)
        (h1 (coords q) q.t_pos)).1 hone
      exact this.symm.trans hp.symm
  · set N := {q : EuclideanSpace ℝ (Fin 4) | 0 < q 0} ∩
      tailPoint ⁻¹' (coords '' ball p (r / 2))
    have hN : IsOpen N := (isOpen_lt continuous_const (by fun_prop)).inter
      (tailPoint.continuous.isOpen_preimage _ (isOpenEmbedding_coords.isOpenMap _ isOpen_ball))
    have himg : coneMap u '' N ∈ 𝓝 (σ • v) := by
      rw [← hp, show u x = coneMap u q₀ by rw [coneMap, htail]; simp [q₀],
        ← hs.map_nhds_eq_of_equiv]
      refine image_mem_map (hN.mem_nhds ⟨by simp [q₀], ?_⟩)
      rw [mem_preimage, htail]
      exact ⟨p, mem_ball_self (half_pos hr.1), rfl⟩
    obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1 himg
    filter_upwards [Ioo_mem_nhdsLT (show 1 - δ ^ 2 / 2 < 1 by nlinarith)] with a ha w hw haw
    have hwmem : w ∈ ball (σ • v) δ := by
      rw [mem_ball, dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
      rw [norm_sub_sq_real, hw, norm_smul, hv, inner_smul_right, real_inner_comm]
      rcases hσ with rfl | rfl <;> norm_num at haw ⊢ <;> nlinarith [ha.1]
    obtain ⟨z, ⟨hz0, q, hq, hqz⟩, hzw⟩ := hδN hwmem
    refine ⟨q, hq, ?_⟩
    have hz1 : z 0 = 1 := by
      have := congrArg norm hzw
      rw [coneMap, norm_smul, h1 _ (by rw [← hqz]; exact q.t_pos), mul_one, hw,
        Real.norm_eq_abs, abs_of_pos hz0] at this
      exact this
    show u (coords q) = w
    rw [← hzw, coneMap, hz1, one_smul, hqz]

namespace SphereMap

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {U K F : Set UpperHalfSpace}
  {u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)} (hs : SphereMap Γ K u)
include hs

/-- Near a point off the translates of the compact set the map lies in the circle. -/
theorem eventually_mem_circle (hu : IsUnfolding Γ U) (hK : IsCompact K) {p : UpperHalfSpace}
    (hp : ∀ γ : Γ, γ • p ∉ K) :
    ∀ᶠ y in 𝓝 (coords p), u y 2 = 0 ∧ u y 3 = 0 := by
  obtain ⟨s, hs'⟩ := exists_finset_eventually_notMem hu hK p
  have hout : ∀ᶠ q in 𝓝 p, ∀ γ ∈ s, γ • q ∉ K := (Finset.eventually_all s).2 fun γ _ =>
    (γ.1.continuous.continuousAt (x := p)).eventually (hK.isClosed.isOpen_compl.mem_nhds (hp γ))
  classical
  rw [← map_coords_nhds, eventually_map]
  filter_upwards [hs', hout] with q hq hq'
  exact hs.mem_circle q fun γ => if hγ : γ ∈ s then hq' γ hγ else hq γ hγ

/-- The map is differentiable on the half-space. -/
theorem differentiableAt (p : UpperHalfSpace) : DifferentiableAt ℝ u (coords p) :=
  (hs.contDiffOn.contDiffAt (isOpen_upperHalf.mem_nhds p.t_pos)).differentiableAt two_ne_zero

/-- Off the translates of the compact set the density and the 2-forms vanish. -/
theorem eq_zero_of_notMem (hu : IsUnfolding Γ U) (hK : IsCompact K) {p : UpperHalfSpace}
    (hp : ∀ γ : Γ, γ • p ∉ K) (h : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    sphereDensity u (coords p) = 0 ∧ spherePrimitive h v u (coords p) = 0 := by
  have hev := hs.eventually_mem_circle hu hK hp
  have hd : ∀ a, fderiv ℝ u (coords p) a 2 = 0 ∧ fderiv ℝ u (coords p) a 3 = 0 := fun a => by
    have key : ∀ i : Fin 4, (∀ᶠ y in 𝓝 (coords p), u y i = 0) →
        fderiv ℝ u (coords p) a i = 0 := fun i hi => by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (coords p)
        (hs.differentiableAt p).hasFDerivAt).unique
        ((hasFDerivAt_const (0 : ℝ) (coords p)).congr_of_eventuallyEq hi)
      simpa using DFunLike.congr_fun h1 a
    exact ⟨key 2 (hev.mono fun _ h => h.1), key 3 (hev.mono fun _ h => h.2)⟩
  obtain ⟨h2, h3⟩ := hev.self_of_nhds
  refine ⟨by simp [sphereDensity, wedgeFour, wedgePlucker, hd, h2, h3], ?_⟩
  refine ContinuousAlternatingMap.ext fun w => ?_
  simp [spherePrimitive_apply, primitiveCoeff, wedgeFour, wedgePlucker, hd, h2, h3]

/-- Near every point an element of the group moves the map by one sign. -/
theorem exists_sign (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (γ : Γ) (p : UpperHalfSpace) :
    ∃ (a : SL(2, ℂ)) (σ : ℝ), γ • p = moebius a p ∧ moebius a = γ ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ᶠ y in 𝓝 (coords p), u (coordinateMap (moebius a) y) = σ • u y := by
  obtain ⟨a, ha⟩ := hor γ γ.2
  have hsm : ∀ q, γ • q = moebius a q := fun q => by rw [ha]; rfl
  have hc : Continuous fun q : UpperHalfSpace => ⟪u (coords (γ • q)), u (coords q)⟫ :=
    ((hs.contDiffOn.continuousOn.comp_continuous continuous_coords fun q => q.t_pos).comp
      γ.1.continuous).inner
      (hs.contDiffOn.continuousOn.comp_continuous continuous_coords fun q => q.t_pos)
  have hone : ∀ q : UpperHalfSpace, ⟪u (coords q), u (coords q)⟫ = 1 := fun q => by
    rw [real_inner_self_eq_norm_sq, hs.norm_eq (coords q) q.t_pos, one_pow]
  obtain ⟨σ, hσ, hp⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * ⟪u (coords (γ • p)), u (coords p)⟫ := by
    rcases hs.eq_or_eq_neg γ p with e | e
    · exact ⟨1, Or.inl rfl, by rw [e, hone, mul_one]; exact one_pos⟩
    · exact ⟨-1, Or.inr rfl, by rw [e, inner_neg_left, hone]; norm_num⟩
  refine ⟨a, σ, hsm p, ha, hσ, ?_⟩
  rw [← map_coords_nhds, eventually_map]
  filter_upwards [(continuous_const.mul hc).continuousAt.eventually (lt_mem_nhds hp)] with q hq
  rw [coordinateMap_coords, ← hsm]
  replace hq : 0 < σ * ⟪u (coords (γ • q)), u (coords q)⟫ := hq
  rcases hs.eq_or_eq_neg γ q with e | e <;> rw [e] at hq ⊢ <;> rcases hσ with rfl | rfl <;>
    simp [inner_neg_left] at hq ⊢ <;> linarith [sq_nonneg ‖u (coords q)‖]

/-- The density is invariant. -/
theorem hyperbolicDensity_smul (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (γ : Γ) (p : UpperHalfSpace) :
    hyperbolicDensity (sphereDensity u) (γ • p) = hyperbolicDensity (sphereDensity u) p := by
  obtain ⟨a, σ, hp, -, hσ, hev⟩ := hs.exists_sign hor γ p
  rw [hp]
  exact hyperbolicDensity_sphereDensity_moebius a (hs.differentiableAt _)
    (by rcases hσ with rfl | rfl <;> norm_num) hev

/-- The 2-form is invariant. -/
theorem isInvariantForm_spherePrimitive (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) {h : ℝ → ℝ}
    (hodd : ∀ s, h (-s) = -h s) (v : EuclideanSpace ℝ (Fin 4)) :
    IsInvariantForm Γ (spherePrimitive h v u) := by
  intro γ p
  obtain ⟨a, σ, hp, ha, hσ, hev⟩ := hs.exists_sign hor γ p
  rw [hp, ← ha]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hcomp := (hs.differentiableAt (moebius a p)).hasFDerivAt
  rw [← coordinateMap_coords (moebius a) p] at hcomp
  have hd := ((hcomp.comp (coords p)
    (differentiableAt_coordinateMap (moebius a) p).hasFDerivAt).unique
    (((hs.differentiableAt p).hasFDerivAt.const_smul σ).congr_of_eventuallyEq hev))
  rw [coordinateMap_coords] at hd
  have hval := hev.self_of_nhds
  rw [coordinateMap_coords] at hval
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [compContinuousLinearMap_apply, spherePrimitive_apply, spherePrimitive_apply]
  have hd' := fun b => DFunLike.congr_fun hd b
  simp only [ContinuousLinearMap.comp_apply] at hd'
  simp only [primitiveCoeff, Function.comp_apply, hd', hval, inner_smul_right]
  rcases hσ with rfl | rfl
  · simp
  · simp [wedgeFour, wedgePlucker, hodd]
    ring

/-- The 2-form is of class one. -/
theorem contDiffOn_spherePrimitive {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (v : EuclideanSpace ℝ (Fin 4)) :
    ContDiffOn ℝ 1 (spherePrimitive h v u) {y | 0 < y.2} := by
  have hc : ∀ a b, ContDiffOn ℝ 1 (primitiveCoeff h v u a b) {y | 0 < y.2} := fun a b => by
    have h0 := contDiffOn_euclidean.1 (hs.contDiffOn.of_le one_le_two)
    have hf := hs.contDiffOn.fderiv_of_isOpen (m := 1) isOpen_upperHalf (by norm_num)
    have ha := contDiffOn_euclidean.1 (hf.clm_apply (contDiffOn_const (c := a)))
    have hb := contDiffOn_euclidean.1 (hf.clm_apply (contDiffOn_const (c := b)))
    refine (hh.comp_contDiffOn
      (contDiffOn_const.inner ℝ (hs.contDiffOn.of_le one_le_two))).mul ?_
    simp only [wedgeFour, wedgePlucker]
    fun_prop
  exact (((hc _ _).smul contDiffOn_const).add ((hc _ _).smul contDiffOn_const)).add
    ((hc _ _).smul contDiffOn_const)

/-- The function of the density is continuous. -/
theorem continuous_hyperbolicDensity : Continuous (hyperbolicDensity (sphereDensity u)) :=
  ((continuous_snd.comp continuous_coords).pow 3).smul
    (continuous_sphereDensity_coords (hs.contDiffOn.of_le one_le_two))

/-- The integral of the density is the integral of its product with a cut-off. -/
theorem setIntegral_eq_cutoff (hu : IsUnfolding Γ U) (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ)
    (hF : IsFundamentalDomain Γ F volume) (hK : IsCompact K) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hodd : ∀ s, h (-s) = -h s) {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) :
    ∫ p in F, hyperbolicDensity (sphereDensity u) p =
      ∫ p in F,
        (1 - sphereBracket h ⟪v, u (coords p)⟫) * hyperbolicDensity (sphereDensity u) p := by
  have := hu.countable
  set D := hyperbolicDensity (sphereDensity u) with hD
  set B := fun p : UpperHalfSpace => sphereBracket h ⟪v, u (coords p)⟫ with hB
  have hsym := sphereBracket_neg hodd
  have hBc : Continuous B := (continuous_sphereBracket hh).comp (continuous_const.inner
    (hs.contDiffOn.continuousOn.comp_continuous continuous_coords fun q => q.t_pos))
  have hinv : ∀ (γ : Γ) p, B (γ • p) = B p := fun γ p => by
    rcases hs.eq_or_eq_neg γ p with e | e <;> simp [hB, e, inner_neg_right, hsym]
  have hsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → D p = 0 := fun p hp => by
    simp [hD, hyperbolicDensity, (hs.eq_zero_of_notMem hu hK hp h v).1]
  have hiD : IntegrableOn D F := integrableOn_of_invariant hF hs.continuous_hyperbolicDensity
    (hs.hyperbolicDensity_smul hor) hK hsupp
  have hiB : IntegrableOn (fun p => B p * D p) F :=
    integrableOn_of_invariant hF (hBc.mul hs.continuous_hyperbolicDensity)
      (fun γ p => show B (γ • p) * D (γ • p) = B p * D p by
      rw [hinv, hD, hs.hyperbolicDensity_smul hor]) hK fun p hp => by simp [hsupp p hp]
  have hzero := setIntegral_extDeriv_eq_zero hu hor hF
    (hs.isInvariantForm_spherePrimitive hor hodd v) (hs.contDiffOn_spherePrimitive hh v) hK
    fun p hp => (hs.eq_zero_of_notMem hu hK hp h v).2
  have hpt : ∀ p : UpperHalfSpace,
      hyperbolicDensity (fun y => extDeriv (spherePrimitive h v u) y tangentBasis) p =
        ((B p * D p : ℝ) : ℂ) := fun p => by
    simp only [hyperbolicDensity, hD, hB]
    have hy : coords p ∈ {y : ℂ × ℝ | 0 < y.2} := p.t_pos
    rw [extDeriv_spherePrimitive (x := coords p)
      (hs.contDiffOn.contDiffAt (isOpen_upperHalf.mem_nhds hy))
      (eventually_of_mem (isOpen_upperHalf.mem_nhds hy) hs.norm_eq) hh hv, Complex.real_smul,
      ← Complex.ofReal_mul, Complex.ofReal_inj, smul_eq_mul]
    ring
  rw [funext hpt, integral_complex_ofReal, Complex.ofReal_eq_zero] at hzero
  have h1 : ∀ p, (1 - B p) * D p = D p - B p * D p := fun p => by ring
  simp only [hB] at h1 hzero hiB
  simp only [h1, integral_sub hiD hiB, hzero, sub_zero]

/-- The points over a regular pole form a finite set modulo the compact set. -/
theorem finite_poles (hK : IsCompact K) {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1)
    (hreg : ∀ y : ℂ × ℝ, 0 < y.2 → (u y = v ∨ u y = -v) → sphereDensity u y ≠ 0) :
    ({p : UpperHalfSpace | u (coords p) = v ∨ u (coords p) = -v} ∩ K).Finite := by
  have huc : Continuous fun q : UpperHalfSpace => u (coords q) :=
    hs.contDiffOn.continuousOn.comp_continuous continuous_coords fun q => q.t_pos
  set P := {p : UpperHalfSpace | u (coords p) = v ∨ u (coords p) = -v}
  have hP : ∀ p ∈ P, ∃ r > (0 : ℝ), ∀ q ∈ ball p r, q ∈ P → q = p := fun p hp => by
    obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ u (coords p) = σ • v := by
      rcases hp with e | e
      exacts [⟨1, Or.inl rfl, by rw [e, one_smul]⟩, ⟨-1, Or.inr rfl, by rw [e, neg_one_smul]⟩]
    obtain ⟨r, hr, hr0⟩ := ((exists_sheet hs.contDiffOn hs.norm_eq hv hσ hσv
      (hreg (coords p) p.t_pos hp)).and self_mem_nhdsWithin).exists
    refine ⟨r, hr0, fun q hq hqP => by_contra fun hne => ?_⟩
    have := (hr.2.1 q (ball_subset_closedBall hq)).2.2 hne
    rcases hqP with e | e <;> simp [e, hv] at this
  choose! r hr0 hr using hP
  have hPc : IsCompact (P ∩ K) := hK.inter_left
    ((isClosed_eq huc continuous_const).union (isClosed_eq huc continuous_const))
  obtain ⟨t, htP, ht⟩ := hPc.elim_nhds_subcover (fun p => ball p (r p)) fun p hp =>
    ball_mem_nhds p (hr0 p hp.1)
  refine t.finite_toSet.subset fun q hq => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht hq)
  rwa [hr p (htP p hp).1 q hqp hq.1]

omit hs in
/-- A finite set has one point of each of its orbits. -/
theorem exists_orbitFinset (hu : IsUnfolding Γ U) {Q : Set UpperHalfSpace} (hQ : Q.Finite) :
    ∃ R : Finset UpperHalfSpace, (∀ p ∈ R, ∃ γ : Γ, ∃ q ∈ Q, γ • q = p) ∧
      (∀ q ∈ Q, ∃ γ : Γ, γ • q ∈ R) ∧
      ∀ p ∈ R, ∀ q ∈ R, ∀ γ : Γ, γ • p = q → p = q ∧ γ = 1 := by
  classical
  choose c hc hcu using hu.existsUnique
  refine ⟨hQ.toFinset.image fun p => c p • p, fun p hp => ?_, fun q hq =>
    ⟨c q, Finset.mem_image.2 ⟨q, hQ.mem_toFinset.2 hq, rfl⟩⟩, fun p hp q hq γ e => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨c q, q, hQ.mem_toFinset.1 hq, rfl⟩
  · obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hq
    have h1 := hcu (c p' • p') 1 (by simpa using hc p')
    have h2 := hcu (c p' • p') γ (by show γ • c p' • p' ∈ U; rw [e]; exact hc q')
    exact ⟨by rw [← e, h2.trans h1.symm, one_smul], h2.trans h1.symm⟩

omit hs in
/-- Small balls about points of different orbits have disjoint translates. -/
theorem eventually_translates_disjoint (hu : IsUnfolding Γ U) {R : Finset UpperHalfSpace}
    (hR : ∀ p ∈ R, ∀ q ∈ R, ∀ γ : Γ, γ • p = q → p = q ∧ γ = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ R, ∀ q ∈ R, ∀ (γ : Γ) z,
      z ∈ closedBall p r → γ • z ∈ closedBall q r → p = q ∧ γ = 1 := by
  classical
  have hC : IsCompact (⋃ p ∈ R, closedBall p (1 : ℝ)) :=
    R.isCompact_biUnion fun p _ => isCompact_closedBall p 1
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ γ ∈ (hu.finite_of_isCompact hC).toFinset,
      ∀ p ∈ R, ∀ q ∈ R, γ • p ≠ q → 2 * r < dist (γ • p) q := by
    refine (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos)).and ?_
    refine (Finset.eventually_all _).2 fun γ _ => (Finset.eventually_all R).2 fun p _ =>
      (Finset.eventually_all R).2 fun q _ => ?_
    by_cases h : γ • p = q
    · exact Eventually.of_forall fun r hne => absurd h hne
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [eventually_lt_nhds (half_pos (dist_pos.2 h))] with r hr _
      linarith
  filter_upwards [hsep] with r hr p hp q hq γ z hz hγz
  refine hR p hp q hq γ (by_contra fun hne => ?_)
  have h2 := hr.2 γ ((Set.Finite.mem_toFinset _).2 ⟨z,
    mem_iUnion₂.2 ⟨p, hp, closedBall_subset_closedBall hr.1 hz⟩,
    mem_iUnion₂.2 ⟨q, hq, closedBall_subset_closedBall hr.1 hγz⟩⟩) p hp q hq hne
  have hiso : dist (γ • p) (γ • z) = dist p z := γ.1.dist_eq p z
  have := dist_triangle (γ • p) (γ • z) q
  rw [mem_closedBall] at hz hγz
  rw [dist_comm] at hz
  linarith

omit hs in
/-- A continuous function less than one on a compact set is less than some number less than
one. -/
theorem eventually_forall_lt {Z : Set UpperHalfSpace} (hZ : IsCompact Z) {T : UpperHalfSpace → ℝ}
    (hT : Continuous T) (hlt : ∀ q ∈ Z, T q < 1) :
    ∀ᶠ a in 𝓝[<] (1 : ℝ), ∀ q ∈ Z, T q < a := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨q₀, hq₀, hmax⟩ := hZ.exists_isMaxOn hne hT.continuousOn
  filter_upwards [Ioo_mem_nhdsLT (hlt q₀ hq₀)] with a ha q hq
  exact lt_of_le_of_lt (hmax hq) ha.1

/-- Finitely many sheets above a regular pole: disjoint balls off whose translates the map keeps
away from the two caps. -/
theorem exists_sheets (hu : IsUnfolding Γ U) (hK : IsCompact K) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : ‖v‖ = 1)
    (hreg : ∀ y : ℂ × ℝ, 0 < y.2 → (u y = v ∨ u y = -v) → sphereDensity u y ≠ 0) :
    ∃ (R : Finset UpperHalfSpace) (r a : ℝ), 0 < a ∧ a < 1 ∧
      (∀ p ∈ R, ∀ q ∈ R, ∀ (γ : Γ) z,
        z ∈ closedBall p r → γ • z ∈ closedBall q r → p = q ∧ γ = 1) ∧
      (∀ q ∈ K, (∀ p ∈ R, ∀ γ : Γ, γ • q ∉ closedBall p r) → |⟪v, u (coords q)⟫| < a) ∧
      (∀ p ∈ R, ∀ q, dist q p = r → |⟪v, u (coords q)⟫| < a) ∧
      ∀ p ∈ R, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ InjOn (fun q => u (coords q)) (closedBall p r) ∧
        (∀ q ∈ closedBall p r, 0 < σ * ⟪v, u (coords q)⟫ ∧
          SignType.sign (sphereDensity u (coords q)) =
            SignType.sign (sphereDensity u (coords p))) ∧
        ∀ w, ‖w‖ = 1 → a < σ * ⟪v, w⟫ → w ∈ (fun q => u (coords q)) '' closedBall p r := by
  classical
  have huc : Continuous fun q : UpperHalfSpace => u (coords q) :=
    hs.contDiffOn.continuousOn.comp_continuous continuous_coords fun q => q.t_pos
  set P := {p : UpperHalfSpace | u (coords p) = v ∨ u (coords p) = -v}
  have hPinv : ∀ (γ : Γ) p, p ∈ P → γ • p ∈ P := fun γ p hp => by
    rcases hs.eq_or_eq_neg γ p with e | e <;> rcases hp with e' | e' <;> simp [P, e, e']
  obtain ⟨R, hRQ, hQR, hR⟩ := exists_orbitFinset hu (hs.finite_poles hK hv hreg)
  have hRP : ∀ p ∈ R, p ∈ P := fun p hp => by
    obtain ⟨γ, q, hq, rfl⟩ := hRQ p hp
    exact hPinv γ q hq.1
  have hσ : ∀ p ∈ R, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ u (coords p) = σ • v := fun p hp => by
    rcases hRP p hp with e | e
    exacts [⟨1, Or.inl rfl, by rw [e, one_smul]⟩, ⟨-1, Or.inr rfl, by rw [e, neg_one_smul]⟩]
  choose! σ hσ hσv using hσ
  obtain ⟨r, ⟨hdisj, hsheet⟩, hr0⟩ := (((eventually_translates_disjoint hu hR).and
    ((Finset.eventually_all R).2 fun p hp => exists_sheet hs.contDiffOn hs.norm_eq hv (hσ p hp)
      (hσv p hp) (hreg (coords p) p.t_pos (hRP p hp)))).and self_mem_nhdsWithin).exists
  replace hr0 : (0 : ℝ) < r := hr0
  set T := fun q : UpperHalfSpace => |⟪v, u (coords q)⟫|
  have hTc : Continuous T := (continuous_const.inner huc).abs
  have hTle : ∀ q, T q ≤ 1 := fun q => by
    simpa [T, hv, hs.norm_eq (coords q) q.t_pos] using abs_real_inner_le_norm v (u (coords q))
  set O := ⋃ p ∈ R, ⋃ γ : Γ, (fun q => γ • q) ⁻¹' ball p (r / 2) with hO
  have hOopen : IsOpen O := isOpen_biUnion fun p _ =>
    isOpen_iUnion fun γ => isOpen_ball.preimage γ.1.continuous
  have hPO : ∀ q ∈ K \ O, T q < 1 := fun q ⟨hqK, hqO⟩ =>
    lt_of_le_of_ne (hTle q) fun h1 => hqO <| by
      have hnv : ‖-v‖ = 1 := by rwa [norm_neg]
      have hqP : q ∈ P := by
        rcases (abs_eq zero_le_one).1 h1 with e | e
        · exact Or.inl ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hv
            (hs.norm_eq (coords q) q.t_pos)).1 e).symm
        · exact Or.inr ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hnv
            (hs.norm_eq (coords q) q.t_pos)).1 (by rw [inner_neg_left, e, neg_neg])).symm
      obtain ⟨γ, hγ⟩ := hQR q ⟨hqP, hqK⟩
      simp only [hO, mem_iUnion, mem_preimage]
      exact ⟨γ • q, hγ, γ, mem_ball_self (half_pos hr0)⟩
  have hfar := eventually_forall_lt (hK.diff hOopen) hTc hPO
  have hshell := (Finset.eventually_all R).2 fun p hp =>
    eventually_forall_lt ((isCompact_closedBall p r).diff isOpen_ball) hTc
      fun q (hq : q ∈ closedBall p r \ ball p (r / 2)) =>
        ((hsheet p hp).2.1 q hq.1).2.2 fun e => hq.2 (by rw [e]; exact mem_ball_self (half_pos hr0))
  have hcaps := (Finset.eventually_all R).2 fun p hp => (hsheet p hp).2.2
  obtain ⟨a, ⟨⟨hc, hf⟩, hsh⟩, ha0, ha1⟩ :=
    (((hcaps.and hfar).and hshell).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hhalf : ∀ p : UpperHalfSpace, ball p (r / 2) ⊆ closedBall p r := fun p =>
    ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr0.le))
  refine ⟨R, r, a, ha0, ha1, hdisj, fun q hq hout => hf q ⟨hq, fun hm => ?_⟩, fun p hp q hq =>
    hsh p hp q ⟨mem_closedBall.2 hq.le, fun hb => ?_⟩, fun p hp => ⟨σ p, hσ p hp, (hsheet p hp).1,
      fun q hq => ⟨((hsheet p hp).2.1 q hq).1, ((hsheet p hp).2.1 q hq).2.1⟩,
      fun w hw haw => Set.image_mono (hhalf p) (hc p hp w hw haw)⟩⟩
  · simp only [hO, mem_iUnion, mem_preimage] at hm
    obtain ⟨p, hp, γ, hγ⟩ := hm
    exact hout p hp γ (hhalf p hγ)
  · rw [mem_ball, hq] at hb
    linarith

/-- The mass of one sheet is `π²` with the sign of the density. -/
theorem integral_sheet {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hodd : ∀ s, h (-s) = -h s) {a : ℝ} (ha : 0 ≤ a)
    (hB : ∀ s, |s| ≤ a → sphereBracket h s = 1) {p : UpperHalfSpace} {r σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hinj : InjOn (fun q => u (coords q)) (closedBall p r))
    (hside : ∀ q ∈ closedBall p r, 0 < σ * ⟪v, u (coords q)⟫ ∧
      SignType.sign (sphereDensity u (coords q)) = SignType.sign (sphereDensity u (coords p)))
    (hcap : ∀ w, ‖w‖ = 1 → a < σ * ⟪v, w⟫ → w ∈ (fun q => u (coords q)) '' closedBall p r) :
    ∫ q, (closedBall p r).indicator (fun q => (1 - sphereBracket h ⟪v, u (coords q)⟫) *
        hyperbolicDensity (sphereDensity u) q) q =
      ((SignType.sign (sphereDensity u (coords p)) : ℤ) : ℝ) * π ^ 2 := by
  set Y := coords '' closedBall p r with hY
  have hYc : IsCompact Y := (isCompact_closedBall p r).image continuous_coords
  have hYpos : ∀ y ∈ Y, y ∈ {y : ℂ × ℝ | 0 < y.2} := by rintro - ⟨q, -, rfl⟩; exact q.t_pos
  have key := setIntegral_cap_mul_abs_sphereDensity hYc
    (fun y hy => (hs.contDiffOn.contDiffAt
      (isOpen_upperHalf.mem_nhds (hYpos y hy))).differentiableAt two_ne_zero)
    (fun y hy => hs.norm_eq y (hYpos y hy))
    (by rintro - ⟨q, hq, rfl⟩ - ⟨q', hq', rfl⟩ e; rw [hinj hq hq' e])
    ha hh hodd hB hv hσ (by rintro - ⟨q, hq, rfl⟩; exact (hside q hq).1)
    (fun w hw haw => by
      obtain ⟨q, hq, rfl⟩ := hcap w hw haw
      exact ⟨coords q, ⟨q, hq, rfl⟩, rfl⟩)
  rw [integral_indicator measurableSet_closedBall,
    show (fun q : UpperHalfSpace => (1 - sphereBracket h ⟪v, u (coords q)⟫) *
        hyperbolicDensity (sphereDensity u) q) =
      hyperbolicDensity fun y => (1 - sphereBracket h ⟪v, u y⟫) * sphereDensity u y from
      funext fun q => by simp [hyperbolicDensity]; ring,
    ← setIntegral_image_coords _ measurableSet_closedBall.nullMeasurableSet, ← key,
    ← integral_const_mul]
  refine setIntegral_congr_fun hYc.measurableSet ?_
  rintro - ⟨q, hq, rfl⟩
  simp only [← (hside q hq).2]
  rcases lt_trichotomy (sphereDensity u (coords q)) 0 with h' | h' | h'
  · simp [sign_neg h', abs_of_neg h']
  · simp [h']
  · simp [sign_pos h', abs_of_pos h']

omit hs in
/-- A function supported in the translates of disjoint balls is the sum of the translates of its
parts in the balls. -/
theorem eq_tsum_indicator {f : UpperHalfSpace → ℝ} (hfinv : ∀ (γ : Γ) q, f (γ • q) = f q)
    {R : Finset UpperHalfSpace} {r : ℝ}
    (hdisj : ∀ p ∈ R, ∀ q ∈ R, ∀ (γ : Γ) z,
      z ∈ closedBall p r → γ • z ∈ closedBall q r → p = q ∧ γ = 1)
    (hf0 : ∀ q, (∀ p ∈ R, ∀ γ : Γ, γ • q ∉ closedBall p r) → f q = 0) (q : UpperHalfSpace) :
    f q = ∑' γ : Γ, ∑ p ∈ R, (closedBall p r).indicator f (γ • q) := by
  classical
  by_cases hq : ∃ p ∈ R, ∃ γ : Γ, γ • q ∈ closedBall p r
  · obtain ⟨p, hp, γ, hγ⟩ := hq
    have hzero : ∀ δ : Γ, ∀ p' ∈ R, (δ, p') ≠ (γ, p) →
        (closedBall p' r).indicator f (δ • q) = 0 := fun δ p' hp' hne =>
      indicator_of_notMem (fun hm => hne (by
        obtain ⟨e1, e2⟩ := hdisj p hp p' hp' (δ * γ⁻¹) (γ • q) hγ (by
          rwa [mul_smul, inv_smul_smul])
        rw [mul_inv_eq_one] at e2
        rw [e1, e2])) f
    rw [tsum_eq_single γ fun δ hδ => Finset.sum_eq_zero fun p' hp' =>
      hzero δ p' hp' fun e => hδ (congrArg Prod.fst e),
      Finset.sum_eq_single p
        (fun p' hp' hne => hzero γ p' hp' fun e => hne (congrArg Prod.snd e))
        (fun hn => absurd hp hn), indicator_of_mem hγ, hfinv]
  · push Not at hq
    have h0 : ∀ γ : Γ, ∑ p ∈ R, (closedBall p r).indicator f (γ • q) = 0 := fun γ =>
      Finset.sum_eq_zero fun p hp => indicator_of_notMem (hq p hp γ) f
    simp only [h0, tsum_zero]
    exact hf0 q hq

omit hs in
/-- The part of a function in a ball is continuous when the function vanishes near the
boundary. -/
theorem continuous_indicator_closedBall {f : UpperHalfSpace → ℝ} (hf : Continuous f)
    {p : UpperHalfSpace} {r : ℝ} (h0 : ∀ q, dist q p = r → ∀ᶠ z in 𝓝 q, f z = 0) :
    Continuous ((closedBall p r).indicator f) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases lt_trichotomy (dist q p) r with h | h | h
  · refine hf.continuousAt.congr ?_
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds h)] with z hz
    exact (indicator_of_mem (mem_closedBall.2 hz.le) f).symm
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0 q h] with z hz
    simp [indicator, hz]
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds h)] with z hz
    exact (indicator_of_notMem (fun hm => not_le.2 hz (mem_closedBall.1 hm)) f).symm

/-- **The integer**: the integral of the pullback of the volume form over a fundamental domain is
an integer multiple of `π²`. -/
theorem exists_int_setIntegral (hu : IsUnfolding Γ U) (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ)
    (hF : IsFundamentalDomain Γ F volume) (hK : IsCompact K) :
    ∃ k : ℤ, ∫ p in F, hyperbolicDensity (sphereDensity u) p = k * π ^ 2 := by
  classical
  have := hu.countable
  obtain ⟨v, hv, hreg⟩ := exists_regular_pole
    (u := u) (hs.contDiffOn.differentiableOn two_ne_zero)
  obtain ⟨R, r, a, ha0, ha1, hdisj, hout, hbd, hsheet⟩ := hs.exists_sheets hu hK hv hreg
  choose! σ hσ hinj hside hcap using hsheet
  obtain ⟨h, hh, hodd, hB⟩ := exists_sphereBracket_eq_one ha0 ha1
  rw [hs.setIntegral_eq_cutoff hu hor hF hK hh hodd hv]
  set f := fun q : UpperHalfSpace =>
    (1 - sphereBracket h ⟪v, u (coords q)⟫) * hyperbolicDensity (sphereDensity u) q with hf
  have huc : Continuous fun q : UpperHalfSpace => u (coords q) :=
    hs.contDiffOn.continuousOn.comp_continuous continuous_coords fun q => q.t_pos
  have hfc : Continuous f := (continuous_const.sub ((continuous_sphereBracket hh).comp
    (continuous_const.inner huc))).mul hs.continuous_hyperbolicDensity
  have hfinv : ∀ (γ : Γ) q, f (γ • q) = f q := fun γ q => by
    have hsym := sphereBracket_neg hodd
    rcases hs.eq_or_eq_neg γ q with e | e <;>
      simp [hf, e, inner_neg_right, hsym, hs.hyperbolicDensity_smul hor]
  have hf0 : ∀ q, |⟪v, u (coords q)⟫| < a → f q = 0 := fun q hq => by simp [hf, hB _ hq.le]
  have hcont : ∀ p ∈ R, Continuous ((closedBall p r).indicator f) := fun p hp =>
    continuous_indicator_closedBall hfc fun q hq =>
      ((continuous_const.inner huc).abs.continuousAt.eventually
        (gt_mem_nhds (hbd p hp q hq))).mono fun z hz => hf0 z hz
  have hpt := eq_tsum_indicator hfinv hdisj fun q hq => by
    by_cases hdeep : ∀ γ : Γ, γ • q ∉ K
    · simp [hf, hyperbolicDensity, (hs.eq_zero_of_notMem hu hK hdeep h v).1]
    · push Not at hdeep
      obtain ⟨γ, hγ⟩ := hdeep
      rw [← hfinv γ]
      refine hf0 _ (hout _ hγ fun p hp δ => ?_)
      rw [← mul_smul]
      exact hq p hp _
  refine ⟨∑ p ∈ R, (SignType.sign (sphereDensity u (coords p)) : ℤ), ?_⟩
  calc ∫ q in F, f q = ∫ q, ∑ p ∈ R, (closedBall p r).indicator f q := by
        rw [← setIntegral_tsum_smul hF (continuous_finsetSum R hcont) (HasCompactSupport.intro
          (R.isCompact_biUnion fun p _ => isCompact_closedBall p r) fun q hq =>
            Finset.sum_eq_zero fun p hp => indicator_of_notMem
              (fun hm => hq (mem_iUnion₂.2 ⟨p, hp, hm⟩)) f)]
        simp only [← hpt]
    _ = ∑ p ∈ R, ∫ q, (closedBall p r).indicator f q := integral_finsetSum _ fun p _ =>
        ((hfc.continuousOn.integrableOn_compact (isCompact_closedBall p r)).integrable_indicator
          measurableSet_closedBall)
    _ = _ := by
        rw [Finset.sum_congr rfl fun p hp => hs.integral_sheet hv hh hodd ha0.le hB (hσ p hp)
          (hinj p hp) (hside p hp) (hcap p hp), ← Finset.sum_mul, Int.cast_sum]

end SphereMap

end VolumeConjecture.Expansion

end
