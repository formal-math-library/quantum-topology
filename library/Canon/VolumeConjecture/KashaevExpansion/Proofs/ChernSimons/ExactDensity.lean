/-
Stokes' theorem for invariant 2-forms on hyperbolic space.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Codifferential
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Periodize
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Covariance
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Exact invariant densities

For a group of orientation preserving isometries with a fundamental domain, the differential of an
invariant 2-form that vanishes off the translates of a compact set has integral zero over the
domain: a partition of unity for the group unfolds the integral to the whole space, where it is
the integral of a derivative.

## Main results

* `VolumeConjecture.Expansion.hyperbolicDensity_wedgeValue_smul`
* `VolumeConjecture.Expansion.setIntegral_extDeriv_eq_zero`
-/

noncomputable section

open MeasureTheory Set Filter Topology ContinuousAlternatingMap

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsUnfolding tangentBasis pairKernel kernelBox
  contDiff_pairKernel pairKernel_eq_zero_of_notMem pairKernel_nonneg pairKernel_self
  isCompact_kernelBox kernelBox_subset contDiffAt_coordinateMap integral_fderiv_eq_zero
  contDiff_of_eq_zero isCompact_preimage_coords)

/-- The half-space of the coordinates is open. -/
theorem isOpen_upperHalf : IsOpen {y : ℂ × ℝ | 0 < y.2} :=
  isOpen_lt continuous_const continuous_snd

/-- The coordinates map neighbourhoods to neighbourhoods. -/
theorem map_coords_nhds (p : UpperHalfSpace) : map coords (𝓝 p) = 𝓝 (coords p) :=
  isOpenEmbedding_coords.map_nhds_eq p

/-- The integral of the exterior derivative of a compactly supported 2-form vanishes. -/
theorem integral_extDeriv_eq_zero {ζ : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ} (hζ : ContDiff ℝ 1 ζ)
    (hc : HasCompactSupport ζ) : ∫ y, extDeriv ζ y tangentBasis = 0 := by
  have := SpineCalculus.InfinitesimalRigidity.isAddHaarMeasure_volume
  have hd : ∀ y, DifferentiableAt ℝ ζ y := fun y => hζ.differentiable one_ne_zero y
  simp only [fun y => extDeriv_apply (hd y) tangentBasis]
  have hC : ∀ i : Fin 3, ContDiff ℝ 1 (fun y => ζ y (i.removeNth tangentBasis)) ∧
      HasCompactSupport (fun y => ζ y (i.removeNth tangentBasis)) := fun i =>
    ⟨(apply ℝ (ℂ × ℝ) ℂ (i.removeNth tangentBasis)).contDiff.comp hζ,
      hc.comp_left (g := fun f : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ => f (i.removeNth tangentBasis)) rfl⟩
  have hi : ∀ i : Fin 3, Integrable fun y =>
      fderiv ℝ (fun y => ζ y (i.removeNth tangentBasis)) y (tangentBasis i) := fun i =>
    (((hC i).1.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((hC i).2.fderiv_apply ℝ _)
  rw [integral_finsetSum _ fun i _ => ((hi i).smul ((-1 : ℤ) ^ (i : ℕ))).congr ?_]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have key : ∀ L : ℂ →L[ℝ] ℝ,
        L (∫ y, fderiv ℝ (fun y => ζ y (i.removeNth tangentBasis)) y (tangentBasis i)) = 0 := by
      intro L
      rw [← L.integral_comp_comm (hi i)]
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
        (integral_fderiv_eq_zero (L.contDiff.comp (hC i).1)
          ((hC i).2.comp_left (g := L) L.map_zero) (tangentBasis i))
      show _ = fderiv ℝ (L ∘ fun y => ζ y (i.removeNth tangentBasis)) y (tangentBasis i)
      rw [(L.hasFDerivAt.comp y ((hC i).1.differentiable one_ne_zero y).hasFDerivAt).fderiv]
      rfl
    have h0 := Complex.ext (key Complex.reCLM) (key Complex.imCLM) (w := (0 : ℂ))
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> simp [h, integral_neg, h0]
  · exact Eventually.of_forall fun y => rfl

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {U : Set UpperHalfSpace}

/-- Near a point only finitely many elements move a point into a given compact set. -/
theorem exists_finset_eventually_notMem (hu : IsUnfolding Γ U) {C : Set UpperHalfSpace}
    (hC : IsCompact C) (p : UpperHalfSpace) :
    ∃ s : Finset Γ, ∀ᶠ q in 𝓝 p, ∀ γ ∉ s, γ • q ∉ C := by
  refine ⟨(hu.finite_of_isCompact ((isCompact_closedBall p 1).union hC)).toFinset, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p one_pos] with q hq γ hγ hm
  exact hγ ((Set.Finite.mem_toFinset _).2 ⟨q, Or.inl hq, Or.inr hm⟩)

/-- Every compact set has a smooth function of compact support positive on it. -/
theorem exists_bump {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ (φ : ℂ × ℝ → ℝ) (C : Set (ℂ × ℝ)), ContDiff ℝ 1 φ ∧ IsCompact C ∧ C ⊆ {y | 0 < y.2} ∧
      (∀ y ∉ C, φ y = 0) ∧ (∀ y, 0 ≤ φ y) ∧ ∀ p ∈ K, 0 < φ (coords p) := by
  classical
  obtain ⟨s, -, hcov⟩ := hK.elim_nhds_subcover
    (fun o => {q | 0 < pairKernel (coords o) (coords q)}) fun o _ =>
    (isOpen_lt continuous_const ((contDiff_pairKernel o.t_pos).continuous.comp
      continuous_coords)).mem_nhds (show 0 < pairKernel (coords o) (coords o) by
        rw [pairKernel_self (show (0 : ℝ) < (coords o).2 from o.t_pos)]; exact one_pos)
  refine ⟨fun y => ∑ o ∈ s, pairKernel (coords o) y, ⋃ o ∈ s, kernelBox (coords o),
    (ContDiff.sum fun o _ => contDiff_pairKernel o.t_pos).of_le (by norm_num),
    s.isCompact_biUnion fun o _ => isCompact_kernelBox _,
    iUnion₂_subset fun o _ => kernelBox_subset o.t_pos,
    fun y hy => Finset.sum_eq_zero fun o ho => pairKernel_eq_zero_of_notMem fun hm =>
      hy (mem_iUnion₂.2 ⟨o, ho, hm⟩),
    fun y => Finset.sum_nonneg fun o _ => pairKernel_nonneg _ _, fun p hp => ?_⟩
  obtain ⟨o, ho, hop⟩ := mem_iUnion₂.1 (hcov hp)
  exact Finset.sum_pos' (fun o _ => pairKernel_nonneg _ _) ⟨o, ho, hop⟩

/-- The sum of the translates of a function. -/
def translateSum (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (φ : ℂ × ℝ → ℝ)
    (y : ℂ × ℝ) : ℝ :=
  ∑' γ : Γ, φ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)

/-- The sum of the translates at the coordinates of a point. -/
theorem translateSum_coords (φ : ℂ × ℝ → ℝ) (p : UpperHalfSpace) :
    translateSum Γ φ (coords p) = ∑' γ : Γ, φ (coords (γ • p)) :=
  tsum_congr fun _ => congrArg φ (coordinateMap_coords _ p)

/-- The sum of the translates is invariant under the group. -/
theorem translateSum_smul (φ : ℂ × ℝ → ℝ) (γ : Γ) (p : UpperHalfSpace) :
    translateSum Γ φ (coords (γ • p)) = translateSum Γ φ (coords p) := by
  rw [translateSum_coords, translateSum_coords, ← (Equiv.mulRight γ).tsum_eq
    fun δ : Γ => φ (coords (δ • p))]
  simp [mul_smul]

variable {φ : ℂ × ℝ → ℝ} {C : Set (ℂ × ℝ)}

/-- Near a point the sum of the translates is a finite sum. -/
theorem exists_translateSum_eq_sum (hu : IsUnfolding Γ U) (hC : IsCompact C)
    (hCU : C ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ C, φ y = 0) (p : UpperHalfSpace) :
    ∃ s : Finset Γ,
      (translateSum Γ φ =ᶠ[𝓝 (coords p)] fun y =>
        ∑ γ ∈ s, φ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) ∧
      ∀ γ ∉ s, (fun y => φ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y))
        =ᶠ[𝓝 (coords p)] 0 := by
  obtain ⟨s, hs⟩ := exists_finset_eventually_notMem hu (isCompact_preimage_coords hC hCU) p
  have hs' : ∀ᶠ y in 𝓝 (coords p), ∀ γ ∉ s,
      φ (coordinateMap ((γ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y) = 0 := by
    rw [← map_coords_nhds, eventually_map]
    filter_upwards [hs] with q hq γ hγ
    rw [coordinateMap_coords]
    exact h0 _ (hq γ hγ)
  exact ⟨s, hs'.mono fun y hy => tsum_eq_sum hy, fun γ hγ => hs'.mono fun y hy => hy γ hγ⟩

/-- The sum of the translates of a function of class one with compact support is of class one. -/
theorem contDiffAt_translateSum (hu : IsUnfolding Γ U) (hφ : ContDiff ℝ 1 φ) (hC : IsCompact C)
    (hCU : C ⊆ {y | 0 < y.2}) (h0 : ∀ y ∉ C, φ y = 0) (p : UpperHalfSpace) :
    ContDiffAt ℝ 1 (translateSum Γ φ) (coords p) := by
  obtain ⟨s, hs, -⟩ := exists_translateSum_eq_sum hu hC hCU h0 p
  refine (ContDiffAt.sum fun γ _ => ?_).congr_of_eventuallyEq hs
  exact hφ.contDiffAt.comp _ ((contDiffAt_coordinateMap _ p.t_pos).of_le (by norm_num))

/-- The pullback of the form by every element of the group is the form. -/
def IsInvariantForm {n : ℕ} (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin n]→L[ℝ] ℂ) : Prop :=
  ∀ (γ : Γ) (p : UpperHalfSpace), (η (coords (γ • p))).compContinuousLinearMap
    (fderiv ℝ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)) (coords p)) = η (coords p)

variable {η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ}

/-- The differential of an invariant form is an invariant form. -/
theorem IsInvariantForm.extDeriv {n : ℕ} {η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin n]→L[ℝ] ℂ}
    (hη : IsInvariantForm Γ η) (hd : ContDiffOn ℝ 1 η {y | 0 < y.2}) :
    IsInvariantForm Γ (_root_.extDeriv η) := by
  intro γ p
  set f : UpperHalfSpace ≃ᵢ UpperHalfSpace := γ.1
  have hev : (fun y => (η (coordinateMap f y)).compContinuousLinearMap
      (fderiv ℝ (coordinateMap f) y)) =ᶠ[𝓝 (coords p)] η := by
    rw [EventuallyEq, ← map_coords_nhds, eventually_map]
    exact Eventually.of_forall fun q => by rw [coordinateMap_coords]; exact hη γ q
  have hx : DifferentiableAt ℝ η (coordinateMap f (coords p)) := by
    rw [coordinateMap_coords]
    exact (hd.contDiffAt (isOpen_upperHalf.mem_nhds (f p).t_pos)).differentiableAt one_ne_zero
  have h := extDeriv_pullback hx (contDiffAt_coordinateMap f p.t_pos) (by simp)
  rw [hev.extDeriv_eq, coordinateMap_coords] at h
  exact h.symm

/-- The function of an invariant 3-form is invariant under orientation preserving isometries. -/
theorem IsInvariantForm.hyperbolicDensity_smul {ω : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ}
    (hω : IsInvariantForm Γ ω) (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (γ : Γ) (p : UpperHalfSpace) :
    hyperbolicDensity (fun y => ω y tangentBasis) (γ • p) =
      hyperbolicDensity (fun y => ω y tangentBasis) p := by
  obtain ⟨a, ha⟩ := hor γ γ.2
  have hsm : γ • p = moebius a p := by rw [ha]; rfl
  have ht : p.t ≠ 0 := p.t_pos.ne'
  simp only [hyperbolicDensity]
  conv_rhs => rw [← hω γ p]
  rw [hsm, compContinuousLinearMap_apply, ← ha]
  show _ = p.t ^ 3 • ω _ fun i => fderiv ℝ (coordinateMap (moebius a)) (coords p) (tangentBasis i)
  rw [apply_fderiv_moebius, smul_smul, ← mul_pow, mul_div_cancel₀ _ ht]

/-- The exterior product of a covector and an alternating 2-form. -/
def wedgeValue (l : ℂ × ℝ →L[ℝ] ℝ) (w : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) :
    (ℂ × ℝ) [⋀^Fin 3]→L[ℝ] ℂ :=
  alternatizeUncurryFin (l.smulRight w)

/-- The exterior product with a fixed 2-form is additive in the covector. -/
theorem wedgeValue_sum {ι : Type*} (s : Finset ι) (l : ι → ℂ × ℝ →L[ℝ] ℝ)
    (w : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) :
    wedgeValue (∑ i ∈ s, l i) w = ∑ i ∈ s, wedgeValue (l i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v; simp [wedgeValue, alternatizeUncurryFin_apply]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, wedgeValue, wedgeValue, wedgeValue,
      ← alternatizeUncurryFin_add]
    congr 1
    exact ContinuousLinearMap.ext fun v => by simp [add_smul]

/-- The exterior product of a derivative and a form, moved by a Möbius transformation. -/
theorem hyperbolicDensity_wedgeValue_moebius (a : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {ψ : ℂ × ℝ → ℝ} (p : UpperHalfSpace)
    (hψ : DifferentiableAt ℝ ψ (coords (moebius a p))) :
    hyperbolicDensity (fun y => wedgeValue (fderiv ℝ ψ y) (η y) tangentBasis) (moebius a p) =
      p.t ^ 3 • wedgeValue (fderiv ℝ (fun y => ψ (coordinateMap (moebius a) y)) (coords p))
        ((η (coords (moebius a p))).compContinuousLinearMap
          (fderiv ℝ (coordinateMap (moebius a)) (coords p))) tangentBasis := by
  have ht : p.t ≠ 0 := p.t_pos.ne'
  set D := fderiv ℝ (coordinateMap (moebius a)) (coords p) with hD
  have hc : fderiv ℝ (fun y => ψ (coordinateMap (moebius a) y)) (coords p) =
      (fderiv ℝ ψ (coords (moebius a p))).comp D := by
    rw [← coordinateMap_coords (moebius a) p] at hψ ⊢
    exact (hψ.hasFDerivAt.comp (coords p)
      (differentiableAt_coordinateMap (moebius a) p).hasFDerivAt).fderiv
  have hw : wedgeValue ((fderiv ℝ ψ (coords (moebius a p))).comp D)
      ((η (coords (moebius a p))).compContinuousLinearMap D) =
        (wedgeValue (fderiv ℝ ψ (coords (moebius a p))) (η (coords (moebius a p)))
          ).compContinuousLinearMap D := by
    ext v
    simp [wedgeValue, alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]
    rfl
  rw [hc, hw, compContinuousLinearMap_apply]
  show _ = p.t ^ 3 • wedgeValue _ _ fun i => D (tangentBasis i)
  rw [hD, apply_fderiv_moebius, smul_smul, ← mul_pow, mul_div_cancel₀ _ ht]
  rfl

/-- The exterior product of a derivative and an invariant form, moved by the group. -/
theorem hyperbolicDensity_wedgeValue_smul (hη : IsInvariantForm Γ η)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) {ψ : ℂ × ℝ → ℝ} (γ : Γ) (p : UpperHalfSpace)
    (hψ : DifferentiableAt ℝ ψ (coords (γ • p))) :
    hyperbolicDensity (fun y => wedgeValue (fderiv ℝ ψ y) (η y) tangentBasis) (γ • p) =
      p.t ^ 3 • wedgeValue
        (fderiv ℝ (fun y => ψ (coordinateMap (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) (coords p))
        (η (coords p)) tangentBasis := by
  obtain ⟨a, ha⟩ := hor γ γ.2
  have hsm : γ • p = moebius a p := by rw [ha]; rfl
  conv_rhs => rw [← hη γ p]
  rw [hsm] at hψ ⊢
  rw [← ha]
  exact hyperbolicDensity_wedgeValue_moebius a p hψ

variable {F : Set UpperHalfSpace}

/-- **Stokes' theorem**: the differential of an invariant 2-form that vanishes off the translates
of a compact set integrates to zero over a fundamental domain. -/
theorem setIntegral_extDeriv_eq_zero (hu : IsUnfolding Γ U)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (hF : IsFundamentalDomain Γ F volume)
    (hη : IsInvariantForm Γ η) (hd : ContDiffOn ℝ 1 η {y | 0 < y.2}) {K : Set UpperHalfSpace}
    (hK : IsCompact K) (hsupp : ∀ p, (∀ γ : Γ, γ • p ∉ K) → η (coords p) = 0) :
    ∫ p in F, hyperbolicDensity (fun y => extDeriv η y tangentBasis) p = 0 := by
  classical
  have := hu.countable
  obtain ⟨φ, C, hφ, hC, hCU, hφ0, hφnn, hφpos⟩ := exists_bump hK
  set P := translateSum Γ φ with hP
  have hPcont : Continuous fun p : UpperHalfSpace => P (coords p) :=
    continuous_iff_continuousAt.2 fun p =>
      (contDiffAt_translateSum hu hφ hC hCU hφ0 p).continuousAt.comp continuous_coords.continuousAt
  have hPle : ∀ p, φ (coords p) ≤ P (coords p) := fun p => by
    rw [hP, translateSum_coords]
    obtain ⟨s, hs⟩ := exists_finset_eventually_notMem hu (isCompact_preimage_coords hC hCU) p
    have hsum : Summable fun γ : Γ => φ (coords (γ • p)) :=
      summable_of_ne_finset_zero fun γ hγ => hφ0 _ (hs.self_of_nhds γ hγ)
    simpa using hsum.le_tsum (1 : Γ) fun γ _ => hφnn _
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ p ∈ K, c < P (coords p) := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hPcont.continuousOn
    have hp : 0 < P (coords p₀) := (hφpos p₀ hp₀).trans_le (hPle p₀)
    exact ⟨P (coords p₀) / 2, half_pos hp, fun p hp' =>
      lt_of_lt_of_le (half_lt_self hp) (hmin hp')⟩
  set k : ℝ → ℝ := fun s => Real.smoothTransition (2 * s / c - 1) / s with hk
  have hkcd : ContDiff ℝ 1 k := by
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    rcases lt_or_ge s (c / 2) with h | h
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with t ht
      simp only [hk]
      rw [Real.smoothTransition.zero_of_nonpos, zero_div]
      rw [sub_nonpos, div_le_one hc]
      linarith
    · exact (Real.smoothTransition.contDiffAt.comp s (by fun_prop)).div contDiffAt_id
        (by linarith : s ≠ 0)
  set ψ : ℂ × ℝ → ℝ := fun y => φ y * k (P y) with hψ
  have hψ0 : ∀ y ∉ C, ψ y = 0 := fun y hy => by simp [hψ, hφ0 y hy]
  obtain ⟨hψcd, -⟩ : ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ := by
    refine contDiff_of_eq_zero hC hCU (fun y hy => ?_) hψ0
    have hP' := contDiffAt_translateSum hu hφ hC hCU hφ0 (UpperHalfSpace.mk y.1 y.2 hy)
    exact (hφ.contDiffAt.mul (hkcd.contDiffAt.comp y hP')).contDiffWithinAt
  set Q := translateSum Γ ψ with hQ
  have hQone : ∀ p, c < P (coords p) → Q (coords p) = 1 := fun p hp => by
    rw [hQ, translateSum_coords]
    simp only [hψ, hP, translateSum_smul]
    rw [tsum_mul_right, ← translateSum_coords, ← hP, hk]
    simp only
    rw [Real.smoothTransition.one_of_one_le, mul_one_div_cancel (hc.trans hp).ne']
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith
  have hgood : ∀ p, (∀ᶠ q in 𝓝 p, η (coords q) = 0) ∨ ∀ᶠ q in 𝓝 p, Q (coords q) = 1 := by
    intro p
    rcases lt_or_ge c (P (coords p)) with h | h
    · exact Or.inr ((hPcont.continuousAt.eventually (lt_mem_nhds h)).mono hQone)
    · left
      have hlt : ∀ q, (∃ γ : Γ, γ • q ∈ K) → c < P (coords q) := fun q ⟨γ, hγ⟩ => by
        simpa [hP, translateSum_smul] using hcK _ hγ
      have hopen : ∀ᶠ q in 𝓝 p, P (coords q) < 2 * c :=
        hPcont.continuousAt.eventually (gt_mem_nhds (by linarith))
      obtain ⟨s, hs⟩ := exists_finset_eventually_notMem hu hK p
      have hout : ∀ᶠ q in 𝓝 p, ∀ γ ∈ s, γ • q ∉ K := by
        rw [Finset.eventually_all]
        intro γ _
        refine (γ.1.continuous.continuousAt (x := p)).eventually
          (hK.isClosed.isOpen_compl.mem_nhds fun hm => not_lt.2 h (hlt p ⟨γ, hm⟩))
      filter_upwards [hs, hout] with q hq hq'
      exact hsupp q fun γ => if hγ : γ ∈ s then hq' γ hγ else hq γ hγ
  set f := hyperbolicDensity fun y => extDeriv η y tangentBasis with hf
  set w := hyperbolicDensity fun y => wedgeValue (fderiv ℝ ψ y) (η y) tangentBasis with hw
  have hfinv := (hη.extDeriv hd).hyperbolicDensity_smul hor
  have hd' : ∀ p : UpperHalfSpace, DifferentiableAt ℝ η (coords p) := fun p =>
    (hd.contDiffAt (isOpen_upperHalf.mem_nhds p.t_pos)).differentiableAt one_ne_zero
  have hfc : Continuous f := by
    refine ((continuous_snd.comp continuous_coords).pow 3).smul ?_
    have h1 : ContinuousOn (fun y => extDeriv η y tangentBasis) {y | 0 < y.2} :=
      ((apply ℝ (ℂ × ℝ) ℂ tangentBasis).continuous.comp (alternatizeUncurryFinCLM ℝ _ _).continuous
        ).comp_continuousOn (hd.continuousOn_fderiv_of_isOpen isOpen_upperHalf le_rfl)
    exact h1.comp_continuous continuous_coords fun p => p.t_pos
  have hψc : HasCompactSupport fun p : UpperHalfSpace => ψ (coords p) :=
    HasCompactSupport.intro (isCompact_preimage_coords hC hCU) fun p hp => hψ0 _ hp
  have hwc : Continuous w ∧ HasCompactSupport w := by
    refine ⟨((continuous_snd.comp continuous_coords).pow 3).smul ?_,
      HasCompactSupport.intro (isCompact_preimage_coords hC hCU) fun p hp => ?_⟩
    · have hη' : ContinuousOn η {y | 0 < y.2} := hd.continuousOn
      have h1 : Continuous fun p : UpperHalfSpace =>
          (fderiv ℝ ψ (coords p)).smulRight (η (coords p)) :=
        ((ContinuousLinearMap.smulRightL ℝ (ℂ × ℝ)
          ((ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ)).continuous₂).comp₂
          ((hψcd.continuous_fderiv one_ne_zero).comp continuous_coords)
          (hη'.comp_continuous continuous_coords fun p => p.t_pos)
      exact ((apply ℝ (ℂ × ℝ) ℂ tangentBasis).continuous.comp
        (alternatizeUncurryFinCLM ℝ _ _).continuous).comp h1
    · have h0 : fderiv ℝ ψ (coords p) = 0 :=
        SpineCalculus.InfinitesimalRigidity.fderiv_eq_zero_of_notMem hC.isClosed hψ0 hp
      simp [hw, hyperbolicDensity, h0, wedgeValue, alternatizeUncurryFin_apply]
  have hpt : ∀ p, f p = ∑' γ : Γ, ψ (coords (γ • p)) • f (γ • p) := fun p => by
    simp_rw [show ∀ γ : Γ, f (γ • p) = f p from fun γ => hfinv γ p]
    rcases hgood p with h | h
    · have : f p = 0 := by
        have he : η =ᶠ[𝓝 (coords p)] fun _ => 0 := by
          rw [EventuallyEq, ← map_coords_nhds, eventually_map]; exact h
        simp [hf, hyperbolicDensity, extDeriv, he.fderiv_eq, alternatizeUncurryFin_apply]
      simp [this]
    · obtain ⟨s, hs⟩ := exists_finset_eventually_notMem hu (isCompact_preimage_coords hC hCU) p
      rw [(summable_of_ne_finset_zero (s := s) (f := fun γ : Γ => ψ (coords (γ • p))) fun γ hγ =>
          hψ0 _ (hs.self_of_nhds γ hγ)).tsum_smul_const,
        ← translateSum_coords, ← hQ, h.self_of_nhds, one_smul]
  have hzero : ∀ p, ∑' γ : Γ, w (γ • p) = 0 := fun p => by
    obtain ⟨s, hs, hs'⟩ := exists_translateSum_eq_sum hu hC hCU hψ0 p
    simp only [hw, hyperbolicDensity_wedgeValue_smul hη hor _ p (hψcd.differentiable one_ne_zero _)]
    rw [tsum_eq_sum (s := s) fun γ hγ => by
      rw [(hs' γ hγ).fderiv_eq]
      simp [wedgeValue, alternatizeUncurryFin_apply]]
    have hdiff : ∀ γ ∈ s, DifferentiableAt ℝ
        (fun y => ψ (coordinateMap ((γ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)) (coords p) :=
      fun γ _ => (hψcd.differentiable one_ne_zero _).comp (coords p)
        (differentiableAt_coordinateMap _ p)
    rw [← Finset.smul_sum, ← ContinuousAlternatingMap.sum_apply, ← wedgeValue_sum,
      ← fderiv_fun_sum hdiff, ← hs.fderiv_eq]
    rcases hgood p with h | h
    · simp [h.self_of_nhds, wedgeValue, alternatizeUncurryFin_apply]
    · have he : translateSum Γ ψ =ᶠ[𝓝 (coords p)] fun _ => (1 : ℝ) := by
        rw [EventuallyEq, ← map_coords_nhds, eventually_map]; exact h
      simp [he.fderiv_eq, wedgeValue, alternatizeUncurryFin_apply]
  set ζ := fun y => ψ y • η y with hζ
  obtain ⟨hζcd, hζc⟩ := contDiff_of_eq_zero hC hCU
    (h := ζ) (hψcd.contDiffOn.smul hd) fun y hy => by
      simp only [hζ, hψ0 y hy]
      exact zero_smul ℝ (η y)
  have hsplit : ∀ p, hyperbolicDensity (fun y => extDeriv ζ y tangentBasis) p =
      ψ (coords p) • f p + w p := fun p => by
    simp only [hyperbolicDensity, hf, hw, hζ, extDeriv, wedgeValue]
    rw [fderiv_fun_smul (hψcd.differentiable one_ne_zero _) (hd' p), alternatizeUncurryFin_add,
      alternatizeUncurryFin_smul, ContinuousAlternatingMap.add_apply, smul_add,
      ContinuousAlternatingMap.smul_apply, smul_comm]
  have hg : Continuous fun p => ψ (coords p) • f p :=
    (hψcd.continuous.comp continuous_coords).smul hfc
  have hgc : HasCompactSupport fun p => ψ (coords p) • f p := hψc.smul_right
  calc ∫ p in F, f p = ∫ p, ψ (coords p) • f p := by
        rw [← setIntegral_tsum_smul hF hg hgc]
        simp only [← hpt]
    _ = (∫ p, hyperbolicDensity (fun y => extDeriv ζ y tangentBasis) p) - ∫ p, w p := by
        simp only [hsplit]
        rw [integral_add (hg.integrable_of_hasCompactSupport hgc)
          (hwc.1.integrable_of_hasCompactSupport hwc.2), add_sub_cancel_right]
    _ = 0 := by
        rw [← setIntegral_tsum_smul hF hwc.1 hwc.2]
        simp only [hzero, integral_zero, sub_zero]
        rw [← setIntegral_univ, ← setIntegral_image_coords _ MeasurableSet.univ.nullMeasurableSet,
          image_univ, range_coords, setIntegral_eq_integral_of_forall_compl_eq_zero,
          integral_extDeriv_eq_zero hζcd hζc]
        intro y hy
        have h0 : fderiv ℝ ζ y = 0 := SpineCalculus.InfinitesimalRigidity.fderiv_eq_zero_of_notMem
          hC.isClosed (fun z hz => by simp only [hζ, hψ0 z hz]; exact zero_smul ℝ (η z))
          fun hm => hy (hCU hm)
        simp [extDeriv, h0, alternatizeUncurryFin_apply]

end VolumeConjecture.Expansion

end
