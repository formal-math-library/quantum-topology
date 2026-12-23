import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Size
import Canon.TangleGeneral.Higher.Proofs.Cap.Unmarked
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Minima above a paraboloid are points of the first step

If near a point of a member the height is at least the height there plus a positive multiple of
the square of a linear map which is injective on the vertical space, then in every chart the
Hessian of the height at the point is positive, so that every mark has data of the first step.

## Main results

* `TangleGeneral.Higher.hasFrameData_filtration_one_of_quadratic`: such points lie in the first
  step for every mark.
-/

open Set Filter Canon.Bordism HigherBord CobordismGeneral
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

/-- A function of one variable which grows at least like the square of a function with a simple
zero has a positive second derivative at the zero. -/
theorem deriv_deriv_pos_of_sq_le {h w : ℝ → ℝ} {a κ : ℝ} (hh : ContDiffAt ℝ 2 h 0)
    (hw : HasDerivAt w a 0) (hw0 : w 0 = 0) (ha : a ≠ 0) (hκ : 0 < κ)
    (hle : ∀ᶠ t in 𝓝 0, h 0 + κ * w t ^ 2 ≤ h t) (hd : deriv h 0 = 0) :
    0 < deriv (deriv h) 0 := by
  by_contra hneg
  push Not at hneg
  let δ : ℝ := κ * a ^ 2 / 8
  have hδ : 0 < δ := by positivity
  have hh1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h t :=
    (hh.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hdd : deriv (fun t ↦ h t - δ * t ^ 2) =ᶠ[𝓝 0] fun t ↦ deriv h t - δ * (2 * t) :=
    hh1.mono fun t ht ↦ by
      simpa using (ht.hasDerivAt.fun_sub ((hasDerivAt_pow 2 t).const_mul δ)).deriv
  have hd2 : DifferentiableAt ℝ (deriv h) 0 :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const 1)
  have hmax : IsLocalMax (fun t ↦ h t - δ * t ^ 2) 0 := by
    refine isLocalMax_of_deriv_deriv_neg ?_ ?_ (hh.continuousAt.sub (by fun_prop))
    · rw [hdd.deriv_eq,
        (hd2.hasDerivAt.fun_sub
          ((HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' (0 : ℝ))).const_mul δ)).deriv]
      linarith
    · rw [hdd.eq_of_nhds, hd]
      simp
  have hlin : ∀ᶠ t in 𝓝 (0 : ℝ), |a| / 2 * |t| ≤ |w t| := by
    have hb := (hasDerivAt_iff_isLittleO.1 hw).def (half_pos (abs_pos.2 ha))
    refine hb.mono fun t ht ↦ ?_
    simp only [hw0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at ht
    have := abs_sub_abs_le_abs_sub (t * a) (w t)
    rw [abs_sub_comm, abs_mul] at this
    linarith
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), h t - δ * t ^ 2 ≤ h 0 - δ * (0 : ℝ) ^ 2 :=
    nhdsWithin_le_nhds hmax
  obtain ⟨t, ht, ht0, htw, hth⟩ := (hev.and (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (hlin.and hle)))).exists
  have htw2 : (|a| / 2 * |t|) ^ 2 ≤ |w t| ^ 2 := pow_le_pow_left₀ (by positivity) htw 2
  rw [mul_pow, div_pow, sq_abs, sq_abs, sq_abs] at htw2
  have ht2 : 0 < δ * t ^ 2 := mul_pos hδ (sq_pos_of_ne_zero ht0)
  have := mul_le_mul_of_nonneg_left htw2 hκ.le
  norm_num [δ] at ht ht2 this
  nlinarith

/-- The first two derivatives of a function along a line through zero are the first two
differentials at zero on the direction. -/
theorem deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (u : E) :
    deriv (fun t : ℝ ↦ g (t • u)) 0 = fderiv ℝ g 0 u ∧
      deriv (deriv fun t : ℝ ↦ g (t • u)) 0 = fderiv ℝ (fun ξ ↦ fderiv ℝ g ξ u) 0 u := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (t • u) :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ u)).eventually
      ((hg.eventually (by simp)).mono fun ξ hξ ↦ hξ.differentiableAt (by simp))
  have h₁ : deriv (fun t : ℝ ↦ g (t • u)) =ᶠ[𝓝 0] fun t ↦ fderiv ℝ g (t • u) u :=
    hev.mono fun t ht ↦ HasDerivAt.deriv (f := fun t : ℝ ↦ g (t • u))
      (ht.hasFDerivAt.comp_hasDerivAt t (f := fun t : ℝ ↦ t • u)
        (by simpa using (hasDerivAt_id t).smul_const u))
  refine ⟨h₁.eq_of_nhds.trans (by simp), h₁.deriv_eq.trans ?_⟩
  have h₂ : HasFDerivAt (fun ξ ↦ fderiv ℝ g ξ u) (fderiv ℝ (fun ξ ↦ fderiv ℝ g ξ u) 0)
      ((fun t : ℝ ↦ t • u) 0) := by
    simp only [zero_smul]
    exact (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const u)).hasFDerivAt
  exact (h₂.comp_hasDerivAt 0 hline).deriv

variable {k n l N : ℕ}

/-- **A point above a paraboloid lies in the first step** for every mark. -/
theorem hasFrameData_filtration_one_of_quadratic
    (M : Set (Total 0 (k + (n + 1)) l)) {c : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin N → ℝ))
    (hA : ∀ v ∈ verticalSpace M ((0 : Fin 0 → ℝ), c, s), A v.2 = 0 → v = 0) {κ : ℝ} (hκ : 0 < κ)
    (hle : ∀ᶠ y in 𝓝 c, ((0 : Fin 0 → ℝ), y, s) ∈ M →
      c (Fin.last (k + n)) + κ * sqLength (A (y - c)) ≤ y (Fin.last (k + n))) (w : Mark k n) :
    HasFrameData (CriticalData.IsInFiltration 1)
      {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ M} ((0 : ℕ → ℝ), c) w := by
  intro f hf C hC hcrit
  rw [CriticalData.isInFiltration_succ]
  refine Or.inl ⟨0, le_rfl, (isMorse_zero_iff _ (fun v ↦ (hessian_criticalData_zero C _ v).1)
    fun v ↦ (hessian_criticalData_zero C _ v).2).2 fun u hu ↦ ?_⟩
  obtain ⟨hpos, hdpos⟩ := hasFDerivAt_position (k := k) hC
  let D : Fin (k + (n + 1)) → ℝ := ∑ i, u i • coordVector (k := k) (f i)
  have hline : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hγ : HasDerivAt (fun t : ℝ ↦ coordVector (k := k) (C (t • u))) D 0 :=
    (hdpos.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ u).symm).congr_deriv (by simp [D])
  have hmem : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace M ((0 : Fin 0 → ℝ), c, s) :=
    fun i ↦ coordVector_mem_verticalSpace (x := ((0 : Fin 0 → ℝ), c, s)) (fun e he ↦ he) hC i
  have hAD : A D ≠ 0 := fun h0 ↦ hu <| by
    have hD : ((0 : Fin 0 → ℝ), D) ∈ verticalSpace M ((0 : Fin 0 → ℝ), c, s) := by
      have := Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) ↦
        Submodule.smul_mem _ (u i) (hmem i)
      convert this using 1
      exact Prod.ext (Subsingleton.elim _ _) (by simp [D, Prod.snd_sum])
    have hD0 : D = 0 := congrArg Prod.snd (hA _ hD h0)
    refine funext fun i ↦ Fintype.linearIndependent_iff.1 hf.linearIndependent u ?_ i
    rw [show (0 : Canon.Bordism.Ambient (n + 1)) = framePoint k n (0, (0 : Fin _ → ℝ)) from
      (map_zero _).symm, ← hD0, ← sum_smul_framePoint]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [framePoint_coordVector (hf.eq_zero j)]
  obtain ⟨i, hi⟩ : ∃ i, A D i ≠ 0 := Function.ne_iff.1 hAD
  have hc0 : coordVector (k := k) (C 0) = c := by simp [hC.apply_zero, coordVector]
  have hwd : HasDerivAt (fun t : ℝ ↦ A (coordVector (k := k) (C (t • u)) - c) i) (A D i) 0 :=
    hasDerivAt_pi.1 (A.hasFDerivAt.comp_hasDerivAt 0 (hγ.sub_const c)) i
  let g : (Fin (n + 1) → ℝ) → ℝ := fun ξ ↦ (C ξ).2 (Fin.last n)
  have hg : ContDiffAt ℝ 2 g 0 :=
    (contDiffAt_pi.1 hC.contDiffAt_snd (Fin.last n)).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨hd1, hd2⟩ := deriv_line hg u
  have hlast : ∀ᶠ t in 𝓝 (0 : ℝ), g ((0 : ℝ) • u) +
      κ * (A (coordVector (k := k) (C (t • u)) - c) i) ^ 2 ≤ g (t • u) := by
    have htend : Tendsto (fun t : ℝ ↦ coordVector (k := k) (C (t • u))) (𝓝 0) (𝓝 c) := by
      have := hγ.continuousAt.tendsto
      rwa [zero_smul, hc0] at this
    have hzero : Tendsto (fun t : ℝ ↦ t • u) (𝓝 0) (𝓝 0) := by
      simpa using hline.continuousAt.tendsto
    filter_upwards [htend.eventually hle, hzero.eventually hC.eventually_mem] with t hty hmemt
    obtain ⟨e, ⟨he0, heM⟩, hec⟩ := hmemt
    have hy : coordVector (k := k) (C (t • u)) = e.2 := by simp [← hec, coordVector]
    rw [hy] at hty ⊢
    have := hty heM
    have hsq := mul_le_mul_of_nonneg_left (sq_le_sqLength (A (e.2 - c)) i) hκ.le
    have hg0 : g ((0 : ℝ) • u) = c (Fin.last (k + n)) := by
      show (C ((0 : ℝ) • u)).2 (Fin.last n) = _
      rw [zero_smul, hC.apply_zero]
      exact congrArg c Fin.natAdd_last
    have hgt : g (t • u) = e.2 (Fin.last (k + n)) := by
      show (C (t • u)).2 (Fin.last n) = _
      rw [← hec]
      exact congrArg e.2 Fin.natAdd_last
    linarith
  have hgl : ContDiffAt ℝ 2 (fun t : ℝ ↦ g (t • u)) 0 :=
    ContDiffAt.comp (0 : ℝ) (g := g) (f := fun t : ℝ ↦ t • u)
      (by simpa using hg) (contDiffAt_id.smul contDiffAt_const)
  have key := deriv_deriv_pos_of_sq_le hgl hwd (by simp [hc0]) hi hκ hlast
    (hd1.trans (DFunLike.congr_fun hcrit u))
  rw [hd2] at key
  exact key

end TangleGeneral.Higher
