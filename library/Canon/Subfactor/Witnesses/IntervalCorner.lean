import Canon.Subfactor.Witnesses.IntervalSubfactor
import Canon.Lemmas.Subfactor.CornerIdentity

/-!
# A projection of the relative commutant of the interval subfactors

For `0 < t < 1`, the projection `p` of `[0, t)` lies in the factor of the partial translations of
the unit interval and commutes with the subfactor of `PartialTranslation.subalgN`: the
partial translations of `[0, t)`, each added to its copy in `[t, 1)`. The trace-preserving
conditional expectation `E` onto the subfactor cuts out the corner of `p`, with the constant
`t`.

## Main results

* `PartialTranslation.rep_proj_mem_commutant`: `p` commutes with the subfactor;
  `PartialTranslation.rep_proj_mul_self`, `PartialTranslation.inner_Ω_rep_proj`: it is an
  idempotent of trace `t`.
* `PartialTranslation.traceExpectation_mul_rep_proj_mul`: `E (y p) p = t p y p` for every `y` in
  the factor.
* `PartialTranslation.sum_mul_rep_proj_mul_star_mul`: for a finite Pimsner–Popa basis `b` of the
  factor for `E`, the sum `∑ i, b i * p * star (b i)` acts on the range of `p` as `1 / t`.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder

universe u

namespace PartialTranslation

variable {t : ℝ}

/-- The interval `[0, t)` is admissible in the unit interval. -/
theorem adm_proj (ht1 : t < 1) : Adm 1 0 t 0 := (adm_whole t).of_le ht1.le

/-- The projection of `[0, t)` is a right unit for the partial translations of `[0, t)`. -/
theorem elt_mul_proj (ht1 : t < 1) {c d s : ℝ} (h : Adm t c d s) :
    elt.{u} c d s * elt 0 t 0 = elt c d s := by
  rw [elt_mul (h.of_le ht1.le) (adm_proj ht1), zero_add, add_zero, max_eq_left h.2.2.1,
    min_eq_left h.2.2.2]

/-- The projection of `[0, t)` is a left unit for the partial translations of `[0, t)`. -/
theorem proj_mul_elt (ht1 : t < 1) {c d s : ℝ} (h : Adm t c d s) :
    elt.{u} 0 t 0 * elt c d s = elt c d s := by
  rw [elt_mul (adm_proj ht1) (h.of_le ht1.le), add_zero, add_zero, zero_add, max_eq_right h.1,
    min_eq_right h.2.1]

/-- A generator of the subalgebra times the projection of `[0, t)` is its part in `[0, t)`. -/
theorem eltN_mul_proj (ht0 : 0 < t) (ht1 : t < 1) {c d s : ℝ} (h : Adm t c d s) :
    eltN.{u} t c d s * elt 0 t 0 = elt c d s := by
  unfold eltN
  rw [add_mul, elt_mul_proj ht1 h, eltUp_mul_elt ht0 ht1 h (adm_whole t), add_zero]

/-- The projection of `[0, t)` times a generator of the subalgebra is its part in `[0, t)`. -/
theorem proj_mul_eltN (ht0 : 0 < t) (ht1 : t < 1) {c d s : ℝ} (h : Adm t c d s) :
    elt.{u} 0 t 0 * eltN t c d s = elt c d s := by
  unfold eltN
  rw [mul_add, proj_mul_elt ht1 h, elt_mul_eltUp ht0 ht1 (adm_whole t) h, add_zero]

/-- The projection of `[0, t)` commutes with the subalgebra. -/
theorem mul_proj_comm (ht0 : 0 < t) (ht1 : t < 1) {x : intervalData.{u}.alg}
    (hx : x ∈ subalgN t ht0 ht1) : x * elt 0 t 0 = elt 0 t 0 * x := by
  refine subalgN_induction ht0 ht1 (p := fun x => x * elt 0 t 0 = elt 0 t 0 * x) ?_
    (fun c d s h => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) hx
  · rw [one_mul, mul_one]
  · rw [eltN_mul_proj ht0 ht1 h, proj_mul_eltN ht0 ht1 h]
  · rw [add_mul, mul_add, hx, hy]
  · rw [smul_mul_assoc, mul_smul_comm, hx]

/-- The projection of `[0, t)` lies in the commutant of the von Neumann algebra of the
subalgebra. -/
theorem rep_proj_mem_commutant (ht0 : 0 < t) (ht1 : t < 1) :
    intervalData.{u}.rep (elt 0 t 0) ∈
      (intervalData.{u}.subAlg (subalgN t ht0 ht1)).commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro g hg
  refine (VonNeumannAlgebra.mem_bicommutant_iff.mp hg _ (fun a ha => ?_)).symm
  obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.mp ha
  rw [TracialData.repHom_apply, ← TracialData.rep_mul, ← TracialData.rep_mul,
    mul_proj_comm ht0 ht1 hx]

/-- The traces against the subalgebra of a partial translation of the unit interval cut down to
the source `[0, t)`: they are those of `t` times the generator attached to its part in
`[0, t)`. -/
theorem tr_smul_eltN_mul (ht0 : 0 < t) (ht1 : t < 1) {α β σ : ℝ} (h : Adm 1 α β σ)
    {b : intervalData.{u}.alg} (hb : b ∈ subalgN t ht0 ht1) :
    intervalData.{u}.tr (((t : ℂ) • eltN t (max α σ) (min (min β (t + σ)) t) σ) * b) =
      intervalData.{u}.tr (elt α β σ * elt 0 t 0 * b) := by
  have hmul : elt.{u} α β σ * elt 0 t 0 = elt (max α σ) (min β (t + σ)) σ := by
    rw [elt_mul h (adm_proj ht1), zero_add, add_zero]
  have hA1 : Adm 1 (max α σ) (min β (t + σ)) σ := by
    have h1 := h.mul (adm_proj ht1)
    rwa [zero_add, add_zero] at h1
  have hℓ : Adm t (max α σ) (min (min β (t + σ)) t) σ :=
    ⟨le_max_of_le_left h.1, min_le_right _ _, le_max_right _ _,
      (min_le_left _ _).trans (min_le_right _ _)⟩
  have ht : ((t : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ ht0.ne', Complex.ofReal_one]
  rw [hmul]
  refine subalgN_induction ht0 ht1
    (p := fun b => intervalData.{u}.tr
      (((t : ℂ) • eltN t (max α σ) (min (min β (t + σ)) t) σ) * b) =
      intervalData.{u}.tr (elt (max α σ) (min β (t + σ)) σ * b))
    ?_ (fun c d s' hcd => ?_) (fun x y hx hy => ?_) (fun k x hx => ?_) hb
  · rw [mul_one, mul_one, map_smul, smul_eq_mul, tr_eltN ht0 ht1 hℓ, ← mul_assoc, ht, one_mul,
      tr_elt (hℓ.of_le ht1.le), tr_elt hA1]
    by_cases hs : σ = 0
    · rw [if_pos hs, if_pos hs, min_eq_left ((min_le_right β (t + σ)).trans (by linarith))]
    · rw [if_neg hs, if_neg hs]
  · rw [smul_mul_assoc, map_smul, smul_eq_mul,
      (isIntervalSystem_eltN ht0 ht1).mul _ _ _ _ _ _ hℓ hcd, tr_eltN ht0 ht1 (hℓ.mul hcd),
      ← mul_assoc, ht, one_mul]
    have hz : elt.{u} (max α σ) (min β (t + σ)) σ * eltUp t c d s' = 0 := by
      have hc := (ratio_pos ht0 ht1).le
      unfold eltUp
      rw [elt_mul hA1 (hcd.up ht0 ht1)]
      refine isIntervalSystem_elt.eq_zero _ _ _ (hA1.mul (hcd.up ht0 ht1)) ?_
      have e1 := mul_nonneg hc hcd.1
      exact (min_le_left _ _).trans ((min_le_right _ _).trans
        (le_trans (by linarith) (le_max_right _ _)))
    have hsplit : elt.{u} (max α σ) (min β (t + σ)) σ * eltN t c d s' =
        elt (max (max α σ) (c + σ)) (min (min β (t + σ)) (d + σ)) (σ + s') := by
      unfold eltN
      rw [mul_add, hz, add_zero, elt_mul hA1 (hcd.of_le ht1.le)]
    rw [hsplit, tr_elt ((hℓ.mul hcd).of_le ht1.le), tr_elt (hA1.mul (hcd.of_le ht1.le))]
    by_cases hs : σ + s' = 0
    · rw [if_pos hs, if_pos hs]
      have hd : d + σ ≤ t := by linarith [hcd.2.2.2]
      rw [min_assoc (min β (t + σ)) t (d + σ), min_eq_right hd]
    · rw [if_neg hs, if_neg hs]
  · rw [mul_add, mul_add, map_add, map_add, hx, hy]
  · rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, hx]

/-- The trace-preserving conditional expectation onto the von Neumann algebra of the subalgebra
sends a partial translation of the unit interval cut down to the source `[0, t)` to `t` times the
generator attached to its part in `[0, t)`. -/
theorem traceExpectation_rep_elt_mul_proj (ht0 : 0 < t) (ht1 : t < 1) {α β σ : ℝ}
    (h : Adm 1 α β σ) :
    VonNeumannAlgebra.traceExpectation (intervalData.{u}.subAlg (subalgN t ht0 ht1))
        (fun x => ⟪intervalData.{u}.Ω, x intervalData.{u}.Ω⟫_ℂ)
        (intervalData.{u}.rep (elt α β σ * elt 0 t 0)) =
      intervalData.{u}.rep ((t : ℂ) • eltN t (max α σ) (min (min β (t + σ)) t) σ) := by
  have hℓ : Adm t (max α σ) (min (min β (t + σ)) t) σ :=
    ⟨le_max_of_le_left h.1, min_le_right _ _, le_max_right _ _,
      (min_le_left _ _).trans (min_le_right _ _)⟩
  refine TracialData.traceExpectation_eq_of_forall_mem (intervalData.rep_mem_vnAlg _)
    (TracialData.rep_mem_subAlg ((subalgN t ht0 ht1).smul_mem (eltN_mem_subalgN ht0 ht1 hℓ) _))
    (fun b hb => ?_)
  rw [← TracialData.rep_mul, ← TracialData.rep_mul, TracialData.inner_Ω_rep,
    TracialData.inner_Ω_rep]
  exact tr_smul_eltN_mul ht0 ht1 h hb

/-- The corner identity on the partial translations of the unit interval: for the projection
`p` of `[0, t)` and the trace-preserving conditional expectation `E` onto the subalgebra,
`E (a p) p = t p a p`. -/
theorem traceExpectation_rep_elt_mul_proj_mul (ht0 : 0 < t) (ht1 : t < 1) {α β σ : ℝ}
    (h : Adm 1 α β σ) :
    VonNeumannAlgebra.traceExpectation (intervalData.{u}.subAlg (subalgN t ht0 ht1))
        (fun x => ⟪intervalData.{u}.Ω, x intervalData.{u}.Ω⟫_ℂ)
        (intervalData.{u}.rep (elt α β σ) * intervalData.{u}.rep (elt 0 t 0)) *
        intervalData.{u}.rep (elt 0 t 0) =
      (t : ℂ) • (intervalData.{u}.rep (elt 0 t 0) * intervalData.{u}.rep (elt α β σ) *
        intervalData.{u}.rep (elt 0 t 0)) := by
  have hℓ : Adm t (max α σ) (min (min β (t + σ)) t) σ :=
    ⟨le_max_of_le_left h.1, min_le_right _ _, le_max_right _ _,
      (min_le_left _ _).trans (min_le_right _ _)⟩
  have hA1 : Adm 1 (max α σ) (min β (t + σ)) σ := by
    have h1 := h.mul (adm_proj ht1)
    rwa [zero_add, add_zero] at h1
  rw [← intervalData.rep_mul (elt α β σ) (elt 0 t 0), traceExpectation_rep_elt_mul_proj ht0 ht1 h,
    ← intervalData.rep_mul, ← intervalData.rep_mul (elt 0 t 0) (elt α β σ),
    ← intervalData.rep_mul, ← intervalData.rep_smul]
  congr 1
  rw [smul_mul_assoc, eltN_mul_proj ht0 ht1 hℓ, mul_assoc, elt_mul h (adm_proj ht1), zero_add,
    add_zero, elt_mul (adm_proj ht1) hA1, add_zero, add_zero, zero_add,
    max_eq_right (le_max_of_le_left h.1), min_comm t]

/-- The corner identity on the algebra of the unit interval. -/
theorem traceExpectation_rep_mul_proj_mul (ht0 : 0 < t) (ht1 : t < 1)
    (a : intervalData.{u}.alg) :
    VonNeumannAlgebra.traceExpectation (intervalData.{u}.subAlg (subalgN t ht0 ht1))
        (fun x => ⟪intervalData.{u}.Ω, x intervalData.{u}.Ω⟫_ℂ)
        (intervalData.{u}.rep a * intervalData.{u}.rep (elt 0 t 0)) *
        intervalData.{u}.rep (elt 0 t 0) =
      (t : ℂ) • (intervalData.{u}.rep (elt 0 t 0) * intervalData.{u}.rep a *
        intervalData.{u}.rep (elt 0 t 0)) := by
  have hNV := TracialData.subAlg_le_vnAlg (D := intervalData.{u}) (subalgN t ht0 ht1)
  have hE := intervalData.{u}.isTrace_vnAlg.isExpectation_traceExpectation hNV
  have hm : ∀ x : intervalData.{u}.alg,
      intervalData.{u}.rep x * intervalData.{u}.rep (elt 0 t 0) ∈ intervalData.{u}.vnAlg :=
    fun x => mul_mem (intervalData.rep_mem_vnAlg _) (intervalData.rep_mem_vnAlg _)
  induction a using alg_induction with
  | h1 =>
    rw [← rep_unit]
    exact traceExpectation_rep_elt_mul_proj_mul ht0 ht1 adm_unit
  | hpt α β σ h => exact traceExpectation_rep_elt_mul_proj_mul ht0 ht1 h
  | hadd x y hx hy =>
    rw [intervalData.rep_add, add_mul, hE.map_add (hm x) (hm y), add_mul, hx, hy, mul_add,
      add_mul, smul_add]
  | hsmul k x hx =>
    rw [intervalData.rep_smul, smul_mul_assoc, hE.map_smul k (hm x), smul_mul_assoc, hx,
      mul_smul_comm, smul_mul_assoc, smul_comm]

/-- **The corner identity.** For the projection `p` of `[0, t)` and the trace-preserving
conditional expectation `E` of the factor of the unit interval onto the subfactor,
`E (y p) p = t p y p` for every `y` in the factor. -/
theorem traceExpectation_mul_rep_proj_mul (ht0 : 0 < t) (ht1 : t < 1)
    {y : intervalData.{u}.Space →L[ℂ] intervalData.{u}.Space}
    (hy : y ∈ intervalData.{u}.subAlg ⊤) :
    VonNeumannAlgebra.traceExpectation (intervalData.{u}.subAlg (subalgN t ht0 ht1))
        (fun x => ⟪intervalData.{u}.Ω, x intervalData.{u}.Ω⟫_ℂ)
        (y * intervalData.{u}.rep (elt 0 t 0)) * intervalData.{u}.rep (elt 0 t 0) =
      (t : ℂ) • (intervalData.{u}.rep (elt 0 t 0) * y * intervalData.{u}.rep (elt 0 t 0)) :=
  TracialData.traceExpectation_mul_mul_eq_smul_of_forall_mem (elt 0 t 0) (t : ℂ)
    (fun a _ => traceExpectation_rep_mul_proj_mul ht0 ht1 a) hy

/-- The projection of `[0, t)` is an idempotent. -/
theorem rep_proj_mul_self (ht1 : t < 1) :
    intervalData.{u}.rep (elt 0 t 0) * intervalData.{u}.rep (elt 0 t 0) =
      intervalData.{u}.rep (elt 0 t 0) := by
  rw [← intervalData.rep_mul, elt_mul_proj ht1 (adm_whole t)]

/-- The trace of the projection of `[0, t)` is `t`. -/
theorem inner_Ω_rep_proj (ht0 : 0 < t) (ht1 : t < 1) :
    ⟪intervalData.{u}.Ω, intervalData.{u}.rep (elt 0 t 0) intervalData.{u}.Ω⟫_ℂ = (t : ℂ) := by
  rw [TracialData.inner_Ω_rep, tr_elt (adm_proj ht1), if_pos rfl, sub_zero, max_eq_left ht0.le]

/-- **The sum over a basis at the projection.** For a finite Pimsner–Popa basis `b` of the factor
of the unit interval for the trace-preserving conditional expectation onto the subfactor and the
projection `p` of `[0, t)`, the sum `∑ i, b i * p * star (b i)` acts on the range of `p` as
`1 / t`. -/
theorem sum_mul_rep_proj_mul_star_mul (ht0 : 0 < t) (ht1 : t < 1) {ι : Type*} [Fintype ι]
    {b : ι → intervalData.{u}.Space →L[ℂ] intervalData.{u}.Space}
    (hb : Subfactor.IsQuasiBasis (intervalData.{u}.subAlg ⊤)
      (VonNeumannAlgebra.traceExpectation (intervalData.{u}.subAlg (subalgN t ht0 ht1))
        (fun x => ⟪intervalData.{u}.Ω, x intervalData.{u}.Ω⟫_ℂ)) b) :
    (∑ i, b i * intervalData.{u}.rep (elt 0 t 0) * star (b i)) *
        intervalData.{u}.rep (elt 0 t 0) =
      (t : ℂ)⁻¹ • intervalData.{u}.rep (elt 0 t 0) :=
  hb.sum_mul_mul_star_mul_of_corner (TracialData.rep_mem_subAlg trivial) (rep_proj_mul_self ht1)
    (Complex.ofReal_ne_zero.mpr ht0.ne')
    (fun _ hy => traceExpectation_mul_rep_proj_mul ht0 ht1 hy)

end PartialTranslation
