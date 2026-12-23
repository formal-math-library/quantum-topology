/-
Tests for quasi-periods of classical r-matrices.
-/
import Canon.Algebra.Lie.YangBaxter.Spectral.Sanity
import Canon.Lemmas.Lie.SpectralYangBaxter.Trigonometric
import Canon.Lemmas.Lie.Sl2VermaDual
import Canon.Published.Lie.QuasiPeriod

/-!
# Tests for `Canon.Published.Lie.QuasiPeriod`

* The quasi-periods of a nondegenerate solution for a simple Lie algebra are its poles.
* Yang's solution has no quasi-period but `0`; those of the trigonometric solution of `sl₂` are the
  multiples of `2 π i`, which is no period.
* Periods are quasi-periods, every number is one for a constant map, and the values on a closed
  discrete set play no role.
* For `exp u • (h ⊗ e)` of `sl₂` the group consists of the multiples of `π i`, for
  `exp u • (e ⊗ h)` of all complex numbers: the automorphism respects the bracket and acts on the
  first factor.
-/

namespace Published.Lie.QuasiPeriodSanity

open Filter LieAlgebra TensorProduct Set
open scoped Topology

section General

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The complement of a point is the complement of a closed discrete set. -/
theorem eventually_ne_codiscrete (a : ℂ) : ∀ᶠ u in codiscrete ℂ, u ≠ a :=
  mem_codiscrete.2 fun z => disjoint_principal_right.2 <| by
    rw [compl_compl]
    obtain rfl | hz := eq_or_ne z a
    · exact eventually_mem_nhdsWithin
    · exact (eventually_ne_nhds hz).filter_mono nhdsWithin_le_nhds

/-- What holds outside a closed discrete set holds at two different points. -/
theorem exists_ne_of_codiscrete {p : ℂ → Prop} (h : ∀ᶠ u in codiscrete ℂ, p u) :
    ∃ u v, u ≠ v ∧ p u ∧ p v := by
  have h' : ∀ {q : ℂ → Prop}, (∀ᶠ u in codiscrete ℂ, q u) → ∃ u, q u := fun {q} hq => by
    have := mem_codiscrete.1 hq 0
    rw [disjoint_principal_right, compl_compl] at this
    exact Eventually.exists this
  obtain ⟨u, hu⟩ := h' h
  obtain ⟨v, hv, hvu⟩ := h' (h.and (eventually_ne_codiscrete u))
  exact ⟨u, v, hvu.symm, hu, hv⟩

/-- A period is a quasi-period. -/
theorem mem_quasiPeriods_of_periodic {r : ℂ → g ⊗[ℂ] g} {w : ℂ} (h : Function.Periodic r w) :
    w ∈ quasiPeriods r :=
  ⟨LieEquiv.refl, Eventually.of_forall fun u =>
    (h u).trans (LinearMap.rTensor_id_apply g g (r u)).symm⟩

/-- Every complex number is a quasi-period of a constant map. -/
theorem quasiPeriods_const (t : g ⊗[ℂ] g) : quasiPeriods (fun _ : ℂ => t) = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_quasiPeriods_of_periodic fun _ => rfl

/-- Maps that agree outside a closed discrete set have the same quasi-periods. -/
theorem quasiPeriods_congr {r r' : ℂ → g ⊗[ℂ] g} (h : r =ᶠ[codiscrete ℂ] r') :
    quasiPeriods r = quasiPeriods r' := by
  have key : ∀ {s s' : ℂ → g ⊗[ℂ] g}, s =ᶠ[codiscrete ℂ] s' → quasiPeriods s ≤ quasiPeriods s' := by
    rintro s s' h w ⟨A, hA⟩
    refine ⟨A, ?_⟩
    filter_upwards [hA, h, (tendsto_add_right_codiscrete w).eventually h] with u h1 h2 h3
    rw [← h2, ← h3, h1]
  exact le_antisymm (key h) (key h.symm)

/-- The quasi-periods of a scalar function times a fixed tensor. -/
theorem mem_quasiPeriods_smul {f : ℂ → ℂ} {t : g ⊗[ℂ] g} {w : ℂ} :
    w ∈ quasiPeriods (fun u => f u • t) ↔ ∃ A : g ≃ₗ⁅ℂ⁆ g, ∀ᶠ u in codiscrete ℂ,
      f (u + w) • t = f u • LinearMap.rTensor g (A : g →ₗ[ℂ] g) t :=
  exists_congr fun A => eventually_congr (Eventually.of_forall fun u => by
    beta_reduce
    rw [map_smul])

/-- Yang's map `u⁻¹ • t` has no quasi-period but `0`. -/
theorem quasiPeriods_inv_smul {t : g ⊗[ℂ] g} (ht : t ≠ 0) :
    quasiPeriods (fun u : ℂ => u⁻¹ • t) = ⊥ := by
  refine eq_bot_iff.2 fun w hw => ?_
  obtain ⟨A, hA⟩ := mem_quasiPeriods_smul.1 hw
  obtain ⟨u, v, huv, ⟨⟨hu, hu0⟩, huw⟩, ⟨hv, hv0⟩, hvw⟩ := exists_ne_of_codiscrete
    ((hA.and (eventually_ne_codiscrete 0)).and (eventually_ne_codiscrete (-w)))
  have huw' : u + w ≠ 0 := fun e => huw (eq_neg_of_add_eq_zero_left e)
  have hvw' : v + w ≠ 0 := fun e => hvw (eq_neg_of_add_eq_zero_left e)
  have h : (u * (u + w)⁻¹) • t = (v * (v + w)⁻¹) • t := by
    rw [mul_smul, mul_smul, hu, hv, smul_inv_smul₀ hu0, smul_inv_smul₀ hv0]
  have h' := smul_left_injective ℂ ht h
  field_simp at h'
  have h3 : (u - v) * w = 0 := by linear_combination h'
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 huv)

/-- Belavin and Drinfeld: the quasi-periods of a nondegenerate solution for a simple Lie algebra are
its poles. -/
theorem coe_quasiPeriods_eq_poleSet [FiniteDimensional ℂ g] [IsSimple ℂ g] {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ) :
    (quasiPeriods r : Set ℂ) = poleSet r :=
  Set.ext fun _ => (mem_poleSet_iff_exists_translate hr hnd).symm

end General

section Sl2

open BelavinDrinfeld.TrigonometricSanity Sl2Chevalley SpecialLinear SpectralSanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The number by which an automorphism of `sl₂` multiplies `h` is `1` or `-1`. -/
theorem sq_eq_one_of_map_h {A : sl (Fin 2) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 2) ℂ} {c : ℂ}
    (hA : A (h ℂ) = c • h ℂ) : c ^ 2 = 1 := by
  have h1 : c • ⁅h ℂ, A (e ℂ)⁆ = (2 : ℂ) • A (e ℂ) := by
    rw [← smul_lie, ← hA, ← LieEquiv.map_lie, lie_h_e, map_smul]
  by_contra hc
  have h0 : A (e ℂ) = 0 := by
    obtain ⟨h00, h01, h10⟩ := (ext_iff_val ℂ _ _).1 h1
    change c * _ = 2 * _ at h00 h01 h10
    rw [(lie_h_val ℂ _).1] at h00
    rw [(lie_h_val ℂ _).2.1] at h01
    rw [(lie_h_val ℂ _).2.2] at h10
    refine (ext_iff_val ℂ _ _).2 ⟨?_, ?_, ?_⟩ <;> change _ = (0 : ℂ)
    · linear_combination -h00 / 2
    · exact (mul_eq_zero.1 (by linear_combination (c + 1) * h01 / 2 :
        (c ^ 2 - 1) * (A (e ℂ)).val 0 1 = 0)).resolve_left (sub_ne_zero.2 hc)
    · exact (mul_eq_zero.1 (by linear_combination (1 - c) * h10 / 2 :
        (c ^ 2 - 1) * (A (e ℂ)).val 1 0 = 0)).resolve_left (sub_ne_zero.2 hc)
  have h2 := congrArg (fun x => x.val 0 1) (A.injective (h0.trans (map_zero A).symm))
  simp [e, val_single] at h2

/-- The quasi-periods of `exp u • (h ⊗ e)` are the multiples of `π i`. -/
theorem quasiPeriods_exp_h_tmul_e :
    quasiPeriods (fun u : ℂ => Complex.exp u • (h ℂ ⊗ₜ[ℂ] e ℂ)) =
      AddSubgroup.zmultiples (Real.pi * Complex.I) := by
  refine le_antisymm (fun w hw => ?_) (AddSubgroup.zmultiples_le_of_mem ?_)
  · obtain ⟨A, hA⟩ := mem_quasiPeriods_smul.1 hw
    obtain ⟨u, -, -, hu, -⟩ := exists_ne_of_codiscrete hA
    rw [LinearMap.rTensor_tmul, Complex.exp_add, mul_smul] at hu
    have h1 := smul_right_injective _ (Complex.exp_ne_zero u) hu
    let φ : Module.Dual ℂ (sl (Fin 2) ℂ) :=
      Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2) ∘ₗ (sl (Fin 2) ℂ).incl.toLinearMap
    have hφ : φ (e ℂ) = 1 := by simp [φ, e, val_single]
    have h2 := congrArg
      (fun t => TensorProduct.rid ℂ (sl (Fin 2) ℂ) (φ.lTensor (sl (Fin 2) ℂ) t)) h1
    simp [hφ] at h2
    have h3 := sq_eq_one_of_map_h h2.symm
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h3
    obtain ⟨n, hn⟩ := h3
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩
    rw [zsmul_eq_mul]
    push_cast at hn
    linear_combination -hn / 2
  · refine mem_quasiPeriods_smul.2 ⟨negTranspose ℂ, Eventually.of_forall fun u => ?_⟩
    rw [LinearMap.rTensor_tmul, Complex.exp_add, Complex.exp_pi_mul_I]
    change _ = _ • (negTranspose ℂ (h ℂ) ⊗ₜ[ℂ] e ℂ)
    rw [negTranspose_h, TensorProduct.neg_tmul]
    module

/-- The conjugation by a diagonal matrix multiplies `e` and `f` by inverse numbers and fixes `h`. -/
theorem torus_apply (a : ℂˣ) : torus a (e ℂ) = (a : ℂ) • e ℂ ∧
    torus a (f ℂ) = ((a⁻¹ : ℂˣ) : ℂ) • f ℂ ∧ torus a (h ℂ) = h ℂ := by
  refine ⟨(ext_iff_val ℂ _ _).2 ?_, (ext_iff_val ℂ _ _).2 ?_, (ext_iff_val ℂ _ _).2 ?_⟩ <;>
    rw [torus_val] <;> simp [e, f, h, val_single, val_singleSubSingle]

/-- Every complex number is a quasi-period of `exp u • (e ⊗ h)`. -/
theorem quasiPeriods_exp_e_tmul_h :
    quasiPeriods (fun u : ℂ => Complex.exp u • (e ℂ ⊗ₜ[ℂ] h ℂ)) = ⊤ := by
  refine eq_top_iff.2 fun w _ => mem_quasiPeriods_smul.2
    ⟨torus (Units.mk0 (Complex.exp w) (Complex.exp_ne_zero w)), Eventually.of_forall fun u => ?_⟩
  rw [LinearMap.rTensor_tmul, Complex.exp_add]
  change _ = _ • (torus _ (e ℂ) ⊗ₜ[ℂ] h ℂ)
  rw [(torus_apply _).1, TensorProduct.smul_tmul', mul_smul]
  rfl

/-- The quasi-periods of the trigonometric solution of `sl₂` are the multiples of `2 π i`, which is
no period. -/
theorem quasiPeriods_trigonometric :
    let r : ℂ → g₂ ⊗[ℂ] g₂ := fun u =>
      (4⁻¹ : ℂ) • (h ℂ ⊗ₜ[ℂ] h ℂ) +
        (Complex.exp u - 1)⁻¹ • ((2⁻¹ : ℂ) • (h ℂ ⊗ₜ[ℂ] h ℂ) +
          Complex.exp (u / 2) • (e ℂ ⊗ₜ[ℂ] f ℂ + f ℂ ⊗ₜ[ℂ] e ℂ)) +
        (Complex.exp (-(u / 2)) - Complex.exp (u / 2)) • (f ℂ ⊗ₜ[ℂ] f ℂ)
    quasiPeriods r = AddSubgroup.zmultiples (2 * Real.pi * Complex.I) ∧
      r (1 + 2 * Real.pi * Complex.I) ≠ r 1 := by
  intro r
  obtain ⟨hr, hnd, -⟩ : IsDifferenceYangBaxterSolution r univ ∧ IsNondegenerateOn r univ ∧
    IsTrigonometric r := isTrigonometric_rMatrix_sl2
  have he : (torus (-1) : g₂ →ₗ[ℂ] g₂) (e ℂ) = -e ℂ := by simpa using (torus_apply (-1)).1
  have hf : (torus (-1) : g₂ →ₗ[ℂ] g₂) (f ℂ) = -f ℂ := by simpa using (torus_apply (-1)).2.1
  have hh : (torus (-1) : g₂ →ₗ[ℂ] g₂) (h ℂ) = h ℂ := (torus_apply (-1)).2.2
  have hshift : ∀ u, r (u + 2 * Real.pi * Complex.I) =
      LinearMap.rTensor g₂ (torus (-1) : g₂ →ₗ[ℂ] g₂) (r u) := fun u => by
    have h1 : Complex.exp ((u + 2 * Real.pi * Complex.I) / 2) = -Complex.exp (u / 2) := by
      rw [show (u + 2 * Real.pi * Complex.I) / 2 = u / 2 + Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    have h2 : Complex.exp (u + 2 * Real.pi * Complex.I) = Complex.exp u := by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [r, map_add, map_smul, LinearMap.rTensor_tmul, he, hf, hh, h1, h2, Complex.exp_neg,
      TensorProduct.neg_tmul, inv_neg]
    module
  refine ⟨le_antisymm (fun w hw => ?_) (AddSubgroup.zmultiples_le_of_mem
    ⟨torus (-1), Eventually.of_forall hshift⟩), fun h1 => ?_⟩
  · have hw' : w ∈ poleSet r := by rwa [← coe_quasiPeriods_eq_poleSet hr hnd, SetLike.mem_coe]
    have h1 : Complex.exp w = 1 := by
      by_contra hne
      refine notMem_poleSet_of_isRegularAt (fun φ => ?_) hw'
      simp only [r, map_add, map_smul, smul_eq_mul]
      have : Complex.exp w - 1 ≠ 0 := sub_ne_zero.2 hne
      fun_prop (disch := assumption)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hn, zsmul_eq_mul]⟩
  · let φ (i j : Fin 2) : Module.Dual ℂ g₂ :=
      Matrix.entryLinearMap ℂ ℂ i j ∘ₗ (sl (Fin 2) ℂ).incl.toLinearMap
    have hφ : φ 0 1 (e ℂ) = 1 ∧ φ 0 1 (f ℂ) = 0 ∧ φ 0 1 (h ℂ) = 0 ∧ φ 1 0 (f ℂ) = 1 := by
      simp [φ, e, f, h, val_single, val_singleSubSingle]
    have h2 := congrArg (TensorProduct.dualDistrib ℂ g₂ g₂ (φ 0 1 ⊗ₜ φ 1 0))
      ((hshift 1).symm.trans h1)
    simp only [r, map_add, map_smul, LinearMap.rTensor_tmul, he, hf, hh, map_neg, hφ,
      TensorProduct.dualDistrib_apply, smul_eq_mul] at h2
    have h3 : Complex.exp 1 - 1 ≠ 0 := fun h3 => by
      have := congrArg Complex.re (sub_eq_zero.1 h3)
      simp [Complex.exp_re] at this
    have h4 := Complex.exp_ne_zero (1 / 2)
    refine mul_ne_zero (inv_ne_zero h3) h4 ?_
    linear_combination -h2 / 2

end Sl2

end Published.Lie.QuasiPeriodSanity
