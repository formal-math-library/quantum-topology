import Canon.Published2.CasimirNumber
import Canon.ColoredJones.RossoJones
import Canon.Lemmas.RootSystem.TypeAForm
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Lemmas.Verlinde.TypeB2

/-!
# Tests for the quadratic Casimir number
-/

namespace Published2.CasimirNumber.Sanity

open QuantumGroup Matrix

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}

private theorem det_map (C : CartanDatum I) :
    (C.cartan.map (Int.cast : ℤ → k)).det = (C.index : k) := by
  have h := (Int.castRingHom k).map_det C.cartan
  simpa [CartanDatum.index] using h.symm

/-- The value in terms of the integral form on the weight lattice. -/
private theorem form_intCast (C : CartanDatum I) (x y : I → ℤ) :
    form C (fun i => (x i : k)) (fun i => (y i : k)) = C.scaledWeightForm x y / C.index := by
  have h : (C.cartan.map (Int.cast : ℤ → k))⁻¹ =
      (C.index : k)⁻¹ • C.cartan.adjugate.map (Int.cast : ℤ → k) := by
    rw [inv_def, det_map, Ring.inverse_eq_inv']
    congr 1
    exact ((Int.castRingHom k).map_adjugate C.cartan).symm
  rw [form, h, C.scaledWeightForm_eq_sum]
  simp only [dotProduct, mulVec, diagonal_mul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Finset.mul_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv]
  ring

/-- For a weight of the weight lattice the product of the Casimir number and the index of the root
lattice is the exponent of the twist scalar. -/
theorem twistScalar_eq {K : Type*} [CommRing K] (s : Kˣ) (hC : C.IsFiniteType) (μ : I → ℤ) (m : ℤ)
    (hm : C.index * casimirNumber C (fun i => (μ i : ℚ)) = m) :
    C.twistScalar s μ = s ^ m := by
  have h0 : (C.index : ℚ) ≠ 0 := by exact_mod_cast CartanDatum.index_ne_zero C hC
  have h1 : casimirNumber C (fun i => (μ i : ℚ)) =
      C.scaledWeightForm μ (μ + 2 • C.rho) / C.index := by
    rw [← form_intCast, casimirNumber]
    congr 1
    funext i
    simp
  rw [h1, mul_div_cancel₀ _ h0] at hm
  rw [CartanDatum.twistScalar]
  congr 1
  exact_mod_cast hm

variable [CharZero k]

/-- The Cartan matrix of finite type is invertible in characteristic `0`. -/
private theorem isUnit_det (hC : C.IsFiniteType) :
    IsUnit (C.cartan.map (Int.cast : ℤ → k)).det := by
  rw [det_map, isUnit_iff_ne_zero]
  exact_mod_cast CartanDatum.index_ne_zero C hC

/-- The form is the one with `(x, α_j) = d_j ⟨x, α_j^∨⟩`. -/
theorem form_simpleRoot (hC : C.IsFiniteType) (x : I → k) (j : I) :
    form C x (fun i => (C.cartan i j : k)) = C.d j * x j := by
  have h : (C.cartan.map (Int.cast : ℤ → k))⁻¹ *ᵥ (fun i => (C.cartan i j : k)) =
      Pi.single j 1 := by
    have h1 : (fun i => (C.cartan i j : k)) =
        (C.cartan.map (Int.cast : ℤ → k)) *ᵥ Pi.single j 1 := by
      funext i
      simp
    rw [h1, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det hC), one_mulVec]
  rw [form, ← mulVec_mulVec, h, dotProduct, Finset.sum_eq_single j]
  · simp [mulVec_diagonal, mul_comm]
  · intro i _ hij
    simp [mulVec_diagonal, hij]
  · simp

/-- The pairing of a weight with the sum of the positive roots. -/
private theorem form_twoRho (hC : C.IsFiniteType) (x : I → k) :
    form C x (2 • fun i => (C.rho i : k)) = ∑ j, (C.twoRho j : k) * (C.d j * x j) := by
  have h : (2 • fun i => (C.rho i : k)) =
      ∑ j, (C.twoRho j : k) • fun i => (C.cartan i j : k) := by
    funext i
    have h1 := congrArg (Int.cast : ℤ → k) (hC.toWeight_twoRho_apply i)
    rw [CartanDatum.toWeight, Finset.sum_apply] at h1
    simp only [Pi.smul_apply, CartanDatum.simpleRoot, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h1, CartanDatum.rho]
    norm_num
  rw [h, form, mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, ← form_simpleRoot hC]
  rfl

/-- **The Casimir element acts as the Casimir number.**  Let `h i` be the operators of the simple
coroots on a module, `h' i` those of the dual basis of the Cartan subalgebra, and `e β`, `f β` those
of root vectors for the positive root `β` and for `-β` with `(e β, f β) = 1`.  The Casimir element
`∑ h i * h' i + ∑ (e β * f β + f β * e β)` multiplies a vector of weight `μ` that is killed by all
`e β` by `c_μ`. -/
theorem casimir_apply_highest (hC : C.IsFiniteType) {V : Type*} [AddCommGroup V] [Module k V]
    (h h' : I → Module.End k V) (e f : (I → ℤ) → Module.End k V)
    (hdual : ∀ j, ∑ i, (C.cartan i j : k) • h' i = (C.d j : k) • h j)
    (hef : ∀ β ∈ C.positiveRoots, e β * f β - f β * e β = ∑ i, (β i * C.d i : k) • h i)
    {μ : I → k} {v : V} (hv : ∀ i, h i v = μ i • v) (he : ∀ β ∈ C.positiveRoots, e β v = 0) :
    ∑ i, h i (h' i v) + ∑ᶠ β ∈ C.positiveRoots, (e β (f β v) + f β (e β v)) =
      casimirNumber C μ • v := by
  have hfin := hC.finite_positiveRoots
  have h1 : ∀ i, h' i v = (∑ j, (C.cartan.map (Int.cast : ℤ → k))⁻¹ j i * (C.d j * μ j)) • v := by
    intro i
    have h2 : ∀ j, ∑ l, (C.cartan l j : k) • h' l v = (C.d j * μ j) • v := fun j => by
      have h3 := congrArg (fun T : Module.End k V => T v) (hdual j)
      simpa [hv, smul_smul] using h3
    have h4 : ∀ l, ∑ j, (C.cartan.map (Int.cast : ℤ → k))⁻¹ j i * (C.cartan l j : k) =
        if l = i then 1 else 0 := fun l => by
      have h5 := congrFun (congrFun (mul_nonsing_inv _ (isUnit_det (k := k) hC)) l) i
      rw [mul_apply, one_apply] at h5
      rw [← h5]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [Finset.sum_smul]
    simp only [← smul_smul _ (_ * _) v, ← h2, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [smul_smul, ← Finset.sum_smul, h4, ite_smul, one_smul, zero_smul]
    simp
  have h6 : ∑ i, h i (h' i v) = form C μ μ • v := by
    simp only [h1, map_smul, hv, smul_smul, ← Finset.sum_smul]
    congr 1
    simp only [form, dotProduct, mulVec, diagonal_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h7 : ∑ᶠ β ∈ C.positiveRoots, (e β (f β v) + f β (e β v)) =
      form C μ (2 • fun i => (C.rho i : k)) • v := by
    have h8 : ∀ β ∈ C.positiveRoots, e β (f β v) + f β (e β v) =
        (∑ i, (β i : k) * (C.d i * μ i)) • v := fun β hβ => by
      have h9 := congrArg (fun T : Module.End k V => T v) (hef β hβ)
      rw [he β hβ, map_zero, add_zero, Finset.sum_smul]
      simpa [he β hβ, hv, smul_smul, mul_assoc] using h9
    have h10 : ∀ i, (C.twoRho i : k) = ∑ β ∈ hfin.toFinset, (β i : k) := fun i => by
      rw [CartanDatum.twoRho, finsum_mem_eq_finite_toFinset_sum _ hfin]
      simp
    rw [finsum_mem_congr rfl h8, finsum_mem_eq_finite_toFinset_sum _ hfin, form_twoRho hC,
      ← Finset.sum_smul, Finset.sum_comm]
    simp only [h10, Finset.sum_mul]
  rw [h6, h7, ← add_smul, casimirNumber, form, form, form, mulVec_add, dotProduct_add]

end General

/-- The value at a weight of the weight lattice. -/
private theorem casimirNumber_intCast {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (μ : I → ℤ) : casimirNumber C (fun i => (μ i : ℚ)) =
      C.scaledWeightForm μ (μ + 2 • C.rho) / C.index := by
  rw [← form_intCast, casimirNumber]
  congr 1
  funext i
  simp

/-- For `sl_2` and the module of dimension `n + 1` it is `n (n + 2) / 2`; for the standard
representation, `3 / 2`. -/
theorem casimirNumber_slTwo (n : ℤ) :
    casimirNumber (CartanDatum.typeA 1) (fun _ => (n : ℚ)) = n * (n + 2) / 2 := by
  rw [casimirNumber_intCast, Verlinde.TypeA1.scaledWeightForm_eq, Verlinde.TypeA1.index_eq]
  simp [CartanDatum.rho]

/-- For the standard representation of `sl_N`, `N = n + 2`, it is `N - 1 / N`. -/
theorem casimirNumber_standard (n : ℕ) :
    casimirNumber (CartanDatum.typeA (n + 1)) (Pi.single 0 (1 : ℚ)) = (n + 2) - 1 / (n + 2) := by
  have h : (Pi.single 0 (1 : ℚ) : Fin (n + 1) → ℚ) =
      fun i => ((CartanDatum.typeAWeight (n + 1) (Pi.single 0 1) i : ℤ) : ℚ) := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · simp [Fin.ext_iff]
  rw [h, casimirNumber_intCast, CartanDatum.scaledWeightForm_typeAWeight_casimir,
    CartanDatum.index_typeA, Finset.sum_eq_single 0 (by simp +contextual) (by simp),
    Finset.sum_eq_single 0 (by simp +contextual) (by simp)]
  have h0 : (n : ℚ) + 2 ≠ 0 := by positivity
  simp
  field_simp
  ring

/-- For `so_5` and the spin representation it is `5`, for the vector representation `8`: here the
two simple roots have different lengths. -/
theorem casimirNumber_typeB2 :
    casimirNumber CartanDatum.typeB2 ![1, 0] = (5 : ℚ) ∧
      casimirNumber CartanDatum.typeB2 ![0, 1] = (8 : ℚ) := by
  have h : ∀ a b : ℤ, casimirNumber CartanDatum.typeB2 ![(a : ℚ), b] =
      casimirNumber CartanDatum.typeB2 (fun i => ((![a, b] i : ℤ) : ℚ)) := fun a b => by
    congr 1
    funext i
    fin_cases i <;> rfl
  have h1 := h 1 0
  have h2 := h 0 1
  rw [casimirNumber_intCast, Verlinde.TypeB2.scaledWeightForm_eq, Verlinde.TypeB2.index_eq] at h1 h2
  constructor
  · refine Eq.trans ?_ (h1.trans ?_)
    · norm_num
    · norm_num [CartanDatum.rho]
  · refine Eq.trans ?_ (h2.trans ?_)
    · norm_num
    · norm_num [CartanDatum.rho]

end Published2.CasimirNumber.Sanity
