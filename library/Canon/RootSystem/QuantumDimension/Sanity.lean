/-
Tests for the quantum dimension of a simple highest weight module.
-/
import Canon.RootSystem.QuantumDimension
import Canon.Lemmas.RootSystem.QuantumRatio
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.RepresentationTheory.QuantumGroup.Verma

/-!
# Tests for `QuantumGroup.CartanDatum.quantumDimension`

* Values: in type `A₁` the module of highest weight `n` has the quantum dimension
  `[n + 1] = (v^{n+1} - v^{-(n+1)}) / (v - v⁻¹)`, for `n = 1` the Laurent polynomial `v + v⁻¹`;
  in type `A₂` the vector module has `v² + 1 + v⁻²` and the adjoint module
  `v⁴ + 2 v² + 2 + 2 v⁻² + v⁻⁴`; in type `B₂`, where the first simple root is short, the vector
  module has `v⁶ + v² + 1 + v⁻² + v⁻⁶` and the spin module `v⁴ + v² + v⁻² + v⁻⁴`.  The trivial
  module has the quantum dimension `1`.
* Properties: the quantum dimension of a dominant weight is not zero, and its degree as a
  rational function is `(2ρ, λ)`.
* The source's terms: the exponents are the values of the form on weights normalised at the
  short roots, and `ρ` is half the sum of the positive roots.
* Default values: `0` for a datum that is not simple, for one whose symmetrizers are not
  normalised, and for a weight that is not dominant.
* The product formula over an abstract set of positive roots, `QuantumGroup.quantumDimension`,
  gives the same rational function.
-/

namespace QuantumGroup

namespace CartanDatum

namespace QuantumDimensionSanity

open RatFunc

/-! ### Values -/

/-- In type `A₁` the vector module, of highest weight `1`, has the quantum dimension
`v + v⁻¹`. -/
theorem quantumDimension_typeA1_one :
    (typeA 1).quantumDimension ![1] = (X : RatFunc ℚ) + X⁻¹ := by
  rw [quantumDimension, if_pos ⟨isSimple_typeA1, fun i => by fin_cases i; simp⟩,
    positiveRoots_typeA1, finprod_mem_coe_finset, Finset.prod_singleton]
  have h1 : (typeA 1).form ![1] (![1] + (typeA 1).rho) = 2 := by
    simp [form, rho, typeA, ofSymm]
  have h2 : (typeA 1).form ![1] (typeA 1).rho = 1 := by
    simp [form, rho, typeA, ofSymm]
  rw [h1, h2, quantumRatio_two_one]

/-- In type `A₁` the module of highest weight `n` has the quantum dimension
`[n + 1] = (v^{n+1} - v^{-(n+1)}) / (v - v⁻¹)`. -/
theorem quantumDimension_typeA1 (n : ℕ) :
    (typeA 1).quantumDimension ![(n : ℤ)] =
      ((X : RatFunc ℚ) ^ ((n : ℤ) + 1) - X ^ (-((n : ℤ) + 1))) /
        (X ^ (1 : ℤ) - X ^ (-1 : ℤ)) := by
  rw [quantumDimension, if_pos ⟨isSimple_typeA1, fun i => by fin_cases i; simp⟩,
    positiveRoots_typeA1, finprod_mem_coe_finset, Finset.prod_singleton]
  have h1 : (typeA 1).form ![1] (![(n : ℤ)] + (typeA 1).rho) = (n : ℤ) + 1 := by
    simp [form, rho, typeA, ofSymm]
  have h2 : (typeA 1).form ![1] (typeA 1).rho = 1 := by
    simp [form, rho, typeA, ofSymm]
  rw [h1, h2]

/-- In type `A₂` the vector module, of highest weight the first fundamental weight, has the
quantum dimension `v² + 1 + v⁻²`. -/
theorem quantumDimension_typeA2_fundamental :
    (typeA 2).quantumDimension ![1, 0] = (X : RatFunc ℚ) ^ 2 + 1 + (X ^ 2)⁻¹ := by
  rw [quantumDimension, if_pos ⟨isSimple_typeA2, fun i => by fin_cases i <;> simp⟩,
    positiveRoots_typeA2, finprod_mem_coe_finset]
  have e1 : (typeA 2).form ![1, 1] (![1, 0] + (typeA 2).rho) = 3 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have e2 : (typeA 2).form ![0, 1] (![1, 0] + (typeA 2).rho) = 1 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have e3 : (typeA 2).form ![1, 0] (![1, 0] + (typeA 2).rho) = 2 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have r1 : (typeA 2).form ![1, 1] (typeA 2).rho = 2 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have r2 : (typeA 2).form ![0, 1] (typeA 2).rho = 1 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have r3 : (typeA 2).form ![1, 0] (typeA 2).rho = 1 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    e1, e2, e3, r1, r2, r3, div_self (X_zpow_sub_X_zpow_neg_ne_zero one_ne_zero), one_mul,
    quantumRatio_a2_fundamental]

/-- In type `A₂` the adjoint module, of highest weight the sum of the two fundamental weights,
has the quantum dimension `v⁴ + 2 v² + 2 + 2 v⁻² + v⁻⁴`, with eight terms. -/
theorem quantumDimension_typeA2_adjoint :
    (typeA 2).quantumDimension ![1, 1] =
      (X : RatFunc ℚ) ^ 4 + 2 * X ^ 2 + 2 + 2 * (X ^ 2)⁻¹ + (X ^ 4)⁻¹ := by
  rw [quantumDimension, if_pos ⟨isSimple_typeA2, fun i => by fin_cases i <;> simp⟩,
    positiveRoots_typeA2, finprod_mem_coe_finset]
  have e1 : (typeA 2).form ![1, 1] (![1, 1] + (typeA 2).rho) = 4 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have e2 : (typeA 2).form ![0, 1] (![1, 1] + (typeA 2).rho) = 2 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have e3 : (typeA 2).form ![1, 0] (![1, 1] + (typeA 2).rho) = 2 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have r1 : (typeA 2).form ![1, 1] (typeA 2).rho = 2 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have r2 : (typeA 2).form ![0, 1] (typeA 2).rho = 1 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  have r3 : (typeA 2).form ![1, 0] (typeA 2).rho = 1 := by
    simp [form, rho, typeA, ofSymm, Fin.sum_univ_two]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    e1, e2, e3, r1, r2, r3, quantumRatio_a2_adjoint]

/-- In type `B₂`, with the first simple root short, the vector module, of highest weight the
fundamental weight of the long simple root, has the quantum dimension
`v⁶ + v² + 1 + v⁻² + v⁻⁶`, with five terms. -/
theorem quantumDimension_typeB2_vector :
    typeB2.quantumDimension ![0, 1] =
      (X : RatFunc ℚ) ^ 6 + X ^ 2 + 1 + (X ^ 2)⁻¹ + (X ^ 6)⁻¹ := by
  rw [quantumDimension, if_pos ⟨isSimple_typeB2, fun i => by fin_cases i <;> simp⟩,
    positiveRoots_typeB2, finprod_mem_coe_finset]
  have e1 : typeB2.form ![2, 1] (![0, 1] + typeB2.rho) = 6 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have e2 : typeB2.form ![1, 1] (![0, 1] + typeB2.rho) = 5 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have e3 : typeB2.form ![0, 1] (![0, 1] + typeB2.rho) = 4 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have e4 : typeB2.form ![1, 0] (![0, 1] + typeB2.rho) = 1 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have r1 : typeB2.form ![2, 1] typeB2.rho = 4 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have r2 : typeB2.form ![1, 1] typeB2.rho = 3 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have r3 : typeB2.form ![0, 1] typeB2.rho = 2 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have r4 : typeB2.form ![1, 0] typeB2.rho = 1 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, e1, e2, e3, e4, r1, r2, r3, r4,
    quantumRatio_b2_vector]

/-- In type `B₂` the spin module, of highest weight the fundamental weight of the short simple
root, has the quantum dimension `v⁴ + v² + v⁻² + v⁻⁴`, with four terms. -/
theorem quantumDimension_typeB2_spin :
    typeB2.quantumDimension ![1, 0] = (X : RatFunc ℚ) ^ 4 + X ^ 2 + (X ^ 2)⁻¹ + (X ^ 4)⁻¹ := by
  rw [quantumDimension, if_pos ⟨isSimple_typeB2, fun i => by fin_cases i <;> simp⟩,
    positiveRoots_typeB2, finprod_mem_coe_finset]
  have e1 : typeB2.form ![2, 1] (![1, 0] + typeB2.rho) = 6 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have e2 : typeB2.form ![1, 1] (![1, 0] + typeB2.rho) = 4 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have e3 : typeB2.form ![0, 1] (![1, 0] + typeB2.rho) = 2 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have e4 : typeB2.form ![1, 0] (![1, 0] + typeB2.rho) = 2 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have r1 : typeB2.form ![2, 1] typeB2.rho = 4 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have r2 : typeB2.form ![1, 1] typeB2.rho = 3 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have r3 : typeB2.form ![0, 1] typeB2.rho = 2 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  have r4 : typeB2.form ![1, 0] typeB2.rho = 1 := by
    simp [form, rho, typeB2, Fin.sum_univ_two]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, e1, e2, e3, e4, r1, r2, r3, r4,
    quantumRatio_b2_spin]

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- A positive root has a positive product with `λ + ρ` for every dominant weight `λ`. -/
theorem form_add_rho_pos {α : I → ℤ} (hα : α ∈ C.positiveRoots) {l : I → ℤ}
    (hl : C.IsDominant l) : 0 < C.form α (l + C.rho) :=
  C.form_pos hα.2 (ne_zero_of_mem_roots hα.1) fun i => by
    have := hl i
    simp only [Pi.add_apply, rho]
    omega

/-- A positive root has a positive product with `ρ`. -/
theorem form_rho_pos {α : I → ℤ} (hα : α ∈ C.positiveRoots) : 0 < C.form α C.rho :=
  C.form_pos hα.2 (ne_zero_of_mem_roots hα.1) fun _ => Int.one_pos

/-- The trivial module, of highest weight `0`, of the quantum group of a simple Lie algebra has
the quantum dimension `1`. -/
theorem quantumDimension_zero (hC : C.IsSimple) : C.quantumDimension 0 = 1 := by
  rw [quantumDimension, if_pos ⟨hC, fun i => le_rfl⟩]
  refine finprod_mem_eq_one_of_forall_eq_one fun α hα => ?_
  rw [zero_add]
  exact div_self (X_zpow_sub_X_zpow_neg_ne_zero (form_rho_pos hα).ne')

/-! ### Properties -/

/-- The quantum dimension of a simple module of dominant highest weight is not zero. -/
theorem quantumDimension_ne_zero (hC : C.IsSimple) {l : I → ℤ} (hl : C.IsDominant l) :
    C.quantumDimension l ≠ 0 := by
  rw [quantumDimension, if_pos ⟨hC, hl⟩,
    finprod_mem_eq_finite_toFinset_prod _ hC.1.finite_positiveRoots]
  refine Finset.prod_ne_zero_iff.2 fun α hα => ?_
  rw [Set.Finite.mem_toFinset] at hα
  exact quantumRatio_ne_zero (form_add_rho_pos hα hl).ne' (form_rho_pos hα).ne'

/-- The degree of the quantum dimension of `L(λ)`, as a rational function of `v`, is the
product `(2ρ, λ)` of the sum of the positive roots with `λ`: its highest term is
`v^{(2ρ, λ)}`. -/
theorem intDegree_quantumDimension (hC : C.IsSimple) {l : I → ℤ} (hl : C.IsDominant l) :
    (C.quantumDimension l).intDegree = C.form (⇑C.twoRho) l := by
  have hfin := hC.1.finite_positiveRoots
  rw [quantumDimension, if_pos ⟨hC, hl⟩, finprod_mem_eq_finite_toFinset_prod _ hfin,
    intDegree_prod _ _ fun α hα =>
      quantumRatio_ne_zero (form_add_rho_pos (hfin.mem_toFinset.1 hα) hl).ne'
        (form_rho_pos (hfin.mem_toFinset.1 hα)).ne']
  have h1 : ∀ α ∈ hfin.toFinset,
      (((X : RatFunc ℚ) ^ C.form α (l + C.rho) - X ^ (-C.form α (l + C.rho))) /
        (X ^ C.form α C.rho - X ^ (-C.form α C.rho))).intDegree = C.form α l := fun α hα => by
    rw [intDegree_quantumRatio (form_add_rho_pos (hfin.mem_toFinset.1 hα) hl)
      (form_rho_pos (hfin.mem_toFinset.1 hα)), form_add_right]
    ring
  rw [Finset.sum_congr rfl h1]
  simp only [form, C.twoRho_apply_of_finite hfin, Finset.sum_mul]
  exact Finset.sum_comm

/-! ### The source's terms -/

/-- The exponents of the quantum dimension are the values `(λ + ρ, α)` and `(ρ, α)` of the
invariant form on weights in which the short roots have square length `2`, at the weights of
the positive roots, and `ρ` is half the sum of the positive roots. -/
theorem quantumDimension_eq_finprod_weightForm [DecidableEq I] (hC : C.IsSimple) {l : I → ℤ}
    (hl : C.IsDominant l) :
    ∃ a b : (I → ℤ) → ℤ,
      (∀ α, (a α : ℚ) = C.weightForm (C.toWeight α) (l + C.rho)) ∧
      (∀ α, (b α : ℚ) = C.weightForm (C.toWeight α) C.rho) ∧
      ∑ᶠ α ∈ C.positiveRoots, C.toWeight α = 2 • C.rho ∧
      C.quantumDimension l = ∏ᶠ α ∈ C.positiveRoots,
        ((X : RatFunc ℚ) ^ a α - X ^ (-a α)) / (X ^ b α - X ^ (-b α)) := by
  have hD : C.index ≠ 0 := C.index_ne_zero hC.1
  have hone : ∀ α x : I → ℤ, (C.form α x : ℚ) = C.weightForm (C.toWeight α) x := fun α x => by
    rw [C.weightForm_toWeight_left hD, C.iInf_d_eq_one hC.2.2, Nat.cast_one, div_one]
  refine ⟨fun α => C.form α (l + C.rho), fun α => C.form α C.rho, fun α => hone α _,
    fun α => hone α _, hC.1.finsum_toWeight_positiveRoots, ?_⟩
  rw [quantumDimension, if_pos ⟨hC, hl⟩]

/-! ### Default values -/

/-- The value is `0` for a datum that is not that of a simple Lie algebra with its short roots
of square length `2`. -/
theorem quantumDimension_of_not_isSimple (hC : ¬ C.IsSimple) (l : I → ℤ) :
    C.quantumDimension l = 0 := by
  rw [quantumDimension, if_neg fun h => hC h.1]

/-- The value is `0` for a weight that is not dominant. -/
theorem quantumDimension_of_not_isDominant {l : I → ℤ} (hl : ¬ C.IsDominant l) :
    C.quantumDimension l = 0 := by
  rw [quantumDimension, if_neg fun h => hl h.2]

/-- In type `A₁` the weight `-2` is not dominant and has the value `0`; the product formula
itself would give `-1` there. -/
theorem quantumDimension_typeA1_neg_two : (typeA 1).quantumDimension ![-2] = 0 :=
  quantumDimension_of_not_isDominant fun h => by
    have := h 0
    simp at this

/-- The affine datum `A₁⁽¹⁾` is not of finite type, and every weight has the value `0`. -/
theorem quantumDimension_affineA1 (l : Fin 2 → ℤ) : affineA1.quantumDimension l = 0 :=
  quantumDimension_of_not_isSimple (fun h => by
    have := h.1 ![1, 1] (by decide)
    revert this
    decide) l

/-- The datum of type `A₁` with the symmetrizer `2`, whose root has the square length `4`, is
not normalised, and every weight has the value `0`. -/
theorem quantumDimension_of_d_eq_two (C : CartanDatum (Fin 1)) (hd : C.d 0 = 2)
    (l : Fin 1 → ℤ) : C.quantumDimension l = 0 :=
  quantumDimension_of_not_isSimple (fun h => by
    obtain ⟨i, hi⟩ := h.2.2
    rw [Subsingleton.elim i 0, hd] at hi
    omega) l

/-! ### The product formula over an abstract set of positive roots -/

end QuantumDimensionSanity

end CartanDatum

end QuantumGroup
