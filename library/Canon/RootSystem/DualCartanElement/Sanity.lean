/-
Tests for the dual basis `H̆_β / d_β` of the real Cartan subalgebra.
-/
import Canon.RootSystem.DualCartanElement
import Canon.RootSystem.RealWeightLattice
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.NormalizedPairing
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumInvariant.WeightForm
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the dual basis `H̆_β / d_β`

Let `C` be a Cartan datum with invertible Cartan matrix, as for every simple Lie algebra, and
write `d_α = d α / m` with `m` the least symmetrizer.

* `(H_α, H̆_β) = δ_αβ d_α`, and `H̆_β` is the only element of `h_ℝ` with these products; the
  pairings of `H̆_β` with the simple coroots are `⟨H̆_β, α^∨⟩ = δ_αβ`, so that `H̆_β` is the image
  of the fundamental weight; its coefficients on the `H_α` are a column of the inverse of the
  Cartan matrix and do not depend on the symmetrizers.
* The element of the definition is `H̆_β / d_β`: multiplied by `d_β` it is `H̆_β`.
* The elements `H̆_β / d_β` are dual to the `H_α`: `(H_α, H̆_β / d_β) = δ_αβ`, and they are the
  only family dual to them.  The product of `H̆_β / d_β` with an element is its coefficient on
  `H_β`, the coefficient of an element on `H̆_β / d_β` is its product with `H_β`; the family is
  linearly independent and spans `h_ℝ`; its matrix of coefficients is symmetric, as is the
  element `∑ H_α ⊗ H̆_α / d_α`.
* Link: the `H̆_β`, read as combinations of the simple roots, generate the weight lattice
  `CartanDatum.realWeightLattice`.
* Link: in finite type the sum of the `H̆_β` is `H_ρ`, with `2ρ = CartanDatum.twoRho` the sum of
  the positive roots.
* The value is `0` exactly when the Cartan matrix is singular.

In type `A₁` the dual element is `H / 2`; in type `A₂` the dual elements are `(2H_1 + H_2) / 3`
and `(H_1 + 2H_2) / 3`; in type `B₂`, where `H̆_1 = H_1 + H_2 / 2` and `H̆_2 = H_1 + H_2`, they
are `H_1 + H_2 / 2` and `(H_1 + H_2) / 2`, and the second is not `H̆_2`; in type `G₂`, where
`H̆_1 = 2H_1 + H_2` and `H̆_2 = 3H_1 + 2H_2`, they are `2H_1 + H_2` and `H_1 + 2H_2 / 3`.  In the
affine type `A₁⁽¹⁾` all values are `0` and no element is dual to the `H_α`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace DualCartanElementSanity

open Matrix

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-! ### The elements `H̆_β` -/

/-- Property: for an invertible Cartan matrix, `(H_α, H̆_β) = δ_αβ d_α`, where `d_α = d α / m`
and `m` is the least symmetrizer. -/
theorem normalizedForm_single_fundamental (hdet : C.cartan.det ≠ 0) (α β : I) :
    C.normalizedForm (Pi.single α 1) (dualCartanElement.fundamental C β) =
      if α = β then (C.d α : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) else 0 := by
  have hex := C.existsUnique_normalizedForm_single hdet
    (fun α => if α = β then C.normalizedForm (Pi.single α 1) (Pi.single α 1) / 2 else 0)
  rw [dualCartanElement.fundamental, dif_pos hex, hex.choose_spec.1 α]
  split_ifs
  · exact C.normalizedForm_single_self_div_two α
  · rfl

/-- Property: for an invertible Cartan matrix, `H̆_β` is the only element `x` of `h_ℝ` with
`(H_α, x) = δ_αβ d_α` for all `α`. -/
theorem fundamental_eq_iff (hdet : C.cartan.det ≠ 0) (β : I) (x : I → ℝ) :
    dualCartanElement.fundamental C β = x ↔ ∀ α, C.normalizedForm (Pi.single α 1) x =
      if α = β then (C.d α : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) else 0 := by
  refine ⟨fun h α => h ▸ normalizedForm_single_fundamental C hdet α β, fun h => ?_⟩
  exact (C.existsUnique_normalizedForm_single hdet _).unique
    (fun α => normalizedForm_single_fundamental C hdet α β) h

/-- Property: the pairings of `H̆_β` with the simple coroots are `⟨H̆_β, α^∨⟩ = δ_αβ`: the
element `H̆_β` is the image of the fundamental weight `ᾰ_β`. -/
theorem sum_cartan_mul_fundamental (hdet : C.cartan.det ≠ 0) (α β : I) :
    ∑ γ, (C.cartan α γ : ℝ) * dualCartanElement.fundamental C β γ = if α = β then 1 else 0 := by
  have h := normalizedForm_single_fundamental C hdet α β
  rw [C.normalizedForm_single_left] at h
  have hd := (C.div_iInf_d_pos α).ne'
  split_ifs at h ⊢
  · exact mul_left_cancel₀ hd (by rw [h, mul_one])
  · exact (mul_eq_zero.mp h).resolve_left hd

/-- Property: for an invertible Cartan matrix, `H̆_β` is the only element whose pairings with
the simple coroots are `δ_αβ`. -/
theorem fundamental_eq_of_coroot (hdet : C.cartan.det ≠ 0) {β : I} {x : I → ℝ}
    (hx : ∀ α, ∑ γ, (C.cartan α γ : ℝ) * x γ = if α = β then 1 else 0) :
    dualCartanElement.fundamental C β = x :=
  C.eq_of_coroot_eq hdet fun α => by rw [sum_cartan_mul_fundamental C hdet, hx]

/-- Value: the coefficients of `H̆_β` on the `H_α` are the column `β` of the inverse of the
Cartan matrix. -/
theorem fundamental_eq_inv (hdet : C.cartan.det ≠ 0) (β : I) :
    dualCartanElement.fundamental C β = fun α => (C.cartan.map (Int.cast : ℤ → ℝ))⁻¹ α β := by
  have hdetA : (C.cartan.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  refine fundamental_eq_of_coroot C hdet fun α => ?_
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv (C.cartan.map (Int.cast : ℤ → ℝ))
    (isUnit_iff_ne_zero.mpr hdetA)) α) β
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa only [Matrix.map_apply] using h

/-- Property: when the Cartan matrix is singular, no element, or more than one, has the
products of `H̆_β`, and the value is `0`. -/
theorem fundamental_eq_zero (hdet : C.cartan.det = 0) (β : I) :
    dualCartanElement.fundamental C β = 0 := by
  rw [dualCartanElement.fundamental, dif_neg]
  rintro ⟨x, hx, huniq⟩
  obtain ⟨y, hne, hy⟩ := C.exists_ne_normalizedForm_single_eq hdet x
  exact hne (huniq y fun α => by rw [hy α, hx α])

/-- Property: the elements `H̆_β` depend on the Cartan matrix only, not on the symmetrizers. -/
theorem fundamental_eq_of_cartan_eq (C C' : CartanDatum I) (h : C.cartan = C'.cartan) :
    dualCartanElement.fundamental C = dualCartanElement.fundamental C' := by
  funext β
  by_cases hdet : C.cartan.det = 0
  · rw [fundamental_eq_zero C hdet, fundamental_eq_zero C' (h ▸ hdet)]
  · rw [fundamental_eq_inv C hdet, fundamental_eq_inv C' (h ▸ hdet), h]

/-! ### The dual basis -/

/-- Link: the element of the definition is `H̆_β / d_β`: multiplied by `d_β = d β / m` it is
`H̆_β`. -/
theorem smul_dualCartanElement (β : I) :
    ((C.d β : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ)) • C.dualCartanElement β =
      dualCartanElement.fundamental C β := by
  rw [dualCartanElement, C.normalizedForm_single_self_div_two, smul_smul,
    mul_inv_cancel₀ (C.div_iInf_d_pos β).ne', one_smul]

/-- Property: the elements `H̆_β / d_β` are dual to the `H_α`:
`(H_α, H̆_β / d_β) = δ_αβ`. -/
theorem normalizedForm_single_dualCartanElement (hdet : C.cartan.det ≠ 0) (α β : I) :
    C.normalizedForm (Pi.single α 1) (C.dualCartanElement β) = if α = β then 1 else 0 := by
  rw [dualCartanElement, C.normalizedForm_single_self_div_two, map_smul, smul_eq_mul,
    normalizedForm_single_fundamental C hdet]
  split_ifs with h
  · rw [h]
    exact inv_mul_cancel₀ (C.div_iInf_d_pos β).ne'
  · rw [mul_zero]

/-- Property: for an invertible Cartan matrix, `H̆_β / d_β` is the only element `x` of `h_ℝ`
with `(H_α, x) = δ_αβ` for all `α`. -/
theorem dualCartanElement_eq_iff (hdet : C.cartan.det ≠ 0) (β : I) (x : I → ℝ) :
    C.dualCartanElement β = x ↔
      ∀ α, C.normalizedForm (Pi.single α 1) x = if α = β then 1 else 0 := by
  refine ⟨fun h α => h ▸ normalizedForm_single_dualCartanElement C hdet α β, fun h => ?_⟩
  exact (C.existsUnique_normalizedForm_single hdet _).unique
    (fun α => normalizedForm_single_dualCartanElement C hdet α β) h

/-- Property: the elements `H̆_β / d_β` are the only family dual to the `H_α`. -/
theorem eq_dualCartanElement_of_dual (hdet : C.cartan.det ≠ 0) (x : I → I → ℝ)
    (hx : ∀ α β, C.normalizedForm (Pi.single α 1) (x β) = if α = β then 1 else 0) :
    x = C.dualCartanElement :=
  funext fun β => ((dualCartanElement_eq_iff C hdet β (x β)).2 fun α => hx α β).symm

/-- Property: the product of an element of `h_ℝ` with `H̆_β / d_β` is its coefficient on
`H_β`. -/
theorem normalizedForm_dualCartanElement_left (hdet : C.cartan.det ≠ 0) (β : I) (x : I → ℝ) :
    C.normalizedForm (C.dualCartanElement β) x = x β := by
  rw [C.normalizedForm_symm, C.normalizedForm_eq_sum_mul]
  simp only [normalizedForm_single_dualCartanElement C hdet, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Property: every element of `h_ℝ` is the combination of the `H̆_β / d_β` whose coefficients
are its products with the `H_β`. -/
theorem eq_sum_normalizedForm_smul_dualCartanElement (hdet : C.cartan.det ≠ 0) (x : I → ℝ) :
    x = ∑ β, C.normalizedForm (Pi.single β 1) x • C.dualCartanElement β := by
  refine (C.existsUnique_normalizedForm_single hdet
    (fun α => C.normalizedForm (Pi.single α 1) x)).unique (fun α => rfl) fun α => ?_
  rw [map_sum, Finset.sum_eq_single α]
  · rw [map_smul, normalizedForm_single_dualCartanElement C hdet, if_pos rfl, smul_eq_mul,
      mul_one]
  · intro β _ hβ
    rw [map_smul, normalizedForm_single_dualCartanElement C hdet, if_neg hβ.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ α) h

/-- Property: the elements `H̆_β / d_β` are linearly independent. -/
theorem linearIndependent_dualCartanElement (hdet : C.cartan.det ≠ 0) :
    LinearIndependent ℝ C.dualCartanElement := by
  rw [Fintype.linearIndependent_iff]
  intro g hg α
  have h := congrArg (C.normalizedForm (Pi.single α 1)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single α] at h
  · rwa [map_smul, normalizedForm_single_dualCartanElement C hdet, if_pos rfl, smul_eq_mul,
      mul_one] at h
  · intro β _ hβ
    rw [map_smul, normalizedForm_single_dualCartanElement C hdet, if_neg hβ.symm, smul_zero]
  · exact fun h => absurd (Finset.mem_univ α) h

/-- Property: the elements `H̆_β / d_β` span `h_ℝ`; with the linear independence, they form a
basis. -/
theorem span_range_dualCartanElement (hdet : C.cartan.det ≠ 0) :
    Submodule.span ℝ (Set.range C.dualCartanElement) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [eq_sum_normalizedForm_smul_dualCartanElement C hdet x]
  exact Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self β))

/-- Property: the matrix of the coefficients of the elements `H̆_β / d_β` on the `H_α` is
symmetric, as is the element `∑ H_α ⊗ H̆_α / d_α`. -/
theorem dualCartanElement_apply_comm (hdet : C.cartan.det ≠ 0) (α β : I) :
    C.dualCartanElement β α = C.dualCartanElement α β := by
  rw [← normalizedForm_dualCartanElement_left C hdet α (C.dualCartanElement β),
    ← normalizedForm_dualCartanElement_left C hdet β (C.dualCartanElement α),
    C.normalizedForm_symm]

/-- Property: the value is `0` exactly when the Cartan matrix is singular. -/
theorem dualCartanElement_eq_zero_iff (β : I) :
    C.dualCartanElement β = 0 ↔ C.cartan.det = 0 := by
  refine ⟨fun h => ?_, fun hdet => ?_⟩
  · by_contra hdet
    have h1 := normalizedForm_single_dualCartanElement C hdet β β
    rw [h, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  · rw [dualCartanElement, fundamental_eq_zero C hdet, smul_zero]

/-! ### Links -/

/-- Link: for an invertible Cartan matrix the elements `H̆_β`, read as combinations of the
simple roots, are the fundamental weights, and generate the weight lattice
`CartanDatum.realWeightLattice`. -/
theorem realWeightLattice_eq_closure_range (hdet : C.cartan.det ≠ 0) :
    C.realWeightLattice =
      AddSubgroup.closure (Set.range (dualCartanElement.fundamental C)) := by
  rw [realWeightLattice]
  congr 1
  ext ϖ
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine exists_congr fun i => ?_
  rw [C.fundamental_iff_coroot]
  refine ⟨fun h => fundamental_eq_of_coroot C hdet fun α => ?_, fun h j => ?_⟩
  · rw [h α]
    simp only [eq_comm]
  · rw [← h, sum_cartan_mul_fundamental C hdet]
    simp only [eq_comm]

/-- Link: in finite type the sum of the elements `H̆_β` is `H_ρ`, where `2ρ` is the sum of the
positive roots `CartanDatum.twoRho`. -/
theorem two_smul_sum_fundamental (hC : C.IsFiniteType) :
    (2 : ℝ) • ∑ β, dualCartanElement.fundamental C β = fun i => (C.twoRho i : ℝ) := by
  have hdet : C.cartan.det ≠ 0 := hC.det_cartan_pos.ne'
  refine C.eq_of_coroot_eq hdet fun α => ?_
  have h1 : ∑ γ, (C.cartan α γ : ℝ) * ((2 : ℝ) • ∑ β, dualCartanElement.fundamental C β) γ =
      2 * ∑ β, ∑ γ, (C.cartan α γ : ℝ) * dualCartanElement.fundamental C β γ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  have h2 : ∑ β, ∑ γ, (C.cartan α γ : ℝ) * dualCartanElement.fundamental C β γ = 1 := by
    simp only [sum_cartan_mul_fundamental C hdet, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  have h3 := hC.toWeight_twoRho_apply α
  rw [toWeight_apply] at h3
  have h4 : ∑ γ, (C.cartan α γ : ℝ) * (C.twoRho γ : ℝ) = 2 := by
    have : ((∑ j, C.twoRho j * C.cartan α j : ℤ) : ℝ) = 2 := by rw [h3]; norm_num
    rw [← this]
    push_cast
    exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
  rw [h1, h2, h4, mul_one]

end General

/-! ### Type `A₁` -/

/-- Example: in type `A₁`, for any symmetrizer, `H̆ = H / 2`. -/
theorem typeA1_fundamental (C : CartanDatum (Fin 1)) :
    dualCartanElement.fundamental C 0 = ![1 / 2] := by
  have hc : C.cartan 0 0 = 2 := C.cartan_diag 0
  have hdet : C.cartan.det ≠ 0 := by
    rw [Matrix.det_unique]
    change C.cartan 0 0 ≠ 0
    rw [hc]
    decide
  refine fundamental_eq_of_coroot C hdet fun α => ?_
  fin_cases α
  simp [hc]

/-- Example: in type `A₁`, for any symmetrizer, the element dual to `H` is `H / 2`: here
`(H, H) = 2` and `d = 1`. -/
theorem typeA1_dualCartanElement (C : CartanDatum (Fin 1)) :
    C.dualCartanElement 0 = ![1 / 2] := by
  have hd : (C.d 0 : ℝ) / ((⨅ k, C.d k : ℕ) : ℝ) = 1 := by
    rw [C.iInf_d_eq (i := 0) fun k => by rw [Subsingleton.elim k 0]]
    exact div_self (Nat.cast_ne_zero.2 (C.d_pos 0).ne')
  rw [← typeA1_fundamental C, ← smul_dualCartanElement C 0, hd, one_smul]

/-- Non-example: in type `A₁` the element `H` is not dual to itself: `(H, H) = 2`. -/
theorem typeA1_dualCartanElement_ne (C : CartanDatum (Fin 1)) :
    C.dualCartanElement 0 ≠ ![1] := by
  rw [typeA1_dualCartanElement]
  intro h
  have := congrFun h 0
  norm_num at this

/-! ### Type `A₂` -/

/-- Example: in type `A₂` the elements are `H̆_1 = (2H_1 + H_2) / 3` and
`H̆_2 = (H_1 + 2H_2) / 3`. -/
theorem typeA2_fundamental (C : CartanDatum (Fin 2)) (hC : C.cartan = !![2, -1; -1, 2]) :
    dualCartanElement.fundamental C 0 = ![2 / 3, 1 / 3] ∧
      dualCartanElement.fundamental C 1 = ![1 / 3, 2 / 3] := by
  have hdet : C.cartan.det ≠ 0 := by
    rw [hC]
    decide
  refine ⟨fundamental_eq_of_coroot C hdet fun α => ?_,
    fundamental_eq_of_coroot C hdet fun α => ?_⟩ <;> fin_cases α <;>
    simp [hC, Fin.sum_univ_two] <;> norm_num

/-- Example: in type `A₂`, where all `d_α = 1`, the dual elements are the `H̆_β`:
`(2H_1 + H_2) / 3` and `(H_1 + 2H_2) / 3`. -/
theorem typeA2_dualCartanElement :
    (typeA 2).dualCartanElement 0 = ![2 / 3, 1 / 3] ∧
      (typeA 2).dualCartanElement 1 = ![1 / 3, 2 / 3] := by
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have hm : (⨅ k, (typeA 2).d k) = 1 := (typeA 2).iInf_d_eq (i := 0) fun k => le_rfl
  have h := typeA2_fundamental (typeA 2) hc
  rw [← smul_dualCartanElement, ← smul_dualCartanElement, hm] at h
  have hd : ∀ β, (((typeA 2).d β : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := fun β => by
    change ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1
    norm_num
  rwa [hd, hd, one_smul, one_smul] at h

/-! ### Type `B₂` -/

/-- Example: in type `B₂`, with `α_1` short and `α_2` long, the elements are
`H̆_1 = H_1 + H_2 / 2` and `H̆_2 = H_1 + H_2`. -/
theorem typeB2_fundamental (C : CartanDatum (Fin 2)) (hC : C.cartan = !![2, -2; -1, 2]) :
    dualCartanElement.fundamental C 0 = ![1, 1 / 2] ∧
      dualCartanElement.fundamental C 1 = ![1, 1] := by
  have hdet : C.cartan.det ≠ 0 := by
    rw [hC]
    decide
  refine ⟨fundamental_eq_of_coroot C hdet fun α => ?_,
    fundamental_eq_of_coroot C hdet fun α => ?_⟩ <;> fin_cases α <;>
    simp [hC, Fin.sum_univ_two] <;> norm_num

/-- Example: in type `B₂`, with `d_1 = 1` and `d_2 = 2`, the dual elements are
`H̆_1 = H_1 + H_2 / 2` and `H̆_2 / 2 = (H_1 + H_2) / 2`. -/
theorem typeB2_dualCartanElement :
    typeB2.dualCartanElement 0 = ![1, 1 / 2] ∧ typeB2.dualCartanElement 1 = ![1 / 2, 1 / 2] := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : typeB2.d = ![1, 2] := rfl
  have hm : (⨅ k, typeB2.d k) = 1 :=
    typeB2.iInf_d_eq (i := 0) fun k => by rw [hd]; fin_cases k <;> simp
  have hdet : typeB2.cartan.det ≠ 0 := by
    rw [hc]
    decide
  refine ⟨(dualCartanElement_eq_iff typeB2 hdet 0 _).2 fun α => ?_,
    (dualCartanElement_eq_iff typeB2 hdet 1 _).2 fun α => ?_⟩ <;>
    rw [CartanDatum.normalizedForm_single_left, hm] <;> fin_cases α <;>
    simp [hc, hd, Fin.sum_univ_two] <;> norm_num

/-- Non-example: in type `B₂` the long Cartan element `H_2` has `(H_2, H̆_2) = 2`, so `H̆_2`
is not the element dual to it. -/
theorem typeB2_dualCartanElement_ne_fundamental :
    typeB2.normalizedForm (Pi.single 1 1) (dualCartanElement.fundamental typeB2 1) = 2 ∧
      typeB2.dualCartanElement 1 ≠ dualCartanElement.fundamental typeB2 1 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : typeB2.d = ![1, 2] := rfl
  have hm : (⨅ k, typeB2.d k) = 1 :=
    typeB2.iInf_d_eq (i := 0) fun k => by rw [hd]; fin_cases k <;> simp
  refine ⟨?_, ?_⟩
  · rw [(typeB2_fundamental typeB2 hc).2, CartanDatum.normalizedForm_single_left, hm]
    simp [hc, hd, Fin.sum_univ_two]
    norm_num
  · rw [typeB2_dualCartanElement.2, (typeB2_fundamental typeB2 hc).2]
    intro h
    have := congrFun h 0
    norm_num at this

/-! ### Type `G₂` -/

/-- Example: in type `G₂`, with `α_1` short and `α_2` long, the elements are
`H̆_1 = 2H_1 + H_2` and `H̆_2 = 3H_1 + 2H_2`, with integer coefficients. -/
theorem typeG2_fundamental (C : CartanDatum (Fin 2)) (hC : C.cartan = !![2, -3; -1, 2]) :
    dualCartanElement.fundamental C 0 = ![2, 1] ∧
      dualCartanElement.fundamental C 1 = ![3, 2] := by
  have hdet : C.cartan.det ≠ 0 := by
    rw [hC]
    decide
  refine ⟨fundamental_eq_of_coroot C hdet fun α => ?_,
    fundamental_eq_of_coroot C hdet fun α => ?_⟩ <;> fin_cases α <;>
    simp [hC, Fin.sum_univ_two] <;> norm_num

/-- Example: in type `G₂`, with `d_1 = 1` and `d_2 = 3`, the dual elements are
`H̆_1 = 2H_1 + H_2` and `H̆_2 / 3 = H_1 + 2H_2 / 3`. -/
theorem typeG2_dualCartanElement :
    typeG2.dualCartanElement 0 = ![2, 1] ∧ typeG2.dualCartanElement 1 = ![1, 2 / 3] := by
  have hc : typeG2.cartan = !![2, -3; -1, 2] := by decide
  have hd : typeG2.d = ![1, 3] := rfl
  have hm : (⨅ k, typeG2.d k) = 1 :=
    typeG2.iInf_d_eq (i := 0) fun k => by rw [hd]; fin_cases k <;> simp
  have hdet : typeG2.cartan.det ≠ 0 := by
    rw [hc]
    decide
  refine ⟨(dualCartanElement_eq_iff typeG2 hdet 0 _).2 fun α => ?_,
    (dualCartanElement_eq_iff typeG2 hdet 1 _).2 fun α => ?_⟩ <;>
    rw [CartanDatum.normalizedForm_single_left, hm] <;> fin_cases α <;>
    simp [hc, hd, Fin.sum_univ_two] <;> norm_num

/-! ### Outside finite type -/

/-- Non-example: in the affine type `A₁⁽¹⁾`, whose Cartan matrix is singular and which is not
the datum of a simple Lie algebra, no element of `h_ℝ` has the products `δ_αβ` with the `H_α`:
the `H_α` have no dual family, and the values are `0`. -/
theorem affineA1_dualCartanElement (β : Fin 2) :
    affineA1.dualCartanElement β = 0 ∧ dualCartanElement.fundamental affineA1 β = 0 ∧
      ¬ ∃ x : Fin 2 → ℝ, ∀ α, affineA1.normalizedForm (Pi.single α 1) x =
        if α = β then 1 else 0 := by
  have hc : affineA1.cartan = !![2, -2; -2, 2] := rfl
  have hdet : affineA1.cartan.det = 0 := by
    rw [hc]
    decide
  refine ⟨(dualCartanElement_eq_zero_iff _ β).2 hdet, fundamental_eq_zero _ hdet β, ?_⟩
  rintro ⟨x, hx⟩
  have hm : (⨅ k, affineA1.d k) = 1 := affineA1.iInf_d_eq (i := 0) fun k => le_rfl
  have h0 := hx 0
  have h1 := hx 1
  rw [CartanDatum.normalizedForm_single_left, hm] at h0 h1
  have hd : ∀ k, ((affineA1.d k : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := fun k => by
    change ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1
    norm_num
  rw [hd] at h0 h1
  simp [hc, Fin.sum_univ_two] at h0 h1
  fin_cases β <;> simp at h0 h1 <;> linarith

end DualCartanElementSanity

end CartanDatum

end QuantumGroup
