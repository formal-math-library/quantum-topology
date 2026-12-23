/-
Tests for simple Cartan data, the index, the invariant form on weights and the sum of positive
roots.
-/
import Canon.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for `Canon.QuantumInvariant.WeightForm`

The Cartan data of the types `A₁`, `A₂`, `B₂`, `G₂` are simple; a decomposable datum of rank
two, the affine datum `A₁⁽¹⁾` and the datum `A₁` with the symmetrizer `2` are not.  The
index, the invariant form on weights with its integer numerator and the sum of the positive
roots are computed for them, and the general relations with the invariant form between the root
lattice and the weight lattice are proved.  For every datum of finite type the index is
positive and is the order of the quotient of the weight lattice by the root lattice; for
`A₁ × A₁` it is `4`, the order of that group and not its exponent.  In `typeB2` and `typeG2`
the first simple root is the short one.

The form on weights is symmetric, bilinear and invariant under the simple reflections; for a
simple datum it is `(α_i, x) = d i * x i` on a simple root and a weight, so
`(ϖ_i, α_j) = δ i j * d i` and `(α_i, α_j) = d i * a i j`, and `D (x, y)` is the integer
numerator.  The form is invariant under the Weyl group, every root has the square length at
least `2` and the shortest roots have the square length `2` whatever the symmetrizers are; for a
singular Cartan matrix the form is `0`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace WeightFormSanity

/-- The coordinates of the weight of an element of the root lattice. -/
theorem toWeight_eq {I : Type*} [Fintype I] (C : CartanDatum I) (β : I → ℤ) (i : I) :
    C.toWeight β i = ∑ k, C.cartan i k * β k := by
  simp [toWeight, simpleRoot, Finset.sum_apply, mul_comm]

/-- The invariant form between the root lattice and the weight lattice, as a sum. -/
theorem form_eq {I : Type*} [Fintype I] (C : CartanDatum I) (β x : I → ℤ) :
    C.form β x = ∑ k, (C.d k : ℤ) * β k * x k := by
  unfold form
  refine Finset.sum_congr rfl fun k _ => ?_
  try simp only [Pi.mul_apply]
  ring

/-- The square length of an element of the root lattice, as a double sum. -/
theorem rootNorm_eq {I : Type*} [Fintype I] (C : CartanDatum I) (β : I → ℤ) :
    C.rootNorm β = ∑ k, (C.d k : ℤ) * β k * ∑ l, C.cartan k l * β l := by
  unfold rootNorm
  rw [form_eq]
  simp only [toWeight_eq]

/-- The scaled form as a double sum over the coordinates. -/
theorem scaledWeightForm_eq {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (x y : I → ℤ) :
    C.scaledWeightForm x y = ∑ i, ∑ j, x i * ((C.d i : ℤ) * C.cartan.adjugate i j) * y j := by
  simp only [scaledWeightForm, dotProduct, Matrix.mulVec, Matrix.diagonal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The datum of type `A₁` is simple. -/
theorem isSimple_typeA1 : (typeA 1).IsSimple := by
  refine ⟨?_, by decide, ⟨0, rfl⟩⟩
  intro β hβ
  have h0 : β 0 ≠ 0 := fun h => hβ (funext fun i => by fin_cases i; exact h)
  have e : (typeA 1).rootNorm β = 2 * β 0 ^ 2 := by
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    simp [rootNorm_eq, hc, hd]
    ring
  rw [e]
  positivity

/-- The datum of type `A₂` is simple. -/
theorem isSimple_typeA2 : (typeA 2).IsSimple := by
  refine ⟨?_, by decide, ⟨0, rfl⟩⟩
  intro β hβ
  have h : β 0 ≠ 0 ∨ β 1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hβ (funext fun i => by fin_cases i; exacts [hcon.1, hcon.2])
  have e : (typeA 2).rootNorm β = β 0 ^ 2 + β 1 ^ 2 + (β 0 - β 1) ^ 2 := by
    have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
    have hd : ∀ i, (typeA 2).d i = 1 := fun _ => rfl
    simp [rootNorm_eq, hc, hd, Fin.sum_univ_two]
    ring
  rw [e]
  rcases h with h | h <;> positivity

/-- The datum of type `B₂` is simple. -/
theorem isSimple_typeB2 : typeB2.IsSimple := by
  refine ⟨?_, by decide, ⟨0, rfl⟩⟩
  intro β hβ
  have h : β 0 ≠ 0 ∨ β 1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hβ (funext fun i => by fin_cases i; exacts [hcon.1, hcon.2])
  have e : typeB2.rootNorm β = 2 * (β 0 - β 1) ^ 2 + 2 * β 1 ^ 2 := by
    have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
    have hd : typeB2.d = ![1, 2] := rfl
    simp [rootNorm_eq, hc, hd, Fin.sum_univ_two]
    ring
  rw [e]
  rcases h with h | h
  · by_cases h1 : β 1 = 0
    · rw [h1]; simp; positivity
    · positivity
  · positivity

/-- The datum of type `G₂` is simple. -/
theorem isSimple_typeG2 : typeG2.IsSimple := by
  refine ⟨?_, by decide, ⟨0, rfl⟩⟩
  intro β hβ
  have h : β 0 ≠ 0 ∨ β 1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hβ (funext fun i => by fin_cases i; exacts [hcon.1, hcon.2])
  have e : 2 * typeG2.rootNorm β = (2 * β 0 - 3 * β 1) ^ 2 + 3 * β 1 ^ 2 := by
    have hc : typeG2.cartan = !![2, -3; -1, 2] := rfl
    have hd : typeG2.d = ![1, 3] := rfl
    simp [rootNorm_eq, hc, hd, Fin.sum_univ_two]
    ring
  have : 0 < (2 * β 0 - 3 * β 1) ^ 2 + 3 * β 1 ^ 2 := by
    rcases h with h | h
    · by_cases h1 : β 1 = 0
      · rw [h1]; simp; positivity
      · positivity
    · positivity
  linarith

/-- A datum on two nodes that are not joined in the Dynkin diagram, such as `A₁ × A₁`, is
decomposable and so not simple. -/
theorem not_isSimple_of_cartan_eq_zero (C : CartanDatum (Fin 2)) (h : C.cartan 0 1 = 0) :
    ¬ C.IsSimple := by
  intro hC
  have h1 := hC.2.1.2 {0} ⟨0, Finset.mem_singleton_self 0⟩ (fun i hi j hj => by
    rw [Finset.mem_singleton] at hi hj
    subst hi
    fin_cases j
    · exact absurd rfl hj
    · exact h)
  have h2 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h1 ▸ Finset.mem_univ 1
  simp at h2

/-- The datum `A₁ × A₁` with both symmetrizers `1` is of finite type and of index `4`, and it is
not simple: its Dynkin diagram is not connected. -/
theorem exists_isFiniteType_not_isSimple :
    ∃ C : CartanDatum (Fin 2), C.IsFiniteType ∧ (∃ i, C.d i = 1) ∧ C.index = 4 ∧
      ¬ C.IsSimple := by
  have hnonpos : ∀ i j : Fin 2, i ≠ j → (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j ≤ 0 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨ofSymm !![2, 0; 0, 2] (by decide) hnonpos (by decide), ?_, ⟨0, rfl⟩,
    by simp [index, ofSymm, Matrix.det_fin_two],
    not_isSimple_of_cartan_eq_zero _ (by simp [ofSymm])⟩
  intro β hβ
  have h : β 0 ≠ 0 ∨ β 1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hβ (funext fun i => by fin_cases i; exacts [hcon.1, hcon.2])
  have e : (ofSymm !![2, 0; 0, 2] (by decide) hnonpos (by decide) : CartanDatum (Fin 2)).rootNorm β
      = 2 * β 0 ^ 2 + 2 * β 1 ^ 2 := by
    simp [rootNorm_eq, ofSymm, Fin.sum_univ_two]
    ring
  rw [e]
  rcases h with h | h <;> positivity

/-- The affine datum `A₁⁽¹⁾` is not simple: the sum of the two simple roots has square length
zero. -/
theorem not_isSimple_affineA1 : ¬ affineA1.IsSimple := by
  intro h
  have h1 := h.1 (fun _ => 1) (fun hc => by simpa using congrFun hc 0)
  have hc : affineA1.cartan = !![2, -2; -2, 2] := rfl
  simp [rootNorm_eq, hc, Fin.sum_univ_two] at h1

/-- The datum of `sl₂` whose root has square length `4` is not simple in the normalised sense:
its only symmetrizer is `2`, not `1`. -/
theorem not_isSimple_of_d_eq_two (C : CartanDatum (Fin 1)) (h : C.d 0 = 2) : ¬ C.IsSimple := by
  rintro ⟨-, -, i, hi⟩
  fin_cases i
  simp [h] at hi

/-- A simple datum is of finite type and indecomposable. -/
theorem IsSimple.isFiniteType_and_isIndecomposable {I : Type*} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} (h : C.IsSimple) : C.IsFiniteType ∧ C.IsIndecomposable :=
  ⟨h.1, h.2.1⟩

/-- The index of `A₁` is `2`. -/
theorem index_typeA1 : (typeA 1).index = 2 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  simp [index, hc]

/-- The index of `A₂` is `3`. -/
theorem index_typeA2 : (typeA 2).index = 3 := by
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  simp [index, hc, Matrix.det_fin_two]

/-- The indices of `A₃` and `A₄` are `4` and `5`, the values `ℓ + 1` of the type `A_ℓ`. -/
theorem index_typeA3_typeA4 : (typeA 3).index = 4 ∧ (typeA 4).index = 5 := by
  unfold index
  constructor <;> decide +kernel

/-- The index of `B₂` is `2`. -/
theorem index_typeB2 : typeB2.index = 2 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  simp [index, hc, Matrix.det_fin_two]

/-- The index of `G₂` is `1`. -/
theorem index_typeG2 : typeG2.index = 1 := by
  have hc : typeG2.cartan = !![2, -3; -1, 2] := rfl
  simp [index, hc, Matrix.det_fin_two]

/-- The index of the affine datum `A₁⁽¹⁾` is `0`. -/
theorem index_affineA1 : affineA1.index = 0 := by
  have hc : affineA1.cartan = !![2, -2; -2, 2] := rfl
  simp [index, hc, Matrix.det_fin_two]

/-- For a Cartan datum of finite type the index is positive. -/
theorem index_pos_of_isFiniteType {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) : 0 < C.index :=
  C.index_pos hC

/-- For a Cartan datum of finite type the index is the order of the group `X / Y`: the number
of elements of the quotient of the weight lattice `X = I → ℤ` by the root lattice `Y`, the
subgroup generated by the simple roots. -/
theorem natCard_quotient_closure_range_simpleRoot {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) :
    (Nat.card ((I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) : ℤ) = C.index :=
  C.index_closure_range_simpleRoot hC

/-- The datum `A₁ × A₁`, where `X / Y` is the product of two groups of order `2`: the index is
`4`, the order of this group, and not `2`, its exponent, although twice every weight lies in the
root lattice. -/
theorem index_eq_four_of_cartan_eq (C : CartanDatum (Fin 2)) (h : C.cartan = !![2, 0; 0, 2]) :
    C.index = 4 ∧ ∀ x : Fin 2 → ℤ, (2 : ℤ) • x ∈ Set.range C.toWeight := by
  refine ⟨by simp [index, h, Matrix.det_fin_two], fun x => ⟨x, funext fun i => ?_⟩⟩
  rw [toWeight_eq, h]
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- On the image of the root lattice the scaled form is `D` times the invariant form between
the root lattice and the weight lattice: `D (β, x) = index * form β x`. -/
theorem scaledWeightForm_toWeight {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (β x : I → ℤ) : C.scaledWeightForm (C.toWeight β) x = C.index * C.form β x := by
  have key : ∀ k j, ∑ i, C.cartan k i * C.cartan.adjugate i j = if k = j then C.index else 0 := by
    intro k j
    have := congrFun (congrFun (Matrix.mul_adjugate C.cartan) k) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [this, index]
    split_ifs <;> simp
  calc C.scaledWeightForm (C.toWeight β) x
      = ∑ i, ∑ j, ∑ k, β k * ((C.d k : ℤ) * C.cartan k i) * C.cartan.adjugate i j * x j := by
        simp only [scaledWeightForm_eq, toWeight_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [← C.symm i k]
        ring
    _ = ∑ k, ∑ j, ∑ i, β k * ((C.d k : ℤ) * C.cartan k i) * C.cartan.adjugate i j * x j := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ k, ∑ j, β k * (C.d k : ℤ) * (∑ i, C.cartan k i * C.cartan.adjugate i j) * x j := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ k, β k * (C.d k : ℤ) * C.index * x k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [key]
        simp
    _ = C.index * C.form β x := by
        rw [form_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

/-- `D` times any weight lies in the root lattice: `D X ⊆ Y`. -/
theorem index_smul_mem_range_toWeight {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (x : I → ℤ) : C.index • x ∈ Set.range C.toWeight := by
  refine ⟨C.cartan.adjugate.mulVec x, funext fun i => ?_⟩
  have h : C.cartan.mulVec (C.cartan.adjugate.mulVec x) i = (C.cartan.det • x) i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [toWeight_eq, index, ← h]
  rfl

/-- In type `A₁` the root lattice has index `2 = D` in the weight lattice: a weight is in the
root lattice exactly when its coordinate is even. -/
theorem mem_range_toWeight_typeA1 (x : Fin 1 → ℤ) :
    x ∈ Set.range (typeA 1).toWeight ↔ (typeA 1).index ∣ x 0 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  have hi : (typeA 1).index = 2 := by simp [index, hc]
  rw [hi]
  constructor
  · rintro ⟨β, rfl⟩
    rw [toWeight_eq, hc]
    simp
  · rintro ⟨k, hk⟩
    refine ⟨fun _ => k, funext fun i => ?_⟩
    fin_cases i
    rw [toWeight_eq, hc]
    simp [hk]

/-- The Gram matrix of the fundamental weights of `B₂`, scaled by `D = 2`: the short fundamental
weight has `(ϖ₁, ϖ₁) = 1`, the long one `(ϖ₂, ϖ₂) = 2`, and `(ϖ₁, ϖ₂) = (ϖ₂, ϖ₁) = 1`. -/
theorem scaledWeightForm_typeB2_fundamental :
    typeB2.scaledWeightForm ![1, 0] ![1, 0] = 2 ∧ typeB2.scaledWeightForm ![1, 0] ![0, 1] = 2 ∧
      typeB2.scaledWeightForm ![0, 1] ![1, 0] = 2 ∧ typeB2.scaledWeightForm ![0, 1] ![0, 1] = 4 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : typeB2.d = ![1, 2] := rfl
  simp [scaledWeightForm_eq, hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]

/-- In type `A₁` the fundamental weight has `D (ϖ, ϖ) = 1`, that is `(ϖ, ϖ) = 1 / 2`. -/
theorem scaledWeightForm_typeA1 (x y : Fin 1 → ℤ) :
    (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
  simp [scaledWeightForm_eq, hc, hd, Matrix.adjugate_fin_one]

/-- In type `A₂` the scaled form is `2 x₀ y₀ + x₀ y₁ + x₁ y₀ + 2 x₁ y₁`: three times the form with
`(ϖ₁, ϖ₁) = 2 / 3` and `(ϖ₁, ϖ₂) = 1 / 3`. -/
theorem scaledWeightForm_typeA2 (x y : Fin 2 → ℤ) :
    (typeA 2).scaledWeightForm x y = 2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
  have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have hd : ∀ i, (typeA 2).d i = 1 := fun _ => rfl
  simp [scaledWeightForm_eq, hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]
  ring

/-- In type `B₂`, with the first simple root short, the scaled form is
`2 x₀ y₀ + 2 x₀ y₁ + 2 x₁ y₀ + 4 x₁ y₁`: twice the form with `(ϖ₁, ϖ₁) = 1`, `(ϖ₁, ϖ₂) = 1`,
`(ϖ₂, ϖ₂) = 2`. -/
theorem scaledWeightForm_typeB2 (x y : Fin 2 → ℤ) :
    typeB2.scaledWeightForm x y = 2 * x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 + 4 * x 1 * y 1 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : typeB2.d = ![1, 2] := rfl
  simp [scaledWeightForm_eq, hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]
  ring

/-- In type `G₂`, with the first simple root short, the scaled form is
`2 x₀ y₀ + 3 x₀ y₁ + 3 x₁ y₀ + 6 x₁ y₁`, which is the form itself since `D = 1`. -/
theorem scaledWeightForm_typeG2 (x y : Fin 2 → ℤ) :
    typeG2.scaledWeightForm x y = 2 * x 0 * y 0 + 3 * x 0 * y 1 + 3 * x 1 * y 0 + 6 * x 1 * y 1 := by
  have hc : typeG2.cartan = !![2, -3; -1, 2] := rfl
  have hd : typeG2.d = ![1, 3] := rfl
  simp [scaledWeightForm_eq, hc, hd, Matrix.adjugate_fin_two, Fin.sum_univ_two]
  ring

/-- The scaled form of `B₂` is symmetric. -/
theorem scaledWeightForm_typeB2_comm (x y : Fin 2 → ℤ) :
    typeB2.scaledWeightForm x y = typeB2.scaledWeightForm y x := by
  rw [scaledWeightForm_typeB2, scaledWeightForm_typeB2]
  ring

/-- For a simple datum, `D` times the form on weights is the integer numerator: the form takes
its values in `(1 / D) ℤ`. -/
theorem index_mul_weightForm_of_isSimple {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (x y : I → ℤ) :
    (C.index : ℚ) * C.weightForm x y = C.scaledWeightForm x y :=
  hC.index_mul_weightForm x y

/-- For a simple datum the form of the simple root `α_i` with a weight `x` is
`d i * ⟨x, α_i^∨⟩ = d i * x i`. -/
theorem weightForm_simpleRoot_of_isSimple {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (i : I) (x : I → ℤ) :
    C.weightForm (C.simpleRoot i) x = C.d i * x i := by
  rw [C.weightForm_simpleRoot_left (C.index_ne_zero hC.1), C.iInf_d_eq_one hC.2.2]
  simp

/-- For a simple datum the fundamental weights are dual to the simple roots in the sense
`(α_j, ϖ_i) = δ i j * d i`. -/
theorem weightForm_simpleRoot_single_of_isSimple {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (i j : I) :
    C.weightForm (C.simpleRoot j) (Pi.single i 1) = if i = j then (C.d i : ℚ) else 0 := by
  rw [weightForm_simpleRoot_of_isSimple C hC]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- For a simple datum the form on the simple roots is `(α_i, α_j) = d i * a i j`; so
`d i = (α_i, α_i) / 2`. -/
theorem weightForm_simpleRoot_simpleRoot_of_isSimple {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (i j : I) :
    C.weightForm (C.simpleRoot i) (C.simpleRoot j) = C.d i * C.cartan i j := by
  rw [weightForm_simpleRoot_of_isSimple C hC]
  rfl

/-- For a simple datum the form of an element `β` of the root lattice with a weight `x` is the
pairing `form β x` of the root lattice with the weight lattice. -/
theorem weightForm_toWeight_of_isSimple {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (β x : I → ℤ) :
    C.weightForm (C.toWeight β) x = C.form β x := by
  rw [C.weightForm_toWeight_left (C.index_ne_zero hC.1), C.iInf_d_eq_one hC.2.2]
  simp

/-- The normalisation: for a datum of finite type the shortest simple roots have the square
length `2`, whatever the symmetrizers are. -/
theorem weightForm_simpleRoot_self_of_isFiniteType {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (C : CartanDatum I) (hC : C.IsFiniteType) :
    (∃ i, C.weightForm (C.simpleRoot i) (C.simpleRoot i) = 2) ∧
      ∀ i, 2 ≤ C.weightForm (C.simpleRoot i) (C.simpleRoot i) :=
  ⟨C.exists_weightForm_simpleRoot_eq_two (C.index_ne_zero hC),
    C.two_le_weightForm_simpleRoot (C.index_ne_zero hC)⟩

/-- The normalisation on all roots: for a datum of finite type every root has the square length
at least `2`, and some root has the square length `2`; so the short roots are the roots of
square length `2`, whatever the symmetrizers are. -/
theorem weightForm_roots_of_isFiniteType {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (C : CartanDatum I) (hC : C.IsFiniteType) :
    (∀ β ∈ C.roots, 2 ≤ C.weightForm (C.toWeight β) (C.toWeight β)) ∧
      ∃ β ∈ C.roots, C.weightForm (C.toWeight β) (C.toWeight β) = 2 :=
  ⟨fun _ hβ => C.two_le_weightForm_of_mem_roots (C.index_ne_zero hC) hβ,
    C.exists_mem_roots_weightForm_eq_two (C.index_ne_zero hC)⟩

/-- The form on weights is invariant under the Weyl group. -/
theorem weightForm_weylGroup {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (x y : I → ℤ) :
    C.weightForm (w x) (w y) = C.weightForm x y :=
  C.weightForm_apply_apply_of_mem_weylGroup hw x y

/-- In rank one the simple root has the square length `2` for every choice of the
symmetrizer. -/
theorem weightForm_simpleRoot_fin_one (C : CartanDatum (Fin 1)) :
    C.weightForm (C.simpleRoot 0) (C.simpleRoot 0) = 2 := by
  have hD : C.index ≠ 0 := by
    have h2 : C.cartan 0 0 = 2 := C.cartan_diag 0
    simp [index, h2]
  obtain ⟨i, hi⟩ := C.exists_weightForm_simpleRoot_eq_two hD
  rwa [Subsingleton.elim i 0] at hi

/-- The form on weights is symmetric. -/
theorem weightForm_symm {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (x y : I → ℤ) : C.weightForm x y = C.weightForm y x :=
  C.weightForm_comm x y

/-- The form on weights is bilinear. -/
theorem weightForm_add_smul {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (m : ℤ) (x x' y : I → ℤ) :
    C.weightForm (x + m • x') y = C.weightForm x y + m * C.weightForm x' y ∧
      C.weightForm y (x + m • x') = C.weightForm y x + m * C.weightForm y x' := by
  rw [weightForm_add_left, weightForm_smul_left, weightForm_add_right, weightForm_smul_right]
  exact ⟨rfl, rfl⟩

/-- The form on weights is invariant under the simple reflections, so under the Weyl group. -/
theorem weightForm_simpleReflection_simpleReflection {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (i : I) (x y : I → ℤ) :
    C.weightForm (C.simpleReflection i x) (C.simpleReflection i y) = C.weightForm x y :=
  C.weightForm_simpleReflection i x y

/-- In type `A₁` the form on weights is `x₀ y₀ / 2`: the fundamental weight has
`(ϖ, ϖ) = 1 / 2`. -/
theorem weightForm_typeA1 (x y : Fin 1 → ℤ) :
    (typeA 1).weightForm x y = x 0 * y 0 / 2 := by
  rw [weightForm_eq_div _ ⟨0, rfl⟩, scaledWeightForm_typeA1, index_typeA1]
  push_cast
  ring

/-- In type `A₂` the form on weights is `(2 x₀ y₀ + x₀ y₁ + x₁ y₀ + 2 x₁ y₁) / 3`: the
fundamental weights have `(ϖ₁, ϖ₁) = 2 / 3` and `(ϖ₁, ϖ₂) = 1 / 3`. -/
theorem weightForm_typeA2 (x y : Fin 2 → ℤ) :
    (typeA 2).weightForm x y =
      (2 * x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1) / 3 := by
  rw [weightForm_eq_div _ ⟨0, rfl⟩, scaledWeightForm_typeA2, index_typeA2]
  push_cast
  ring

/-- In type `B₂`, with the first simple root short, the form on weights is
`x₀ y₀ + x₀ y₁ + x₁ y₀ + 2 x₁ y₁`: the fundamental weights have `(ϖ₁, ϖ₁) = 1`,
`(ϖ₁, ϖ₂) = 1` and `(ϖ₂, ϖ₂) = 2`. -/
theorem weightForm_typeB2 (x y : Fin 2 → ℤ) :
    typeB2.weightForm x y = x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1 := by
  rw [weightForm_eq_div _ ⟨0, rfl⟩, scaledWeightForm_typeB2, index_typeB2]
  push_cast
  ring

/-- In type `G₂`, with the first simple root short, the form on weights is
`2 x₀ y₀ + 3 x₀ y₁ + 3 x₁ y₀ + 6 x₁ y₁`, with integer values. -/
theorem weightForm_typeG2 (x y : Fin 2 → ℤ) :
    typeG2.weightForm x y = 2 * x 0 * y 0 + 3 * x 0 * y 1 + 3 * x 1 * y 0 + 6 * x 1 * y 1 := by
  rw [weightForm_eq_div _ ⟨0, rfl⟩, scaledWeightForm_typeG2, index_typeG2]
  push_cast
  ring

/-- The form on the weights of `A₂` is positive definite. -/
theorem weightForm_typeA2_self_pos (x : Fin 2 → ℤ) (hx : x ≠ 0) :
    0 < (typeA 2).weightForm x x := by
  rw [weightForm_typeA2]
  have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext fun i => by fin_cases i <;> simp [hcon.1, hcon.2])
  have h0 : (0 : ℚ) ≤ (x 0 : ℚ) ^ 2 := sq_nonneg _
  have h1 : (0 : ℚ) ≤ (x 1 : ℚ) ^ 2 := sq_nonneg _
  have h2 : (0 : ℚ) ≤ ((x 0 : ℚ) + x 1) ^ 2 := sq_nonneg _
  have hpos : (0 : ℚ) < (x 0 : ℚ) ^ 2 + (x 1 : ℚ) ^ 2 := by
    rcases h with h | h
    · have : (0 : ℚ) < (x 0 : ℚ) ^ 2 := by positivity
      linarith
    · have : (0 : ℚ) < (x 1 : ℚ) ^ 2 := by positivity
      linarith
  have e : (2 * (x 0 : ℚ) * x 0 + x 0 * x 1 + x 1 * x 0 + 2 * x 1 * x 1) / 3 =
      ((x 0 : ℚ) ^ 2 + (x 1 : ℚ) ^ 2 + ((x 0 : ℚ) + x 1) ^ 2) / 3 := by ring
  rw [e]
  positivity

/-- For the affine datum `A₁⁽¹⁾`, whose Cartan matrix is singular, the form on weights
is `0`. -/
theorem weightForm_affineA1 (x y : Fin 2 → ℤ) : affineA1.weightForm x y = 0 := by
  rw [weightForm, index_affineA1]
  simp

/-- The sum of the positive roots of `A₁` is the simple root. -/
theorem twoRho_typeA1 : (typeA 1).twoRho 0 = 1 := by
  rw [twoRho_apply_of_positiveRoots_eq _ positiveRoots_typeA1]
  rfl

/-- The sum of the positive roots `α₁`, `α₂`, `α₁ + α₂` of `A₂` is `2 α₁ + 2 α₂`. -/
theorem twoRho_typeA2 : (typeA 2).twoRho 0 = 2 ∧ (typeA 2).twoRho 1 = 2 := by
  constructor <;> rw [twoRho_apply_of_positiveRoots_eq _ positiveRoots_typeA2] <;> rfl

/-- The sum of the four positive roots of `B₂`, the first simple root being short, is
`4 α₁ + 3 α₂`. -/
theorem twoRho_typeB2 : typeB2.twoRho 0 = 4 ∧ typeB2.twoRho 1 = 3 := by
  constructor <;> rw [twoRho_apply_of_positiveRoots_eq _ positiveRoots_typeB2] <;> rfl

/-- The sum of the six positive roots of `G₂`, the first simple root being short, is
`10 α₁ + 6 α₂`. -/
theorem twoRho_typeG2 : typeG2.twoRho 0 = 10 ∧ typeG2.twoRho 1 = 6 := by
  constructor <;> rw [twoRho_apply_of_positiveRoots_eq _ positiveRoots_typeG2] <;> rfl

/-- The affine datum `A₁⁽¹⁾` has infinitely many positive roots, among them
`(n + 1) α₀ + n α₁` for every `n`. -/
theorem infinite_positiveRoots_affineA1 : affineA1.positiveRoots.Infinite := by
  have hinj : Function.Injective fun n : ℕ => (![(n : ℤ) + 1, (n : ℤ)] : Fin 2 → ℤ) := by
    intro m n h
    have h1 := congrFun h 1
    simpa using h1
  refine Set.infinite_of_injective_forall_mem hinj fun n => ⟨(mem_roots_affineA1 n).1, ?_⟩
  intro i
  fin_cases i
  · simp
    positivity
  · simp

/-- For the affine datum `A₁⁽¹⁾`, which has infinitely many positive roots, the sum of the
positive roots has its default value `0`. -/
theorem twoRho_affineA1 : affineA1.twoRho = 0 :=
  twoRho_eq_zero_of_infinite _ infinite_positiveRoots_affineA1

/-- For every Cartan datum of finite type the sum of the positive roots is twice the Weyl
vector `ρ`, the sum of the fundamental weights: `⟨2ρ, α_i^∨⟩ = 2` for every simple coroot. -/
theorem toWeight_twoRho_of_isFiniteType {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) : C.toWeight C.twoRho = 2 • C.rho ∧ ∀ i, C.toWeight C.twoRho i = 2 :=
  ⟨hC.toWeight_twoRho, hC.toWeight_twoRho_apply⟩

/-- For every Cartan datum of finite type `(2ρ, α_i) = 2 d i = (α_i, α_i)` for every simple
root. -/
theorem form_twoRho_simpleRoot_of_isFiniteType {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (i : I) :
    C.form C.twoRho (C.simpleRoot i) = 2 * C.d i ∧
      C.form C.twoRho (C.simpleRoot i) = C.rootNorm (Pi.single i 1) := by
  rw [rootNorm_single]
  exact ⟨hC.form_twoRho_simpleRoot i, hC.form_twoRho_simpleRoot i⟩

/-- For a simple datum the form on weights gives `(2ρ, α_i) = 2 d i`, the square length of the
simple root `α_i`. -/
theorem weightForm_twoRho_simpleRoot_of_isSimple {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (i : I) :
    C.weightForm (C.toWeight C.twoRho) (C.simpleRoot i) = 2 * C.d i ∧
      C.weightForm (C.toWeight C.twoRho) (C.simpleRoot i) =
        C.weightForm (C.simpleRoot i) (C.simpleRoot i) := by
  have h1 : C.weightForm (C.toWeight C.twoRho) (C.simpleRoot i) = 2 * C.d i := by
    rw [C.weightForm_toWeight_left (C.index_ne_zero hC.1), C.iInf_d_eq_one hC.2.2,
      hC.1.form_twoRho_simpleRoot]
    simp
  refine ⟨h1, ?_⟩
  rw [h1, C.weightForm_simpleRoot_self (C.index_ne_zero hC.1), C.iInf_d_eq_one hC.2.2]
  simp

/-- For every Cartan datum of finite type the coefficient of the sum of the positive roots on
the simple root `α_i` is `2 * (∑ j, adj i j) / D`: the sum is twice the sum of the fundamental
weights, and `adj i j / D` is the coefficient of the fundamental weight `ϖ_j` on `α_i`. -/
theorem index_mul_twoRho_of_isFiniteType {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (i : I) :
    C.index * C.twoRho i = 2 * ∑ j, C.cartan.adjugate i j :=
  hC.index_mul_twoRho i

/-- For every Cartan datum of finite type each simple root occurs in the sum of the positive
roots, so this sum is not `0` when there is a simple root. -/
theorem one_le_twoRho_of_isFiniteType {I : Type*} [Fintype I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (i : I) : 1 ≤ C.twoRho i ∧ C.twoRho ≠ 0 := by
  refine ⟨hC.one_le_twoRho i, fun h => ?_⟩
  have h1 := hC.one_le_twoRho i
  rw [h] at h1
  simp at h1

/-- In the types `A₁`, `A₂`, `B₂`, `G₂` the image of `twoRho` in the weight lattice has all its
coordinates in the fundamental weights equal to `2`: it is twice the Weyl vector. -/
theorem toWeight_twoRho :
    (∀ i, (typeA 1).toWeight (typeA 1).twoRho i = 2) ∧
      (∀ i, (typeA 2).toWeight (typeA 2).twoRho i = 2) ∧
        (∀ i, typeB2.toWeight typeB2.twoRho i = 2) ∧
          ∀ i, typeG2.toWeight typeG2.twoRho i = 2 := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have hc : (typeA 1).cartan = !![2] := by decide
    rw [toWeight_eq, hc]
    fin_cases i
    simp [twoRho_typeA1]
  · have hc : (typeA 2).cartan = !![2, -1; -1, 2] := by decide
    rw [toWeight_eq, hc, Fin.sum_univ_two, twoRho_typeA2.1, twoRho_typeA2.2]
    fin_cases i <;> simp
  · have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
    rw [toWeight_eq, hc, Fin.sum_univ_two, twoRho_typeB2.1, twoRho_typeB2.2]
    fin_cases i <;> simp
  · have hc : typeG2.cartan = !![2, -3; -1, 2] := rfl
    rw [toWeight_eq, hc, Fin.sum_univ_two, twoRho_typeG2.1, twoRho_typeG2.2]
    fin_cases i <;> simp

/-- In type `B₂` the sum of the positive roots pairs with the simple roots to `2 d i`:
`(2ρ, α₁) = 2` for the short root and `(2ρ, α₂) = 4` for the long one. -/
theorem form_twoRho_typeB2 :
    typeB2.form typeB2.twoRho (typeB2.simpleRoot 0) = 2 ∧
      typeB2.form typeB2.twoRho (typeB2.simpleRoot 1) = 4 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : typeB2.d = ![1, 2] := rfl
  rw [form_eq, form_eq, Fin.sum_univ_two, Fin.sum_univ_two, twoRho_typeB2.1, twoRho_typeB2.2]
  simp [simpleRoot, hc, hd]

end WeightFormSanity

end CartanDatum

end QuantumGroup
