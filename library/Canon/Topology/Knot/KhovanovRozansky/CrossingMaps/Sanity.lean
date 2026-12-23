import Canon.Topology.Knot.KhovanovRozansky.CrossingMaps
import Canon.KhovanovRozansky.Crossing.Sanity
import Canon.Topology.Knot.KhovanovRozansky.WideEdge.Sanity
import Canon.Lemmas.KhovanovRozansky.CrossingRoot
import Canon.Lemmas.KhovanovRozansky.ChiParameter
import Canon.Lemmas.KhovanovRozansky.ChiConstantTerm
import Canon.Lemmas.KhovanovRozansky.ChiUnique
import Canon.Lemmas.MatrixFactorization.TensorUnitHomotopy
import Mathlib.Tactic

/-!
# Tests for the maps `χ₀` and `χ₁` of a crossing

The two maps at the crossing alone are computed: their matrices for every `n`, the images of
single basis elements, and all entries for `n = 2` over `ℚ[x₁, x₂, x₃, x₄]`. They have degree `1`,
preserve parity and commute with the differentials. Both composites are homotopic to the
multiplication by `x₁ - x₃`. For `n ≥ 2` neither map is null-homotopic, and for four different
marks every homomorphism of degree `1` in the same direction is homotopic to one rational multiple
of it. The maps of the source
with another value of the integer parameter are homotopic to them, and they are the differentials
of the complexes of a positive and of a negative crossing. The pair for a factorization `M` of the
rest of a larger graph is computed on pure tensors; it is natural in `M`, has the same degree, and
its composites are again homotopic to the multiplication by `x₁ - x₃`; for the unit factorization
it is the pair at the crossing alone, under the unitors.
-/

namespace KhovanovRozansky

open CategoryTheory MatrixFactorization MvPolynomial TensorProduct

variable {ι : Type}

/-! ### Values -/

/-- Value. The map `χ₀` is given by the matrices `U₀`, on the even parts, and `U₁`, on the odd
parts, of the source with `μ = 0`: the rows of `U₀` are `(x₄ - x₂, 0)` and `(a₁, 1)` with
`a₁ = -u₂ + (u₁ + x₁ u₂ - π₂₃) / (x₁ - x₄)`, and the rows of `U₁` are `(x₄, -x₂)` and
`(-1, 1)`. -/
theorem crossingChi_zero_val (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingChi.zero n i₁ i₂ i₃ i₄).1 = Matrix.toLin' (Matrix.fromBlocks
      !![X i₄ - X i₂, 0;
        crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄) - wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄), 1]
      0 0 !![X i₄, -X i₂; -1, 1]) := by
  show Matrix.toLin' (Matrix.fromBlocks (chiZeroMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).1 0 0
    (chiZeroMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).2) = _
  congr 2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiZeroMatrices]

/-- Value. The map `χ₁` is given by the matrices `V₀`, on the even parts, and `V₁`, on the odd
parts, of the source with `λ = 0`: the rows of `V₀` are `(1, 0)` and `(a₂, x₁ - x₃)` with
`a₂ = (u₁ + x₁ u₂ - π₂₃) / (x₄ - x₁)`, and the rows of `V₁` are `(1, x₃)` and `(1, x₁)`. -/
theorem crossingChi_one_val (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingChi.one n i₁ i₂ i₃ i₄).1 = Matrix.toLin' (Matrix.fromBlocks
      !![1, 0; -crossingQuot n (X i₁) (X i₂) (X i₃) (X i₄), X i₁ - X i₃]
      0 0 !![1, X i₃; 1, X i₁]) := by
  show Matrix.toLin' (Matrix.fromBlocks (chiOneMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).1 0 0
    (chiOneMatrices n 0 (X i₁) (X i₂) (X i₃) (X i₄)).2) = _
  congr 2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiOneMatrices]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiOneMatrices]

/-- Value. The map `χ₀` sends the second basis element of the even part of `C(Γ⁰)`, the product
`ab` of the labels of the two arcs, to the second basis element `a'b'` of the even part of
`C(Γ¹)`. -/
theorem crossingChi_zero_apply_inl_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingChi.zero n i₁ i₂ i₃ i₄).1
        (Pi.single (Sum.inl 1) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
      = (Pi.single (Sum.inl 1) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) := by
  refine (congrArg (fun f : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) => f (Pi.single (Sum.inl 1) 1))
    (crossingChi_zero_val n i₁ i₂ i₃ i₄)).trans ?_
  simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext (i | i) <;> fin_cases i <;> simp

/-- Value. The map `χ₀` sends the first basis element `a` of the odd part of `C(Γ⁰)`, the label
of the arc from `x₄` to `x₁`, to `x₄ a' - b'`. -/
theorem crossingChi_zero_apply_inr_zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingChi.zero n i₁ i₂ i₃ i₄).1
        (Pi.single (Sum.inr 0) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
      = (Pi.single (Sum.inr 0) (X i₄) - Pi.single (Sum.inr 1) 1 :
          Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) := by
  refine (congrArg (fun f : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) => f (Pi.single (Sum.inr 0) 1))
    (crossingChi_zero_val n i₁ i₂ i₃ i₄)).trans ?_
  simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext (i | i) <;> fin_cases i <;> simp

/-- Value. The map `χ₁` sends the first basis element `a'` of the odd part of `C(Γ¹)` to the sum
`a + b` of the two basis elements of the odd part of `C(Γ⁰)`. -/
theorem crossingChi_one_apply_inr_zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingChi.one n i₁ i₂ i₃ i₄).1
        (Pi.single (Sum.inr 0) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
      = (Pi.single (Sum.inr 0) 1 + Pi.single (Sum.inr 1) 1 :
          Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) := by
  refine (congrArg (fun f : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) => f (Pi.single (Sum.inr 0) 1))
    (crossingChi_one_val n i₁ i₂ i₃ i₄)).trans ?_
  simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext (i | i) <;> fin_cases i <;> simp

/-- Value. The map `χ₁` sends the second basis element `b'` of the odd part of `C(Γ¹)` to
`x₃ a + x₁ b`. -/
theorem crossingChi_one_apply_inr_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingChi.one n i₁ i₂ i₃ i₄).1
        (Pi.single (Sum.inr 1) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ)
      = (Pi.single (Sum.inr 0) (X i₃) + Pi.single (Sum.inr 1) (X i₁) :
          Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) := by
  refine (congrArg (fun f : (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ]
      (Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) => f (Pi.single (Sum.inr 1) 1))
    (crossingChi_one_val n i₁ i₂ i₃ i₄)).trans ?_
  simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext (i | i) <;> fin_cases i <;> simp

/-- For `n = 2` and the four variables of `ℚ[x₁, x₂, x₃, x₄]` the quotient
`(u₁ + x₁ u₂ - π₂₃) / (x₁ - x₄)` is `x₁ - x₂ - 2 x₃ - x₄`. -/
theorem crossingQuot_two :
    crossingQuot 2 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)
      = X 0 - X 1 - 2 * X 2 - X 3 := by
  have hu := wideEdgeU_two (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)
  have h1 : wideEdgeU₁ 2 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)
      = (X 0 + X 1) ^ 2 + (X 0 + X 1) * (X 2 + X 3) + (X 2 + X 3) ^ 2 - 3 * (X 0 * X 1) :=
    hu.1
  have h2 : wideEdgeU₂ 2 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3) = -3 * (X 2 + X 3) :=
    hu.2
  have h := crossingQuot_mul_sub 2 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)
  have hne : (X 0 - X 3 : MvPolynomial (Fin 4) ℚ) ≠ 0 :=
    sub_ne_zero.mpr fun e => absurd (X_injective e) (by decide)
  refine mul_right_cancel₀ hne ?_
  rw [h, h1, h2]
  simp only [arcPoly, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Example. For `n = 2`, the case of `sl(3)`, and the marks `x₁, x₂, x₃, x₄` of
`ℚ[x₁, x₂, x₃, x₄]`, as in the source: `U₀` has the rows `(x₄ - x₂, 0)` and
`(x₁ - x₂ + x₃ + 2 x₄, 1)`, and `U₁` has the rows `(x₄, -x₂)` and `(-1, 1)`. -/
theorem crossingChi_zero_two :
    (crossingChi.zero 2 (0 : Fin 4) 1 2 3).1 = Matrix.toLin' (Matrix.fromBlocks
      !![X 3 - X 1, 0; X 0 - X 1 + X 2 + 2 * X 3, 1] 0 0 !![X 3, -X 1; -1, 1]) := by
  have h2 : wideEdgeU₂ 2 (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3) = -3 * (X 2 + X 3) :=
    (wideEdgeU_two (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)).2
  have e : (X 0 - X 1 - 2 * X 2 - X 3 - -3 * (X 2 + X 3) : MvPolynomial (Fin 4) ℚ)
      = X 0 - X 1 + X 2 + 2 * X 3 := by ring
  rw [crossingChi_zero_val, crossingQuot_two, h2, e]

/-- Example. For `n = 2` and the marks `x₁, x₂, x₃, x₄` of `ℚ[x₁, x₂, x₃, x₄]`: `V₀` has the rows
`(1, 0)` and `(-x₁ + x₂ + 2 x₃ + x₄, x₁ - x₃)`, and `V₁` has the rows `(1, x₃)` and
`(1, x₁)`. -/
theorem crossingChi_one_two :
    (crossingChi.one 2 (0 : Fin 4) 1 2 3).1 = Matrix.toLin' (Matrix.fromBlocks
      !![1, 0; -X 0 + X 1 + 2 * X 2 + X 3, X 0 - X 2] 0 0 !![1, X 2; 1, X 0]) := by
  have e : (-(X 0 - X 1 - 2 * X 2 - X 3) : MvPolynomial (Fin 4) ℚ)
      = -X 0 + X 1 + 2 * X 2 + X 3 := by ring
  rw [crossingChi_one_val, crossingQuot_two, e]

/-! ### Homomorphisms of degree `1` -/

/-- Property. As a map from `C(Γ⁰)` to `C(Γ¹)`, without a shift of the grading, `χ₀` preserves
parity and has degree `1`. -/
theorem isGradedMap_crossingChi_zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    IsGradedMap (resolutionZero n i₁ i₂ i₃ i₄).basis (resolutionZero n i₁ i₂ i₃ i₄).parity
      (resolutionZero n i₁ i₂ i₃ i₄).deg (resolutionOne n i₁ i₂ i₃ i₄).basis
      (resolutionOne n i₁ i₂ i₃ i₄).parity (resolutionOne n i₁ i₂ i₃ i₄).deg
      (crossingChi.zero n i₁ i₂ i₃ i₄).1 0 1 :=
  isGradedMap_of_deg_eq (crossingChi.zero n i₁ i₂ i₃ i₄).2.1 fun g h => by
    show (resolutionZero n i₁ i₂ i₃ i₄).deg g + 0 - ((resolutionOne n i₁ i₂ i₃ i₄).deg h + -1)
      = (resolutionZero n i₁ i₂ i₃ i₄).deg g + 1 - (resolutionOne n i₁ i₂ i₃ i₄).deg h
    ring

/-- Property. As a map from `C(Γ¹)` to `C(Γ⁰)`, without a shift of the grading, `χ₁` preserves
parity and has degree `1`. -/
theorem isGradedMap_crossingChi_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    IsGradedMap (resolutionOne n i₁ i₂ i₃ i₄).basis (resolutionOne n i₁ i₂ i₃ i₄).parity
      (resolutionOne n i₁ i₂ i₃ i₄).deg (resolutionZero n i₁ i₂ i₃ i₄).basis
      (resolutionZero n i₁ i₂ i₃ i₄).parity (resolutionZero n i₁ i₂ i₃ i₄).deg
      (crossingChi.one n i₁ i₂ i₃ i₄).1 0 1 :=
  isGradedMap_of_deg_eq (crossingChi.one n i₁ i₂ i₃ i₄).2.1 fun g h => by
    show (resolutionOne n i₁ i₂ i₃ i₄).deg g + 0 - ((resolutionZero n i₁ i₂ i₃ i₄).deg h + -1)
      = (resolutionOne n i₁ i₂ i₃ i₄).deg g + 1 - (resolutionZero n i₁ i₂ i₃ i₄).deg h
    ring

/-- Property. The map `χ₀` commutes with the differentials of `C(Γ⁰)` and `C(Γ¹)`. -/
theorem crossingChi_zero_comp_d (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingChi.zero n i₁ i₂ i₃ i₄).1 ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d
      = (resolutionOne n i₁ i₂ i₃ i₄).d ∘ₗ (crossingChi.zero n i₁ i₂ i₃ i₄).1 :=
  (crossingChi.zero n i₁ i₂ i₃ i₄).2.2

/-- Property. The map `χ₁` commutes with the differentials of `C(Γ¹)` and `C(Γ⁰)`. -/
theorem crossingChi_one_comp_d (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingChi.one n i₁ i₂ i₃ i₄).1 ∘ₗ (resolutionOne n i₁ i₂ i₃ i₄).d
      = (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ (crossingChi.one n i₁ i₂ i₃ i₄).1 :=
  (crossingChi.one n i₁ i₂ i₃ i₄).2.2

/-! ### The composites -/

/-- Property. The composite `χ₁ χ₀` is homotopic to the multiplication by `x₁ - x₃` on `C(Γ⁰)`:
the difference is `h d + d h` for a map `h` that reverses parity and has degree `1 - n`. -/
theorem crossingChi_one_comp_crossingChi_zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ h : (resolutionZero n i₁ i₂ i₃ i₄).carrier
        →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier,
      IsGradedMap (resolutionZero n i₁ i₂ i₃ i₄).basis (resolutionZero n i₁ i₂ i₃ i₄).parity
          (resolutionZero n i₁ i₂ i₃ i₄).deg (resolutionZero n i₁ i₂ i₃ i₄).basis
          (resolutionZero n i₁ i₂ i₃ i₄).parity (resolutionZero n i₁ i₂ i₃ i₄).deg h 1 (1 - n)
        ∧ ((crossingChi.one n i₁ i₂ i₃ i₄).1 ∘ₗ (crossingChi.zero n i₁ i₂ i₃ i₄).1 :
              (resolutionZero n i₁ i₂ i₃ i₄).carrier
                →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier)
            - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id
          = h ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d + (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ h :=
  ⟨chiHomotopyZero n i₁ i₂ i₃ i₄,
    isGradedMap_of_deg_eq (isGradedMap_chiHomotopyZero n i₁ i₂ i₃ i₄ 0) (fun g h => by
      show (resolutionZero n i₁ i₂ i₃ i₄).deg g + 0 + (1 - (n : ℤ))
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h + 0)
        = (resolutionZero n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ))
          - (resolutionZero n i₁ i₂ i₃ i₄).deg h
      ring),
    chiOne_comp_chiZero_sub_smul n i₁ i₂ i₃ i₄⟩

/-- Property. The composite `χ₀ χ₁` is homotopic to the multiplication by `x₁ - x₃` on `C(Γ¹)`:
the difference is `h d + d h` for a map `h` that reverses parity and has degree `1 - n`. -/
theorem crossingChi_zero_comp_crossingChi_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ h : (resolutionOne n i₁ i₂ i₃ i₄).carrier
        →ₗ[MvPolynomial ι ℚ] (resolutionOne n i₁ i₂ i₃ i₄).carrier,
      IsGradedMap (resolutionOne n i₁ i₂ i₃ i₄).basis (resolutionOne n i₁ i₂ i₃ i₄).parity
          (resolutionOne n i₁ i₂ i₃ i₄).deg (resolutionOne n i₁ i₂ i₃ i₄).basis
          (resolutionOne n i₁ i₂ i₃ i₄).parity (resolutionOne n i₁ i₂ i₃ i₄).deg h 1 (1 - n)
        ∧ ((crossingChi.zero n i₁ i₂ i₃ i₄).1 ∘ₗ (crossingChi.one n i₁ i₂ i₃ i₄).1 :
              (resolutionOne n i₁ i₂ i₃ i₄).carrier
                →ₗ[MvPolynomial ι ℚ] (resolutionOne n i₁ i₂ i₃ i₄).carrier)
            - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id
          = h ∘ₗ (resolutionOne n i₁ i₂ i₃ i₄).d + (resolutionOne n i₁ i₂ i₃ i₄).d ∘ₗ h :=
  ⟨chiHomotopyOne n i₁ i₂ i₃ i₄,
    isGradedMap_of_deg_eq (isGradedMap_chiHomotopyOne n i₁ i₂ i₃ i₄ 0) (fun g h => by
      show (resolutionOne n i₁ i₂ i₃ i₄).deg g + 0 + (1 - (n : ℤ))
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h + 0)
        = (resolutionOne n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ))
          - (resolutionOne n i₁ i₂ i₃ i₄).deg h
      ring),
    chiZero_comp_chiOne_sub_smul n i₁ i₂ i₃ i₄⟩

/-! ### Not null-homotopic -/

/-- Property. For `n ≥ 2` the map `χ₀` is not of the form `h d + d h` for any linear map `h`
from the module of `C(Γ⁰)` to the module of `C(Γ¹)`: the entries of the differentials have no
constant terms, and `χ₀` sends `ab` to `a'b'`. -/
theorem crossingChi_zero_ne_comp_add_comp {n : ℕ} (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι)
    (h : (resolutionZero n i₁ i₂ i₃ i₄).carrier
      →ₗ[MvPolynomial ι ℚ] (resolutionOne n i₁ i₂ i₃ i₄).carrier) :
    (crossingChi.zero n i₁ i₂ i₃ i₄).1
      ≠ h ∘ₗ (resolutionZero n i₁ i₂ i₃ i₄).d + (resolutionOne n i₁ i₂ i₃ i₄).d ∘ₗ h := by
  intro e
  have hU := map_constantCoeff_eq_zero_of_eq_comp_add_comp
    (map_constantCoeff_resolutionZero (by omega) i₁ i₂ i₃ i₄)
    (map_constantCoeff_resolutionOne hn i₁ i₂ i₃ i₄) h
    ((crossingChi_zero_val n i₁ i₂ i₃ i₄).symm.trans e)
  have h1 := congrFun (congrFun hU (Sum.inl 1)) (Sum.inl 1)
  simp at h1

/-- Property. For `n ≥ 2` the map `χ₁` is not of the form `h d + d h` for any linear map `h`
from the module of `C(Γ¹)` to the module of `C(Γ⁰)`. -/
theorem crossingChi_one_ne_comp_add_comp {n : ℕ} (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι)
    (h : (resolutionOne n i₁ i₂ i₃ i₄).carrier
      →ₗ[MvPolynomial ι ℚ] (resolutionZero n i₁ i₂ i₃ i₄).carrier) :
    (crossingChi.one n i₁ i₂ i₃ i₄).1
      ≠ h ∘ₗ (resolutionOne n i₁ i₂ i₃ i₄).d + (resolutionZero n i₁ i₂ i₃ i₄).d ∘ₗ h := by
  intro e
  have hU := map_constantCoeff_eq_zero_of_eq_comp_add_comp
    (map_constantCoeff_resolutionOne hn i₁ i₂ i₃ i₄)
    (map_constantCoeff_resolutionZero (by omega) i₁ i₂ i₃ i₄) h
    ((crossingChi_one_val n i₁ i₂ i₃ i₄).symm.trans e)
  have h1 := congrFun (congrFun hU (Sum.inl 0)) (Sum.inl 0)
  simp at h1

/-- Non-example. For `n ≥ 2` the map `χ₀` is not homotopic to the zero homomorphism. -/
theorem not_homotopic_crossingChi_zero_zero {n : ℕ} (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι) :
    ¬ GradedFactorization.Homotopic (crossingChi.zero n i₁ i₂ i₃ i₄) 0 := by
  rintro ⟨h, -, e⟩
  exact crossingChi_zero_ne_comp_add_comp hn i₁ i₂ i₃ i₄ h ((sub_zero _).symm.trans e)

/-- Non-example. For `n ≥ 2` the map `χ₁` is not homotopic to the zero homomorphism. -/
theorem not_homotopic_crossingChi_one_zero {n : ℕ} (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι) :
    ¬ GradedFactorization.Homotopic (crossingChi.one n i₁ i₂ i₃ i₄) 0 := by
  rintro ⟨h, -, e⟩
  exact crossingChi_one_ne_comp_add_comp hn i₁ i₂ i₃ i₄ h ((sub_zero _).symm.trans e)

/-! ### Unique up to homotopy and a factor -/

/-- Property. For `n ≥ 2` and four different marks `χ₀` is, up to homotopy and a rational factor,
the only homomorphism from `C(Γ⁰)` to `C(Γ¹)` of degree `1`: every such homomorphism `f` is
homotopic to `c χ₀` for exactly one rational number `c`. -/
theorem existsUnique_homotopic_smul_crossingChi_zero {n : ℕ} (hn : 2 ≤ n) {i₁ i₂ i₃ i₄ : ι}
    (hi : [i₁, i₂, i₃, i₄].Nodup)
    (f : resolutionZero n i₁ i₂ i₃ i₄ ⟶ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-1)) :
    ∃! c : ℚ, ∃ g : resolutionZero n i₁ i₂ i₃ i₄ ⟶
        (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-1),
      g.1 = (C c : MvPolynomial ι ℚ) • (crossingChi.zero n i₁ i₂ i₃ i₄).1
        ∧ GradedFactorization.Homotopic f g := by
  obtain ⟨c, hc⟩ := exists_homotopic_smul_chiZero hn hi f
  obtain ⟨g, hg⟩ := exists_eq_C_smul (crossingChi.zero n i₁ i₂ i₃ i₄) c
  refine ⟨c, ⟨g, hg, hc g hg⟩, ?_⟩
  rintro c' ⟨g', hg', h'⟩
  exact eq_of_homotopic_C_smul (not_homotopic_crossingChi_zero_zero hn i₁ i₂ i₃ i₄) hg' hg
    (h'.symm.trans (hc g hg))

/-- Property. For `n ≥ 2` and four different marks `χ₁` is, up to homotopy and a rational factor,
the only homomorphism from `C(Γ¹)` to `C(Γ⁰)` of degree `1`: every such homomorphism `f` is
homotopic to `c χ₁` for exactly one rational number `c`. -/
theorem existsUnique_homotopic_smul_crossingChi_one {n : ℕ} (hn : 2 ≤ n) {i₁ i₂ i₃ i₄ : ι}
    (hi : [i₁, i₂, i₃, i₄].Nodup)
    (f : resolutionOne n i₁ i₂ i₃ i₄ ⟶ (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (-1)) :
    ∃! c : ℚ, ∃ g : resolutionOne n i₁ i₂ i₃ i₄ ⟶
        (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (-1),
      g.1 = (C c : MvPolynomial ι ℚ) • (crossingChi.one n i₁ i₂ i₃ i₄).1
        ∧ GradedFactorization.Homotopic f g := by
  obtain ⟨c, hc⟩ := exists_homotopic_smul_chiOne hn hi f
  obtain ⟨g, hg⟩ := exists_eq_C_smul (crossingChi.one n i₁ i₂ i₃ i₄) c
  refine ⟨c, ⟨g, hg, hc g hg⟩, ?_⟩
  rintro c' ⟨g', hg', h'⟩
  exact eq_of_homotopic_C_smul (not_homotopic_crossingChi_one_zero hn i₁ i₂ i₃ i₄) hg' hg
    (h'.symm.trans (hc g hg))

/-! ### The parameter, and the complex of a crossing -/

/-- Property. The map `χ₀` of the source with any value `μ` of its integer parameter, taken as a
homomorphism from `C(Γ⁰)` to `C(Γ¹)` with the grading shifted down by `1`, is homotopic to `χ₀`:
the choice `μ = 0` does not matter up to homotopy. -/
theorem exists_homotopic_crossingChi_zero (n : ℕ) (μ : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ f : resolutionZero n i₁ i₂ i₃ i₄ ⟶ (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-1),
      f.1 = (chiZeroB n μ i₁ i₂ i₃ i₄).1
        ∧ GradedFactorization.Homotopic f (crossingChi.zero n i₁ i₂ i₃ i₄) := by
  obtain ⟨h, hh, e⟩ := homotopic_chiZero n μ i₁ i₂ i₃ i₄
  refine ⟨⟨(chiZeroB n μ i₁ i₂ i₃ i₄).1,
    isGradedMap_of_deg_eq (chiZeroB n μ i₁ i₂ i₃ i₄).2.1 (fun g h' => ?_),
    (chiZeroB n μ i₁ i₂ i₃ i₄).2.2⟩, rfl, h, isGradedMap_of_deg_eq hh (fun g h' => ?_), e⟩
  · show (resolutionZero n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ)) + 0
        - ((resolutionOne n i₁ i₂ i₃ i₄).deg h' + -(n : ℤ))
      = (resolutionZero n i₁ i₂ i₃ i₄).deg g + 0 - ((resolutionOne n i₁ i₂ i₃ i₄).deg h' + -1)
    ring
  · show (resolutionZero n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ)) + -((n : ℤ) + 1)
        - ((resolutionOne n i₁ i₂ i₃ i₄).deg h' + -(n : ℤ))
      = (resolutionZero n i₁ i₂ i₃ i₄).deg g + -((n : ℤ) + 1)
        - ((resolutionOne n i₁ i₂ i₃ i₄).deg h' + -1)
    ring

/-- Property. The map `χ₁` of the source with any value `λ` of its integer parameter, taken as a
homomorphism from `C(Γ¹)` to `C(Γ⁰)` with the grading shifted down by `1`, is homotopic to
`χ₁`. -/
theorem exists_homotopic_crossingChi_one (n : ℕ) (l : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    ∃ f : resolutionOne n i₁ i₂ i₃ i₄ ⟶ (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (-1),
      f.1 = (chiOneB n l i₁ i₂ i₃ i₄).1
        ∧ GradedFactorization.Homotopic f (crossingChi.one n i₁ i₂ i₃ i₄) := by
  obtain ⟨h, hh, e⟩ := homotopic_chiOne n l i₁ i₂ i₃ i₄
  refine ⟨⟨(chiOneB n l i₁ i₂ i₃ i₄).1,
    isGradedMap_of_deg_eq (chiOneB n l i₁ i₂ i₃ i₄).2.1 (fun g h' => ?_),
    (chiOneB n l i₁ i₂ i₃ i₄).2.2⟩, rfl, h, isGradedMap_of_deg_eq hh (fun g h' => ?_), e⟩
  · show (resolutionOne n i₁ i₂ i₃ i₄).deg g + (n : ℤ) + 0
        - ((resolutionZero n i₁ i₂ i₃ i₄).deg h' + ((n : ℤ) - 1))
      = (resolutionOne n i₁ i₂ i₃ i₄).deg g + 0 - ((resolutionZero n i₁ i₂ i₃ i₄).deg h' + -1)
    ring
  · show (resolutionOne n i₁ i₂ i₃ i₄).deg g + (n : ℤ) + -((n : ℤ) + 1)
        - ((resolutionZero n i₁ i₂ i₃ i₄).deg h' + ((n : ℤ) - 1))
      = (resolutionOne n i₁ i₂ i₃ i₄).deg g + -((n : ℤ) + 1)
        - ((resolutionZero n i₁ i₂ i₃ i₄).deg h' + -1)
    ring

/-- Link. The differential of the complex `crossingComplexB` of a positive crossing, from its
term in degree `0` to its term in degree `1`, is the map `χ₀`. -/
theorem positiveCrossingMap_eq_crossingChi_zero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    positiveCrossingMap n i₁ i₂ i₃ i₄ = (crossingChi.zero n i₁ i₂ i₃ i₄).1 := by
  unfold positiveCrossingMap
  rw [positiveCrossingHom_eq]
  rfl

/-- Link. The differential of the complex `crossingComplexB` of a negative crossing, from its
term in degree `-1` to its term in degree `0`, is the map `χ₁`. -/
theorem negativeCrossingMap_eq_crossingChi_one (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    negativeCrossingMap n i₁ i₂ i₃ i₄ = (crossingChi.one n i₁ i₂ i₃ i₄).1 := by
  unfold negativeCrossingMap
  rw [negativeCrossingHom_eq]
  rfl

/-! ### The pair, for a factorization of the rest of the graph -/

/-- Value. On a pure tensor `x ⊗ m`, with `x` in the module of `C(Γ⁰)` and `m` in the module of
the factorization `M` of the rest of the graph, the first map of the pair is `χ₀` on `x` and the
identity on `m`. -/
theorem crossingChi_fst_tmul (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) (x : (resolutionZero n i₁ i₂ i₃ i₄).carrier)
    (m : M.carrier) :
    (crossingChi n i₁ i₂ i₃ i₄ M).1.1 (x ⊗ₜ[MvPolynomial ι ℚ] m)
      = (crossingChi.zero n i₁ i₂ i₃ i₄).1 x ⊗ₜ[MvPolynomial ι ℚ] m :=
  rfl

/-- Value. On a pure tensor `x ⊗ m`, with `x` in the module of `C(Γ¹)`, the second map of the
pair is `χ₁` on `x` and the identity on `m`. -/
theorem crossingChi_snd_tmul (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) (x : (resolutionOne n i₁ i₂ i₃ i₄).carrier)
    (m : M.carrier) :
    (crossingChi n i₁ i₂ i₃ i₄ M).2.1 (x ⊗ₜ[MvPolynomial ι ℚ] m)
      = (crossingChi.one n i₁ i₂ i₃ i₄).1 x ⊗ₜ[MvPolynomial ι ℚ] m :=
  rfl

/-- Value. The first map of the pair sends `a ⊗ m`, for the first basis element `a` of the odd
part of `C(Γ⁰)`, to `(x₄ a' - b') ⊗ m`. -/
theorem crossingChi_fst_single_tmul (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) (m : M.carrier) :
    (crossingChi n i₁ i₂ i₃ i₄ M).1.1
        ((Pi.single (Sum.inr 0) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] m)
      = (Pi.single (Sum.inr 0) (X i₄) - Pi.single (Sum.inr 1) 1 :
          Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] m :=
  (crossingChi_fst_tmul n i₁ i₂ i₃ i₄ M _ m).trans
    (congrArg (fun y : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ => y ⊗ₜ[MvPolynomial ι ℚ] m)
      (crossingChi_zero_apply_inr_zero n i₁ i₂ i₃ i₄))

/-- Value. The second map of the pair sends `b' ⊗ m`, for the second basis element `b'` of the
odd part of `C(Γ¹)`, to `(x₃ a + x₁ b) ⊗ m`. -/
theorem crossingChi_snd_single_tmul (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) (m : M.carrier) :
    (crossingChi n i₁ i₂ i₃ i₄ M).2.1
        ((Pi.single (Sum.inr 1) 1 : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] m)
      = (Pi.single (Sum.inr 0) (X i₃) + Pi.single (Sum.inr 1) (X i₁) :
          Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ) ⊗ₜ[MvPolynomial ι ℚ] m :=
  (crossingChi_snd_tmul n i₁ i₂ i₃ i₄ M _ m).trans
    (congrArg (fun y : Fin 2 ⊕ Fin 2 → MvPolynomial ι ℚ => y ⊗ₜ[MvPolynomial ι ℚ] m)
      (crossingChi_one_apply_inr_one n i₁ i₂ i₃ i₄))

open GradedFactorization in
/-- Example. The crossing alone: for the unit factorization, the polynomial ring in even parity
and degree `0` with zero differential, the first map of the pair is `χ₀` under the right unitors
`C(Γ) ⊗ R ≅ C(Γ)`. -/
theorem crossingChi_tensorUnit_fst_comp_rightUnitor (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (ofEqFunctor (add_zero _)).map (crossingChi n i₁ i₂ i₃ i₄ (tensorUnit ι n)).1
        ≫ (tensorRightUnitor ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-1))
            (add_zero _) rfl).hom
      = (tensorRightUnitor (resolutionZero n i₁ i₂ i₃ i₄) (add_zero _) rfl).hom
        ≫ (ofEqFunctor rfl).map (crossingChi.zero n i₁ i₂ i₃ i₄) :=
  tensorRightUnitor_hom_naturality _ _ _

open GradedFactorization in
/-- Example. The crossing alone: for the unit factorization the second map of the pair is `χ₁`
under the right unitors `C(Γ) ⊗ R ≅ C(Γ)`. -/
theorem crossingChi_tensorUnit_snd_comp_rightUnitor (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (ofEqFunctor (add_zero _)).map (crossingChi n i₁ i₂ i₃ i₄ (tensorUnit ι n)).2
        ≫ (tensorRightUnitor ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift (-1))
            (add_zero _) rfl).hom
      = (tensorRightUnitor (resolutionOne n i₁ i₂ i₃ i₄) (add_zero _) rfl).hom
        ≫ (ofEqFunctor rfl).map (crossingChi.one n i₁ i₂ i₃ i₄) :=
  tensorRightUnitor_hom_naturality _ _ _

open GradedFactorization in
/-- Property. The pair is natural in the factorization of the rest of the graph: both maps
commute with `id ⊗ f` for every homomorphism `f : M → M'`. -/
theorem crossingChi_comp_tensorMap_id (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    {M M' : GradedFactorization ι n w} (f : M ⟶ M') :
    (crossingChi n i₁ i₂ i₃ i₄ M).1 ≫ tensorMap (𝟙 _) f
        = tensorMap (𝟙 _) f ≫ (crossingChi n i₁ i₂ i₃ i₄ M').1
      ∧ (crossingChi n i₁ i₂ i₃ i₄ M).2 ≫ tensorMap (𝟙 _) f
        = tensorMap (𝟙 _) f ≫ (crossingChi n i₁ i₂ i₃ i₄ M').2 := by
  constructor
  · show tensorMap (crossingChi.zero n i₁ i₂ i₃ i₄) (𝟙 M) ≫ tensorMap (𝟙 _) f
      = tensorMap (𝟙 _) f ≫ tensorMap (crossingChi.zero n i₁ i₂ i₃ i₄) (𝟙 M')
    rw [← tensorMap_comp, ← tensorMap_comp, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]
  · show tensorMap (crossingChi.one n i₁ i₂ i₃ i₄) (𝟙 M) ≫ tensorMap (𝟙 _) f
      = tensorMap (𝟙 _) f ≫ tensorMap (crossingChi.one n i₁ i₂ i₃ i₄) (𝟙 M')
    rw [← tensorMap_comp, ← tensorMap_comp, Category.comp_id, Category.id_comp,
      Category.comp_id, Category.id_comp]

/-- Property. Without the shifts of the grading, both maps of the pair preserve parity and have
degree `1` for the parities and degrees of the tensor products with `M`. -/
theorem isGradedMap_crossingChi (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) :
    IsGradedMap ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).basis
        ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).parity
        ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).deg
        ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).basis
        ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).parity
        ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).deg (crossingChi n i₁ i₂ i₃ i₄ M).1.1 0 1
      ∧ IsGradedMap ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).basis
        ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).parity
        ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).deg
        ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).basis
        ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).parity
        ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).deg (crossingChi n i₁ i₂ i₃ i₄ M).2.1 0 1 :=
  ⟨isGradedMap_of_deg_eq (crossingChi n i₁ i₂ i₃ i₄ M).1.2.1 fun g h => by
      show (resolutionZero n i₁ i₂ i₃ i₄).deg g.1 + M.deg g.2 + 0
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h.1 + -1 + M.deg h.2)
        = (resolutionZero n i₁ i₂ i₃ i₄).deg g.1 + M.deg g.2 + 1
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h.1 + M.deg h.2)
      ring,
    isGradedMap_of_deg_eq (crossingChi n i₁ i₂ i₃ i₄ M).2.2.1 fun g h => by
      show (resolutionOne n i₁ i₂ i₃ i₄).deg g.1 + M.deg g.2 + 0
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h.1 + -1 + M.deg h.2)
        = (resolutionOne n i₁ i₂ i₃ i₄).deg g.1 + M.deg g.2 + 1
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h.1 + M.deg h.2)
      ring⟩

/-- The second map of the pair after the first is `(χ₁ χ₀) ⊗ id`. -/
theorem crossingChi_snd_comp_fst (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) :
    ((crossingChi n i₁ i₂ i₃ i₄ M).2.1 ∘ₗ (crossingChi n i₁ i₂ i₃ i₄ M).1.1 :
        ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).carrier
          →ₗ[MvPolynomial ι ℚ] ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).carrier)
      = TensorProduct.map
          ((crossingChi.one n i₁ i₂ i₃ i₄).1 ∘ₗ (crossingChi.zero n i₁ i₂ i₃ i₄).1)
          LinearMap.id := by
  apply TensorProduct.ext'
  intro x m
  exact (congrArg (crossingChi n i₁ i₂ i₃ i₄ M).2.1
    (crossingChi_fst_tmul n i₁ i₂ i₃ i₄ M x m)).trans (crossingChi_snd_tmul n i₁ i₂ i₃ i₄ M _ m)

/-- The first map of the pair after the second is `(χ₀ χ₁) ⊗ id`. -/
theorem crossingChi_fst_comp_snd (n : ℕ) (i₁ i₂ i₃ i₄ : ι) {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) :
    ((crossingChi n i₁ i₂ i₃ i₄ M).1.1 ∘ₗ (crossingChi n i₁ i₂ i₃ i₄ M).2.1 :
        ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).carrier
          →ₗ[MvPolynomial ι ℚ] ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).carrier)
      = TensorProduct.map
          ((crossingChi.zero n i₁ i₂ i₃ i₄).1 ∘ₗ (crossingChi.one n i₁ i₂ i₃ i₄).1)
          LinearMap.id := by
  apply TensorProduct.ext'
  intro x m
  exact (congrArg (crossingChi n i₁ i₂ i₃ i₄ M).1.1
    (crossingChi_snd_tmul n i₁ i₂ i₃ i₄ M x m)).trans (crossingChi_fst_tmul n i₁ i₂ i₃ i₄ M _ m)

/-- Property. The two maps of the pair are normalised together, for every factorization `M` of
the rest of the graph: the second after the first is homotopic to the multiplication by `x₁ - x₃`
on `C(Γ⁰) ⊗ M`, through a map `h` that reverses parity and has degree `1 - n`. -/
theorem exists_crossingChi_snd_comp_fst_sub_smul (n : ℕ) (i₁ i₂ i₃ i₄ : ι)
    {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) :
    ∃ h : ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).carrier
        →ₗ[MvPolynomial ι ℚ] ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).carrier,
      IsGradedMap ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).basis
          ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).parity
          ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).deg
          ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).basis
          ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).parity
          ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).deg h 1 (1 - n)
        ∧ ((crossingChi n i₁ i₂ i₃ i₄ M).2.1 ∘ₗ (crossingChi n i₁ i₂ i₃ i₄ M).1.1 :
              ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).carrier
                →ₗ[MvPolynomial ι ℚ] ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).carrier)
            - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id
          = h ∘ₗ ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).d
            + ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).d ∘ₗ h := by
  have hh : IsGradedMap (resolutionZero n i₁ i₂ i₃ i₄).basis (resolutionZero n i₁ i₂ i₃ i₄).parity
      (resolutionZero n i₁ i₂ i₃ i₄).deg (resolutionZero n i₁ i₂ i₃ i₄).basis
      (resolutionZero n i₁ i₂ i₃ i₄).parity (resolutionZero n i₁ i₂ i₃ i₄).deg
      (chiHomotopyZero n i₁ i₂ i₃ i₄) 1 (1 - n) :=
    isGradedMap_of_deg_eq (isGradedMap_chiHomotopyZero n i₁ i₂ i₃ i₄ 0) (fun g h => by
      show (resolutionZero n i₁ i₂ i₃ i₄).deg g + 0 + (1 - (n : ℤ))
          - ((resolutionZero n i₁ i₂ i₃ i₄).deg h + 0)
        = (resolutionZero n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ))
          - (resolutionZero n i₁ i₂ i₃ i₄).deg h
      ring)
  obtain ⟨H, hH, e⟩ := GradedFactorization.exists_map_sub_smul_eq M hh
    (chiOne_comp_chiZero_sub_smul n i₁ i₂ i₃ i₄)
  exact ⟨H, hH, (congrArg (fun c : ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).carrier
      →ₗ[MvPolynomial ι ℚ] ((resolutionZero n i₁ i₂ i₃ i₄).tensor M).carrier =>
        c - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id)
      (crossingChi_snd_comp_fst n i₁ i₂ i₃ i₄ M)).trans e⟩

/-- Property. The two maps of the pair are normalised together, for every factorization `M` of
the rest of the graph: the first after the second is homotopic to the multiplication by `x₁ - x₃`
on `C(Γ¹) ⊗ M`, through a map `h` that reverses parity and has degree `1 - n`. -/
theorem exists_crossingChi_fst_comp_snd_sub_smul (n : ℕ) (i₁ i₂ i₃ i₄ : ι)
    {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w) :
    ∃ h : ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).carrier
        →ₗ[MvPolynomial ι ℚ] ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).carrier,
      IsGradedMap ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).basis
          ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).parity
          ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).deg
          ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).basis
          ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).parity
          ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).deg h 1 (1 - n)
        ∧ ((crossingChi n i₁ i₂ i₃ i₄ M).1.1 ∘ₗ (crossingChi n i₁ i₂ i₃ i₄ M).2.1 :
              ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).carrier
                →ₗ[MvPolynomial ι ℚ] ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).carrier)
            - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id
          = h ∘ₗ ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).d
            + ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).d ∘ₗ h := by
  have hh : IsGradedMap (resolutionOne n i₁ i₂ i₃ i₄).basis (resolutionOne n i₁ i₂ i₃ i₄).parity
      (resolutionOne n i₁ i₂ i₃ i₄).deg (resolutionOne n i₁ i₂ i₃ i₄).basis
      (resolutionOne n i₁ i₂ i₃ i₄).parity (resolutionOne n i₁ i₂ i₃ i₄).deg
      (chiHomotopyOne n i₁ i₂ i₃ i₄) 1 (1 - n) :=
    isGradedMap_of_deg_eq (isGradedMap_chiHomotopyOne n i₁ i₂ i₃ i₄ 0) (fun g h => by
      show (resolutionOne n i₁ i₂ i₃ i₄).deg g + 0 + (1 - (n : ℤ))
          - ((resolutionOne n i₁ i₂ i₃ i₄).deg h + 0)
        = (resolutionOne n i₁ i₂ i₃ i₄).deg g + (1 - (n : ℤ))
          - (resolutionOne n i₁ i₂ i₃ i₄).deg h
      ring)
  obtain ⟨H, hH, e⟩ := GradedFactorization.exists_map_sub_smul_eq M hh
    (chiZero_comp_chiOne_sub_smul n i₁ i₂ i₃ i₄)
  exact ⟨H, hH, (congrArg (fun c : ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).carrier
      →ₗ[MvPolynomial ι ℚ] ((resolutionOne n i₁ i₂ i₃ i₄).tensor M).carrier =>
        c - (X i₁ - X i₃ : MvPolynomial ι ℚ) • LinearMap.id)
      (crossingChi_fst_comp_snd n i₁ i₂ i₃ i₄ M)).trans e⟩

open GradedFactorization in
/-- Non-example. For `n ≥ 2` and the unit factorization, the crossing alone, neither map of the
pair is homotopic to the zero homomorphism. -/
theorem not_homotopic_crossingChi_tensorUnit_zero {n : ℕ} (hn : 2 ≤ n) (i₁ i₂ i₃ i₄ : ι) :
    ¬ Homotopic (crossingChi n i₁ i₂ i₃ i₄ (tensorUnit ι n)).1 0
      ∧ ¬ Homotopic (crossingChi n i₁ i₂ i₃ i₄ (tensorUnit ι n)).2 0 := by
  refine ⟨fun h => not_homotopic_crossingChi_zero_zero hn i₁ i₂ i₃ i₄
    (Homotopic.of_tensorMap_tensorUnit ?_), fun h => not_homotopic_crossingChi_one_zero hn
    i₁ i₂ i₃ i₄ (Homotopic.of_tensorMap_tensorUnit ?_)⟩
  · rw [tensorMap_zero_left]
    exact h
  · rw [tensorMap_zero_left]
    exact h

end KhovanovRozansky
