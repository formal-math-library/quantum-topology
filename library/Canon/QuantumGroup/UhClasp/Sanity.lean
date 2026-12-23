/-
Tests of the clasp element and the quasi-clasp element of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhClasp
import Canon.QuantumGroup.UhInvariant
import Canon.Hadic.UniversalInvariant.Sanity
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.Lemmas.QuantumGroup.UhVectorClasp
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.RootSystem.RankOne
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Tests for `Canon.QuantumGroup.UhClasp`

* The clasp element is the universal invariant `J_{C⁺}` of the clasp bottom tangle of
  `U_h(𝔤)`, and the quasi-clasp element gives it back: `Γ D⁻² = c`.
* Both elements are the same along every reduced word of the longest element of the Weyl
  group.
* For `U_h(𝔰𝔩₂)` the clasp element and the quasi-clasp element are computed in the tensor
  square of the vector representation.  With `v = e^{h/2}`, in the basis `e₀ ⊗ e₀`, `e₀ ⊗ e₁`,
  `e₁ ⊗ e₀`, `e₁ ⊗ e₁`, the clasp element has the diagonal entries `v⁻¹`, `v`, `v`,
  `v⁻¹ (1 + (v - v⁻¹)²)`, the entry `-(v - v⁻¹)` at the place of `F ⊗ E` and the entry
  `-v⁻² (v - v⁻¹)` at the place of `E ⊗ F`; the quasi-clasp element has the diagonal entries
  `1`, `1`, `1`, `1 + (v - v⁻¹)²` and the entries `-v⁻¹ (v - v⁻¹)` and `-v⁻³ (v - v⁻¹)`.
* Closing the clasp gives the Hopf link: the quantum trace of the clasp element on the tensor
  square of the vector representation, taken with the balanced element `K_{-2ρ}`, is
  `v³ + v + v⁻¹ + v⁻³`, the quantum integer `[4]`.
* Over `ℚ` the clasp element of `U_h(𝔰𝔩₂)` is not `1`, and the quasi-clasp element is not the
  clasp element.
* The hypotheses of the tests for `U_h(𝔰𝔩₂)` hold: the datum of type `A₁` is of finite type and
  `[0]` is a reduced word of the longest element.
-/

namespace QuantumGroup

namespace UhClaspSanity

open PowerSeries TensorProduct Diagram.Sliced BottomWord UhB
open scoped Kronecker

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- **The clasp.**  The universal invariant `J_{C⁺}` of the clasp bottom tangle, computed in
`U_h(𝔤)`, is the clasp element: the image of `c` in the completed tensor power of order two. -/
theorem universalInvariant_clasp (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    universalInvariant k C hC w clasp 2 =
      Hadic.UniversalInvariantSanity.pairPower k (claspElement k C hC w) :=
  Hadic.UniversalInvariantSanity.universalInvariant_clasp k _ (antipode_mul k C _) _ _

/-- The quasi-clasp element gives the clasp element back: `Γ D⁻² = c`. -/
theorem quasiClaspElement_mul_inv_sq (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    quasiClaspElement k C hC w *
        (((diagonalPart k C (halfParameter k) hC)⁻¹ :
          (Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k)))ˣ) :
          Hadic.completedTensor k (UhB k C (halfParameter k)) (UhB k C (halfParameter k))) ^ 2 =
      claspElement k C hC w := by
  rw [quasiClaspElement, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, mul_one]

/-- **Independence of the word.**  The clasp element is the same along every reduced word of
the longest element of the Weyl group: over every commutative `ℚ`-algebra the choice of `w`
does not matter. -/
theorem claspElement_eq_of_isLongestWord (hC : C.IsFiniteType)
    (w w' : {w : List I // C.IsLongestWord w}) :
    claspElement k C hC w = claspElement k C hC w' := by
  unfold claspElement
  rw [show universalRMatrix k C hC w = universalRMatrix k C hC w' from
    rMatrixOp_C_eq_of_isLongestWord k C hC
      ((IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ k)) w.2 w'.2]

/-- The quasi-clasp element is the same along every reduced word of the longest element of the
Weyl group. -/
theorem quasiClaspElement_eq_of_isLongestWord (hC : C.IsFiniteType)
    (w w' : {w : List I // C.IsLongestWord w}) :
    quasiClaspElement k C hC w = quasiClaspElement k C hC w' := by
  rw [quasiClaspElement, quasiClaspElement, claspElement_eq_of_isLongestWord k C hC w w']

end General

section SlTwo

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- **The clasp element of `U_h(𝔰𝔩₂)` in the vector representation.**  In the tensor square of
the vector representation, with `v = e^{h/2}`, the clasp element is the matrix with the diagonal
entries `v⁻¹`, `v`, `v`, `v⁻¹ (1 + (v - v⁻¹)²)` in the basis `e₀ ⊗ e₀`, `e₀ ⊗ e₁`, `e₁ ⊗ e₀`,
`e₁ ⊗ e₁`, the entry `-(v - v⁻¹)` at the place of `F ⊗ E` and the entry `-v⁻² (v - v⁻¹)` at the
place of `E ⊗ F`. -/
theorem vectorRep_claspElement (hC : (CartanDatum.typeA 1).IsFiniteType) :
    Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
        (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
        (claspElement k (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) =
      (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        ((((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
            (1 + (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2)) •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-(((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-((((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 *
            (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)))) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  have h := tensorRep_claspElement_rMatrixOp_singleton k (CartanDatum.typeA 1) (halfParameter k)
    hC 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one] at h
  exact h

/-- **The quasi-clasp element of `U_h(𝔰𝔩₂)` in the vector representation.**  In the tensor
square of the vector representation, with `v = e^{h/2}`, the quasi-clasp element is the matrix
with the diagonal entries `1`, `1`, `1`, `1 + (v - v⁻¹)²`, the entry `-v⁻¹ (v - v⁻¹)` at the
place of `F ⊗ E` and the entry `-v⁻³ (v - v⁻¹)` at the place of `E ⊗ F`. -/
theorem vectorRep_quasiClaspElement (hC : (CartanDatum.typeA 1).IsFiniteType) :
    Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
        (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
        (quasiClaspElement k (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) =
      1 + (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ 2 •
          ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-((((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
            (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)))) •
          ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) +
        (-((((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 *
            (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
              (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)))) •
          ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧)) := by
  have h := tensorRep_claspElement_mul_diagonalPart_sq k (CartanDatum.typeA 1) (halfParameter k)
    hC 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one] at h
  exact h

/-- Two entries of the clasp element of `U_h(𝔰𝔩₂)` in the tensor square of the vector
representation, with `v = e^{h/2}`: the coefficient of `e₀ ⊗ e₀` in the image of `e₀ ⊗ e₀` is
`v⁻¹`, and the coefficient of `e₁ ⊗ e₀` in the image of `e₀ ⊗ e₁`, the entry at the place of
`F ⊗ E`, is `-(v - v⁻¹)`. -/
theorem vectorRep_claspElement_apply (hC : (CartanDatum.typeA 1).IsFiniteType) :
    Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
          (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
          (claspElement k (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)
          (0, 0) (0, 0) = (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ∧
      Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
          (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
          (claspElement k (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)
          (1, 0) (0, 1) = -(((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) := by
  rw [vectorRep_claspElement]
  exact Hadic.clasp_matrix_apply _ _ _ _ _ _

/-- The first diagonal entry of the quasi-clasp element of `U_h(𝔰𝔩₂)` in the tensor square of
the vector representation, the coefficient of `e₀ ⊗ e₀` in the image of `e₀ ⊗ e₀`, is `1`. -/
theorem vectorRep_quasiClaspElement_apply (hC : (CartanDatum.typeA 1).IsFiniteType) :
    Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
        (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
        (quasiClaspElement k (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)
        (0, 0) (0, 0) = 1 := by
  rw [vectorRep_quasiClaspElement, Hadic.quasiClasp_matrix_apply]

/-- **No hypothesis is left open.**  The Cartan datum of type `A₁` is of finite type and `[0]`
is a reduced word of the longest element of its Weyl group: with this proof and this word the
first diagonal entries of the clasp element and of the quasi-clasp element of `U_h(𝔰𝔩₂)` in the
tensor square of the vector representation are `v⁻¹` and `1`, `v = e^{h/2}`. -/
theorem exists_vectorRep_claspElement_apply :
    ∃ (hC : (CartanDatum.typeA 1).IsFiniteType)
      (w : {w : List (Fin 1) // (CartanDatum.typeA 1).IsLongestWord w}),
      Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
            (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
            (claspElement k (CartanDatum.typeA 1) hC w) (0, 0) (0, 0) =
          (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ∧
        Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
            (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
            (quasiClaspElement k (CartanDatum.typeA 1) hC w) (0, 0) (0, 0) = 1 :=
  ⟨CartanDatum.isFiniteType_fin_one _, ⟨[0], CartanDatum.isLongestWord_typeA_one⟩,
    (vectorRep_claspElement_apply k _).1, vectorRep_quasiClaspElement_apply k _⟩

/-- **Closing the clasp gives the Hopf link.**  The quantum trace of the clasp element of
`U_h(𝔰𝔩₂)` on the tensor square of the vector representation, taken with the balanced element
`K_{-2ρ}` on both factors, is `v³ + v + v⁻¹ + v⁻³`, `v = e^{h/2}`: the quantum integer `[4]`,
the invariant of the Hopf link coloured by the vector representation. -/
theorem trace_claspElement (hC : (CartanDatum.typeA 1).IsFiniteType) :
    Matrix.trace
        ((rankOneRep k (CartanDatum.typeA 1) (halfParameter k)
              (rootK k (CartanDatum.typeA 1) (halfParameter k)
                (-(CartanDatum.typeA 1).twoRho) : UhB k (CartanDatum.typeA 1) (halfParameter k)) ⊗ₖ
            rankOneRep k (CartanDatum.typeA 1) (halfParameter k)
              (rootK k (CartanDatum.typeA 1) (halfParameter k)
                (-(CartanDatum.typeA 1).twoRho) : UhB k (CartanDatum.typeA 1) (halfParameter k))) *
          Hadic.tensorRep k (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
            (rankOneRep k (CartanDatum.typeA 1) (halfParameter k))
            (claspElement k (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩)) =
      ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 + ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) +
        (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) +
        (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hK := (rankOneRep_rootK_of_apply_eq_one k (CartanDatum.typeA 1) (halfParameter k) 0
    QuantumInvariant.twoRho_typeA_one).2
  rw [(q_half_val_sq k (halfParameter k) _).1, (q_half_val_sq k (halfParameter k) _).2, hd,
    pow_one] at hK
  have hv : ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) *
      (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := Units.mul_inv _
  rw [hK, vectorRep_claspElement, Hadic.trace_kronecker_diagonal_mul_clasp_matrix]
  linear_combination
    (3 * ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) + ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 -
      2 * ((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) *
        (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) *
          (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) + 1) +
      (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) *
        (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) *
          (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) + 1)) * hv

/-- Over `ℚ` the clasp element of `U_h(𝔰𝔩₂)` is not `1`: its first diagonal entry in the vector
representation is `v⁻¹ = 1 - h/2 + ⋯`. -/
theorem claspElement_ne_one (hC : (CartanDatum.typeA 1).IsFiniteType) :
    claspElement ℚ (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun (vectorRep_claspElement ℚ hC) (0, 0)) (0, 0)
  rw [h, map_one, (Hadic.clasp_matrix_apply _ _ _ _ _ _).1] at h1
  have h2 := congrArg (coeff 1) h1
  rw [← pow_one (q ℚ (halfParameter ℚ)), (coeff_one_q_pow ℚ (halfParameter ℚ) 1).2] at h2
  simp [halfParameter] at h2

/-- Over `ℚ` the quasi-clasp element of `U_h(𝔰𝔩₂)` is not the clasp element: the first diagonal
entries in the vector representation are `1` and `v⁻¹`. -/
theorem quasiClaspElement_ne_claspElement (hC : (CartanDatum.typeA 1).IsFiniteType) :
    quasiClaspElement ℚ (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ ≠
      claspElement ℚ (CartanDatum.typeA 1) hC ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ := by
  intro h
  have h1 := congrFun (congrFun (vectorRep_quasiClaspElement ℚ hC) (0, 0)) (0, 0)
  rw [h, vectorRep_claspElement, (Hadic.clasp_matrix_apply _ _ _ _ _ _).1,
    Hadic.quasiClasp_matrix_apply] at h1
  have h2 := congrArg (coeff 1) h1
  rw [← pow_one (q ℚ (halfParameter ℚ)), (coeff_one_q_pow ℚ (halfParameter ℚ) 1).2] at h2
  simp [halfParameter] at h2

end SlTwo

end UhClaspSanity

end QuantumGroup
