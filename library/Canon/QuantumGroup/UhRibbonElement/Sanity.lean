/-
Tests for the ribbon element of the h-adic quantum group of `𝔰𝔩₂` at `v = e^{h/2}`.
-/
import Canon.QuantumGroup.UhRibbonElement
import Canon.Hadic.Core
import Canon.Lemmas.QuantumGroup.UhVectorContraction
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.QuantumGroup.UhCentralGroupLike
import Canon.Lemmas.Hadic.DrinfeldCoproduct

/-!
# Tests for `slTwoRibbonElement`

The tests state what the source says of the ribbon element `r = ∑ S(α) K⁻¹ β` of `U_h(𝔰𝔩₂)`.

* In the algebra, over every commutative `ℚ`-algebra: the element is the general formula
  `Hadic.ribbonFormula` at the antipode, the universal R-matrix and `K⁻¹`; the two-tensor in the
  formula is a universal R-matrix and `K⁻¹` satisfies `K⁻¹ x = S²(x) K⁻¹`; the ribbon element is
  `S(u) K⁻¹` for the Drinfeld element `u = ∑ S(β) α`, it is central and invertible, the antipode
  sends it to `K u`, the sum `∑ β K⁻¹ α` is the inverse of its image under the antipode, the
  product of `u` and this sum is `K⁻¹`, and `K` commutes with `u`.
* In the algebra, over a field of characteristic zero, where a central group-like element that
  is `1` modulo `h` is `1`: the antipode sends `u` to `u K²`, so that `r = u K` and `S(r) = r`;
  the second formula `∑ β K S(α)` of the source is the ribbon element; the two formulas
  `∑ α K β` and `∑ β K⁻¹ α` of the source are inverses of the ribbon element; the product
  `κ = (∑ S(β) α) r⁻¹` is `K⁻¹`; and the remaining laws of a ribbon element hold, `r² = u S(u)`,
  `ε(r) = 1` and `Δ(r) R₂₁ R = r ⊗̂ r`.
* In the vector representation, over every commutative `ℚ`-algebra: the representation exists
  and the ribbon element acts by the scalar `v^{-3/2} = e^{-3h/4}`; the second formula
  `∑ β K S(α)` of the source acts by the same scalar; the two formulas `∑ α K β` and
  `∑ β K⁻¹ α` of the source for the inverse act by the inverse scalar `e^{3h/4}`; the Drinfeld
  element acts by `e^{-3h/4} K⁻¹`, so that the product `κ = (∑ S(β) α) r⁻¹` acts as `K⁻¹`.
* Over `ℚ`, the case of the source: the vector representation exists, the ribbon element acts on
  it by `e^{-3h/4} = 1 - (3/4) h + ⋯`, it is not `1`, and the Drinfeld element is another
  element.
-/

namespace QuantumGroup

namespace UhB

namespace RibbonElementSanity

open PowerSeries

section Laws

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The ribbon element of `U_h(𝔰𝔩₂)` is the formula `Hadic.ribbonFormula`, the sum
`∑ S(R₁) g R₂`, at the antipode, the universal R-matrix and the element `g = K⁻¹`. -/
theorem slTwoRibbonElement_eq_ribbonElement :
    slTwoRibbonElement k =
      Hadic.ribbonFormula k (antipode k (CartanDatum.typeA 1) (halfParameter k))
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
        (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) :=
  rfl

/-- The universal R-matrix in the formula of the ribbon element is a universal R-matrix for the
coproduct of `U_h(𝔰𝔩₂)`: the one-letter word is a reduced word of the longest element. -/
theorem isUniversalRMatrix_rMatrixOp_typeA_one :
    Hadic.IsUniversalRMatrix k (comul k (CartanDatum.typeA 1) (halfParameter k))
      (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) :=
  isUniversalRMatrix_rMatrixOp_C k (CartanDatum.typeA 1) _
    ((isUnit_iff_ne_zero.2 (by norm_num : (1 / 2 : ℚ) ≠ 0)).map (algebraMap ℚ k))
    CartanDatum.isLongestWord_typeA_one

/-- `K⁻¹ x = S²(x) K⁻¹` for all `x`: conjugation by `K⁻¹` is the square of the antipode. -/
theorem K_inv_mul (x : UhB k (CartanDatum.typeA 1) (halfParameter k)) :
    (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
        (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) * x =
      antipode k (CartanDatum.typeA 1) (halfParameter k)
          (antipode k (CartanDatum.typeA 1) (halfParameter k) x) *
        (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) :=
  K_inv_mul_typeA_one k (halfParameter k) x

/-- `K` commutes with the Drinfeld element `u = ∑ S(β) α`: the square of the antipode, which is
the conjugation by `K⁻¹`, fixes `u`. -/
theorem K_mul_drinfeldElement :
    (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) *
        Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) =
      Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) *
        (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) := by
  have h := K_inv_mul k
    (Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]))
  rw [(isUniversalRMatrix_rMatrixOp_typeA_one k).antipode_antipode_drinfeldElement k
    (isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k))] at h
  exact (Commute.units_inv_left_iff.mp h).eq

/-- **The ribbon element and the Drinfeld element.**  `r = S(u) K⁻¹` for the Drinfeld element
`u = ∑ S(β) α` of the universal R-matrix. -/
theorem slTwoRibbonElement_eq_antipode_drinfeldElement_mul :
    slTwoRibbonElement k =
      antipode k (CartanDatum.typeA 1) (halfParameter k)
          (Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
            (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
              CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])) *
        (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) :=
  (isAntipode_antipode k (CartanDatum.typeA 1)
    (halfParameter k)).completionLinearLift_antipode_mul_mul k (K_inv_mul k) _

/-- **The ribbon element is central.** -/
theorem slTwoRibbonElement_mul_comm (x : UhB k (CartanDatum.typeA 1) (halfParameter k)) :
    slTwoRibbonElement k * x = x * slTwoRibbonElement k := by
  rw [slTwoRibbonElement_eq_antipode_drinfeldElement_mul]
  exact (isUniversalRMatrix_rMatrixOp_typeA_one k).antipode_drinfeldElement_mul_central k
    (isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k)) (K_inv_mul k) x

/-- **The ribbon element is invertible.** -/
theorem isUnit_slTwoRibbonElement : IsUnit (slTwoRibbonElement k) := by
  rw [slTwoRibbonElement_eq_antipode_drinfeldElement_mul]
  exact ((isUniversalRMatrix_rMatrixOp_typeA_one k).isUnit_antipode_drinfeldElement k
    (isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k))).mul
    ((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹).isUnit

/-- The antipode sends the ribbon element to `K u`, for the Drinfeld element `u = ∑ S(β) α`. -/
theorem antipode_slTwoRibbonElement :
    antipode k (CartanDatum.typeA 1) (halfParameter k) (slTwoRibbonElement k) =
      (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) *
        Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) := by
  rw [slTwoRibbonElement_eq_antipode_drinfeldElement_mul, antipode_mul, antipode_K_inv,
    (isUniversalRMatrix_rMatrixOp_typeA_one k).antipode_antipode_drinfeldElement k
      (isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k))]

/-- The sum `∑ β K⁻¹ α`, the second formula of the source for the inverse of the ribbon element,
is the inverse of `S(r)`. -/
theorem antipode_slTwoRibbonElement_mul_ribbonInverse :
    antipode k (CartanDatum.typeA 1) (halfParameter k) (slTwoRibbonElement k) *
        Hadic.ribbonInverse k
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
          (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
            (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
            UhB k (CartanDatum.typeA 1) (halfParameter k)) = 1 := by
  have h := Hadic.completionLinearLift_mul_mul k (K_inv_mul k)
    (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
  rw [antipode_slTwoRibbonElement, Hadic.ribbonInverse, h, mul_assoc,
    ← mul_assoc (Hadic.drinfeldElement k _ _),
    (isUniversalRMatrix_rMatrixOp_typeA_one k).drinfeldElement_mul_drinfeldInverse k
      (isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k)), one_mul, Units.mul_inv]

/-- **The group-like element of the ribbon element.**  The product of the Drinfeld element
`u = ∑ S(β) α` and the sum `∑ β K⁻¹ α` is `K⁻¹`.  Over a field of characteristic zero the sum is
the inverse of the ribbon element, by `slTwoRibbonElement_mul_ribbonInverse` below, and this is
the identity `κ = (∑ S(β) α) r⁻¹ = K⁻¹` of the source. -/
theorem drinfeldElement_mul_ribbonInverse :
    Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) *
        Hadic.ribbonInverse k
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
          (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) =
      (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) := by
  have h := antipode_slTwoRibbonElement_mul_ribbonInverse k
  rw [antipode_slTwoRibbonElement, mul_assoc] at h
  have h2 := congrArg (fun y => (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) * y) h
  simp only [mul_one] at h2
  rwa [← mul_assoc, Units.inv_mul, one_mul] at h2

end Laws

section Field

variable (k : Type*) [Field k] [Algebra ℚ k]

/-- **The ribbon element and the Drinfeld element, over a field of characteristic zero.**
`r = u K` for the Drinfeld element `u = ∑ S(β) α`: the antipode sends `u` to `u K²`. -/
theorem slTwoRibbonElement_eq_drinfeldElement_mul_K :
    slTwoRibbonElement k =
      Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) *
        (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) := by
  rw [slTwoRibbonElement_eq_antipode_drinfeldElement_mul, antipode_drinfeldElement_typeA_one,
    mul_assoc, Units.mul_inv, mul_one]

/-- **The antipode fixes the ribbon element**, `S(r) = r`, over a field of characteristic
zero. -/
theorem antipode_slTwoRibbonElement_eq_self :
    antipode k (CartanDatum.typeA 1) (halfParameter k) (slTwoRibbonElement k) =
      slTwoRibbonElement k := by
  rw [antipode_slTwoRibbonElement, slTwoRibbonElement_eq_drinfeldElement_mul_K,
    K_mul_drinfeldElement]

/-- **The inverse of the ribbon element**, over a field of characteristic zero: the sum
`∑ β K⁻¹ α`, the second formula of the source for `r⁻¹`, is a right inverse of `r`. -/
theorem slTwoRibbonElement_mul_ribbonInverse :
    slTwoRibbonElement k *
        Hadic.ribbonInverse k
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
          (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) = 1 := by
  have h := antipode_slTwoRibbonElement_mul_ribbonInverse k
  rwa [antipode_slTwoRibbonElement_eq_self] at h

/-- The sum `∑ β K⁻¹ α` is also a left inverse of the ribbon element, which is central. -/
theorem ribbonInverse_mul_slTwoRibbonElement :
    Hadic.ribbonInverse k
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
          (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) *
        slTwoRibbonElement k = 1 := by
  rw [← slTwoRibbonElement_mul_comm, slTwoRibbonElement_mul_ribbonInverse]

/-- **The second formula of the source for the ribbon element**, over a field of characteristic
zero: `∑ β K S(α) = r`. -/
theorem sum_mul_K_mul_antipode_eq_slTwoRibbonElement :
    Hadic.completionLinearLift k
        (TensorProduct.lift
          ((LinearMap.mul k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k))).flip.compl₁₂
            (LinearMap.mulLeft k⟦X⟧
                (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) ∘ₗ
              antipode k (CartanDatum.typeA 1) (halfParameter k))
            LinearMap.id))
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) =
      slTwoRibbonElement k := by
  have h := (isUniversalRMatrix_rMatrixOp_typeA_one
    k).antipode_completionLinearLift_antipode_mul_mul k
    (isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k))
    (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k))
  rw [antipode_K_inv] at h
  exact h.symm.trans (antipode_slTwoRibbonElement_eq_self k)

/-- **The first formula of the source for the inverse of the ribbon element**, over a field of
characteristic zero: the sum `∑ α K β` is a right inverse of `r`. -/
theorem slTwoRibbonElement_mul_sum_mul_K_mul :
    slTwoRibbonElement k *
        Hadic.ribbonFormula k LinearMap.id
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
          (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) = 1 := by
  have h := (isUniversalRMatrix_rMatrixOp_typeA_one
    k).antipode_completionLinearLift_mul_mul k
    (isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k))
    (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k))
  rw [antipode_K_inv] at h
  have h1 := congrArg (antipode k (CartanDatum.typeA 1) (halfParameter k))
    (slTwoRibbonElement_mul_ribbonInverse k)
  rw [antipode_mul, antipode_slTwoRibbonElement_eq_self, antipode_one] at h1
  rw [slTwoRibbonElement_mul_comm, Hadic.ribbonFormula, LinearMap.comp_id, ← h]
  exact h1

/-- **The square of the ribbon element**, over a field of characteristic zero: `r² = u S(u)` for
the Drinfeld element `u = ∑ S(β) α`. -/
theorem slTwoRibbonElement_mul_self :
    slTwoRibbonElement k * slTwoRibbonElement k =
      Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) *
        antipode k (CartanDatum.typeA 1) (halfParameter k)
          (Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
            (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
              CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])) := by
  rw [antipode_drinfeldElement_typeA_one, slTwoRibbonElement_eq_drinfeldElement_mul_K,
    mul_assoc, ← mul_assoc _ (Hadic.drinfeldElement k _ _), K_mul_drinfeldElement, mul_assoc]

/-- **The counit of the ribbon element**, over a field of characteristic zero: `ε(r) = 1`. -/
theorem counit_slTwoRibbonElement :
    counit k (CartanDatum.typeA 1) (halfParameter k) (slTwoRibbonElement k) = 1 := by
  rw [slTwoRibbonElement_eq_drinfeldElement_mul_K, map_mul,
    (isUniversalRMatrix_rMatrixOp_typeA_one k).counit_drinfeldElement k
      (isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k)), counit_K, mul_one]

/-- **The coproduct of the ribbon element**, over a field of characteristic zero:
`Δ(r) R₂₁ R = r ⊗̂ r`, that is `Δ(r) = (R₂₁ R)⁻¹ (r ⊗̂ r)`, where `R₂₁` is the universal R-matrix
with its two factors exchanged. -/
theorem comul_slTwoRibbonElement_mul :
    comul k (CartanDatum.typeA 1) (halfParameter k) (slTwoRibbonElement k) *
        (Hadic.completedTensorComm k _ _
            (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
              CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) *
          rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) =
      Hadic.tmul k (slTwoRibbonElement k) (slTwoRibbonElement k) := by
  have hR := isUniversalRMatrix_rMatrixOp_typeA_one k
  have hS := isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k)
  rw [slTwoRibbonElement_eq_drinfeldElement_mul_K, map_mul, mul_assoc,
    ← hR.comm_mul_mul_comul k, ← mul_assoc, hR.comul_drinfeldElement_mul k hS, comul_K,
    Hadic.tmul_mul_tmul]

end Field

section Vector

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- **The value of the ribbon element on the vector representation.**  In a representation on
`k⟦X⟧²` in which `E`, `F`, `H` act by the standard matrices of `𝔰𝔩₂`, the ribbon element acts by
the scalar `v^{-3/2} = e^{-3h/4}`: the case `n = 1` of the scalar `v^{-n(n+2)/2}` of the
representation of dimension `n + 1`. -/
theorem map_slTwoRibbonElement_vector
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1]) :
    ρ (slTwoRibbonElement k) =
      (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • 1 := by
  rw [slTwoRibbonElement_eq_ribbonElement,
    map_ribbonElement_rMatrixOp_singleton _ 0 ρ hE hF hH _ _ _
      (map_antipode_of_vector 0 ρ hE hF hH),
    map_K_inv_of_map_H k _ _ ρ 0 hH, halfParameter_mul_C_typeA_one,
    q_halfParameter_pow_typeA_one, q_three_quarters]
  generalize q k (PowerSeries.C (algebraMap ℚ k (1 / 4))) = u
  have hxy : (u : k⟦X⟧) * ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := Units.mul_inv u
  simp only [← inv_pow, Units.val_pow_eq_pow_val, vectorAntipode_apply]
  generalize (u : k⟦X⟧) = x at hxy ⊢
  generalize ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = y at hxy ⊢
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp
  · ring
  · linear_combination (-(x ^ 2 - y ^ 2) * y * (x * y + 1)) * hxy

/-- **The vector representation exists, and the ribbon element acts on it by `e^{-3h/4}`.**  Over
every commutative `ℚ`-algebra there is a representation of `U_h` on `k⟦X⟧²` in which `E`, `F`,
`H` act by the standard matrices of `𝔰𝔩₂`, and the ribbon element acts on it by the scalar
`v^{-3/2} = e^{-3h/4}`. -/
theorem exists_vector_rep_and_map_slTwoRibbonElement :
    ∃ ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧,
      ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0] ∧
      ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0] ∧
      ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1] ∧
      ρ (slTwoRibbonElement k) =
        (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • 1 :=
  ⟨rankOneRep k _ _, rankOneRep_E k _ _ 0, rankOneRep_F k _ _ 0, rankOneRep_H k _ _ 0,
    map_slTwoRibbonElement_vector k _ (rankOneRep_E k _ _ 0) (rankOneRep_F k _ _ 0)
      (rankOneRep_H k _ _ 0)⟩

/-- The sum `∑ β K S(α)`, the second formula of the source for the ribbon element, acts on the
vector representation by the same scalar `e^{-3h/4}` as the ribbon element. -/
theorem map_sum_mul_K_mul_antipode_vector
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1]) :
    ρ (Hadic.completionLinearLift k
        (TensorProduct.lift
          ((LinearMap.mul k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k))).flip.compl₁₂
            (LinearMap.mulLeft k⟦X⟧
                (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
                  UhB k (CartanDatum.typeA 1) (halfParameter k)) ∘ₗ
              antipode k (CartanDatum.typeA 1) (halfParameter k))
            LinearMap.id))
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])) =
      ρ (slTwoRibbonElement k) := by
  have hφ : ∀ a b : UhB k (CartanDatum.typeA 1) (halfParameter k),
      ρ (((LinearMap.mul k⟦X⟧ (UhB k (CartanDatum.typeA 1) (halfParameter k))).flip.compl₁₂
        (LinearMap.mulLeft k⟦X⟧
            (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
              UhB k (CartanDatum.typeA 1) (halfParameter k)) ∘ₗ
          antipode k (CartanDatum.typeA 1) (halfParameter k))
        LinearMap.id) a b) =
      ((LinearMap.mul k⟦X⟧ (Matrix (Fin 2) (Fin 2) k⟦X⟧)).flip.compl₁₂
        (LinearMap.mulLeft k⟦X⟧
            (ρ (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
              UhB k (CartanDatum.typeA 1) (halfParameter k))) ∘ₗ
          vectorAntipode
            ((q k (halfParameter k) ^ (CartanDatum.typeA 1).d 0 : k⟦X⟧ˣ) : k⟦X⟧)
            (((q k (halfParameter k) ^ (CartanDatum.typeA 1).d 0)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))
        LinearMap.id) (ρ a) (ρ b) := fun a b => by
    simp [map_antipode_of_vector 0 ρ hE hF hH]
  rw [map_slTwoRibbonElement_vector k ρ hE hF hH,
    map_completionLinearLift_lift_rMatrixOp_singleton _ 0 ρ hE hF hH _ _ hφ,
    map_K_of_map_H k _ _ ρ 0 hH, halfParameter_mul_C_typeA_one,
    q_halfParameter_pow_typeA_one, q_three_quarters]
  simp only [LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_coe, id_eq]
  generalize q k (PowerSeries.C (algebraMap ℚ k (1 / 4))) = u
  have hxy : (u : k⟦X⟧) * ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := Units.mul_inv u
  simp only [← inv_pow, Units.val_pow_eq_pow_val, vectorAntipode_apply]
  generalize (u : k⟦X⟧) = x at hxy ⊢
  generalize ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = y at hxy ⊢
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp <;> grind

/-- The sum `∑ α K β`, the first formula of the source for the inverse of the ribbon element,
acts on the vector representation by the scalar `e^{3h/4}`, the inverse of the scalar of the
ribbon element. -/
theorem map_sum_mul_K_mul_vector
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1]) :
    ρ (Hadic.ribbonFormula k LinearMap.id
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
        (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k))) =
      ((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))) : k⟦X⟧ˣ) : k⟦X⟧) • 1 := by
  rw [map_ribbonElement_rMatrixOp_singleton _ 0 ρ hE hF hH _ _ LinearMap.id (fun _ => rfl),
    map_K_of_map_H k _ _ ρ 0 hH, halfParameter_mul_C_typeA_one,
    q_halfParameter_pow_typeA_one, q_three_quarters]
  simp only [LinearMap.id_coe, id_eq]
  generalize q k (PowerSeries.C (algebraMap ℚ k (1 / 4))) = u
  have hxy : (u : k⟦X⟧) * ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := Units.mul_inv u
  simp only [← inv_pow, Units.val_pow_eq_pow_val]
  generalize (u : k⟦X⟧) = x at hxy ⊢
  generalize ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = y at hxy ⊢
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp <;> grind

/-- The sum `∑ β K⁻¹ α`, the second formula of the source for the inverse of the ribbon element,
acts on the vector representation by the scalar `e^{3h/4}`. -/
theorem map_ribbonInverse_vector
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1]) :
    ρ (Hadic.ribbonInverse k
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
        (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k))) =
      ((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))) : k⟦X⟧ˣ) : k⟦X⟧) • 1 := by
  rw [map_ribbonInverse_rMatrixOp_singleton _ 0 ρ hE hF hH,
    map_K_inv_of_map_H k _ _ ρ 0 hH, halfParameter_mul_C_typeA_one,
    q_halfParameter_pow_typeA_one, q_three_quarters]
  generalize q k (PowerSeries.C (algebraMap ℚ k (1 / 4))) = u
  have hxy : (u : k⟦X⟧) * ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := Units.mul_inv u
  simp only [← inv_pow, Units.val_pow_eq_pow_val]
  generalize (u : k⟦X⟧) = x at hxy ⊢
  generalize ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = y at hxy ⊢
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp <;> grind

/-- On the vector representation the two sums `∑ S(α) K⁻¹ β` and `∑ β K⁻¹ α` are inverse to each
other. -/
theorem map_slTwoRibbonElement_mul_ribbonInverse_vector
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1]) :
    ρ (slTwoRibbonElement k *
        Hadic.ribbonInverse k
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
          (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
            (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
            UhB k (CartanDatum.typeA 1) (halfParameter k))) = 1 := by
  rw [map_mul, map_slTwoRibbonElement_vector k ρ hE hF hH, map_ribbonInverse_vector k ρ hE hF hH,
    smul_mul_smul_comm, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- The Drinfeld element `u = ∑ S(β) α` acts on the vector representation by `e^{-3h/4} K⁻¹`. -/
theorem map_drinfeldElement_vector
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1]) :
    ρ (Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
        (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])) =
      (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        ρ (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) := by
  rw [map_drinfeldElement_rMatrixOp_singleton _ 0 ρ hE hF hH _ _
      (map_antipode_of_vector 0 ρ hE hF hH),
    map_K_inv_of_map_H k _ _ ρ 0 hH, halfParameter_mul_C_typeA_one,
    q_halfParameter_pow_typeA_one, q_three_quarters]
  generalize q k (PowerSeries.C (algebraMap ℚ k (1 / 4))) = u
  have hxy : (u : k⟦X⟧) * ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = 1 := Units.mul_inv u
  simp only [← inv_pow, Units.val_pow_eq_pow_val, vectorAntipode_apply]
  generalize (u : k⟦X⟧) = x at hxy ⊢
  generalize ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = y at hxy ⊢
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp <;> grind

/-- **The grouplike element of the ribbon element, on the vector representation.**  The product
`κ = (∑ S(β) α) r⁻¹` of the Drinfeld element and the sum `∑ β K⁻¹ α` acts as `K⁻¹`. -/
theorem map_drinfeldElement_mul_ribbonInverse_vector
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE : ρ (E k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 1; 0, 0])
    (hF : ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0) = !![0, 0; 1, 0])
    (hH : ρ (H k (CartanDatum.typeA 1) (halfParameter k) 0) = !![1, 0; 0, -1]) :
    ρ (Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) *
        Hadic.ribbonInverse k
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
          (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
            (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
            UhB k (CartanDatum.typeA 1) (halfParameter k))) =
      ρ (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) := by
  rw [map_mul, map_drinfeldElement_vector k ρ hE hF hH, map_ribbonInverse_vector k ρ hE hF hH,
    smul_mul_smul_comm, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

end Vector

section Rat

/-- Over `ℚ` the vector representation of `U_h(𝔰𝔩₂)` exists: `E`, `F`, `H` act on `ℚ⟦X⟧²` by
the standard matrices of `𝔰𝔩₂`. -/
theorem exists_vector_rep_rat :
    ∃ ρ : UhB ℚ (CartanDatum.typeA 1) (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧,
      ρ (E ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 1; 0, 0] ∧
      ρ (F ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 0; 1, 0] ∧
      ρ (H ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![1, 0; 0, -1] :=
  ⟨rankOneRep ℚ _ _, rankOneRep_E ℚ _ _ 0, rankOneRep_F ℚ _ _ 0, rankOneRep_H ℚ _ _ 0⟩

/-- **Over `ℚ`, the source's case: the ribbon element of `U_h` acts on the vector representation
by `v^{-3/2} = e^{-3h/4}`.** -/
theorem map_slTwoRibbonElement_vector_rat
    (ρ : UhB ℚ (CartanDatum.typeA 1) (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 1; 0, 0])
    (hF : ρ (F ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![1, 0; 0, -1]) :
    ρ (slTwoRibbonElement ℚ) = (((q ℚ (PowerSeries.C (3 / 4)))⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) • 1 := by
  have h := map_slTwoRibbonElement_vector ℚ ρ hE hF hH
  rwa [Algebra.algebraMap_self, RingHom.id_apply] at h

/-- Over `ℚ`: on the highest weight vector of the vector representation the ribbon element acts
by `1 - (3/4) h + ⋯`. -/
theorem coeff_one_map_slTwoRibbonElement_vector_rat
    (ρ : UhB ℚ (CartanDatum.typeA 1) (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)
    (hE : ρ (E ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 1; 0, 0])
    (hF : ρ (F ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 0; 1, 0])
    (hH : ρ (H ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![1, 0; 0, -1]) :
    coeff 1 (ρ (slTwoRibbonElement ℚ) 0 0) = -(3 / 4) := by
  have h := coeff_one_q_zpow (PowerSeries.C (3 / 4 : ℚ)) (-1)
  rw [zpow_neg_one, constantCoeff_C] at h
  rw [map_slTwoRibbonElement_vector_rat ρ hE hF hH, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, h]
  norm_num

/-- **Over `ℚ`, without hypotheses.**  There is a representation of `U_h` on `ℚ⟦X⟧²` in which
`E`, `F`, `H` act by the standard matrices of `𝔰𝔩₂`, and on its highest weight vector the ribbon
element acts by `1 - (3/4) h + ⋯`. -/
theorem exists_vector_rep_and_coeff_one_map_slTwoRibbonElement_rat :
    ∃ ρ : UhB ℚ (CartanDatum.typeA 1) (halfParameter ℚ) →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧,
      ρ (E ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 1; 0, 0] ∧
      ρ (F ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![0, 0; 1, 0] ∧
      ρ (H ℚ (CartanDatum.typeA 1) (halfParameter ℚ) 0) = !![1, 0; 0, -1] ∧
      coeff 1 (ρ (slTwoRibbonElement ℚ) 0 0) = -(3 / 4) :=
  ⟨rankOneRep ℚ _ _, rankOneRep_E ℚ _ _ 0, rankOneRep_F ℚ _ _ 0, rankOneRep_H ℚ _ _ 0,
    coeff_one_map_slTwoRibbonElement_vector_rat _ (rankOneRep_E ℚ _ _ 0) (rankOneRep_F ℚ _ _ 0)
      (rankOneRep_H ℚ _ _ 0)⟩

/-- Over `ℚ` the ribbon element is not `1`. -/
theorem slTwoRibbonElement_ne_one : slTwoRibbonElement ℚ ≠ 1 := by
  intro h
  have h1 := coeff_one_map_slTwoRibbonElement_vector_rat (rankOneRep ℚ _ _)
    (rankOneRep_E ℚ _ _ 0) (rankOneRep_F ℚ _ _ 0) (rankOneRep_H ℚ _ _ 0)
  rw [h, map_one, Matrix.one_apply_eq, coeff_one, if_neg one_ne_zero] at h1
  norm_num at h1

/-- Over `ℚ` the Drinfeld element `u = ∑ S(β) α` is not the ribbon element: on the vector
representation it acts by `e^{-3h/4} K⁻¹`, which is not a scalar. -/
theorem drinfeldElement_ne_slTwoRibbonElement :
    Hadic.drinfeldElement ℚ (antipode ℚ (CartanDatum.typeA 1) (halfParameter ℚ))
        (rMatrixOp ℚ (CartanDatum.typeA 1) (halfParameter ℚ)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) ≠
      slTwoRibbonElement ℚ := by
  intro h
  have h1 := map_drinfeldElement_vector ℚ (rankOneRep ℚ _ _)
    (rankOneRep_E ℚ _ _ 0) (rankOneRep_F ℚ _ _ 0) (rankOneRep_H ℚ _ _ 0)
  rw [h, map_slTwoRibbonElement_vector ℚ _ (rankOneRep_E ℚ _ _ 0) (rankOneRep_F ℚ _ _ 0)
    (rankOneRep_H ℚ _ _ 0), rankOneRep_K_inv, q_halfParameter_pow_typeA_one,
    q_three_quarters] at h1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  have hxy : ((q ℚ (PowerSeries.C (1 / 4)) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
      (((q ℚ (PowerSeries.C (1 / 4)))⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := Units.mul_inv _
  have h2 := congrFun (congrFun h1 0) 0
  simp only [← inv_pow, Units.val_pow_eq_pow_val, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at h2
  exact q_quarter_pow_val_ne_one (n := 2) (by norm_num) (by grind)

end Rat

end RibbonElementSanity

end UhB

end QuantumGroup
