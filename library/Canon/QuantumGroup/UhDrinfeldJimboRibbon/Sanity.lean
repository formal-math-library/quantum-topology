/-
Tests for the Drinfeld–Jimbo quantum group as a ribbon Hopf algebra.
-/
import Canon.QuantumGroup.UhDrinfeldJimboRibbon
import Canon.QuantumGroup.UhCartan.Sanity
import Canon.Lemmas.QuantumGroup.UhCentralGroupLike
import Canon.Lemmas.QuantumGroup.UhKillingFirstOrder
import Canon.Lemmas.QuantumGroup.UhParameterZero
import Canon.Lemmas.QuantumGroup.UhRMatrixSecondOrder
import Canon.Lemmas.QuantumGroup.UhRootKComul
import Canon.Lemmas.QuantumGroup.UhVectorContract
import Canon.Lemmas.QuantumGroup.UhVectorContraction
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLimit
import Canon.Lemmas.Hadic.BalancedRibbon
import Canon.Lemmas.Hadic.DrinfeldCoproduct
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.Lemmas.Lie.PrimitiveTensors
import Canon.Lemmas.Lie.RankOneCasimir
import Canon.Lemmas.Lie.Split.KillingCoroot
import Canon.Lemmas.Lie.Sp4Chevalley
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.SmallRank

/-!
# Tests for the Drinfeld–Jimbo quantum group as a ribbon Hopf algebra

Let `(R, v)` be the pair `(QuantumGroup.UhB.drinfeldJimboRibbon b C hb hC hC' w hw i).1`, for
Chevalley generators `b` of a simple Lie algebra `𝔤` of finite dimension and a reduced word `w`
of the longest element of the Weyl group.  The laws of the pair are part of the definition; the
tests give its values, its examples and what fails the laws.

## The ribbon Hopf algebra

* `isUniversalRMatrix_fst`: `R` is a universal R-matrix for the coproduct of `U_h(𝔤)`.
* `snd_eq_antipode_drinfeldElement_mul`, `rootK_mul_snd`: `v = S(u) K_{-2ρ}` and `K_{-2ρ} v = u`
  for the Drinfeld element `u` of `R`: the element `K_{-2ρ}⁻¹` is the balanced element.
* `snd_mul_comm`, `snd_mul_self`, `antipode_snd`, `counit_snd`, `comul_snd_mul`: `v` is central,
  `v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and `Δ(v) R₂₁ R = v ⊗̂ v`.
* `isRibbonElement_snd`: `v` is a ribbon element for `R`, in the sense of
  `Hadic.IsRibbonElement`.

## The choices

* `drinfeldJimboRibbon_eq_of_isLongestWord`: the pair does not depend on the reduced word of the
  longest element; `drinfeldJimboRibbon_typeA_two_eq`, `drinfeldJimboRibbon_sp_four_eq`: the two
  words of types `A₂` and `B₂`.
* `killingParameter_eq`, `heq_drinfeldJimboRibbon`: the parameter and the pair do not depend on
  the index, for an indecomposable Cartan datum.
* `killingParameter_of_killingForm_eq_zero`: where `κ(h_i, h_i) = 0` the parameter is `0`;
  `isUnit_inv_mul_killingForm`: in finite dimension it is an invertible constant.

## The examples `𝔰𝔩₂` and `𝔰𝔭₄`

* `killingParameter_sl_two`: the parameter is `1/8`; `isNormalisedRibbon_sl_two`: the laws
  `IsNormalisedRibbon` for the Killing form hold for `U_h(𝔰𝔩₂)` at `q = e^{h/8}`, with
  `v = ∑ S(α) K⁻¹ β` (`snd_sl_two_eq`); `isUniversalRMatrix_fst_sl_two`,
  `isRibbonElement_snd_sl_two`.
* `not_isNormalisedRibbon_fst_one_sl_two`: the R-matrix of `U_h(𝔰𝔩₂)` with the element `1` fails
  the laws; `not_isNormalisedRibbon_half_killingForm_sl_two`: so does the pair `(R, v)` for half the
  Killing form.
* `exists_casimirTensor_eq_and_completedTensorComm_fst_mul_fst`: in rank one, modulo `h²`,
  `R₂₁ R = 1 + h τ` for the symmetric invariant tensor `τ` dual to the Killing form, read in
  `U_h(𝔤)` through the generators; `exists_completedTensorComm_fst_mul_fst_sl_two`:
  `τ = (1/4) (e ⊗ f + f ⊗ e + (1/2) h ⊗ h)`; `casimirTensor_eq_of_isNormalisedRibbon`: the laws
  determine this tensor.
* `rankOneRep_snd`, `coeff_one_rankOneRep_snd_sl_two`, `coeff_one_tensorRep_fst_sl_two_rat`:
  values of `v` and `R` in the vector representation; `drinfeldElement_ne_snd_sl_two`,
  `snd_sl_two_ne_one`: the Drinfeld element is not the ribbon element, which is not `1`.
* `coeff_one_rankOneRep_ribbonElement_sl_two_rat`: the normalisation seen on the ribbon element,
  which acts on the vector representation of `𝔰𝔩₂` by `e^{-3h/16}`, with `3/8` the value of the
  Casimir element of the Killing form.
* `isRibbonElement_snd_sp_four`: the laws hold for `𝔰𝔭₄` over `ℚ`, of rank two.
-/

namespace QuantumGroup

namespace UhB

namespace DrinfeldJimboRibbonSanity

open PowerSeries

universe u

section General

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type u} [Field K] [Algebra ℚ K]
  {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [LieAlgebra.IsSimple K 𝔤]
  {𝔥 : LieSubalgebra K 𝔤} (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I)
  (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (hC' : C.IsIndecomposable)
  {w : List I} (hw : C.IsLongestWord w) (i : I)

omit [DecidableEq I] [LieAlgebra.IsSimple K 𝔤] in
/-- In finite dimension `κ(h_i, h_i) ≠ 0`, and the parameter `1 / (d_i κ(h_i, h_i))` is an
invertible constant. -/
theorem isUnit_inv_mul_killingForm :
    IsUnit (((C.d i : K) * killingForm K 𝔤 (b.h i) (b.h i))⁻¹) := by
  have : CharZero K := algebraRat.charZero K
  have hd : (C.d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  exact isUnit_iff_ne_zero.mpr (inv_ne_zero (mul_ne_zero hd (b.killingForm_h_h_ne_zero i)))

/-- **First property: `R` is a universal R-matrix.**  Along a reduced word of the longest
element of the Weyl group, the first component is an invertible element of the completed tensor
square that intertwines the coproduct with its opposite and satisfies the two hexagon
identities. -/
theorem isUniversalRMatrix_fst :
    Hadic.IsUniversalRMatrix K (comul K C (killingParameter b C i))
      (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1 :=
  isUniversalRMatrix_rMatrixOp_C K C hC (isUnit_inv_mul_killingForm b C i) hw

/-- **Second property: `v` is the ribbon element of Reshetikhin and Turaev.**  The second
component is `S(u) K_{-2ρ}` for the Drinfeld element `u = ∑ S(β) α` of `R = ∑ α ⊗ β`. -/
theorem snd_eq_antipode_drinfeldElement_mul :
    (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 =
      antipode K C (killingParameter b C i)
          (Hadic.drinfeldElement K (antipode K C (killingParameter b C i))
            (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1) *
        (rootK K C (killingParameter b C i) (-C.twoRho) : UhB K C (killingParameter b C i)) :=
  (isAntipode_antipode K C _).completionLinearLift_antipode_mul_mul K
    (KillingRibbon.rootK_neg_twoRho_mul K C _ hC) _

/-- **The ribbon element is central.** -/
theorem snd_mul_comm (x : UhB K C (killingParameter b C i)) :
    (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 * x =
      x * (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 := by
  rw [snd_eq_antipode_drinfeldElement_mul]
  exact (isUniversalRMatrix_fst b C hb hC hC' hw i).antipode_drinfeldElement_mul_central K
    (isAntipode_antipode K C _) (KillingRibbon.rootK_neg_twoRho_mul K C _ hC) x

/-- **The balanced element.**  `K_{-2ρ}² S(u) = u` for the Drinfeld element `u`: the element
`u⁻¹ S(u) K_{-2ρ}²` is central, group-like and `1` modulo `h`. -/
theorem rootK_mul_rootK_mul_antipode_drinfeldElement :
    (rootK K C (killingParameter b C i) (-C.twoRho) : UhB K C (killingParameter b C i)) *
          (rootK K C (killingParameter b C i) (-C.twoRho) : UhB K C (killingParameter b C i)) *
        antipode K C (killingParameter b C i)
          (Hadic.drinfeldElement K (antipode K C (killingParameter b C i))
            (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1) =
      Hadic.drinfeldElement K (antipode K C (killingParameter b C i))
        (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1 := by
  have : CharZero K := algebraRat.charZero K
  have ht : constantCoeff (killingParameter b C i) ≠ 0 := by
    rw [killingParameter, constantCoeff_C]
    exact (isUnit_inv_mul_killingForm b C i).ne_zero
  exact mul_mul_antipode_drinfeldElement K C _ b hC ht w hw hb
    (isUniversalRMatrix_fst b C hb hC hC' hw i)
    (exists_rMatrixOp_eq_one_add_X_smul K C _ hC w) (comul_rootK K C _ _)
    (KillingRibbon.rootK_neg_twoRho_mul K C _ hC) (KillingRibbon.exists_rootK_neg_twoRho_eq K C _)

/-- `K_{-2ρ} v = u`: the element `K_{-2ρ}` is the balanced element `u v⁻¹` of the ribbon
element. -/
theorem rootK_mul_snd :
    (rootK K C (killingParameter b C i) (-C.twoRho) : UhB K C (killingParameter b C i)) *
        (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 =
      Hadic.drinfeldElement K (antipode K C (killingParameter b C i))
        (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1 := by
  rw [snd_eq_antipode_drinfeldElement_mul]
  exact (isUniversalRMatrix_fst b C hb hC hC' hw i).mul_antipode_drinfeldElement_mul K
    (isAntipode_antipode K C _) (KillingRibbon.rootK_neg_twoRho_mul K C _ hC)
    (rootK_mul_rootK_mul_antipode_drinfeldElement b C hb hC hC' hw i)

/-- **Third property, the square of the ribbon element:** `v² = u S(u)`. -/
theorem snd_mul_self :
    (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 *
        (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 =
      Hadic.drinfeldElement K (antipode K C (killingParameter b C i))
          (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1 *
        antipode K C (killingParameter b C i)
          (Hadic.drinfeldElement K (antipode K C (killingParameter b C i))
            (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1) := by
  rw [snd_eq_antipode_drinfeldElement_mul]
  exact (isUniversalRMatrix_fst b C hb hC hC' hw i).antipode_drinfeldElement_mul_mul_self K
    (isAntipode_antipode K C _) (KillingRibbon.rootK_neg_twoRho_mul K C _ hC)
    (rootK_mul_rootK_mul_antipode_drinfeldElement b C hb hC hC' hw i)

/-- **Third property, the antipode:** `S(v) = v`. -/
theorem antipode_snd :
    antipode K C (killingParameter b C i) (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 =
      (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 := by
  rw [snd_eq_antipode_drinfeldElement_mul]
  exact (isUniversalRMatrix_fst b C hb hC hC' hw i).antipode_antipode_drinfeldElement_mul K
    (isAntipode_antipode K C _) (KillingRibbon.rootK_neg_twoRho_mul K C _ hC)
    (rootK_mul_rootK_mul_antipode_drinfeldElement b C hb hC hC' hw i)
    ((isAntipode_antipode K C _).antipode_mul_self_of_comul_eq_tmul K (Units.isUnit _)
      (comul_rootK K C _ _))

/-- **Third property, the counit:** `ε(v) = 1`. -/
theorem counit_snd :
    counit K C (killingParameter b C i) (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 = 1 :=
  (isUniversalRMatrix_fst b C hb hC hC' hw i).counit_eq_one_of_mul_eq_drinfeldElement K
    (isAntipode_antipode K C _) (Units.isUnit _) (comul_rootK K C _ _)
    (rootK_mul_snd b C hb hC hC' hw i)

/-- **Third property, the coproduct:** `Δ(v) R₂₁ R = v ⊗̂ v`, that is
`Δ(v) = (R₂₁ R)⁻¹ (v ⊗̂ v)`, where `R₂₁` is `R` with its two factors exchanged. -/
theorem comul_snd_mul :
    comul K C (killingParameter b C i) (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 *
        (Hadic.completedTensorComm K _ _ (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1 *
          (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1) =
      Hadic.tmul K (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2
        (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 :=
  (isUniversalRMatrix_fst b C hb hC hC' hw i).comul_mul_eq_tmul_of_mul_eq_drinfeldElement K
    (isAntipode_antipode K C _) (Units.isUnit _) (comul_rootK K C _ _)
    (rootK_mul_snd b C hb hC hC' hw i)

/-- **Third property: the triple is a ribbon Hopf algebra.**  The second component is a ribbon
element of `U_h(𝔤)` for the universal R-matrix `R`, in the sense of `Hadic.IsRibbonElement`: it
is central, with `v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and `R₂₁ R Δ(v) = v ⊗̂ v`. -/
theorem isRibbonElement_snd :
    Hadic.IsRibbonElement K (comul K C (killingParameter b C i))
      (counit K C (killingParameter b C i)) (antipode K C (killingParameter b C i))
      (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1
      (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 := by
  rw [snd_eq_antipode_drinfeldElement_mul]
  exact (isUniversalRMatrix_fst b C hb hC hC' hw i).isRibbonElement_antipode_drinfeldElement_mul K
    (isAntipode_antipode K C _) (Units.isUnit _) (comul_rootK K C _ _)
    (KillingRibbon.rootK_neg_twoRho_mul K C _ hC)
    (rootK_mul_rootK_mul_antipode_drinfeldElement b C hb hC hC' hw i)

end General

section Choice

variable {I : Type} [Fintype I] {K : Type u} [Field K] [Algebra ℚ K]
  {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra K 𝔤] {𝔥 : LieSubalgebra K 𝔤}
  (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)

omit [Algebra ℚ K] in
/-- **The value outside the domain.**  Where `κ(h_i, h_i) = 0` the parameter is `0`. -/
theorem killingParameter_of_killingForm_eq_zero (i : I)
    (h : killingForm K 𝔤 (b.h i) (b.h i) = 0) : (killingParameter b C i : K⟦X⟧) = 0 := by
  rw [killingParameter, h, mul_zero, inv_zero, map_zero]

include hb in
/-- **The choice of the index is harmless.**  For an indecomposable Cartan datum the parameter
`1 / (d_i κ(h_i, h_i))` does not depend on `i`. -/
theorem killingParameter_eq (hC : C.IsIndecomposable) (i j : I) :
    (killingParameter b C i : K⟦X⟧) = killingParameter b C j := by
  rw [killingParameter, killingParameter, KillingRibbon.d_mul_killingForm_eq b C hb hC i j]

variable [DecidableEq I] [FiniteDimensional K 𝔤] [LieAlgebra.IsSimple K 𝔤]

include hb in
/-- **The pair does not depend on the index.**  For an indecomposable Cartan datum the pairs
`(R, v)` at two indices `i` and `j` are the same pair of the same algebra. -/
theorem heq_drinfeldJimboRibbon (hC : C.IsFiniteType) (hC' : C.IsIndecomposable) (w : List I)
    (hw : C.IsLongestWord w) (i j : I) :
    HEq (drinfeldJimboRibbon (K := K) b C hb hC hC' w hw i).1
      (drinfeldJimboRibbon (K := K) b C hb hC hC' w hw j).1 :=
  congr_arg_heq
    (fun t : K⟦X⟧ =>
      ((rMatrixOp K C t hC w,
        Hadic.ribbonFormula K (antipode K C t) (rMatrixOp K C t hC w)
          (rootK K C t (-C.twoRho))) :
        Hadic.completedTensor K (UhB K C t) (UhB K C t) × UhB K C t))
    (killingParameter_eq b C hb hC' i j)

/-- **The choice of the word is harmless.**  The pairs `(R, v)` along two reduced words of the
longest element of the Weyl group are equal: in type `A₂`, the pair along `s₁ s₂ s₁` is the pair
along `s₂ s₁ s₂`. -/
theorem drinfeldJimboRibbon_eq_of_isLongestWord (hC : C.IsFiniteType)
    (hC' : C.IsIndecomposable) {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') (i : I) :
    drinfeldJimboRibbon (K := K) b C hb hC hC' w hw i =
      drinfeldJimboRibbon b C hb hC hC' w' hw' i := by
  have h : rMatrixOp K C (killingParameter b C i) hC w =
      rMatrixOp K C (killingParameter b C i) hC w' :=
    rMatrixOp_C_eq_of_isLongestWord K C hC (isUnit_inv_mul_killingForm b C i) hw hw'
  exact Subtype.ext (congrArg
    (fun R : Hadic.completedTensor K (UhB K C (killingParameter b C i))
        (UhB K C (killingParameter b C i)) =>
      (R, Hadic.ribbonFormula K (antipode K C (killingParameter b C i)) R
        (rootK K C (killingParameter b C i) (-C.twoRho)))) h)

/-- **Two words in type `A₂`.**  For Chevalley generators of type `A₂` the pair `(R, v)` along
the word `s₁ s₂ s₁` is the pair along the word `s₂ s₁ s₂`. -/
theorem drinfeldJimboRibbon_typeA_two_eq {𝔥 : LieSubalgebra K 𝔤} (b : LieAlgebra.Basis (Fin 2) 𝔥)
    (hb : ∀ i j, b.A i j = (CartanDatum.typeA 2).cartan j i)
    (hC : (CartanDatum.typeA 2).IsFiniteType) (hC' : (CartanDatum.typeA 2).IsIndecomposable)
    (i : Fin 2) :
    drinfeldJimboRibbon (K := K) b (CartanDatum.typeA 2) hb hC hC' [0, 1, 0]
        CartanDatum.isLongestWord_typeA_two i =
      drinfeldJimboRibbon b (CartanDatum.typeA 2) hb hC hC' [1, 0, 1]
        CartanDatum.isLongestWord_typeA_two' i :=
  drinfeldJimboRibbon_eq_of_isLongestWord b _ hb hC hC' _ _ i

end Choice

section Vector

variable {I : Type} [Fintype I] [DecidableEq I] [Subsingleton I] {K : Type u} [Field K]
  [Algebra ℚ K] {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤]
  [LieAlgebra.IsSimple K 𝔤] {𝔥 : LieSubalgebra K 𝔤}
  (b : LieAlgebra.Basis I 𝔥) (C : CartanDatum I) (hb : ∀ i j, b.A i j = C.cartan j i)
  (hC : C.IsFiniteType) (hC' : C.IsIndecomposable) {w : List I} (hw : C.IsLongestWord w) (i : I)

/-- **The value of the ribbon element on the vector representation**, in rank one: `v` acts by
the scalar `u⁻³`, where `u = e^{t h d_i / 2}` is the square root of `q_i = e^{t h d_i}`. -/
theorem rankOneRep_snd (hρ : C.twoRho i = 1) :
    rankOneRep K C (killingParameter b C i) (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 =
      (((q K (killingParameter b C i * PowerSeries.C (algebraMap ℚ K (C.d i / 2))))⁻¹ :
        K⟦X⟧ˣ) : K⟦X⟧) ^ 3 • 1 := by
  obtain rfl := hw.eq_singleton i
  have h := rankOneRep_contract_antipode_id i
    (rootK K C (killingParameter b C i) (-C.twoRho) : UhB K C (killingParameter b C i)) _
    (tensorRep_rMatrixOp_singleton K C (killingParameter b C i) hC i)
    (rankOneRep_rootK_of_apply_eq_one K C (killingParameter b C i) i hρ).2
  have hxy : ((q K (killingParameter b C i * PowerSeries.C (algebraMap ℚ K (C.d i / 2))) :
      K⟦X⟧ˣ) : K⟦X⟧) * (((q K (killingParameter b C i *
        PowerSeries.C (algebraMap ℚ K (C.d i / 2))))⁻¹ : K⟦X⟧ˣ) : K⟦X⟧) = 1 := Units.mul_inv _
  refine h.trans ?_
  generalize ((q K (killingParameter b C i * PowerSeries.C (algebraMap ℚ K (C.d i / 2))) :
      K⟦X⟧ˣ) : K⟦X⟧) = x at hxy ⊢
  generalize (((q K (killingParameter b C i * PowerSeries.C (algebraMap ℚ K (C.d i / 2))))⁻¹ :
      K⟦X⟧ˣ) : K⟦X⟧) = y at hxy ⊢
  ext a c : 1
  fin_cases a <;> fin_cases c <;> simp
  · ring
  · linear_combination ((x * y + 1) * (y ^ 3 - y * x ^ 2)) * hxy

/-- On the highest weight vector of the vector representation, in rank one, the ribbon element
acts by `1 - (3 / (2 κ(h_i, h_i))) h + ⋯`. -/
theorem coeff_one_rankOneRep_snd (hρ : C.twoRho i = 1) :
    coeff 1 (rankOneRep K C (killingParameter b C i)
        (drinfeldJimboRibbon b C hb hC hC' w hw i).1.2 0 0) =
      -(3 / (2 * killingForm K 𝔤 (b.h i) (b.h i))) := by
  have : CharZero K := algebraRat.charZero K
  have hd : (C.d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  have h := coeff_one_q_zpow
    (killingParameter b C i * PowerSeries.C (algebraMap ℚ K (C.d i / 2))) (-3)
  rw [zpow_neg, ← inv_zpow, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    Units.val_pow_eq_pow_val] at h
  rw [rankOneRep_snd b C hb hC hC' hw i hρ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, h, map_mul, constantCoeff_C, killingParameter, constantCoeff_C, map_div₀,
    map_natCast, map_ofNat]
  by_cases hκ : killingForm K 𝔤 (b.h i) (b.h i) = 0
  · simp [hκ]
  · field_simp
    push_cast
    ring

/-- **Fourth property, in rank one.**  The symmetric invariant tensor `τ` dual to the Killing form
`κ`, the Casimir tensor of `κ`, is `c (e ⊗ f + f ⊗ e + (1/2) h ⊗ h)` for a scalar `c ≠ 0`, and
the first component satisfies `R₂₁ R = 1 + h (c (E ⊗ F + F ⊗ E + (1/2) H ⊗ H) + h Y)` for some
`Y`: modulo `h²` it is the tensor `1 + h τ`, read in `U_h(𝔤)` through the generators `E`, `F`,
`H`.  Here `R₂₁` is the flip of `R`. -/
theorem exists_casimirTensor_eq_and_completedTensorComm_fst_mul_fst :
    ∃ c : K, c ≠ 0 ∧
      LieAlgebra.casimirTensor (killingForm K 𝔤) =
        c • (TensorProduct.tmul K (b.e i) (b.f i) + TensorProduct.tmul K (b.f i) (b.e i) +
          (2 : K)⁻¹ • TensorProduct.tmul K (b.h i) (b.h i)) ∧
      ∃ Y : Hadic.completedTensor K (UhB K C (killingParameter b C i))
          (UhB K C (killingParameter b C i)),
        Hadic.completedTensorComm K _ _ (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1 *
            (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1 =
          1 + (X : K⟦X⟧) • ((PowerSeries.C c : K⟦X⟧) •
              (Hadic.tmul K (E K C (killingParameter b C i) i) (F K C (killingParameter b C i) i) +
                Hadic.tmul K (F K C (killingParameter b C i) i)
                  (E K C (killingParameter b C i) i) +
                (PowerSeries.C ((2 : K)⁻¹) : K⟦X⟧) •
                  Hadic.tmul K (H K C (killingParameter b C i) i)
                    (H K C (killingParameter b C i) i)) +
            (X : K⟦X⟧) • Y) := by
  obtain rfl := hw.eq_singleton i
  have : CharZero K := algebraRat.charZero K
  have : LieAlgebra.IsKilling K 𝔤 := b.isKilling C hb hC
  have hκ := LieAlgebra.IsKilling.killingForm_nondegenerate K 𝔤
  have h0 := b.killingForm_h_h_ne_zero (K := K) i
  have hd : (C.d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  refine ⟨2 / killingForm K 𝔤 (b.h i) (b.h i), div_ne_zero two_ne_zero h0,
    b.casimirTensor_killingForm_of_subsingleton hκ i, ?_⟩
  exact exists_completedTensorComm_rMatrixOp_singleton_mul_of_eq C (killingParameter b C i) hC i
    (by rw [killingParameter, constantCoeff_C]; field_simp)

/-- **The normalisation determines the tensor**, in rank one.  If the first component satisfies the
laws for a form `κ'`, with any ribbon element, the Casimir tensor of `κ'` is that of the Killing
form: the coefficient of `h` in `R₂₁ R` is the same under all identifications of `U_h(𝔤)` with
`U(𝔤)⟦h⟧`. -/
theorem casimirTensor_eq_of_isNormalisedRibbon {κ' : LinearMap.BilinForm K 𝔤}
    {v : UhB K C (killingParameter b C i)}
    (h : IsNormalisedRibbon κ' b C (killingParameter b C i)
      (drinfeldJimboRibbon b C hb hC hC' w hw i).1.1 v) :
    LieAlgebra.casimirTensor κ' = LieAlgebra.casimirTensor (killingForm K 𝔤) := by
  have : CharZero K := algebraRat.charZero K
  have : LieAlgebra.IsKilling K 𝔤 := b.isKilling C hb hC
  refine UniversalEnvelopingAlgebra.legPair_injective K 𝔤
    (UniversalEnvelopingAlgebra.ι_injective_of_isKilling K 𝔤) ?_
  obtain ⟨-, -, ψ, Y, hY, hE, hF, hH⟩ := h
  obtain ⟨c, -, hc, Z, hZ⟩ :=
    exists_casimirTensor_eq_and_completedTensorComm_fst_mul_fst b C hb hC hC' hw i
  have key (x y : UhB K C (killingParameter b C i)) :
      constantCoeff (Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K 𝔤)
          (Hadic.completedTensorMap K ψ.toAlgHom ψ.toAlgHom (Hadic.tmul K x y)))) =
        PiTensorProduct.singleAlgHom (R := K)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K 𝔤) 0
            (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ x))) *
          PiTensorProduct.singleAlgHom (R := K)
            (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra K 𝔤) 1
            (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ y))) := by
    rw [Hadic.completedTensorMap_tmul, Hadic.FormalSeries.tensorSquare,
      Hadic.FormalSeries.tensorLift_tmul, map_mul, map_mul]
    rfl
  have hX (p : PowerSeries (PiTensorProduct K fun _ : Fin 2 => UniversalEnvelopingAlgebra K 𝔤)) :
      coeff 1 (X * p) = constantCoeff p :=
    (coeff_succ_X_mul 0 p).trans (coeff_zero_eq_constantCoeff_apply p)
  rw [hZ] at hY
  have h1 := congrArg (coeff 1) hY
  simp only [map_add, map_one, map_smul, Hadic.FormalSeries.toPowerSeries_smul, map_X, map_C] at h1
  replace h1 := add_left_cancel h1
  simp only [hX, map_add, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, add_zero, key, hE,
    hF, hH] at h1
  rw [hc, ← h1]
  simp only [map_smul, map_add, UniversalEnvelopingAlgebra.legPair_tmul,
    UniversalEnvelopingAlgebra.legι_apply, Algebra.smul_def]

end Vector

section SlTwo

open LieAlgebra.SpecialLinear

variable (K : Type*) [Field K] [CharZero K]

/-- **The parameter of `𝔰𝔩₂`** normalised by the Killing form is `1/8`: `q = e^{h/8}`. -/
theorem killingParameter_sl_two :
    killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 =
      PowerSeries.C ((8 : K)⁻¹) := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [killingParameter, LieAlgebra.Sl2Chevalley.killingForm_basisFin_h, hd, Nat.cast_one, one_mul]

/-- **Example: `U_h(𝔰𝔩₂)`.**  For the Chevalley generators of `𝔰𝔩₂` over a field of
characteristic zero, the first component is a universal R-matrix of `U_h(𝔰𝔩₂)` at `q = e^{h/8}`. -/
theorem isUniversalRMatrix_fst_sl_two :
    Hadic.IsUniversalRMatrix K
      (comul K (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1 :=
  isUniversalRMatrix_fst _ _ _ _ _ CartanDatum.isLongestWord_typeA_one 0

/-- **Example: `U_h(𝔰𝔩₂)` is a ribbon Hopf algebra.**  For the Chevalley generators of `𝔰𝔩₂`
over a field of characteristic zero, the second component is a ribbon element for the first: it
is central, with `v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and `R₂₁ R Δ(v) = v ⊗̂ v`. -/
theorem isRibbonElement_snd_sl_two :
    Hadic.IsRibbonElement K
      (comul K (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))
      (counit K (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))
      (antipode K (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.2 :=
  isRibbonElement_snd _ _ _ _ _ CartanDatum.isLongestWord_typeA_one 0

/-- **The fourth property for `𝔰𝔩₂`.**  For the Chevalley generators of `𝔰𝔩₂` and every Cartan
datum `C` with their Cartan matrix, whatever its symmetrizer, the first component satisfies
`R₂₁ R = 1 + h ((1/4) (E ⊗ F + F ⊗ E + (1/2) H ⊗ H) + h Y)` for some `Y`; the Casimir tensor of
the Killing form of `𝔰𝔩₂` is `(1/4) (e ⊗ f + f ⊗ e + (1/2) h ⊗ h)`. -/
theorem exists_completedTensorComm_fst_mul_fst_sl_two (C : CartanDatum Unit)
    (hb : ∀ i j, (LieAlgebra.Sl2Chevalley.basis K).A i j = C.cartan j i)
    (hC : C.IsFiniteType) (hC' : C.IsIndecomposable) (i : Unit) (hw : C.IsLongestWord [i]) :
    ∃ Y : Hadic.completedTensor K
        (UhB K C (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i))
        (UhB K C (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i)),
      Hadic.completedTensorComm K _ _
          (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basis K) C hb hC hC' [i] hw i).1.1 *
        (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basis K) C hb hC hC' [i] hw i).1.1 =
      1 + (X : K⟦X⟧) • ((PowerSeries.C ((4 : K)⁻¹) : K⟦X⟧) •
          (Hadic.tmul K (E K C (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i) i)
              (F K C (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i) i) +
            Hadic.tmul K (F K C (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i) i)
              (E K C (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i) i) +
            (PowerSeries.C ((2 : K)⁻¹) : K⟦X⟧) •
              Hadic.tmul K (H K C (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i) i)
                (H K C (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i) i)) +
        (X : K⟦X⟧) • Y) := by
  have hd : (C.d i : K) ≠ 0 := Nat.cast_ne_zero.mpr (C.d_pos i).ne'
  have h8 : killingForm K (sl (Fin 2) K) ((LieAlgebra.Sl2Chevalley.basis K).h i)
      ((LieAlgebra.Sl2Chevalley.basis K).h i) = 8 :=
    LieAlgebra.Sl2Chevalley.killingForm_basisFin_h K 0
  exact exists_completedTensorComm_rMatrixOp_singleton_mul_of_eq C
    (killingParameter (LieAlgebra.Sl2Chevalley.basis K) C i) hC i
    (by
      rw [killingParameter, constantCoeff_C, h8]
      field_simp
      norm_num)

/-- **The value of the ribbon element of `U_h(𝔰𝔩₂)`.**  On the highest weight vector of the
vector representation `v` acts by `e^{-3h/16} = 1 - (3/16) h + ⋯`: the exponent is `-h/2` times
the value `3/8` of the Casimir element of the Killing form. -/
theorem coeff_one_rankOneRep_snd_sl_two :
    coeff 1 (rankOneRep K (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0)
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.2 0 0) =
      -(3 / 16) := by
  rw [coeff_one_rankOneRep_snd _ _ _ _ _ _ 0 QuantumInvariant.twoRho_typeA_one,
    LieAlgebra.Sl2Chevalley.killingForm_basisFin_h]
  norm_num

/-- The sum of the positive roots of `𝔰𝔩₂` is the simple root, so that `K_{-2ρ} = K⁻¹`: the
second component is the sum `∑ S(α) K⁻¹ β` over the first component `∑ α ⊗ β`. -/
theorem snd_sl_two_eq :
    (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.2 =
      Hadic.ribbonFormula K (antipode K (CartanDatum.typeA 1) _)
        (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
          (LieAlgebra.Sl2Chevalley.basisFin_A K)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1
        (((UhB.K K (CartanDatum.typeA 1) _ 0)⁻¹ : (UhB K (CartanDatum.typeA 1)
          (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))ˣ) :
          UhB K (CartanDatum.typeA 1)
            (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0)) := by
  have h2ρ : (CartanDatum.typeA 1).twoRho = Finsupp.single 0 1 := by
    refine Finsupp.ext fun j => ?_
    rw [Subsingleton.elim j 0, QuantumInvariant.twoRho_typeA_one, Finsupp.single_eq_same]
  have hK : rootK K (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0)
        (-(CartanDatum.typeA 1).twoRho) =
      (UhB.K K (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0) 0)⁻¹ := by
    rw [h2ρ, UhCartanSanity.rootK_neg, UhCartanSanity.rootK_single]
  exact congrArg (fun g : (UhB K (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))ˣ =>
    Hadic.ribbonFormula K (antipode K (CartanDatum.typeA 1) _)
      (rMatrixOp K (CartanDatum.typeA 1) _
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
      (g : UhB K (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))) hK

/-- **A non-example.**  The Drinfeld element `u = ∑ S(β) α` of the R-matrix of `U_h(𝔰𝔩₂)` is not
the ribbon element: `u = K⁻¹ v`, and `K⁻¹` does not act on the vector representation by `1`. -/
theorem drinfeldElement_ne_snd_sl_two :
    Hadic.drinfeldElement K (antipode K (CartanDatum.typeA 1) _)
        (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
          (LieAlgebra.Sl2Chevalley.basisFin_A K)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1 ≠
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.2 := by
  intro h
  have h1 := rootK_mul_snd (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
    (LieAlgebra.Sl2Chevalley.basisFin_A K)
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 CartanDatum.isLongestWord_typeA_one 0
  rw [h] at h1
  have h2 := congrArg (rankOneRep K (CartanDatum.typeA 1) _) h1
  rw [map_mul, rankOneRep_snd _ _ _ _ _ _ 0 QuantumInvariant.twoRho_typeA_one,
    (rankOneRep_rootK_of_apply_eq_one K _ _ 0 QuantumInvariant.twoRho_typeA_one).2] at h2
  have hs : constantCoeff (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K)
      (CartanDatum.typeA 1) 0 *
      PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))) ≠ 0 := by
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [killingParameter_sl_two, hd, map_mul, constantCoeff_C, constantCoeff_C, Nat.cast_one,
      map_div₀, map_one, map_ofNat]
    norm_num
  have hne := q_pow_val_ne_one _ hs (n := 2) (by norm_num)
  have hxy : ((q K (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 *
      PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))) : K⟦X⟧ˣ) : K⟦X⟧) *
      (((q K (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 *
        PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))))⁻¹ : K⟦X⟧ˣ) :
        K⟦X⟧) = 1 := Units.mul_inv _
  have h3 := congrFun (congrFun h2 0) 0
  generalize ((q K (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 *
      PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))) : K⟦X⟧ˣ) : K⟦X⟧) = x
    at hxy hne h3
  generalize (((q K (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 *
      PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))))⁻¹ : K⟦X⟧ˣ) :
      K⟦X⟧) = y at hxy h3
  simp at h3
  apply hne
  linear_combination (-x ^ 5) * h3 + (1 + x * y + x ^ 2 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 4 * y ^ 4
    - x ^ 2 * (1 + x * y + x ^ 2 * y ^ 2)) * hxy

/-- The ribbon element of `U_h(𝔰𝔩₂)` is not `1`. -/
theorem snd_sl_two_ne_one :
    (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
      (LieAlgebra.Sl2Chevalley.basisFin_A K)
      CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.2 ≠ 1 := by
  intro h
  have h1 := coeff_one_rankOneRep_snd_sl_two K
  rw [h, map_one, Matrix.one_apply_eq, coeff_one, if_neg one_ne_zero] at h1
  norm_num at h1

/-- **Example: the laws for `U_h(𝔰𝔩₂)`.**  For the Chevalley generators of `𝔰𝔩₂` over a field of
characteristic zero, at `q = e^{h/8}`, the R-matrix of the word `s₁` and the element
`∑ S(α) K⁻¹ β` satisfy the laws `IsNormalisedRibbon` for the Killing form: `U_h(𝔰𝔩₂)` is a
topological Hopf algebra, the pair makes it a ribbon Hopf algebra, and
`R₂₁ R = 1 + h τ + O(h²)` under an identification with `U(𝔰𝔩₂)⟦h⟧`. -/
theorem isNormalisedRibbon_sl_two :
    IsNormalisedRibbon (killingForm K _) (LieAlgebra.Sl2Chevalley.basisFin K)
      (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0)
      (rMatrixOp K (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
      (Hadic.ribbonFormula K (antipode K (CartanDatum.typeA 1) _)
        (rMatrixOp K (CartanDatum.typeA 1)
          (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
        (((UhB.K K (CartanDatum.typeA 1) _ 0)⁻¹ : (UhB K (CartanDatum.typeA 1)
          (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))ˣ) :
          UhB K (CartanDatum.typeA 1)
            (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0))) := by
  have h := (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
    (LieAlgebra.Sl2Chevalley.basisFin_A K)
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
    CartanDatum.isLongestWord_typeA_one 0).2
  rw [snd_sl_two_eq] at h
  exact h

/-- **A non-example of the laws.**  For `U_h(𝔰𝔩₂)` the universal R-matrix `R` together with the
element `1` does not satisfy the laws `IsNormalisedRibbon` for the Killing form: a ribbon
element has `v² = u S(u)`, and `u S(u)`, the square of the ribbon element `e^{-3h/16} ⋯`, does
not act on the vector representation by `1`. -/
theorem not_isNormalisedRibbon_fst_one_sl_two :
    ¬ IsNormalisedRibbon (killingForm K _) (LieAlgebra.Sl2Chevalley.basisFin K)
      (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0)
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1 1 := by
  intro h
  have h1 := h.2.1.sq
  have h2 := snd_mul_self (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
    (LieAlgebra.Sl2Chevalley.basisFin_A K)
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 CartanDatum.isLongestWord_typeA_one 0
  have h3 := congrArg (rankOneRep K (CartanDatum.typeA 1) _)
    (h2.trans (h1.symm.trans (mul_one 1)))
  rw [map_mul, rankOneRep_snd _ _ _ _ _ _ 0 QuantumInvariant.twoRho_typeA_one, map_one] at h3
  have hs : constantCoeff (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K)
      (CartanDatum.typeA 1) 0 *
      PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))) ≠ 0 := by
    have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
    rw [killingParameter_sl_two, hd, map_mul, constantCoeff_C, constantCoeff_C, Nat.cast_one,
      map_div₀, map_one, map_ofNat]
    norm_num
  have hne := q_pow_val_ne_one _ hs (n := 6) (by norm_num)
  have hxy : ((q K (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 *
      PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))) : K⟦X⟧ˣ) : K⟦X⟧) *
      (((q K (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 *
        PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))))⁻¹ : K⟦X⟧ˣ) :
        K⟦X⟧) = 1 := Units.mul_inv _
  have h4 := congrFun (congrFun h3 0) 0
  generalize ((q K (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 *
      PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))) : K⟦X⟧ˣ) : K⟦X⟧) = x
    at hxy hne h4
  generalize (((q K (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0 *
      PowerSeries.C (algebraMap ℚ K (((CartanDatum.typeA 1).d 0 : ℕ) / 2))))⁻¹ : K⟦X⟧ˣ) :
      K⟦X⟧) = y at hxy h4
  simp at h4
  apply hne
  linear_combination (-x ^ 6) * h4 +
    (1 + x * y + x ^ 2 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 4 * y ^ 4 + x ^ 5 * y ^ 5) * hxy

/-- **A second non-example: another normalisation.**  The pair `(R, v)` of `U_h(𝔰𝔩₂)` does not
satisfy the laws `IsNormalisedRibbon` for half the Killing form, whose Casimir tensor is twice that
of the Killing form. -/
theorem not_isNormalisedRibbon_half_killingForm_sl_two :
    ¬ IsNormalisedRibbon ((2 : K)⁻¹ • killingForm K _) (LieAlgebra.Sl2Chevalley.basisFin K)
      (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1) 0)
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin K) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A K)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.2 := by
  intro h
  have hκ : killingForm K (sl (Fin 2) K) = (4 : K) • LieAlgebra.Sl2Chevalley.traceForm K :=
    LieAlgebra.Sl2Chevalley.killingForm_eq K
  have h4 : (4 : K) * 4⁻¹ = 1 := by norm_num
  have h1 := casimirTensor_eq_of_isNormalisedRibbon _ _ _ _ _ _ _ h
  rw [hκ, smul_smul, LieAlgebra.casimirTensor_smul_of_ne_zero (LieAlgebra.bijective_of_nondegenerate
    (LieAlgebra.Sl2Chevalley.nondegenerate_traceForm K)) (by norm_num),
    ← hκ, LieAlgebra.Sl2Chevalley.casimirTensor_killingForm,
    LieAlgebra.Sl2Chevalley.casimirTensor_traceForm] at h1
  have h2 := congrArg ((4 : K) • ·) h1
  simp only [smul_smul, h4, one_smul] at h2
  have h3 := (LieAlgebra.Sl2Chevalley.smul_casimir_eq_iff K _).1 h2
  norm_num at h3

end SlTwo

section SpFour

/-- The matrix of the Chevalley generators of `𝔰𝔭₄` is the transpose of the Cartan matrix of the
Cartan datum of type `B₂`. -/
theorem sp_four_A (i j : Fin 2) :
    LieAlgebra.Sp4Chevalley.basis.A i j = CartanDatum.typeB2.cartan j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- In type `B₂` the word `s₂ s₁ s₂ s₁` is a reduced word of the longest element. -/
theorem isLongestWord_typeB2' : CartanDatum.typeB2.IsLongestWord [1, 0, 1, 0] :=
  CartanDatum.RankTwo.isLongestWord_of_forall _ _
    (CartanDatum.RankTwo.isReducedWord_of_forall _ _ (by decide)) (by decide)

/-- **Example of rank two: `U_h(𝔰𝔭₄)` is a ribbon Hopf algebra.**  For the Chevalley generators
of `𝔰𝔭₄` over `ℚ`, of type `B₂`, and the word `s₁ s₂ s₁ s₂`, the first component is a universal
R-matrix and the second component is a ribbon element for it. -/
theorem isRibbonElement_snd_sp_four :
    Hadic.IsUniversalRMatrix ℚ
        (comul ℚ CartanDatum.typeB2
          (killingParameter LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 0))
        (drinfeldJimboRibbon LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 sp_four_A
          CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
          CartanDatum.typeB2_isFiniteType_and_isIndecomposable.2 [0, 1, 0, 1]
          CartanDatum.isLongestWord_typeB2 0).1.1 ∧
      Hadic.IsRibbonElement ℚ
        (comul ℚ CartanDatum.typeB2
          (killingParameter LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 0))
        (counit ℚ CartanDatum.typeB2
          (killingParameter LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 0))
        (antipode ℚ CartanDatum.typeB2
          (killingParameter LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 0))
        (drinfeldJimboRibbon LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 sp_four_A
          CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
          CartanDatum.typeB2_isFiniteType_and_isIndecomposable.2 [0, 1, 0, 1]
          CartanDatum.isLongestWord_typeB2 0).1.1
        (drinfeldJimboRibbon LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 sp_four_A
          CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
          CartanDatum.typeB2_isFiniteType_and_isIndecomposable.2 [0, 1, 0, 1]
          CartanDatum.isLongestWord_typeB2 0).1.2 :=
  ⟨isUniversalRMatrix_fst _ _ _ _ _ CartanDatum.isLongestWord_typeB2 0,
    isRibbonElement_snd _ _ _ _ _ CartanDatum.isLongestWord_typeB2 0⟩

/-- **Two words in type `B₂`.**  For `𝔰𝔭₄` the pair `(R, v)` along the word `s₁ s₂ s₁ s₂` is the
pair along the word `s₂ s₁ s₂ s₁`. -/
theorem drinfeldJimboRibbon_sp_four_eq :
    drinfeldJimboRibbon LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 sp_four_A
        CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeB2_isFiniteType_and_isIndecomposable.2 [0, 1, 0, 1]
        CartanDatum.isLongestWord_typeB2 0 =
      drinfeldJimboRibbon LieAlgebra.Sp4Chevalley.basis CartanDatum.typeB2 sp_four_A
        CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeB2_isFiniteType_and_isIndecomposable.2 [1, 0, 1, 0]
        isLongestWord_typeB2' 0 :=
  drinfeldJimboRibbon_eq_of_isLongestWord _ _ _ _ _ _ _ 0

end SpFour

section Rat

/-- **Over `ℚ`: the value of the ribbon element of `U_h(𝔰𝔩₂)`.**  On the highest weight vector of
the vector representation `v` acts by `e^{-3h/16} = 1 - (3/16) h + ⋯`. -/
theorem coeff_one_rankOneRep_snd_sl_two_rat :
    coeff 1 (rankOneRep ℚ (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A ℚ)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.2 0 0) = -(3 / 16) :=
  coeff_one_rankOneRep_snd_sl_two ℚ

/-- **Over `ℚ`: the normalisation seen on the ribbon element.**  For `U_h(𝔰𝔩₂)` over `ℚ` at the
parameter of the Killing form, the element `∑ S(α) K_{-2ρ} β` of the universal R-matrix
`R = ∑ α ⊗ β` acts on the highest weight vector of the vector representation by `e^{-3h/16}`:
the coefficient of `h` is `-3/16`, which is `-1/2` times the value `3/8` of the Casimir element
of the Killing form on that representation, as `R₂₁ R = 1 + h τ + O(h²)` asks.  The statement
names the parameter, the R-matrix and the ribbon element, not the pair. -/
theorem coeff_one_rankOneRep_ribbonElement_sl_two_rat :
    coeff 1 (rankOneRep ℚ (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
      (Hadic.ribbonFormula ℚ
        (antipode ℚ (CartanDatum.typeA 1)
          (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0))
        (rMatrixOp ℚ (CartanDatum.typeA 1)
          (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
        (rootK ℚ (CartanDatum.typeA 1)
          (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
          (-(CartanDatum.typeA 1).twoRho))) 0 0) = -(3 / 16) :=
  coeff_one_rankOneRep_snd_sl_two_rat

/-- **Over `ℚ`: the value of the R-matrix of `U_h(𝔰𝔩₂)`.**  In the tensor square of the vector
representation, the entry of `R` from `e₀ ⊗ e₁` to `e₁ ⊗ e₀` is
`(q - q⁻¹) e^{-h/16} = h/4 + ⋯`, with `q = e^{h/8}`. -/
theorem coeff_one_tensorRep_fst_sl_two_rat :
    coeff 1 (Hadic.tensorRep ℚ
      (rankOneRep ℚ (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0))
      (rankOneRep ℚ (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0))
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A ℚ)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1 (1, 0) (0, 1)) =
      1 / 4 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have h1 := coeff_one_q_zpow (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ)
    (CartanDatum.typeA 1) 0 * PowerSeries.C (algebraMap ℚ ℚ
      (((CartanDatum.typeA 1).d 0 : ℕ) / 2))) 1
  have h2 := coeff_one_q_zpow (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ)
    (CartanDatum.typeA 1) 0 * PowerSeries.C (algebraMap ℚ ℚ
      (((CartanDatum.typeA 1).d 0 : ℕ) / 2))) (-3)
  rw [zpow_one, killingParameter_sl_two, hd, map_mul, constantCoeff_C, constantCoeff_C] at h1
  rw [zpow_neg, ← inv_zpow, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    Units.val_pow_eq_pow_val, killingParameter_sl_two, hd, map_mul, constantCoeff_C,
    constantCoeff_C] at h2
  change coeff 1 (Hadic.tensorRep ℚ _ _ (rMatrixOp ℚ (CartanDatum.typeA 1) _ _ [0])
    (1, 0) (0, 1)) = 1 / 4
  rw [tensorRep_rMatrixOp_singleton, killingParameter_sl_two, hd]
  have hxy : ((q ℚ (PowerSeries.C ((8 : ℚ)⁻¹) *
      PowerSeries.C (algebraMap ℚ ℚ (((1 : ℕ) : ℚ) / 2))) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
      (((q ℚ (PowerSeries.C ((8 : ℚ)⁻¹) *
        PowerSeries.C (algebraMap ℚ ℚ (((1 : ℕ) : ℚ) / 2))))⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 :=
    Units.mul_inv _
  generalize ((q ℚ (PowerSeries.C ((8 : ℚ)⁻¹) *
      PowerSeries.C (algebraMap ℚ ℚ (((1 : ℕ) : ℚ) / 2))) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = x at hxy h1 h2 ⊢
  generalize (((q ℚ (PowerSeries.C ((8 : ℚ)⁻¹) *
      PowerSeries.C (algebraMap ℚ ℚ (((1 : ℕ) : ℚ) / 2))))⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = y at hxy h2 ⊢
  rw [Matrix.diagonal_mul]
  simp
  have e : y * (x ^ 2 - y ^ 2) = x - y ^ 3 := by linear_combination x * hxy
  rw [e, map_sub, h1, h2]
  norm_num

/-- **Over `ℚ`: the laws for `U_h(𝔰𝔩₂)`.**  The pair `(R, v)` of `U_h(𝔰𝔩₂)` over `ℚ` at
`q = e^{h/8}` satisfies the laws `IsNormalisedRibbon` for the Killing form. -/
theorem isNormalisedRibbon_sl_two_rat :
    IsNormalisedRibbon (killingForm ℚ _) (LieAlgebra.Sl2Chevalley.basisFin ℚ)
      (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
      (rMatrixOp ℚ (CartanDatum.typeA 1)
        (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
      (Hadic.ribbonFormula ℚ (antipode ℚ (CartanDatum.typeA 1) _)
        (rMatrixOp ℚ (CartanDatum.typeA 1)
          (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
          CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])
        (((UhB.K ℚ (CartanDatum.typeA 1) _ 0)⁻¹ : (UhB ℚ (CartanDatum.typeA 1)
          (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0))ˣ) :
          UhB ℚ (CartanDatum.typeA 1)
            (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0))) :=
  isNormalisedRibbon_sl_two ℚ

/-- **Over `ℚ`: a non-example of the laws.**  The universal R-matrix of `U_h(𝔰𝔩₂)` over `ℚ`
together with the element `1` does not satisfy the laws `IsNormalisedRibbon` for the Killing
form: `1` is not a ribbon element. -/
theorem not_isNormalisedRibbon_fst_one_sl_two_rat :
    ¬ IsNormalisedRibbon (killingForm ℚ _) (LieAlgebra.Sl2Chevalley.basisFin ℚ)
      (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A ℚ)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1 1 :=
  not_isNormalisedRibbon_fst_one_sl_two ℚ

/-- **Over `ℚ`: another normalisation fails the laws.**  The pair `(R, v)` of `U_h(𝔰𝔩₂)` over `ℚ`
does not satisfy the laws `IsNormalisedRibbon` for half the Killing form. -/
theorem not_isNormalisedRibbon_half_killingForm_sl_two_rat :
    ¬ IsNormalisedRibbon ((2 : ℚ)⁻¹ • killingForm ℚ _) (LieAlgebra.Sl2Chevalley.basisFin ℚ)
      (CartanDatum.typeA 1)
      (killingParameter (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1) 0)
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A ℚ)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.1
      (drinfeldJimboRibbon (LieAlgebra.Sl2Chevalley.basisFin ℚ) (CartanDatum.typeA 1)
        (LieAlgebra.Sl2Chevalley.basisFin_A ℚ)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.2 [0]
        CartanDatum.isLongestWord_typeA_one 0).1.2 :=
  not_isNormalisedRibbon_half_killingForm_sl_two ℚ

end Rat

end DrinfeldJimboRibbonSanity

end UhB

end QuantumGroup
