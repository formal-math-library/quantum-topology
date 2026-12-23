/-
Tests for the chain map of a saddle for a rank two Frobenius system.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Links3.Khovanov.SaddleChainMap
import Canon.Published3.Khovanov.RankTwoSaddle

/-!
# Tests for `Published3.rankTwoEdgeMap` and `Published3.rankTwoSaddleMap`

For `h = t = 0` both maps are those of Khovanov's theory.  Two diagrams with one crossing give the
values for `h = 7`, `t = 11` where the saddle merges two circles and where it splits one.  At every
crossing of a diagram the saddle map commutes with the differentials of the two smoothed diagrams,
and the edge maps at two crossings commute.
-/

namespace Published3

namespace RankTwoSaddleSanity

open Diagram Diagram.Example KhovanovB

/-! ### Khovanov's theory -/

/-- For `h = t = 0` the structure constants of the product are Khovanov's. -/
theorem rankTwoMulCoeff_zero {R : Type*} [CommRing R] (a b c : Bool) :
    rankTwoMulCoeff (0 : R) 0 a b c = (mulCoeff a b c : R) := by
  cases a <;> cases b <;> cases c <;> simp [rankTwoMulCoeff, mulCoeff]

/-- For `h = t = 0` the structure constants of the comultiplication are Khovanov's. -/
theorem rankTwoComulCoeff_zero {R : Type*} [CommRing R] (a b c : Bool) :
    rankTwoComulCoeff (0 : R) 0 a b c = (comulCoeff a b c : R) := by
  cases a <;> cases b <;> cases c <;> simp [rankTwoComulCoeff, comulCoeff]

/-- For `h = t = 0` the edge maps are those of Khovanov's cube. -/
theorem rankTwoEdgeMap_zero {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) :
    rankTwoEdgeMap (0 : R) 0 D c = edgeMap R D c := by
  have h : ∀ x y, rankTwoEdgeCoeff (0 : R) 0 D c x y =
      (edgeIncidence mulCoeff comulCoeff D c x y : R) := by
    intro x y
    unfold rankTwoEdgeCoeff edgeIncidence
    split_ifs <;> simp only [rankTwoMulCoeff_zero, rankTwoComulCoeff_zero, Int.cast_zero]
  unfold rankTwoEdgeMap edgeMap
  simp only [h]

/-- For `h = t = 0` the saddle map is the official one of Khovanov's theory. -/
theorem rankTwoSaddleMap_zero {R : Type*} [CommRing R] (D : PD) (c : D.Crossing) :
    rankTwoSaddleMap (0 : R) 0 D c = saddleMap R D c := by
  unfold rankTwoSaddleMap saddleMap
  rw [rankTwoEdgeMap_zero]

/-! ### Values -/

/-- The label that an enhanced state gives to the `i`-th component without crossings: `true` for
`X`, `false` for `1` and where there is no such component. -/
def loopLabel {D : PD} (S : EnhancedState D) (i : ℕ) : Bool :=
  if h : i < D.loops then S.label (D.loopCircle S.state ⟨i, h⟩) else false

set_option maxRecDepth 100000 in
/-- Value: a merge, for `h = 7` and `t = 11`, so `X² = 7 X + 11`.  The `0`-smoothing of the diagram
`kink` is two circles and its `1`-smoothing is one circle.  The chain `(3 + 5 X) ⊗ (2 + 13 X)`
goes to the product `6 + 49 X + 65 X² = 721 + 504 X` in `A`. -/
theorem rankTwoSaddleMap_kink :
    ∀ x : EnhancedState (kink.resolve (0 : Fin 1) true),
      rankTwoSaddleMap (7 : ℤ) 11 kink (0 : Fin 1)
          (fun S => (if loopLabel S 0 then 5 else 3) * (if loopLabel S 1 then 13 else 2)) x =
        if loopLabel x 0 then 504 else 721 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value: a split, for `h = 7` and `t = 11`.  The `0`-smoothing of the diagram `kinkNeg` is one
circle and its `1`-smoothing is two circles.  The chain `3 + 5 X` goes to
`3 (1 ⊗ X + X ⊗ 1 - 7 (1 ⊗ 1)) + 5 (X ⊗ X + 11 (1 ⊗ 1))`. -/
theorem rankTwoSaddleMap_kinkNeg :
    ∀ x : EnhancedState (kinkNeg.resolve (0 : Fin 1) true),
      rankTwoSaddleMap (7 : ℤ) 11 kinkNeg (0 : Fin 1) (fun S => if loopLabel S 0 then 5 else 3) x =
        if loopLabel x 0 then (if loopLabel x 1 then 5 else 3)
        else (if loopLabel x 1 then 3 else 34) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Value in Lee's theory, `h = 0` and `t = 1`, the source's: the product of `X` and `X` is `1`. -/
theorem rankTwoSaddleMap_kink_lee :
    ∀ x : EnhancedState (kink.resolve (0 : Fin 1) true),
      rankTwoSaddleMap (0 : ℤ) 1 kink (0 : Fin 1)
          (fun S => if loopLabel S 0 && loopLabel S 1 then 1 else 0) x =
        if loopLabel x 0 then 0 else 1 := by
  decide +kernel

/-- What fails: in Khovanov's theory the same chain `X ⊗ X` goes to zero, so the parameters
matter. -/
theorem rankTwoSaddleMap_kink_ne :
    rankTwoSaddleMap (0 : ℤ) 1 kink (0 : Fin 1) ≠ rankTwoSaddleMap (0 : ℤ) 0 kink (0 : Fin 1) := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h fun S =>
    if loopLabel S 0 && loopLabel S 1 then 1 else 0) ⟨fun _ => false, fun _ => false⟩
  rw [rankTwoSaddleMap_kink_lee] at h1
  revert h1
  decide +kernel

/-! ### The cube -/

/-- The edge maps of a diagram at two different crossings commute. -/
theorem rankTwoEdgeMap_comm {R : Type*} [CommRing R] (h t : R) (D : PD) {c k : D.Crossing}
    (hne : c ≠ k) :
    rankTwoEdgeMap h t D k ∘ₗ rankTwoEdgeMap h t D c =
      rankTwoEdgeMap h t D c ∘ₗ rankTwoEdgeMap h t D k := by
  refine LinearMap.ext fun f => funext fun z => ?_
  show ∑ y, (∑ x, f x * rankTwoEdgeCoeff h t D c x y) * rankTwoEdgeCoeff h t D k y z =
    ∑ y, (∑ x, f x * rankTwoEdgeCoeff h t D k x y) * rankTwoEdgeCoeff h t D c y z
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun y x =>
    f x * (rankTwoEdgeCoeff h t D k x y * rankTwoEdgeCoeff h t D c y z))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_rankTwoEdgeCoeff_comm h t hne]

/-- The differential of the rank two cube of a diagram is the sum of the edge maps with signs. -/
theorem sum_rankTwoEdgeMap {R : Type*} [CommRing R] (h t : R) (D : PD)
    (σ : D.State → D.Crossing → ℤ) (hσ : IsSignAssignment D σ) (f : EnhancedState D → R)
    (y : EnhancedState D) :
    ∑ x, f x * rankTwoIncidence h t D σ hσ x y =
      ∑ c, rankTwoEdgeMap h t D c (fun x => (σ x.state c : R) * f x) y := by
  show _ = ∑ c, ∑ x, (σ x.state c : R) * f x * rankTwoEdgeCoeff h t D c x y
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold rankTwoIncidence
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The saddle map is a map of complexes: at every crossing of a diagram it commutes with the
differentials of the two smoothed diagrams. -/
theorem rankTwoSaddleMap_comm_differential {R : Type*} [CommRing R] (h t : R) (D : PD)
    (c : D.Crossing) {σ : (D.resolve c false).State → (D.resolve c false).Crossing → ℤ}
    (hσ₀ : IsSignAssignment (D.resolve c false) σ) (hσ₁ : IsSignAssignment (D.resolve c true) σ) :
    Matrix.vecMulLinear (Matrix.of (rankTwoIncidence h t (D.resolve c true) σ hσ₁)) ∘ₗ
        rankTwoSaddleMap h t D c =
      rankTwoSaddleMap h t D c ∘ₗ
        Matrix.vecMulLinear (Matrix.of (rankTwoIncidence h t (D.resolve c false) σ hσ₀)) :=
  LinearMap.ext fun f => funext fun x₁ => sum_rankTwoIncidence_saddle h t hσ₀ hσ₁ f x₁

end RankTwoSaddleSanity

end Published3
