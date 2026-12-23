/-
Tests of the evaluation of link diagrams labelled by colours.
-/
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Published3.Tangle.ColourEvaluation
import Canon.Published3.Tangle.StandardDiagrams
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Ring

/-!
# Tests for link diagrams labelled by colours

* In the pointed category of the bicharacter `2 ^ (x * y)` on `ℤ/4`, with values in `ℤ/5` and
  dimensions `(-1) ^ x`, the circle, the Hopf link and the circle with a curl are evaluated at all
  colours made of the lines of the degrees `1` and `2`.
* Components labelled by members of the family have the value of the diagram labelled by objects.
* The value is linear in the colour of every component.
-/

namespace Published3.SlicedTangle

universe u v w w'

open CategoryTheory MonoidalCategory

section Pointed

open TensorCat.Pointed ModifiedTrace.Example

/-- The circle labelled by the colour `a X₁ + b X₂` has the value `b - a`, its dimension. -/
theorem scalar_colourEvaluation_circle : ∀ a b : ZMod 5,
    scalar (colourEvaluation (K := Empty) (bot := Empty.elim) (top := Empty.elim) signTwist
      (fun j : Bool => ob (cond j 2 1)) (fun _ j => cond j b a) (circle ((), true))) = b - a := by
  decide +kernel

/-- The Hopf link labelled by the colours `a X₁ + b X₂` and `a' X₁ + b' X₂`. -/
theorem scalar_colourEvaluation_hopfLink : ∀ a b a' b' : ZMod 5,
    scalar (colourEvaluation (K := Empty) (bot := Empty.elim) (top := Empty.elim) signTwist
      (fun j : Bool => ob (cond j 2 1)) (fun i j => cond i (cond j b' a') (cond j b a))
        (hopfLink (false, true) (true, true) true)) = -a * a' - a * b' - b * a' + b * b' := by
  decide +kernel

/-- The circle with a positive curl labelled by the colour `a X₁ + b X₂`: the lines have the twists
`3` and `1`. -/
theorem scalar_colourEvaluation_curledCircle : ∀ a b : ZMod 5,
    scalar (colourEvaluation (K := Empty) (bot := Empty.elim) (top := Empty.elim) signTwist
      (fun j : Bool => ob (cond j 2 1)) (fun _ j => cond j b a) (curledCircle ((), true) true)) =
        b - 3 * a := by
  decide +kernel

end Pointed

variable {I : Type w} {K : Type w'} [IsEmpty K] {bot top : K → List (TangleEnd I)} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  {k : Type*} [CommRing k] [Linear k C] [Fintype I] [DecidableEq I] {J : Type*} [Fintype J]
  (θ : 𝟭 C ≅ 𝟭 C) (V : J → C) (T : SlicedTangle bot top [] [])

/-- When every component is labelled by a member of the family, the value is that of the diagram
labelled by objects. -/
theorem colourEvaluation_single [DecidableEq J] (f : I → J) :
    colourEvaluation θ V (fun i j => if j = f i then (1 : k) else 0) T =
      T.linkValue θ fun i => V (f i) := by
  refine (Finset.sum_eq_single f (fun col _ h => ?_) fun h => absurd (Finset.mem_univ f) h).trans ?_
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_smul]
  · rw [Finset.prod_eq_one fun i _ => if_pos rfl, one_smul]

/-- The value is linear in the colour of each component. -/
theorem colourEvaluation_update (c : I → J → k) (i : I) (a b : k) (x y : J → k) :
    colourEvaluation θ V (Function.update c i (a • x + b • y)) T =
      a • colourEvaluation θ V (Function.update c i x) T +
        b • colourEvaluation θ V (Function.update c i y) T := by
  have h (z : J → k) (col : I → J) : ∏ l, Function.update c i z l (col l) =
      z (col i) * ∏ l ∈ Finset.univ.erase i, c l (col l) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun l hl =>
      congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hl) z c) _)
  simp only [colourEvaluation, h, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
  refine Finset.sum_congr rfl fun col _ => congrArg (· • _) ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Published3.SlicedTangle
