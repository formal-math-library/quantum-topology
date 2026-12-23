/-
Tests of the bigrading of Khovanov generators.
-/
import Canon.Khovanov.QuantumGrading.Sanity
import Canon.Published3.Khovanov.GeneratorBidegree

/-!
# Tests of the bigrading of Khovanov generators

* The two gradings by the height and the degree of the enhanced state in the bracket.
* The chains with the bidegree `(i, j)` are those from which the homology group of this bidegree is
  built, and the Khovanov differential has bidegree `(1, 0)`.
* The signed count of the generators by their gradings is the unnormalized Jones polynomial.
* Values for the unknot without crossings, for its diagrams with one crossing and for the two
  trefoils.
-/

namespace Published3.GeneratorBidegreeSanity

open Diagram Diagram.Example KhovanovB KhovanovB.BasicSanity KhovanovB.QuantumGradingSanity

variable {D : PD} (o : D.Orientation)

/-- The bracket is shifted by `-n₋` in height and by `n₊ - 2 n₋` in degree. -/
theorem generatorBidegree_eq (x : EnhancedState D) :
    generatorBidegree o x =
      (x.height - (Finset.univ.filter fun c => D.sign o c = -1).card,
        x.qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card) :=
  Prod.ext rfl (quantumDegree_eq_qDegree o x)

/-- The chains with generators of bidegree `(i, j)` are the chains from which the Khovanov homology
group of this bidegree is built. -/
theorem mem_bracketPiece_iff_generatorBidegree (R : Type) [CommRing R] (i j : ℤ)
    (f : EnhancedState D → R) :
    f ∈ bracketPiece R D
        (i + ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ))
        (j - ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
          2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)) ↔
      ∀ x, f x ≠ 0 → generatorBidegree o x = (i, j) := by
  rw [mem_bracketPiece_iff_mem_quantumGrading, mem_quantumGrading_iff]
  exact ⟨fun h x hx => Prod.ext (h.1 x hx) (h.2 x hx),
    fun h => ⟨fun x hx => congrArg Prod.fst (h x hx), fun x hx => congrArg Prod.snd (h x hx)⟩⟩

/-- The Khovanov differential has bidegree `(1, 0)`: a generator `y` that occurs in the
differential of `x` has the homological grading one higher and the same quantum grading. -/
theorem generatorBidegree_of_differentialCoeff_ne_zero {x y : EnhancedState D}
    (h : differentialCoeff D y x ≠ 0) :
    generatorBidegree o y = generatorBidegree o x + (1, 0) := by
  have h' := incidence_ne_zero D.isPlanar h
  rw [generatorBidegree_eq, generatorBidegree_eq, h'.1, h'.2, Prod.mk_add_mk, add_zero]
  congr 1
  ring

/-- **The graded Euler characteristic**: the sum of `(-1) ^ i * q ^ j` over the generators, of
bidegree `(i, j)`, is the unnormalized Jones polynomial. -/
theorem sum_generatorBidegree_eq_unnormalizedJones :
    ∑ x : EnhancedState D, (((generatorBidegree o x).1.negOnePow : ℤˣ) : ℤ) •
        (LaurentPolynomial.T (generatorBidegree o x).2 : LaurentPolynomial ℤ) =
      LinkPoly.unnormalizedJones D o := by
  rw [← sum_enhancedState_eq_unnormalizedJones D o]
  exact Finset.sum_congr rfl fun x _ => by rw [generatorBidegree_eq]

/-- The round circle has two generators, of the bidegrees `(0, 1)` and `(0, -1)`. -/
theorem generatorBidegree_unknot (o : unknot.Orientation) :
    generatorBidegree o (mk unknot (st0 1) [] []) = (0, 1) ∧
      generatorBidegree o (mk unknot (st0 1) [] [loop]) = (0, -1) := by
  rw [generatorBidegree_eq, generatorBidegree_eq,
    Finset.filter_eq_empty_iff.2 fun c : unknot.Crossing => c.elim0,
    Finset.filter_eq_empty_iff.2 fun c : unknot.Crossing => c.elim0]
  decide

/-- The diagrams of the unknot with one positive and with one negative crossing, all circles
labelled `v₊`: the oriented smoothing, by `0` at the positive and by `1` at the negative crossing,
lies in the homological degree `0`. -/
theorem generatorBidegree_kink :
    generatorBidegree kinkOrientation ⟨fun _ => false, fun _ => false⟩ = (0, 3) ∧
      generatorBidegree kinkOrientation ⟨fun _ => true, fun _ => false⟩ = (1, 3) ∧
      generatorBidegree kinkNegOrientation ⟨fun _ => true, fun _ => false⟩ = (0, 1) ∧
      generatorBidegree kinkNegOrientation ⟨fun _ => false, fun _ => false⟩ = (-1, -1) := by
  decide +kernel

/-- The extreme generators of the two trefoils: those of the left-handed trefoil have the opposite
bidegrees of those of the right-handed one. -/
theorem generatorBidegree_trefoil :
    generatorBidegree trefoilRightOrientation ⟨fun _ => false, fun _ => true⟩ = (0, 1) ∧
      generatorBidegree trefoilRightOrientation ⟨fun _ => true, fun _ => false⟩ = (3, 9) ∧
      generatorBidegree trefoilLeftOrientation ⟨fun _ => true, fun _ => false⟩ = (0, -1) ∧
      generatorBidegree trefoilLeftOrientation ⟨fun _ => false, fun _ => true⟩ = (-3, -9) := by
  decide +kernel

end Published3.GeneratorBidegreeSanity
