/-
Tests for the positive and the negative part of the Lie algebra of a Cartan matrix.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.TypeA
import Canon.Lemmas.Links2.KacMoody.TriangularDecomposition
import Canon.Published2.KacMoody.TriangularParts

/-!
# Tests for `Published2.KacMoody.positivePart` and `Published2.KacMoody.negativePart`

* Link: over the complex numbers they are the nilradicals of the dual Poisson group.
* Example: in type `A n` they are the strictly upper and the strictly lower triangular matrices.
* Properties: they are spanned by the iterated brackets of the generators, and with the span of the
  `h i` they form the triangular decomposition.
-/

namespace Published2.KacMoody.TriangularPartsSanity

open QuantumGroup.ReductiveDatum.lieAlgebra

/-- Link. The positive part is the subalgebra `𝔫₊` of the dual Poisson group. -/
theorem positivePart_eq {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) :
    positivePart ℂ A = CartanMatrix.posNilradical A := rfl

/-- Link. The negative part is the subalgebra `𝔫₋` of the dual Poisson group. -/
theorem negativePart_eq {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) :
    negativePart ℂ A = CartanMatrix.negNilradical A := rfl

/-- Example. In type `A n` the positive part consists of the strictly upper triangular matrices. -/
theorem mem_positivePart_iff (n : ℕ) (x : Matrix.ToLieAlgebra ℂ (CartanMatrix.A n)) :
    x ∈ positivePart ℂ (CartanMatrix.A n) ↔
      ∀ i j, j ≤ i → FurtherTheory.DualPoissonTypeA.toMatrix n x i j = 0 :=
  (FurtherTheory.DualPoissonTypeA.mem_posNilradical_iff n x).trans
    (forall₂_congr fun _ _ => imp_congr_left Nat.lt_succ_iff)

/-- Example. In type `A n` the negative part consists of the strictly lower triangular matrices. -/
theorem mem_negativePart_iff (n : ℕ) (x : Matrix.ToLieAlgebra ℂ (CartanMatrix.A n)) :
    x ∈ negativePart ℂ (CartanMatrix.A n) ↔
      ∀ i j, i ≤ j → FurtherTheory.DualPoissonTypeA.toMatrix n x i j = 0 :=
  (FurtherTheory.DualPoissonTypeA.mem_negNilradical_iff n x).trans
    ⟨fun h i j hij => h j i (Nat.lt_succ_iff.2 hij), fun h i j hij => h j i (Nat.lt_succ_iff.1 hij)⟩

section

variable (K : Type*) [Field K] {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

/-- Property. The iterated brackets of the elements `e i` span the positive part. -/
theorem toSubmodule_positivePart : (positivePart K A).toSubmodule =
    Submodule.span K {x | ∃ (w : List I) (i : I), x = w.foldr (fun j y => ⁅serreE K A j, y⁆) (serreE K A i)} :=
  toSubmodule_lieSpan_range K (serreE K A)

/-- Property. The iterated brackets of the elements `f i` span the negative part. -/
theorem toSubmodule_negativePart : (negativePart K A).toSubmodule =
    Submodule.span K {x | ∃ (w : List I) (i : I), x = w.foldr (fun j y => ⁅serreF K A j, y⁆) (serreF K A i)} :=
  toSubmodule_lieSpan_range K (serreF K A)

/-- Property. Over a field of characteristic zero the Lie algebra is the direct sum of the negative
part, the span of the `h i` and the positive part. -/
theorem isInternal [CharZero K] : DirectSum.IsInternal
    ![(negativePart K A).toSubmodule, Submodule.span K (Set.range (serreH K A)),
      (positivePart K A).toSubmodule] :=
  isInternal_triangular K A

end

end Published2.KacMoody.TriangularPartsSanity
