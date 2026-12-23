import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.StatementNotions.WebsterWilliamson.Stalk
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The pointwise weights of a Weil sheaf

## Main definitions

* `WebsterWilliamson.IsPointwisePure V u`: the Weil sheaf `V` is pointwise pure of weight `u`.
* `WebsterWilliamson.HasPointwiseWeights V U`: the Weil sheaf `V` is mixed with pointwise weights in
  the set `U`.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] (V : WeilSystem S F O)

/-- The constructible `ℓ`-adic Weil sheaf `V` is pointwise pure of weight `u`: at every point over
the field with `q ^ n` elements, the eigenvalues of `F_(q ^ n)^*` on the stalk are algebraic numbers
whose complex conjugates have the absolute value `q ^ (n * u / 2)`. For a sheaf that is not
constructible, this is only the condition on the eigenvalues.

See more: bbd-faisceaux-pervers p.127 -/
def IsPointwisePure (u : ℤ) : Prop :=
  ∀ (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
    ∀ α : AlgebraicClosure (FractionRing O), Module.End.HasEigenvalue
      (LinearMap.baseChange (AlgebraicClosure (FractionRing O)) (pointFrobenius V f).hom) α →
        IsWeilNumber (Nat.card k ^ n) u α

/-- The `ℓ`-adic Weil sheaf `V` is mixed with pointwise weights in the set `U`: it has a finite
filtration, such that each quotient of successive steps is pointwise pure of a weight in `U`.

See more: webster-williamson-geometric-construction-colored p.10
See more: bbd-faisceaux-pervers p.127 -/
def HasPointwiseWeights (U : Set ℤ) : Prop :=
  Relation.ReflTransGen (fun A B : Subobject V ↦
    ∃ h : A ≤ B, ∃ u ∈ U, IsPointwisePure (cokernel (A.ofLE B h)) u) ⊥ ⊤

end WebsterWilliamson
