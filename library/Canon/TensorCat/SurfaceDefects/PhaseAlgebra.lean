/-
The algebras that label bulk phases.
-/
import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.TwistPivotal
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Phase algebras

* `TensorCat.IsPhaseAlgebra k θ hθ A`: `A` is a haploid Δ-separable symmetric Frobenius algebra
  for the pivotal structure of the twist `θ`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- The label of a bulk phase: a Δ-separable symmetric Frobenius algebra, for the pivotal
structure of the twist, that is haploid.

See more: kmrs-domain-walls-between p.9; kmrs-domain-walls-between p.10
Convention: commutativity is a separate hypothesis. -/
def IsPhaseAlgebra (k : Type w) [Field k] {E : Type u} [Category.{v} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E]
    (θ : 𝟭 E ≅ 𝟭 E) (hθ : IsTwist θ) (A : E) [FrobeniusObj A] : Prop :=
  letI : PivotalCategoryB E := twistPivotal θ hθ
  Module.finrank k (𝟙_ E ⟶ A) = 1 ∧ IsDeltaSeparableSymmetric A

end TensorCat
