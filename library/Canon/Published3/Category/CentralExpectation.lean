/-
The conditional expectation onto the morphisms of the Drinfeld centre.
-/
import Canon.Lemmas.Center.Averaging
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.TensorCat.SemisimpleSpherical

/-!
# The conditional expectation onto the Drinfeld centre

Let `C` be a semisimple spherical category with finitely many simple objects `S i`.  A morphism of
`C` between two objects of the Drinfeld centre need not commute with the half-braidings.  The sum of
its encirclings by loops of the colours `S i`, weighted by the dimensions, does.

## Main definition

* `Published3.centralExpectation k S X Y`: the operator `E_{X,Y}` on the morphisms of `C`.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory
open TensorCat TensorCat.DrinfeldCenter

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type*} [Fintype ι] (S : ι → C)

/-- The **conditional expectation** `E_{X,Y} : Hom_C(X, Y) → Hom_C(X, Y)` for objects `X`, `Y` of
the Drinfeld centre of a spherical category `C` with the simple objects `S i`. The value at `t` is
`(dim C)⁻¹ ∑ i, dᵢ tᵢ`, where `dᵢ` is the dimension of `S i`, `dim C = ∑ i, dᵢ²`, and `tᵢ : X ⟶ Y`
is `t` encircled by a loop of colour `S i`, which crosses the strands `X` and `Y` by their
half-braidings.

Convention: the loop crosses `Y` with the strand `S i`, by the inverse of the half-braiding of `Y`, where the source lets it cross with the dual strand, by the half-braiding; both give the same `tᵢ`.  The operator is defined for every finite family `S` in a pivotal category, and is zero when `∑ i, dᵢ²` is.

See more: muger-subfactors-categories-ii p.13 -/
def centralExpectation (X Y : TensorCat.DrinfeldCenter C) :
    ((forget C).obj X ⟶ (forget C).obj Y) →ₗ[k] ((forget C).obj X ⟶ (forget C).obj Y) where
  toFun t :=
    letI := fun i => PivotalCategoryB.leftDualPairing (S i)
    (PivotalCategoryB.categoryDim k S)⁻¹ • CenterAveraging.average S (fun i => (S i)ᘁ)
      (fun i => PivotalCategoryB.scalarDim k (S i)) X Y t
  map_add' t t' := by
    simp [CenterAveraging.average, CenterAveraging.conj, Pivotal.rightPartialTrace,
      Finset.sum_add_distrib]
  map_smul' a t := by
    simp [CenterAveraging.average, CenterAveraging.conj, Pivotal.rightPartialTrace,
      Finset.smul_sum, smul_smul, mul_comm, mul_left_comm]

end Published3

end
