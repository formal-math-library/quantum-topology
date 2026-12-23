import Canon.Published.TensorCategory.ForgetGrading
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The forgetful functor from graded vector spaces as a quasi-fibre functor

The tensor product of two `G`-graded vector spaces has the tensor product of the two spaces as its
underlying space. So the forgetful functor `F : Vec_G^ω ⥤ Vec` is a quasi-fibre functor for every
3-cocycle `ω`.

## Main definition

* `Published.TensorCategory.forgetGradingTensor ω`: the natural isomorphism
  `F X ⊗ F Y ≅ F (X ⊗ Y)`.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

open scoped TensorProduct

namespace Published.TensorCategory

section Coordinates

variable (k : Type u) [CommRing k]

/-- The isomorphism `k^ι ⊗ k^κ ≃ k^(ι × κ)` for finite types `ι` and `κ`: it sends `x ⊗ y` to the
function `(i, j) ↦ x i * y j`, and so the tensor of the basis vectors `i` and `j` to the basis
vector `(i, j)`. -/
def tensorCoordinates (ι κ : Type) [Fintype ι] [Fintype κ] :
    (ι → k) ⊗[k] (κ → k) ≃ₗ[k] (ι × κ → k) :=
  ((Pi.basisFun k ι).tensorProduct (Pi.basisFun k κ)).equivFun

theorem tensorCoordinates_tmul {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → k) (y : κ → k)
    (p : ι × κ) : tensorCoordinates k ι κ (x ⊗ₜ y) p = x p.1 * y p.2 := by
  obtain ⟨i, j⟩ := p
  rw [tensorCoordinates, Module.Basis.equivFun_apply, Module.Basis.tensorProduct_repr_tmul_apply]
  simp [mul_comm]

end Coordinates

/-- The isomorphism `F X ⊗ F Y ≅ F (X ⊗ Y)`, natural in `X` and `Y`, of the forgetful functor `F`
from `Vec_G^ω` to vector spaces: it sends the tensor `x ⊗ y` of two coordinate vectors to the
coordinate vector `(i, j) ↦ x i * y j`. With it `F` is a quasi-fibre functor, for every
3-cocycle `ω`.

Convention: the source leaves the choice of this isomorphism free; it is the one that sends the tensor of two basis vectors to their pair, which is a basis vector of the tensor product.

See more: egno-tensor-categories p.108 -/
def forgetGradingTensor {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ) :
    (forgetGrading k ω).prod (forgetGrading k ω) ⋙ tensor (FGModuleCat.{u} k) ≅
      tensor (VecG k ω) ⋙ forgetGrading k ω :=
  NatIso.ofComponents (fun X => (tensorCoordinates k X.1.ι X.2.ι).toFGModuleCatIso) fun {X Y} f =>
    FGModuleCat.hom_ext <| TensorProduct.ext' fun (x : X.1.ι → k) (y : X.2.ι → k) =>
      funext fun p => by
        change tensorCoordinates k Y.1.ι Y.2.ι
            ((Matrix.vecMul x (VecG.mat f.1)) ⊗ₜ (Matrix.vecMul y (VecG.mat f.2))) p =
          ∑ q : X.1.ι × X.2.ι, tensorCoordinates k X.1.ι X.2.ι (x ⊗ₜ y) q *
            (VecG.mat f.1 q.1 p.1 * VecG.mat f.2 q.2 p.2)
        rw [tensorCoordinates_tmul, Fintype.sum_prod_type]
        change (∑ i, x i * VecG.mat f.1 i p.1) * (∑ j, y j * VecG.mat f.2 j p.2) = _
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [tensorCoordinates_tmul]
        ring

end Published.TensorCategory

end
