/-
The action of the linear forms on the coordinate ring on a representation of a group functor.
-/
import Canon.Published2.GroupFunctor.Coaction

/-!
# The action of linear forms on a representation

Let `V` be a representation of a group functor `G` over a commutative ring `k`, and `w` a point of
`G` with values in a `k`-algebra `U`.  A linear form on `U` turns the coaction `V → U ⊗ V` through
`w` into an endomorphism of `V`.  If `G` is an affine group scheme with coordinate ring `U` and `w`
is its universal point, this is the action of the dual algebra of `U` on the comodule `V`.

## Main definitions

* `Published2.GroupFunctor.Rep.dualAction V w`: the action of the linear forms on `U`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor.Rep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V : Rep G)

/-- The **action of linear forms** on a representation `V` of `G`, through a point `w` of `G(U)`:
the linear form `l` on `U` sends `v` to `∑ l(uᵢ) vᵢ` if the coaction through `w` sends `v` to
`∑ uᵢ ⊗ vᵢ`.

See more: Baker, Power operations and coactions in highly commutative homology theories,
arXiv:1309.2323; Baker, Notes on Hopf algebras over fields
Convention: a standard treatment has a comodule over a coalgebra; here a representation of a group functor and any point `w`, which for an affine group scheme with its universal point is the usual action on the comodule over the coordinate ring. -/
def dualAction {U : CommAlgCat.{u} k} (w : G.obj U) : Module.Dual k U →ₗ[k] Module.End k V where
  toFun l := (TensorProduct.lid k V).toLinearMap ∘ₗ l.rTensor V ∘ₗ V.coaction w
  map_add' l l' := by rw [LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c l := by rw [LinearMap.rTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]; rfl

end Published2.GroupFunctor.Rep
