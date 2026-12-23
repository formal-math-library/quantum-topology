/-
The global dimension of a fusion category as the sum of the squared norms of its simple objects.
-/
import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.Lemmas.SquaredNorm.Fusion

/-!
# The global dimension of a fusion category

Let `C` be a fusion category over a field `k` with right duals `x*` (evaluation `x* ⊗ x ⟶ 𝟙`,
coevaluation `𝟙 ⟶ x ⊗ x*`).

* `TensorCat.quantumTraceOfIso k a`: the quantum trace `Tr(a)` of an isomorphism `a : x ≅ x**`.
* `TensorCat.fusionGlobalDim.squaredNorm k x`: the squared norm `Tr(a) · Tr((a*)⁻¹)` of an
  object `x`, the scalar that all the isomorphisms `a : x ≅ x**` give.
* `TensorCat.fusionGlobalDim k C`: the global dimension of `C`, the sum over the isomorphism
  classes of simple objects of the squared norms of their representatives.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Trace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- The quantum trace `Tr(a)` of an isomorphism `a : x ≅ x**` of an object of a fusion category
over `k` with its double dual: the scalar of the endomorphism `𝟙 ⟶ x* ⊗ x** ⟶ x* ⊗ x ⟶ 𝟙` of
the unit object made of the coevaluation of `x*`, of the inverse of `a` on the right factor,
and of the evaluation of `x`. -/
noncomputable def quantumTraceOfIso [IsFusion k C] {x : C} (a : x ≅ ((xᘁ : C)ᘁ : C)) : k :=
  endScalar k (η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ≫ (xᘁ : C) ◁ a.inv ≫ ε_ x (xᘁ : C))

open Classical in
/-- The squared norm `|x|² = Tr(a) · Tr((a*)⁻¹)` of an object `x` of a fusion category: the
scalar that the product of the two quantum traces gives for all the isomorphisms `a : x ≅ x**`
of `x` with its double dual, and `0` if `x` has no such isomorphism or if two of them give
different products. Here `Tr(a)` is the quantum trace of `a`, and `(a*)⁻¹ : x* ≅ x***` is the
inverse of the dual `a* : x*** ⟶ x*` of `a`, whose quantum trace is taken for the object
`x*`. -/
noncomputable def fusionGlobalDim.squaredNorm [IsFusion k C] (x : C) : k :=
  if h : ∃ v : k, Set.range (fun a : x ≅ ((xᘁ : C)ᘁ : C) =>
      quantumTraceOfIso k a * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C))) = {v} then
    h.choose
  else 0

end Trace

/-- The global dimension `dim C` of a fusion category `C` over a field `k`: the sum, over the
isomorphism classes of simple objects of `C`, of the squared norm `|x|² = Tr(a) · Tr((a*)⁻¹)`
of the representative `x` of the class, the scalar that every isomorphism `a : x ≅ x**` of `x`
with its double dual gives. Duals are the right duals of the rigid structure of `C` (evaluation
`x* ⊗ x ⟶ 𝟙`). An endomorphism of the unit object is read as the scalar `c` for which it is
`c • 𝟙`, by `TensorCat.endScalar`, and the sum is Mathlib's `finsum`: their defaults `0` are not
used, since in a fusion category the endomorphisms of the unit object are the scalars and the
classes of simple objects are finitely many. All isomorphisms `a` give one scalar when simple
objects have scalar endomorphisms, as for algebraically closed `k`. The representative of a
class is chosen; the sum does not depend on it.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.19
See more: dsps-dualizable-tensor-categories p.59
See more: dsps-dualizable-tensor-categories p.58
See more: douglas-reutter-fusion-2-categories-4-manifolds p.19
See more: dsps-dualizable-tensor-categories p.59
Convention: the squared norm of `x` is the scalar `Tr(a) · Tr((a*)⁻¹)` given by all isomorphisms `a : x ≅ x**`; in the source one exists and is fixed up to a scalar, so all give the same scalar. So the defaults `0` (no `a`, two scalars, those of `endScalar` and `finsum`) lie outside the source's domain. -/
noncomputable def fusionGlobalDim (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C] :
    k :=
  ∑ᶠ c : SimpleClass C, fusionGlobalDim.squaredNorm k c.out

end TensorCat
