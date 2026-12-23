/-
The quantum dimension of an object of a ribbon category, as a scalar.
-/
import Canon.TensorCat.Modular

/-!
# The quantum dimension

In a ribbon category over a field `k` in which the endomorphisms of the unit object are the
scalars, the closed loop labelled by an object `X` is an endomorphism of the unit object, so an
element of `k`: the quantum dimension of `X`.

* `TensorCat.quantumDimension k θ X`: the quantum dimension of `X` for the ribbon structure `θ`,
  and `0` when `θ` is not a ribbon structure.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

open Classical in
/-- The quantum dimension `d_X ∈ k` of an object `X`, in the source a simple object `S_i`, of a
ribbon category `C` over a field `k` with ribbon structure `θ`: the value of the string diagram
that consists of a single closed loop labelled `X`.  The loop is the endomorphism
`𝟙 ⟶ X ⊗ X^* ⟶ 𝟙` of the unit object made of the coevaluation of `X`, the twist `θ_X`, the
braiding and the evaluation of `X`, that is, the trace of the identity of `X`, and `d_X` is the
scalar by which it acts: the endomorphisms of the unit object are identified with `k`.

See more: bdsv-modular-categories-bordism p.35
Convention: the value is `0` when the argument `θ`, an automorphism of the identity functor of a braided `k`-linear category with duals, is not a ribbon structure, or when the loop is not a unique scalar multiple of the identity of `𝟙`; any object is allowed, the source's being simple. -/
noncomputable def quantumDimension (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (X : C) : k :=
  if IsRibbon θ then ribbonScalarDim k θ X else 0

end TensorCat
