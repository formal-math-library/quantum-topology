import Canon.TensorCat.Modular

/-!
# The twist of a class of simple objects

In a ribbon fusion category over an algebraically closed field `k` the twist `θ` acts on a
simple object `X` by a scalar `θ_X`, and isomorphic simple objects have the same scalar.  So
the twist is a function on the set of classes of simple objects, the labels of an anyon model,
where the scalar `θ_a` of a label `a` is called its topological spin.

## Main definitions

* `TensorCat.SimpleClass.twist k θ a`: the scalar by which `θ` acts on the simple objects of the
  class `a`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace SimpleClass

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- The topological spin (twist) `θ_a` of a label `a`, a class of simple objects of a `k`-linear
braided monoidal category with duals and a ribbon structure `θ` (`TensorCat.IsRibbon`), as in a
ribbon fusion category: the scalar `c : k` by which the ribbon twist acts on the simple objects
of the class `a`, that is `θ_X = c • 𝟙 X`, read on the chosen simple object of the class by
`TensorCat.twistScalar`.

Convention: the ribbon structure `θ` is given with the category, not derived from a unitary one; fusion and algebraic closedness are not assumed. Outside the source's domain the value is the default `0`: if `θ` is not a ribbon structure or does not act on the chosen simple object by a unique scalar.

See more: kitaev-anyons p.82 -/
noncomputable def twist (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) : k :=
  if IsRibbon θ then twistScalar k θ a.out else 0

end SimpleClass

end TensorCat
