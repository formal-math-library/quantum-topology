/-
The quantum dimensions of the labels of a modular category.
-/
import Canon.TensorCat.Modular

/-!
# The quantum dimensions of a modular category

The labels of a modular category `C` are the isomorphism classes of its simple objects, the
elements of `TensorCat.SimpleClass C`, each with its chosen representative.  The quantum
dimension of a label `a` is the value that the ribbon structure gives to a round circle in the
plane coloured by `a`: the trace of the identity of the representative of `a`, an endomorphism
of the unit object, read as an element of the ground field.

* `TensorCat.SimpleClass.quantumDim k θ a`: the quantum dimension `d_a` of the label `a` of the
  category with ribbon structure `θ`, and `0` when `θ` does not make the category modular.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace SimpleClass

open Classical in
/-- The quantum dimension `d_a ∈ k` of a label `a` of a modular category `C` over the field `k`
with ribbon structure `θ`, the labels being the isomorphism classes of simple objects, each with
a chosen representative.  It is the value on the unknot with framing zero coloured by `a`, a
circle in the plane without kinks, of the invariant of coloured framed links that the ribbon
structure determines, taken without normalisation, so that the empty link has the value `1`.
That value is the quantum trace of the identity of the representative of `a`: the closed loop
`𝟙 ⟶ a ⊗ a^* ⟶ 𝟙`, an endomorphism of the unit object, read as an element of `k`.  The family
of the `d_a` over all labels `a` consists of the quantum dimensions of `C`.

See more: rowell-wang-math-tqc p.38
Convention: the value is `0` when `θ` does not make `C` a modular category, outside the domain of the source; the representative of a label is the chosen simple object of its class, and the value does not depend on this choice. -/
noncomputable def quantumDim (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) : k :=
  if IsModular k θ then ribbonScalarDim k θ a.out else 0

end SimpleClass

end TensorCat
