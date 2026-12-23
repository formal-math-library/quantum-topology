import Canon.TensorCat.SimpleClassTwist

/-!
# The T-matrix of a modular category

The labels of a modular category are its classes of simple objects up to isomorphism.  The twist
acts on the simple objects of a label `a` by one scalar `θ_a`, the topological twist of the
label, and the T-matrix is the diagonal matrix of these scalars, with rows and columns indexed
by the labels.

## Main definition

* `TensorCat.topologicalTMatrix k θ`: the matrix with the entries `T_{ab} = δ_{ab} θ_a`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

open Classical in
/-- The T-matrix of a modular category `C` over a field `k` with twist `θ`: the square matrix
indexed by the labels of `C`, the classes of simple objects up to isomorphism, with the entries
`T_{ab} = δ_{ab} θ_a`.  It is diagonal, and its entry at `(a, a)` is the topological twist `θ_a`
of the label `a`, the scalar by which `θ` acts on the simple objects of the class `a`.

Convention: when `θ` does not make `C` modular, outside the domain of the source, the value is the zero matrix. The diagonal holds the twists themselves, not their inverses, each read on the chosen simple object of its class by `TensorCat.SimpleClass.twist`; any field `k` may take the place of `ℂ`.

See more: rowell-wang-math-tqc p.39
See more: kitaev-anyons p.88
See more: rowell-wang-math-tqc p.39 -/
noncomputable def topologicalTMatrix (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) :
    Matrix (SimpleClass C) (SimpleClass C) k :=
  if IsModular k θ then Matrix.diagonal (SimpleClass.twist k θ) else 0

end TensorCat
