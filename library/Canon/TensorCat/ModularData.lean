import Canon.TensorCat.ModularRep

/-!
# The modular data of a modular category

The modular data of a modular category is the pair of its S-matrix and its T-matrix, both
indexed by the isomorphism classes of simple objects.  Rowell and Wang, who name the pair, take
for the S-matrix the invariants of the Hopf link, `S_{a, b} = Tr(c_{b, a^*} ∘ c_{a^*, b})`, and
for the T-matrix the diagonal matrix of the twists: these are `TensorCat.dualSMatrix` and
`TensorCat.twistMatrix`, the two matrices to which the generators `!![0, -1; 1, 0]` and
`!![1, 1; 0, 1]` of the modular group are sent by a projective representation.

## Main definition

* `TensorCat.modularData k θ`: the pair `(S, T)` of a modular category with twist `θ`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

open Classical in
/-- The modular data of a modular category `C` over a field `k` with twist `θ`: the ordered
pair `(S, T)` of its S-matrix and its T-matrix, both indexed by the isomorphism classes of
simple objects.  The S-matrix has the entries `S_{a, b} = Tr(c_{b, a^*} ∘ c_{a^*, b})`, the
invariants of the Hopf link coloured by the dual of `a` and by `b`, and the T-matrix is the
diagonal matrix of the twists `θ_a`.

Convention: when `θ` does not make `C` modular, outside the domain of the source, the value is the pair of zero matrices. `S` has no normalising factor and the dual on its first index, `T` the twists themselves and not their inverses: the matrices `TensorCat.dualSMatrix` and `TensorCat.twistMatrix`.

See more: rowell-wang-math-tqc p.39
See more: rowell-wang-math-tqc p.39 -/
noncomputable def modularData (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) :
    Matrix (SimpleClass C) (SimpleClass C) k × Matrix (SimpleClass C) (SimpleClass C) k :=
  if IsModular k θ then (dualSMatrix k θ, twistMatrix k θ) else (0, 0)

end TensorCat
