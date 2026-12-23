import Canon.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.ModularRep
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The projective modular representation of a modular category

The S-matrix and the T-matrix of a modular category with twist `θ` over an algebraically closed
field satisfy, up to scalars, the relations of the two standard generators of `SL(2, ℤ)`.
Sending the generators to the classes of the two matrices in the projective general linear
group therefore defines a projective representation of the modular group on the space with
basis the classes of simple objects.

## Main definitions

* `TensorCat.modularRep k θ`: the homomorphism from `SL(2, ℤ)` to
  `Matrix.ProjGenLinGroup (TensorCat.SimpleClass C) k`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Matrix MatrixGroups

open Classical in
/-- The projective modular representation of a modular category with twist `θ` over an
algebraically closed field: the homomorphism from `SL(2, ℤ)` to the projective general linear
group on the classes of simple objects that sends `S = !![0, -1; 1, 0]` to the class of the
S-matrix `TensorCat.dualSMatrix`, with entries `Tr(c_{b, a^*} ∘ c_{a^*, b})`, and
`T = !![1, 1; 0, 1]` to the class of the T-matrix `TensorCat.twistMatrix`, the diagonal matrix
of the twists `θ_a`.  In a modular category there is exactly one such homomorphism
(`TensorCat.IsModular.existsUnique_projRep_dualSMatrix_twistMatrix`): the two matrices are
invertible and satisfy the relations of `S` and `T` up to scalars, and `S` and `T` generate
`SL(2, ℤ)`.

Convention: when `θ` does not make `C` modular, outside the domain of the source, the value is the trivial homomorphism. `S` goes to the class of `(s_{a^*, b})` and `T` to that of `diag (θ_a)`; the pair `(s_{a, b})`, `diag (θ_a⁻¹)` of EGNO gives the composite with conjugation by `diag (1, -1)`.

See more: rowell-wang-math-tqc p.39; rowell-wang-math-tqc p.39 -/
noncomputable def modularRep (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k :=
  if h : IsModular k θ then
    Exists.choose (h.existsUnique_projRep_dualSMatrix_twistMatrix k)
  else 1

end TensorCat
