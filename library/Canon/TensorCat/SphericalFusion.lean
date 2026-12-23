import Canon.TensorCat.Basic
import Canon.TensorCat.Pivotal

/-!
# Spherical fusion categories

A spherical fusion category over a field `k` is a fusion category over `k` together with a
spherical structure, that is, a pivotal structure for which the two traces of every
endomorphism agree.  The pivotal structure is the instance `CategoryTheory.PivotalCategoryB C`;
duals are Mathlib's right duals.

## Main definitions

* `TensorCat.IsSphericalFusion k C`: the pivotal category `C` is a spherical fusion category
  over `k`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A spherical fusion category over the field `k`: the `k`-linear monoidal category `C`,
with its pivotal structure, is a fusion category over `k` and the pivotal structure is
spherical, so that the left and the right trace of every endomorphism agree.

See more: dgno-braided-fusion-i p.10
Convention: spherical means `CategoryTheory.IsSpherical`, equality of the left and right traces of all endomorphisms; on a fusion category over an algebraically closed field this is the source's condition d₊(X) = d₋(X) for all X, by its Remark 2.9. The field `k` is arbitrary. -/
class IsSphericalFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] : Prop
    extends IsFusion k C, IsSpherical C

end TensorCat
