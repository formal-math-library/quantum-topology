/-
Local relations for a system of fields.
-/
import Canon.StatementNotions.PLFields
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Local relations

Linear combinations of fields are elements of the free module on the fields.  A local relation is
a family of submodules of the linear combinations of fields on balls of top dimension with given
boundary value, which is functorial, contains the differences of extended isotopic fields and is
an ideal for gluing.

## Main definitions

* `PLBlob.LocalRelations S K`: the local relations with coefficients in `K`.
-/

open Set

universe w

noncomputable section

namespace PLBlob

/-- A **local relation** for an `(n + 1)`-dimensional system of fields: for every `(n + 1)`-ball
and boundary value a submodule of the linear combinations of fields with this boundary value,
preserved by homeomorphisms, containing the differences of extended isotopic fields, and an ideal
for gluing: if a ball `B` is glued from a ball `B'` and `B''`, then a relation on `B'` and a field on
`B''` give a relation on `B`.

See more: morrison-walker-blob-complex p.18 ; morrison-walker-blob-complex p.21 ; morrison-walker-blob-complex p.23
Convention: the coefficients form a commutative ring, and the dimension is at least `1`; the two parts of `B` may be glued in several steps, as on p.22, and parts of the boundary of `B'` may be glued together, as p.23 allows for a blob in a larger one, whose label p.21 gets from this law. -/
structure LocalRelations {n : ℕ} (S : SystemOfFields (n + 1)) (K : Type w) [CommRing K] where
  /-- The relations on a ball with given boundary value. -/
  rel : ∀ B : Manifold (n + 1), B.IsBall → S.Field B.boundary → Submodule K (S.Field B →₀ K)
  bd_eq_of_mem : ∀ {B hB b u}, u ∈ rel B hB b → ∀ x ∈ u.support, S.bd x = b
  map_rel : ∀ {B B' : Manifold (n + 1)} (hB hB') (e : B.Homeo B') b,
    (rel B hB b).map (Finsupp.lmapDomain K K (S.map e)) = rel B' hB' (S.map e.boundary b)
  sub_mem_of_extendedIsotopic : ∀ {B : Manifold (n + 1)} {b : S.Field B.boundary} hB
    (x y : S.Field B), (S.bd x = b ∧ S.bd y = b) ∧ ExtendedIsotopic S x y →
      Finsupp.single x 1 - Finsupp.single y 1 ∈ rel B hB b
  /-- If `B` is glued from `B'` and `B''`, then gluing a field `r` on `B''` to every term of a
  relation on `B'` gives a relation on `B`. -/
  ideal : ∀ {B' B'' Z B : Manifold (n + 1)} {i : B' → Z} {j : B'' → Z} (hB' hB)
    (h : GluingSequence Z B) (r : S.Field B'') (glued : S.Field B' → S.Field B) {b' b u},
    Manifold.IsSum i j → u ∈ rel B' hB' b' →
      (∀ x ∈ u.support, S.Restricts (h.proj ∘ i) (glued x) x ∧
        S.Restricts (h.proj ∘ j) (glued x) r ∧ S.bd (glued x) = b) →
      u.mapDomain glued ∈ rel B hB b

end PLBlob

end
