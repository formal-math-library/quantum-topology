/-
Reflections of modules over the preprojective algebra of a quiver.
-/
import Canon.Published3.RepresentationTheory.PreprojectiveRep

/-!
# Reflections of modules over the preprojective algebra

The reflection of a module over the preprojective algebra of a quiver at a vertex keeps the spaces
at the other vertices.  The new space at the vertex is the cokernel of the sum of the arrows out of
it, a map to the direct sum of the spaces at the other ends of these arrows.

## Main definitions

* `Published3.PreprojectiveRep.Reflection M S N`: the module `N` is the reflection of `M` at `S`.
-/

namespace Published3.PreprojectiveRep

universe u v v' w w'

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{v'} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)]

/-- The module `N` is the **reflection** of the module `M` at the set `S` of vertices, between which
there are no arrows: the spaces away from `S` are kept, and the space at a vertex `i` of `S` is the
cokernel of the map from the space of `M` at `i` to the direct sum of the spaces at the other ends
of the arrows at `i`.  The signed sum of the arrows into `i` is the projection to the cokernel, and
an arrow out of `i` is the arrow of `M` after the signed sum of the arrows of `M` into `i`.

See more: standard notion (P. Baumann and J. Kamnitzer, Preprojective algebras and MV polytopes)
Convention: the reference has one vertex at a time and also a second reflection, with the kernel of the sum of the arrows into `i` as the new space; the isomorphisms with the kept spaces and the cokernels are part of the data. -/
structure Reflection (M : PreprojectiveRep.{u, v, v', w} k Q) (S : Set Q)
    (N : PreprojectiveRep.{u, v, v', w'} k Q) where
  /-- There are no arrows between vertices of `S`. -/
  notMem {i j : Q} (hi : i ∈ S) (a : (i ⟶ j) ⊕ (j ⟶ i)) : j ∉ S
  /-- The space at a vertex outside of `S` is kept. -/
  keep {i : Q} (hi : i ∉ S) : M.space i ≃ₗ[k] N.space i
  /-- The maps between vertices outside of `S` are kept. -/
  keep_map {i j : Q} (hi : i ∉ S) (hj : j ∉ S) (a : (i ⟶ j) ⊕ (j ⟶ i)) (x : M.space i) :
    keep hj (M.map a x) = N.map a (keep hi x)
  /-- The sum of the new arrows into a vertex `i` of `S` is a projection to the cokernel. -/
  incoming_surjective {i : Q} (hi : i ∈ S) : Function.Surjective (N.incoming i)
  /-- The kernel of this projection is the image of the sum of the old arrows out of `i`. -/
  incoming_eq_zero_iff {i : Q} (hi : i ∈ S) (x : (a : DoubleStar i) → M.space a.1) :
    N.incoming i (fun a => keep (notMem hi a.2) (x a)) = 0 ↔ ∃ y, ∀ a, x a = M.map a.2 y
  /-- The new arrows out of a vertex of `S`. -/
  map_incoming {i : Q} (hi : i ∈ S) (x : (a : DoubleStar i) → M.space a.1) (a : DoubleStar i) :
    N.map a.2 (N.incoming i fun a => keep (notMem hi a.2) (x a)) =
      keep (notMem hi a.2) (M.map a.2 (M.incoming i x))

end Published3.PreprojectiveRep
