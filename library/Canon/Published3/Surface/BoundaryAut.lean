import Canon.Geometry.Manifold.FlatConnection.Moduli
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Mapping classes as automorphisms of a free group

The fundamental group of a surface of genus `g` with one boundary circle, based at a point of this
circle, is free on `a_0, b_0, …, a_{g-1}, b_{g-1}`, and the boundary is the product of the
commutators `[a_i, b_i]`. By the theorem of Dehn, Nielsen and Baer a mapping class that fixes the
boundary is the same as an automorphism of this free group that fixes the boundary word.

## Main definitions

* `Published3.BoundaryAut g`: the group of these automorphisms.
* `Published3.BoundaryAut.torelli g`: its Torelli group.
-/

namespace Published3

/-- The automorphisms of the free group on `a_0, b_0, …, a_{g-1}, b_{g-1}`, the fundamental group of
a surface of genus `g` with one boundary circle, that fix the boundary word
`[a_0, b_0] ⋯ [a_{g-1}, b_{g-1}]`. By Nielsen's theorem the mapping class group of the surface is
isomorphic to this group.

See more: garoufalidis-levine-tree-level-invariants p.7
See more: wang-dehn-nielsen-baer p.5
See more: wang-dehn-nielsen-baer p.2
Convention: the base point lies on the boundary; `(i, 0)` stands for `a_i` and `(i, 1)` for `b_i`. -/
def BoundaryAut (g : ℕ) : Subgroup (MulAut (FreeGroup (Fin g × Fin 2))) :=
  MulAction.stabilizer _ (FreeGroup.mk (FlatConnection.surfaceWord g))

/-- The Torelli group of a surface of genus `g` with one boundary circle: the automorphisms of its
fundamental group that fix the boundary word and act trivially on the first homology group, the
abelianisation of the fundamental group.

See more: garoufalidis-levine-tree-level-invariants p.6
See more: garoufalidis-levine-tree-level-invariants p.7
See more: putman-johnson-homomorphism-its p.2
Convention: a mapping class that fixes the boundary is given by the automorphism of the fundamental group that it induces, which determines it by the theorem of Dehn, Nielsen and Baer. -/
def BoundaryAut.torelli (g : ℕ) : Subgroup (MulAut (FreeGroup (Fin g × Fin 2))) where
  carrier := {φ | φ ∈ BoundaryAut g ∧ ∀ x, Abelianization.of (φ x) = Abelianization.of x}
  one_mem' := ⟨one_mem _, fun _ => rfl⟩
  mul_mem' hφ hψ := ⟨mul_mem hφ.1 hψ.1, fun x => (hφ.2 _).trans (hψ.2 x)⟩
  inv_mem' {φ} hφ := ⟨inv_mem hφ.1, fun x => by
    rw [← hφ.2, MulAut.apply_inv_self]⟩

end Published3
