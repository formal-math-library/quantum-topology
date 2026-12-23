/-
Equivariant isomorphisms of projective spaces.
-/
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Equivariant isomorphisms of projective spaces

The flat sections of a projectivised vector bundle over a contractible base form a projective
space: the values at any one point of the base are homogeneous coordinates. This file says when a
bijection of the projectivisation of a vector space, on which a group acts up to scalars, with such
a projective space is an isomorphism that respects the action of the group.

## Main definitions

* `QuantumRep.SUn.IsEquivariantProjectiveIso coord a ρ e`: the bijection `e` is an isomorphism of
  projective spaces that intertwines two projective actions.
-/

open scoped LinearAlgebra.Projectivization

namespace QuantumRep.SUn

variable {K V W P G : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Group G]

/-- The bijection `e : ℙ V ≃ P` is an **equivariant isomorphism of projective spaces**.
* The points of `P` have homogeneous coordinates in the vector space `W`, `coord y w` saying that
  `w` are coordinates of `y`.  In coordinates `e` is a linear isomorphism `L` of `V` with `W`: the
  coordinates of the image of the line through `v` are the non-zero multiples of `L v`.
* The group `G` acts on `V` by the projective representation `a : G →* PGL(V)`, so on `ℙ V` through
  the automorphisms of `V` in the classes `a f`, and on `P` by `ρ`.  The bijection `e` intertwines
  the two actions.

See more: andersen-ueno-rt-from-cft p.4
See more: standard notion (isomorphism of projective spaces: a bijection induced by a linear isomorphism)
Convention: `ℙ V` is the space of lines, divided by all non-zero scalars, as flat sections of a projectivised bundle demand; p.4's `(V - 0)/ℝ₊` is for real `V` (tangent directions). The actions are respected because the isomorphism comes from one of modular functors (p.2, Theorem 1.1). A flat section has its values in one fibre, on which it depends alone, as coordinates. -/
def IsEquivariantProjectiveIso (coord : P → W → Prop) (a : G →* LinearEquiv.ProjGenLinGroup K V)
    (ρ : G →* Equiv.Perm P) (e : ℙ K V ≃ P) : Prop :=
  (∃ L : V ≃ₗ[K] W, ∀ (v : V) (hv : v ≠ 0) (w : W),
    coord (e (Projectivization.mk K v hv)) w ↔ ∃ c : K, c ≠ 0 ∧ w = c • L v) ∧
  ∀ (f : G) (A : V ≃ₗ[K] V), a f = QuotientGroup.mk A → ∀ x, e (A • x) = ρ f (e x)

end QuantumRep.SUn
