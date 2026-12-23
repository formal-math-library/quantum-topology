/-
The cusps of a discrete group of isometries of hyperbolic space of finite covolume.
-/
import Canon.Published.Hyperbolic.Busemann
import Canon.Published.Hyperbolic.FixedAtInfinity

/-!
# Cusp systems of discrete groups of hyperbolic isometries

A complete hyperbolic manifold of finite volume is the union of a compact part and finitely many
cusps, and each cusp is the quotient of a horoball by a group that acts cocompactly on the
horosphere that bounds it. Read on hyperbolic space, this is a finite family of horoballs, one for
each cusp.

## Main definitions

* `Published.Hyperbolic.IsCuspSystem Γ p o`: the horoballs at the points `p i` at infinity, bounded
  by the horospheres through the points `o i`, are such a family for the group `Γ`.
-/

noncomputable section

open Hyperbolic

namespace Published.Hyperbolic

variable {n : ℕ}

/-- A cusp system of a discrete group `Γ` of isometries of hyperbolic space: finitely many points
`p i` at infinity, each with the horoball that is bounded by the horosphere through a point `o i`.
The images of these horoballs under `Γ` are pairwise disjoint or equal, and the horoballs of
different cusps are not equivalent. The stabilizer of each `p i` acts cocompactly on the horosphere,
and outside the images of the horoballs the group `Γ` acts cocompactly.

See more: thurston-gt3m-notes p.128 ; purcell-hyperbolic-knot-theory p.106
Convention: the dimension is `n + 1` for every `n`; orientability is not asked, and the group may have torsion. -/
structure IsCuspSystem (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) {k : ℕ}
    (p : Fin k → OnePoint (EuclideanSpace ℝ (Fin n))) (o : Fin k → HalfSpaceModel n) : Prop where
  /-- The group acts properly discontinuously. -/
  properlyDiscontinuous : ProperlyDiscontinuousSMul Γ (HalfSpaceModel n)
  /-- An element of the group that moves a horoball of the family to meet a horoball of the family
  maps the first horoball to itself, and the two belong to the same cusp. -/
  eq_of_nonempty_inter : ∀ i j, ∀ γ ∈ Γ,
    (γ '' horoball (p i) (o i) ∩ horoball (p j) (o j)).Nonempty →
      i = j ∧ γ '' horoball (p i) (o i) = horoball (p i) (o i)
  /-- The stabilizer of a cusp acts cocompactly on its horosphere. -/
  exists_isCompact_horosphere : ∀ i, ∃ K, IsCompact K ∧
    ∀ x ∈ horosphere (p i) (o i), ∃ γ ∈ stabilizerAtInfinity Γ (p i), γ x ∈ K
  /-- A compact set, the horoballs and their images cover the hyperbolic space. -/
  exists_isCompact_cover : ∃ K, IsCompact K ∧ ∀ x, ∃ γ ∈ Γ, γ x ∈ K ∪ ⋃ i, horoball (p i) (o i)

end Published.Hyperbolic

end
