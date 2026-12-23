import Canon.RepresentationTheory.Smooth.Coefficient

/-!
# The coefficients of a representation

A matrix coefficient of a representation of a group is the function `g ↦ λ (ρ g v)` of a vector `v`
and a linear form `λ`. Sums of matrix coefficients belong to the endomorphisms of finite rank.
-/

namespace Published2.RepresentationCoefficient

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- The *coefficient* of the representation `ρ` of the group `G` that belongs to the endomorphism
`u` of finite rank: the function on `G` with the value `tr (ρ g ∘ u)` at `g`. The space of the
representation may have infinite dimension; the trace of an endomorphism of finite rank is the trace
of its restriction to its range.

See more: getz-hahn p.57
See more: getz-hahn p.55
Convention: the value is zero if `u` has infinite rank. -/
noncomputable def coefficient (ρ : Representation k G V) (u : Module.End k V) (g : G) : k :=
  (ρ g ∘ₗ u).finiteRankTrace

end Published2.RepresentationCoefficient
