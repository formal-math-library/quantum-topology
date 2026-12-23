import Canon.PlanarAlgebra.Basic

/-!
# Irreducible planar algebras

A planar algebra is irreducible when its space of boxes with one string has dimension one, so
that every such box is a scalar multiple of the straight string.

## Main definitions

* `PlanarAlgebraB.Presentation.IsIrreducible`: irreducible planar algebras.
-/

universe u v w

namespace PlanarAlgebraB.Presentation

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- An irreducible planar algebra: a planar algebra, given by its presenting map `Φ` (a general
planar algebra that is a planar algebra, `IsPlanar`), whose space `P 1` of boxes with one string
on each edge has dimension one over the ground field.

See more: jones-planar-algebras-i p.77
See more: jones-planar-algebras-i p.77 -/
def IsIrreducible (Φ : Presentation K L P incl) : Prop :=
  Φ.IsPlanar ∧ Module.finrank K (P 1) = 1

end PlanarAlgebraB.Presentation
