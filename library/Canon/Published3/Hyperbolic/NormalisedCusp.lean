import Canon.Hyperbolic.CuspCompactification
import Canon.Published3.Hyperbolic.TranslationLattice

/-!
# Normalised cusps

A group of Möbius transformations with a cusp is conjugated so that the cusp lies at infinity. The
elements of the group that fix infinity are then translations of the plane, and the coordinate is
scaled so that their lattice is of the form `ℤ + ℤ τ`.

## Main definition

* `Published3.Hyperbolic.HasNormalisedCusp Γ τ`: the group `Γ` has a cusp at infinity, with the
  lattice `ℤ + ℤ τ`.
-/

open scoped MatrixGroups OnePoint

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The subgroup `Γ` of `SL(2, ℂ)`, acting on hyperbolic 3-space by Möbius transformations, has a
**normalised cusp** at infinity, with the lattice `ℤ + ℤ τ`: the elements of `Γ` that fix `∞` act as
the translations `(z, t) ↦ (z + w, t)` by the elements `w` of the lattice.

Original citation: Maclachlan, Reid, The Arithmetic of Hyperbolic 3-Manifolds.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 4.1.3;
Purcell, Hyperbolic Knot Theory, arXiv:2002.12652, Chapter 4)
Convention: `τ` is any number that spans the lattice together with `1`, in either half-plane. -/
structure HasNormalisedCusp (Γ : Subgroup SL(2, ℂ)) (τ : ℂ) : Prop where
  /-- The numbers `1` and `τ` span a lattice of the plane. -/
  im_ne_zero : τ.im ≠ 0
  /-- The group contains the translation by `w` exactly when `w` belongs to the lattice. -/
  translationLattice_eq : translationLattice (Γ.map moebius) 1 = AddSubgroup.closure {1, τ}
  /-- The elements that fix infinity are translations. -/
  exists_shift : ∀ g ∈ Γ, moebiusAtInfinity g ∞ = ∞ →
    ∃ w, ∀ p : UpperHalfSpace, g • p = UpperHalfSpace.shift w p

end Published3.Hyperbolic
