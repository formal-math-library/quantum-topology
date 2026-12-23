import Canon.Torsion.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The data from which the sign-refined torsion of a based chain complex is computed

The torsion of a chain complex of vector spaces with bases of its chain spaces and of its homology
is an alternating product of determinants. It needs some vectors that are chosen, and its
sign-refined form needs a sign that depends only on dimensions.

## Main definitions

* `Published2.BasedComplex.TorsionChoice C h`: the auxiliary choices, in every degree chains whose
  boundaries form a basis of the image of the differential, and cycles that represent the given
  basis of the homology.
* `Published2.BasedComplex.signExponent m C`: the exponent `N(C)`, modulo `2`, of the sign of the
  sign-refined torsion.
-/

open CategoryTheory

namespace Published2.BasedComplex

universe u v

variable {F : Type u} [Field F]

/-- **Auxiliary choices for the torsion** of a chain complex `C` of vector spaces over a field
whose homology spaces carry the bases `h i`. They are, in every degree `i`,

* finitely many vectors `lift i` of `C_i` whose boundaries form a basis of the image of
  `∂ : C_i → C_{i-1}` (no vector for `i = 0`);
* cycles `cycle i` in `C_i` whose homology classes are the vectors of the basis `h i`, in the
  given order.

Together with the boundaries of `lift (i + 1)` they form a basis of `C_i`, and the torsion is the
alternating product of the determinants of these bases.

See more: turaev-surgery-formula-torsions-sw p.9 -/
structure TorsionChoice (C : ChainComplex (ModuleCat.{v} F) ℕ) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) where
  /-- The number of vectors chosen in degree `i`, the rank of `∂ : C_i → C_{i-1}`. -/
  rank : ℕ → ℕ
  /-- The vectors of `C_i` whose boundaries form a basis of the image of `∂ : C_i → C_{i-1}`. -/
  lift : ∀ i, Fin (rank i) → C.X i
  /-- The cycles that represent the basis of the homology. -/
  cycle : ∀ i, Fin (k i) → C.cycles i
  /-- The boundaries of the vectors are bases of the images of the differentials, and the classes
  of the cycles are the vectors of the given bases. -/
  isSplitting : Torsion.IsSplitting C h lift cycle

/-- The **sign exponent** `N(C) = ∑_{i=0}^{m} α_i(C) β_i(C)`, a residue modulo `2`, of a
finite-dimensional chain complex `C = (C_m → ⋯ → C_0)` of length `m` over a field. Here
`α_i(C) = dim C_i + ⋯ + dim C_0` and `β_i(C) = dim H_i(C) + ⋯ + dim H_0(C)`. The sign-refined
torsion of `C` is `(-1) ^ N(C)` times its torsion.

See more: turaev-surgery-formula-torsions-sw p.9
See more: turaev-surgery-formula-torsions-sw p.10
Convention: the length `m` is an argument, since `N(C)` depends on it; a space of infinite dimension, which the source excludes, counts as `0`. -/
noncomputable def signExponent (m : ℕ) (C : ChainComplex (ModuleCat.{v} F) ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range (m + 1),
    (∑ j ∈ Finset.range (i + 1), (Module.finrank F (C.X j) : ZMod 2)) *
      ∑ j ∈ Finset.range (i + 1), (Module.finrank F (C.homology j) : ZMod 2)

end Published2.BasedComplex
