/-
The Coxeter number of a Cartan datum that need not be indecomposable.
-/
import Canon.RootSystem.Highest

/-!
# The Coxeter number of a semisimple Lie algebra

The Coxeter number `CartanDatum.coxeterNumber` is that of an indecomposable Cartan datum of
finite type, the datum of a simple Lie algebra: `h = ⟨ρ, φ^∨⟩ + 1` for the highest short root
`φ`.  A decomposable datum has no highest short root.  This file defines the Coxeter number of
any Cartan datum of finite type, the datum of a semisimple Lie algebra, as one more than the
greatest value of `⟨ρ, β^∨⟩` over all roots `β`: the greatest of the Coxeter numbers of the
simple factors.

## Main definitions

* `CartanDatum.maxCoxeterNumber`: the Coxeter number of a semisimple Lie algebra.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The Coxeter number of a Cartan datum of finite type, the datum of a finite-dimensional
semisimple Lie algebra.  For a simple Lie algebra it is one more than the height of the highest
root (`CartanDatum.IsFiniteType.maxCoxeterNumber_eq_height_add_one`), and for a semisimple one it
is the greatest of these numbers over the simple factors
(`CartanDatum.IsFiniteType.isGreatest_height_add_one`).

The definition takes one more than the greatest value of the pairing `⟨ρ, β^∨⟩` of the Weyl
vector with the coroot of a root `β`.  A positive number `ℓ` is at least this number exactly
when `⟨ρ, β^∨⟩ < ℓ` for every root `β`.  For an indecomposable datum the greatest value is
taken at the highest short root `φ`, and the number is `⟨ρ, φ^∨⟩ + 1`.

See more: barrett-westbury-pl-invariants p.27
Convention: for a datum that is not indecomposable the number is the greatest Coxeter number of a simple factor, not the least common multiple of these; the value is `1` for a datum without roots or with unbounded pairings `⟨ρ, β^∨⟩`, which occur only outside finite type. -/
noncomputable def maxCoxeterNumber : ℕ :=
  sSup {n : ℕ | ∃ β ∈ C.roots, (n : ℤ) = C.corootPairing β C.rho} + 1

end CartanDatum

end QuantumGroup
