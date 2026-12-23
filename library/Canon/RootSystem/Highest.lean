/-
Highest roots, the Weyl vector, Coxeter numbers and the lacing number of a Cartan datum.
-/
import Canon.RootSystem.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.Lattice.Nat

/-!
# Highest roots and Coxeter numbers

For a Cartan datum `C` on a finite index type this file defines the highest root and the
highest short root, the Weyl vector, the Coxeter number, the dual Coxeter number and the lacing
number.  Roots are in root lattice coordinates, so the coordinatewise order on `I → ℤ` is the
usual order on roots: `β ≤ γ` when `γ - β` is a nonnegative combination of simple roots.

## Main definitions

* `CartanDatum.highestRoot`, `CartanDatum.highestShortRoot`: the greatest root `θ` and the
  greatest short root `φ`.
* `CartanDatum.rho`: the Weyl vector `ρ`, a weight.
* `CartanDatum.coxeterNumber`, `CartanDatum.dualCoxeterNumber`: the numbers
  `h = ⟨ρ, φ^∨⟩ + 1` and `h^∨ = ⟨ρ, θ^∨⟩ + 1`.
* `CartanDatum.lacingNumber`: the ratio of the square lengths of the long and the short roots
  of an indecomposable datum.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The short roots: the roots of least square length `(β, β)`.  If all roots have the same
length, every root is short. -/
def shortRoots : Set (I → ℤ) :=
  {β | β ∈ C.roots ∧ ∀ γ ∈ C.roots, C.rootNorm β ≤ C.rootNorm γ}

open Classical in
/-- The greatest element of a set `S` of elements of the root lattice, for the order in which
`β ≤ γ` when `γ - β` is a nonnegative combination of simple roots; it is `0` when `S` has no
greatest element.  A greatest element is unique, as the order is antisymmetric. -/
noncomputable def greatestRoot (S : Set (I → ℤ)) : I → ℤ :=
  if h : ∃ θ ∈ S, ∀ β ∈ S, β ≤ θ then h.choose else 0

/-- The highest root `θ` of a Cartan datum: the root that is greatest in the order on roots,
in which `β ≤ γ` when `γ - β` is a nonnegative combination of simple roots.  For an
indecomposable datum of finite type it is a long root, and its weight is dominant.

See more: sawin-roots-of-unity p.6
Convention: if the datum has no greatest root (it is decomposable, or not of finite type), the value is `0`. -/
noncomputable def highestRoot : I → ℤ :=
  greatestRoot C.roots

/-- The highest short root `φ` of a Cartan datum: the short root that is greatest in the order
on roots.  For an indecomposable datum of finite type its weight is dominant; it is the highest
root when all roots have the same length.  Short roots are those of least length in the whole
datum: if one component of a decomposable datum of finite type holds them all, the value is the
highest short root of that component, and if two components hold some, no short root is
greatest.

See more: sawin-roots-of-unity p.6
Convention: if the datum has no greatest short root (it is decomposable, or not of finite type), the value is `0`. -/
noncomputable def highestShortRoot : I → ℤ :=
  greatestRoot C.shortRoots

/-- The Weyl vector `ρ`: the weight with `⟨ρ, α_i^∨⟩ = 1` for every simple coroot, that is,
the sum of the fundamental weights.  For a datum of finite type it is half the sum of the
positive roots.

See more: sawin-roots-of-unity p.5
Convention: the Weyl vector is given by its coordinates `⟨ρ, α_i^∨⟩ = 1` in the fundamental weights, that is, as the sum of the fundamental weights, which is half the sum of the positive roots for a datum of finite type; this weight is taken for every Cartan datum. -/
def rho (_C : CartanDatum I) : I → ℤ :=
  fun _ => 1

/-- The Coxeter number `h = ⟨ρ, φ^∨⟩ + 1` of an indecomposable Cartan datum of finite type,
where `φ` is the highest short root.  It is one more than the greatest height `∑ i, β i` of a
root.

See more: sawin-roots-of-unity p.6
Convention: for a datum without a highest short root the value is `1`, and a negative pairing counts as `0`. -/
noncomputable def coxeterNumber : ℕ :=
  (C.corootPairing C.highestShortRoot C.rho).toNat + 1

/-- The dual Coxeter number `h^∨ = ⟨ρ, θ^∨⟩ + 1` of an indecomposable Cartan datum of finite
type, where `θ` is the highest root.

See more: sawin-roots-of-unity p.6
Convention: for a datum without a highest root the value is `1`, and a negative pairing counts as `0`. -/
noncomputable def dualCoxeterNumber : ℕ :=
  (C.corootPairing C.highestRoot C.rho).toNat + 1

open Classical in
/-- The lacing number of an indecomposable Cartan datum: the ratio of the square length of a
long root to that of a short root.  It is `1` for the types `A`, `D`, `E`, it is `2` for `B`,
`C`, `F₄` and it is `3` for `G₂`.  The symmetrizers of an indecomposable datum are determined by
its Cartan matrix up to a common factor, so the number depends on the Cartan matrix alone.

See more: sawin-roots-of-unity p.5
Convention: the ratio is taken between the greatest and the least square length of a root and rounded down to a natural number, which changes nothing in finite type, where it is `1`, `2` or `3`; a datum that is not indecomposable, whose components have no common scale of lengths, has the value `0`, and so has a datum on an empty index type. -/
noncomputable def lacingNumber : ℕ :=
  if C.IsIndecomposable then
    (sSup (C.rootNorm '' C.roots) / sInf (C.rootNorm '' C.roots)).toNat
  else 0

end CartanDatum

end QuantumGroup
