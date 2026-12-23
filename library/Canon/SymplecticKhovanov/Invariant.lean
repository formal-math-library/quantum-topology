/-
The symplectic Khovanov cohomology of a braid.
-/
import Canon.Braid.ExponentSum
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# Symplectic Khovanov cohomology

The symplectic Khovanov cohomology of a braid `β` on `n` strands is the Floer cohomology of the
Lagrangian of the nested matching and its image under the monodromy of `β × 1_n`, shifted by
`n + w`, for the exponent sum `w` of `β`.

## Main definitions

* `SymplecticKhovanov.InvariantData.cohomology`, over the field with two elements.
* `SymplecticKhovanov.InvariantData.cohomologyOver`, over rings.
-/

open EmbeddedKahler Set Braid
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace SymplecticKhovanov

/-- The degree in Floer cohomology of the degree `k` of the symplectic Khovanov cohomology of
the braid `β` on `n` strands: `k + n + w`, for the exponent sum `w` of `β`. -/
def floerDegree {n : ℕ} (β : BraidGroup n) (k : ℤ) : ℤ :=
  k + n + Multiplicative.toAdd (BraidGroup.exponentSum n β)

namespace InvariantData

variable {n : ℕ} {β : BraidGroup n} (D : InvariantData n β)

/-- The symplectic Khovanov cohomology of the braid in degree `k`, over the field with two
elements: the Floer cohomology in degree `k + n + w`, `w` the exponent sum.

See more: seidel-smith-link-invariant-symplectic p.4 ; seidel-smith-link-invariant-symplectic p.46
Convention: the coefficients are the integers mod two, for which no orientations are needed (`cohomologyOver` gives the other rings); that all data give isomorphic groups is a claim of `abouzaidSmith_khovanov_charZero`. -/
def cohomology (k : ℤ) : Type :=
  D.floer.cohomology (floerDegree β k)
deriving AddCommGroup, Module (ZMod 2)

/-- The symplectic Khovanov cohomology of the braid in degree `k` over a ring, for coherent
orientations of the rigid strips.

See more: abouzaid-smith-khovanov-homology-floer p.3 ; seidel-smith-link-invariant-symplectic p.4
Convention: wider: every commutative ring and every coherent orientation of the given data; the independence of data and orientations is not built in, and the degree is the absolute one of Seidel–Smith. -/
def cohomologyOver (R : Type) [CommRing R]
    (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ) : Type :=
  D.floer.cohomologyOver R o (floerDegree β k)
deriving AddCommGroup, Module R

end InvariantData

end SymplecticKhovanov
