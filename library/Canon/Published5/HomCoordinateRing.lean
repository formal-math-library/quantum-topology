/-
The ring of functions on the scheme of homomorphisms from a group to an affine group scheme.
-/
import Canon.CharacterStack.Points
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The ring of functions on a representation variety

Let `G = Spec H` be an affine group scheme over a commutative ring `k` and let `Γ` be a group.
The homomorphisms from `Γ` to `G` form an affine scheme `Hom(Γ, G)` over `k`: its points with
values in a commutative `k`-algebra `R` are the group homomorphisms from `Γ` to `G(R)`.  Every
`γ` in `Γ` and every function `h` on `G` give a function on `Hom(Γ, G)`, the coordinate
`ρ ↦ h (ρ γ)`, and these functions generate the ring of functions.

## Main definitions

* `Published5.HomCoordinateRing k H Γ`: the ring of functions on `Hom(Γ, G)`.
* `Published5.HomCoordinateRing.coordinate γ h`: the coordinate function `ρ ↦ h (ρ γ)`.
-/

open AffineGroup

universe u

noncomputable section

namespace Published5

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (Γ : Type u) [Group Γ]

/-- The polynomials in the coordinates `ρ ↦ h (ρ γ)`, for `γ` in `Γ` and `h` in `H`, that take
the value zero at every homomorphism `ρ` from `Γ` to the points of `Spec H` with values in any
commutative `k`-algebra `R`. -/
def vanishingIdeal : Ideal (MvPolynomial (Γ × H) k) :=
  ⨅ (R : CommAlgCat.{u} k) (ρ : Γ →* Points k H R),
    RingHom.ker (MvPolynomial.aeval fun x : Γ × H => (ρ x.1).hom x.2)

/-- The **ring of functions on the representation variety** `Hom(Γ, G)` of a group `Γ` in the
affine group scheme `G = Spec H` over the commutative ring `k`, a commutative `k`-algebra.  The
representation variety is the affine scheme over `k` whose points with values in a commutative
`k`-algebra `R` are the group homomorphisms from `Γ` to the group `G(R)`.  Its ring of functions
consists of the polynomials over `k` in the coordinates `ρ ↦ h (ρ γ)`, one for every `γ` in `Γ` and
every `h` in `H`; two polynomials are the same function when they take the same values at all
homomorphisms `Γ → G(R)`, for all commutative `k`-algebras `R`.

See more: bzbj-integrating-quantum-groups p.10
Convention: Γ is any group, where the source has the fundamental group of a surface; the scheme is determined by its points in all commutative k-algebras, so its ring of functions may have nilpotent elements. -/
def HomCoordinateRing : CommAlgCat.{u} k :=
  .of k (MvPolynomial (Γ × H) k ⧸ vanishingIdeal k H Γ)

namespace HomCoordinateRing

variable {k H Γ}

/-- The coordinate function `ρ ↦ h (ρ γ)` on the representation variety, for an element `γ` of the
group and a function `h` on the group scheme. -/
def coordinate (γ : Γ) (h : H) : HomCoordinateRing k H Γ :=
  Ideal.Quotient.mk (vanishingIdeal k H Γ) (MvPolynomial.X (γ, h))

end HomCoordinateRing

end Published5
