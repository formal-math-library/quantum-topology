/-
The skein algebra of the plane without finitely many points.
-/
import Canon.Skein.Algebra
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The skein algebra of the punctured plane

The complex plane without `n` points is a sphere with `n + 1` holes, the point at infinity being
the last one.  Three points give the sphere with four holes, the smallest surface of genus zero
whose Kauffman bracket skein algebra is not commutative.

## Main definitions

* `Published3.puncturedPlane P`: the complex plane without the points of the finite set `P`.
* `Published3.PuncturedPlaneSkein P R A`: its Kauffman bracket skein algebra.
-/

open scoped Manifold

noncomputable section

namespace Published3

/-- The complex plane without the points of the finite set `P`. -/
def puncturedPlane (P : Finset ℂ) : TopologicalSpace.Opens ℂ :=
  ⟨(P : Set ℂ)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩

/-- The usual orientation of the complex plane, for which the basis `1, i` is positive. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

/-- The Kauffman bracket skein algebra of the sphere with holes, drawn as the complex plane
without the points of the finite set `P`, over the commutative ring `R` with the unit `A`.  Three
points give the skein algebra of the sphere with four holes.

See more: bullock-przytycki-multiplicative p.4
Convention: the four holes of the source's surface are the three points of `P` and the point at infinity; formed for any finite set of points; the plane has its usual orientation. -/
abbrev PuncturedPlaneSkein (P : Finset ℂ) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  Skein.SkeinAlgebra (planeOrientation.restrictOpens (puncturedPlane P)) R A

end Published3
