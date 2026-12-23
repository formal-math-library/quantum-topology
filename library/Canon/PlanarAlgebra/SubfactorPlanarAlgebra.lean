/-
Subfactor planar algebras, after V. F. R. Jones, Planar algebras I, section 1, and V. F. R. Jones,
S. Morrison and N. Snyder.
-/
import Canon.PlanarAlgebra.Star
import Mathlib.Analysis.Complex.Basic

/-!
# Subfactor planar algebras

A subfactor planar algebra is a spherical C*-planar algebra.  Its two closed loops then have one
value, the loop parameter, which is a positive real number.

## Main definitions

* `PlanarAlgebraB.Presentation.IsSubfactorPlanarAlgebra`: subfactor planar algebras, given by a
  presentation on labelled tangles.
-/

universe u v

namespace PlanarAlgebraB.Presentation

/-- A presentation over `ℂ` is a subfactor planar algebra when it is a C*-planar algebra (a
non-degenerate planar star algebra with finite-dimensional levels and one-dimensional spaces
without marked points, that is closed networks of either shading spanning lines, and a positive
partition function) and it is spherical.  Its loop
parameter `Φ.loopParameter` is then one positive real number for both shadings.

See more: jones-morrison-snyder-index-5 p.12 ; jones-planar-algebras-i p.27
Convention: P(n,+) are the levels, P(n,−) lie in them behind a straight string; P(0,+) (level 0) and P(0,−) (level 1 behind a string) are lines; spherical (extremal); positive definiteness is stated as positivity and non-degeneracy of the partition function, together equivalent to it. -/
structure IsSubfactorPlanarAlgebra {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, InvolutiveStar (L k)] [∀ k, Ring (P k)] [∀ k, StarRing (P k)] [∀ k, Algebra ℂ (P k)]
    [∀ k, StarModule ℂ (P k)] {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)}
    (Φ : Presentation ℂ L P incl) : Prop where
  /-- The two spaces without marked points are lines, as in every planar algebra. -/
  finrank_eq_one : Module.finrank ℂ (P 0) = 1 ∧ Module.finrank ℂ (Φ.straight 1 1) = 1
  /-- The presentation is a C*-planar algebra. -/
  isCStar : Φ.IsCStar
  /-- The partition function is invariant on the sphere. -/
  isSpherical : Φ.IsSpherical

end PlanarAlgebraB.Presentation
