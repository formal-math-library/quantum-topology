/-
Defining functions of a domain with smooth boundary.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Defining functions of a domain

A domain with smooth boundary in a normed space, for instance the inside of a smooth Jordan curve
in the plane, is described by one inequality: it is the set where a smooth function is negative.
The function vanishes on the boundary, and its differential does not vanish there.

## Main definitions

* `Published3.IsDomainDefiningFunction Ω U ρ`: the function `ρ` on the open set `U` is a defining
  function of the open set `Ω`.

A function that defines a hypersurface, with no condition on the sides, is a
`Published3.LocalDefiningFunction`.
-/

open scoped ContDiff

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function `ρ` is a **defining function** of the domain `Ω` with smooth boundary, on the
neighbourhood `U` of its closure.  It is smooth on the open set `U`, which contains the closure of
`Ω`.  In `U` it is negative exactly at the points of `Ω` and zero exactly at the boundary points of
`Ω`, so it is positive at all other points.  Its differential vanishes at no boundary point.

See more: standard textbooks
Convention: the function is negative inside; it is smooth of class `C^∞` on a neighbourhood of the closed domain, and its values outside `U` have no meaning; `Ω` need not be connected or bounded. -/
structure IsDomainDefiningFunction (Ω U : Set E) (ρ : E → ℝ) : Prop where
  /-- The set on which the function is considered is open. -/
  isOpen : IsOpen U
  /-- It contains the domain and its boundary. -/
  closure_subset : closure Ω ⊆ U
  /-- The function is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ ρ U
  /-- The function is negative inside. -/
  neg_iff : ∀ x ∈ U, ρ x < 0 ↔ x ∈ Ω
  /-- The function vanishes on the boundary only. -/
  zero_iff : ∀ x ∈ U, ρ x = 0 ↔ x ∈ frontier Ω
  /-- The differential vanishes at no boundary point. -/
  fderiv_ne_zero : ∀ x ∈ frontier Ω, fderiv ℝ ρ x ≠ 0

end Published3
