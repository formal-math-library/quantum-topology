/-
Fundamental solutions of homogeneous systems of linear equations.
-/
import Mathlib.Data.Matrix.Mul

/-!
# Fundamental solutions

The solutions in natural numbers of a homogeneous system of linear equations with integer
coefficients form a monoid under addition.  The nonzero solutions that are not the sum of two
nonzero solutions generate it; they are the minimal Hilbert basis of the cone of the nonnegative
real solutions.  For the matching equations of a triangulated 3-manifold those that satisfy the
quadrilateral conditions are the fundamental solutions, the vectors of Haken's fundamental surfaces.

## Main definitions

* `Published3.NormalSurface.IsHilbertBasisElement A v`: the vector `v` is an element of the minimal
  Hilbert basis for the system with the matrix `A`.
* `Published3.NormalSurface.IsFundamentalSolution A Q v`: the vector `v` is a fundamental solution,
  where `Q` tells which coordinates exclude each other.
-/

open Matrix

namespace Published3.NormalSurface

variable {m n : Type*} [Fintype n]

/-- The vector `v` of natural numbers is an element of the **minimal Hilbert basis** of the
solutions of the homogeneous system of linear equations with the integer matrix `A`: it is a
solution, it is not zero, and it is not the sum of two nonzero solutions in natural numbers.

See more: hass-lagarias-pippenger-complexity p.15
Convention: for any system in place of the matching equations. -/
def IsHilbertBasisElement (A : Matrix m n ℤ) (v : n → ℕ) : Prop :=
  A *ᵥ (fun i => (v i : ℤ)) = 0 ∧ v ≠ 0 ∧
    ∀ v₁ v₂ : n → ℕ, A *ᵥ (fun i => (v₁ i : ℤ)) = 0 → A *ᵥ (fun i => (v₂ i : ℤ)) = 0 →
      v = v₁ + v₂ → v₁ = 0 ∨ v₂ = 0

/-- The vector `v` of natural numbers is a **fundamental solution** of the homogeneous system of
linear equations with the integer matrix `A` under the quadrilateral conditions `Q`: it is an
element of the minimal Hilbert basis, and if the coordinates `i` and `j` exclude each other, which
is the meaning of `Q i j`, then one of them is zero.

See more: hass-lagarias-pippenger-complexity p.15
Convention: for any system in place of the matching equations, and any pairs of coordinates in place of the quadrilaterals of two different types in one tetrahedron. -/
def IsFundamentalSolution (A : Matrix m n ℤ) (Q : n → n → Prop) (v : n → ℕ) : Prop :=
  IsHilbertBasisElement A v ∧ ∀ i j, Q i j → v i = 0 ∨ v j = 0

end Published3.NormalSurface
