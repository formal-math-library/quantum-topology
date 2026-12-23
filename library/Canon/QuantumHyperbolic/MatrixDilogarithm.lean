/-
The matrix quantum dilogarithms of Faddeev and Kashaev and their symmetrisations.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.GroupTheory.Perm.Sign

/-!
# Matrix quantum dilogarithms

Let `N = 2p + 1 > 1` be odd and `ζ = exp (2πi / N)`.  This file defines the entries of the
`N² × N²` matrix quantum dilogarithm `R (x, y, z)` and of its inverse `R̄ (x, y, z)`, functions on
the curve `x ^ N + y ^ N = z ^ N`, and the symmetrised dilogarithm of a charged tetrahedron.

## Main definitions

* `QuantumHyperbolic.dilogH N`: the function `h (x) = x ^ (-p) g (x) / g (1)`.
* `QuantumHyperbolic.omega N x y z n`: the periodic product `ω (x, y, z | n)`.
* `QuantumHyperbolic.matrixDilog N`, `QuantumHyperbolic.matrixDilogInv N`: `R` and `R̄`.
* `QuantumHyperbolic.ChargedTetrahedron`: charged `I`-tetrahedra.
* `QuantumHyperbolic.ChargedTetrahedron.Roots`: roots of the numerators of their moduli.
* `QuantumHyperbolic.symDilog N`: the symmetrised quantum dilogarithm.
-/

noncomputable section

open Finset TuraevViro

namespace QuantumHyperbolic

variable (N : ℕ) [NeZero N]

/-- The function `g (x) = ∏ (1 - x ζ ^ j) ^ (j / N)`, the product over `1 ≤ j < N` taken with
principal powers: the analytic continuation from the unit disc to the plane cut radially outwards
from the `N`-th roots of unity.  Another choice of cuts changes the value by an `N`-th root of
unity. -/
def dilogG (x : ℂ) : ℂ :=
  ∏ j ∈ Finset.Ico 1 N, (1 - x * ZMod.stdAddChar (j : ZMod N)) ^ ((j : ℂ) / (N : ℂ))

/-- The function `h (x) = x ^ (-p) g (x) / g (1)` of Faddeev and Kashaev, `N = 2p + 1`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.18
Convention: `N` is odd in the source; `g` takes principal powers, so cuts are radial, with the principal value on a cut, where the source turns the cuts: continuations differ there by `N`-th roots of unity only; at `0`, where `h` is not defined, the value is `0` for `N > 2`. -/
def dilogH (x : ℂ) : ℂ :=
  x ^ (-((N / 2 : ℕ) : ℤ)) * dilogG N x / dilogG N 1

/-- The product `ω (x, y, z | n) = ∏ (y / z) / (1 - (x / z) ζ ^ j)` over `1 ≤ j ≤ n`, for the
representative `n` in `[0, N)`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.19
Convention: the source takes any natural `n`; on the curve `x ^ N + y ^ N = z ^ N` with `y z ≠ 0` the product has period `N`, so the residue determines it. -/
def omega (x y z : ℂ) (n : ZMod N) : ℂ :=
  ∏ j ∈ Finset.Icc 1 n.val, (y / z) / (1 - x / z * ZMod.stdAddChar (j : ZMod N))

/-- The entry `R (x, y, z)` with lower indices `α, β` and upper indices `γ, δ` of the matrix
quantum dilogarithm.  The exponent `α² / 2` is `(p + 1) α²` modulo `N = 2p + 1`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.19
Convention: `N > 1` is odd in the source; for even `N`, where `2` has no inverse modulo `N`, the formula is kept as a default outside that domain. -/
def matrixDilog (x y z : ℂ) (α β γ δ : ZMod N) : ℂ :=
  if γ + δ = β then
    dilogH N (z / x) * ZMod.stdAddChar (α * δ + ((N / 2 + 1 : ℕ) : ZMod N) * α ^ 2) *
      omega N x y z (γ - α)
  else 0

/-- The entry `R̄ (x, y, z)` with upper indices `α, β` and lower indices `γ, δ` of the inverse
matrix quantum dilogarithm, with the factor `[x / z]`, where `[u] = N⁻¹ (1 + u + ⋯ + u ^ (N-1))`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.19
Convention: `[u]` is written as the polynomial `N⁻¹ (1 + u + ⋯)`, which is `N⁻¹ (1 - u ^ N) / (1 - u)` for `u ≠ 1`; `N > 1` is odd in the source, and for even `N` the formula is kept as a default outside that domain. -/
def matrixDilogInv (x y z : ℂ) (α β γ δ : ZMod N) : ℂ :=
  if γ + δ = β then
    (∑ k ∈ Finset.range N, (x / z) ^ k) / (N : ℂ) / dilogH N (z / x) *
      ZMod.stdAddChar (-(α * δ) - ((N / 2 + 1 : ℕ) : ZMod N) * α ^ 2) /
        omega N (x / ZMod.stdAddChar (1 : ZMod N)) y z (γ - α)
  else 0

/-- A charged `I`-tetrahedron `(Δ, b, w, c)`: an oriented tetrahedron with vertices `0, …, 3`, a
branching `b`, given by the place of each vertex in it, the modular triple `w` of the pairs of
opposite edges `v₀v₁`, `v₁v₂`, `v₀v₂` and an integral charge `c` on the edges.  The moduli are in
`ℂ \ {0, 1}`: none is `0`, and so by their law none is `1`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.21
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.13
Convention: the orientation is recorded as its sign on the order `0, 1, 2, 3` of the vertices. -/
structure ChargedTetrahedron where
  /-- The orientation, as the sign of the order `0, 1, 2, 3` of the vertices. -/
  orientation : ℤˣ
  /-- The place of each vertex in the branching. -/
  rank : Equiv.Perm (Fin 4)
  /-- The modular triple. -/
  modulus : Fin 3 → ℂ
  /-- No modulus is `0`. -/
  modulus_ne_zero : ∀ j, modulus j ≠ 0
  /-- Each modulus determines the next. -/
  modulus_succ : ∀ j, modulus (j + 1) = 1 / (1 - modulus j)
  /-- The charge of each edge. -/
  charge : TetEdge → ℤ
  /-- Opposite edges have one charge. -/
  charge_opposite : ∀ s s' : TetEdge, Disjoint s.1 s'.1 → charge s = charge s'
  /-- The charges of the edges `v₀v₁`, `v₁v₂`, `v₀v₂` have sum one. -/
  charge_sum : charge ⟨{rank.symm 0, rank.symm 1}, Finset.card_pair (by simp)⟩ +
    charge ⟨{rank.symm 1, rank.symm 2}, Finset.card_pair (by simp)⟩ +
    charge ⟨{rank.symm 0, rank.symm 2}, Finset.card_pair (by simp)⟩ = 1

/-- The index `*`: `1` if the `b`-orientation, that of the order `v₀, v₁, v₂, v₃`, is the
orientation of the tetrahedron, `-1` otherwise. -/
def ChargedTetrahedron.index (D : ChargedTetrahedron) : ℤˣ :=
  D.orientation * Equiv.Perm.sign D.rank

/-- The charge `c j` of the edge `e j` among `e₀ = v₀v₁`, `e₁ = v₁v₂`, `e₂ = v₀v₂`. -/
def ChargedTetrahedron.edgeCharge (D : ChargedTetrahedron) : Fin 3 → ℤ :=
  ![D.charge ⟨{D.rank.symm 0, D.rank.symm 1}, Finset.card_pair (by simp)⟩,
    D.charge ⟨{D.rank.symm 1, D.rank.symm 2}, Finset.card_pair (by simp)⟩,
    D.charge ⟨{D.rank.symm 0, D.rank.symm 2}, Finset.card_pair (by simp)⟩]

/-- Common determinations of the `N`-th roots of numerators of the modular triple of `D`: numbers
`p j` with sum zero that give `w j = -p (j+1) / p (j+2)`, so that none is zero, and one function
that takes every number to an `N`-th root of it.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.19
Convention: the numerators of a modular triple are fixed up to a common factor only, and are part of the data; three independent determinations, with different roots of equal numerators, come in through the flattening `u` of `symDilog` alone. -/
structure ChargedTetrahedron.Roots (D : ChargedTetrahedron) (N : ℕ) where
  /-- The numerators. -/
  numerator : Fin 3 → ℂ
  /-- The numerators have sum zero. -/
  numerator_sum : numerator 0 + numerator 1 + numerator 2 = 0
  /-- The numerators give the moduli. -/
  modulus_eq : ∀ j, D.modulus j = -numerator (j + 1) / numerator (j + 2)
  /-- The determination of the `N`-th root. -/
  determination : ℂ → ℂ
  /-- Its values are `N`-th roots. -/
  determination_pow : ∀ p, determination p ^ N = p

/-- The root of the numerator `p j`. -/
def ChargedTetrahedron.Roots.root {D : ChargedTetrahedron} {N : ℕ} (q : D.Roots N) (j : Fin 3) :
    ℂ :=
  q.determination (q.numerator j)

/-- The roots turned by `N`-th roots of unity `u j`, the effect of a flattening modulo `N`. -/
def ChargedTetrahedron.Roots.turn {D : ChargedTetrahedron} {N : ℕ} (q : D.Roots N)
    (u : Fin 3 → rootsOfUnity N ℂ) (j : Fin 3) : ℂ :=
  (u j : ℂˣ) * q.root j

/-- Turned roots are roots of the numerators. -/
theorem ChargedTetrahedron.Roots.turn_pow {D : ChargedTetrahedron} {N : ℕ} (q : D.Roots N)
    (u : Fin 3 → rootsOfUnity N ℂ) (j : Fin 3) : q.turn u j ^ N = q.numerator j := by
  rw [turn, mul_pow, ← Units.val_pow_eq_pow_val, (u j).2, Units.val_one, one_mul, root,
    q.determination_pow]

/-- No turned root is zero, no modulus being zero. -/
theorem ChargedTetrahedron.Roots.turn_ne_zero {D : ChargedTetrahedron} {N : ℕ} [NeZero N]
    (q : D.Roots N) (u : Fin 3 → rootsOfUnity N ℂ) (j : Fin 3) : q.turn u j ≠ 0 :=
  fun h => D.modulus_ne_zero (j - 1) <| by
    rw [q.modulus_eq, sub_add_cancel, ← q.turn_pow u, h, zero_pow (NeZero.ne N), neg_zero, zero_div]

/-- The entry of the symmetrised quantum dilogarithm of a charged `I`-tetrahedron `D`, for common
determinations `q 0, q 1, q 2` of the roots of numerators of its moduli, turned by a flattening `u`
if one is given: the scalar `((-q 1 / q 2) ^ (-c₁) (-q 2 / q 0) ^ c₀) ^ p` times the entry of `R`,
for index `1`, or of `R̄`, for index `-1`, at `(q 1, q 0, -q 2)`, with its indices shifted by the
halves `c'` of the charges modulo `N`.

See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.21
See more: baseilhac-benedetti-quantum-hyperbolic-invariants p.19
See more: baseilhac-benedetti-classical-quantum-dilogarithmic p.31
Convention: `α, β` are the lower indices of `R'` and the upper ones of `R̄'`; the roots are an argument, as only a common factor of them is harmless; `u = 1` is the source's, other `u` are flattenings modulo `N`, later found hidden in its roots; `N > 1` is odd in the source, other `N` are a default. -/
def symDilog (D : ChargedTetrahedron) (q : D.Roots N) (α β γ δ : ZMod N)
    (u : Fin 3 → rootsOfUnity N ℂ := 1) : ℂ :=
  ((-(q.turn u 1) / q.turn u 2) ^ (-D.edgeCharge 1) *
      (-(q.turn u 2) / q.turn u 0) ^ D.edgeCharge 0) ^ (N / 2) *
    ZMod.stdAddChar (((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 1 : ZMod N) * (γ - α)) *
    if D.index = 1 then
      matrixDilog N (q.turn u 1) (q.turn u 0) (-(q.turn u 2)) α
        (β - ((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 0 : ZMod N))
        (γ - ((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 0 : ZMod N)) δ
    else
      matrixDilogInv N (q.turn u 1) (q.turn u 0) (-(q.turn u 2)) α
        (β + ((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 0 : ZMod N))
        (γ + ((N / 2 + 1 : ℕ) : ZMod N) * (D.edgeCharge 0 : ZMod N)) δ

end QuantumHyperbolic
