import Canon.Soergel.CompleteHomogeneous
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The relations of the twisted dot-sliding algebra

`Soergel.IsTwistedAction` collects the relations of the twisted dot-sliding algebra of Gorsky,
Hogancamp and Mellit, as they hold for elements of a bigraded ring, with their degrees and a bound
on the index of the higher homotopies: by default the number of strands, as in the algebra itself,
and none for the tautological operators.
-/

namespace Soergel

variable {ι A : Type*} [Fintype ι] [Ring A]

/-- Elements `x i`, `y i`, `d`, `ξ i` and `u k` of a ring whose elements of bidegree
`(q, h)` form `deg (q, h)`, with the degrees and the relations of the twisted dot-sliding algebra
`A_w`; in the endomorphisms of a bigraded module they make it a dg module over `A_w`. The degrees
`(q, h)` are `(2, 0)` for the `x i` and `y i`, `(0, -1)` for `d`, `(2, 1)` for the `ξ i` and
`(2 k, 2)` for `u k`. The relations of the base ring `B` are that the `x i`, `y i` commute with
one another and with everything else and that every symmetric polynomial takes one value on the
`x i` and on the `y i`, as `B = R ⊗ R` over the symmetric polynomials. Those of the generators:
`d` squares to zero, the `ξ i` anticommute and square to zero, the `u k` commute with one another
and with the `ξ i`, and the graded commutators with `d` are `[d, ξ i] = x i - y (σ i)` and, for
`1 ≤ k ≤ N`, `[d, u k] = ∑ i, hTwo k (x i) (y (σ i)) * ξ i`. `u 0` and the `u k` with `N < k`
are zero. `N` is by default the number `n` of variables, as in `A_w`.

See more: ghm-tautological-classes-symmetry p.19
See more: ghm-tautological-classes-symmetry p.22
See more: ghm-tautological-classes-symmetry p.18
Convention: `A` is any ring and `deg` any family (`⊤` forgets degrees); over a field `k` a dg `A_w`-module is the case of endomorphisms of a bigraded `k`-complex. `B`'s relations are all integral symmetric polynomials. `N` defaults to the source's `n`; `⊤` has all `u k` (p.5, p.32). `σ = w⁻¹`. -/
structure IsTwistedAction (σ : Equiv.Perm ι) (x y : ι → A) (d : A) (ξ : ι → A) (u : ℕ → A)
    (deg : ℤ × ℤ → AddSubgroup A) (N : ℕ∞ := Fintype.card ι) :
    Prop where
  x_x : ∀ i j, Commute (x i) (x j)
  y_y : ∀ i j, Commute (y i) (y j)
  x_y : ∀ i j, Commute (x i) (y j)
  map_symmetric : ∀ φ ψ : MvPolynomial ι ℤ →+* A, (∀ i, φ (.X i) = x i) →
    (∀ i, ψ (.X i) = y i) → ∀ p : MvPolynomial ι ℤ, p.IsSymmetric → φ p = ψ p
  x_d : ∀ i, Commute (x i) d
  y_d : ∀ i, Commute (y i) d
  x_ξ : ∀ i j, Commute (x i) (ξ j)
  y_ξ : ∀ i j, Commute (y i) (ξ j)
  x_u : ∀ i k, Commute (x i) (u k)
  y_u : ∀ i k, Commute (y i) (u k)
  u_u : ∀ k l, Commute (u k) (u l)
  u_ξ : ∀ k i, Commute (u k) (ξ i)
  d_d : d * d = 0
  ξ_sq : ∀ i, ξ i * ξ i = 0
  ξ_ξ : ∀ i j, ξ i * ξ j = -(ξ j * ξ i)
  d_ξ : ∀ i, d * ξ i + ξ i * d = x i - y (σ i)
  u_zero : u 0 = 0
  u_eq_zero : ∀ k : ℕ, N < k → u k = 0
  x_deg : ∀ i, x i ∈ deg (2, 0)
  y_deg : ∀ i, y i ∈ deg (2, 0)
  d_deg : d ∈ deg (0, -1)
  ξ_deg : ∀ i, ξ i ∈ deg (2, 1)
  u_deg : ∀ k : ℕ, u k ∈ deg (2 * k, 2)
  d_u : ∀ k : ℕ, (k : ℕ∞) ≤ N → d * u k - u k * d = ∑ i, hTwo k (x i) (y (σ i)) * ξ i

end Soergel
