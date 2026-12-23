/-
The factorisation of an element of a pro-unipotent group at a point.
-/
import Canon.Lemmas.Links3.Cluster.UnipotentFactor
import Mathlib.Data.Real.Basic

/-!
# The factorisation of a group element at a point

The consistent scattering diagrams of a seed correspond to the elements `g` of a pro-unipotent group
whose Lie algebra is graded by the non-zero exponents `n ∈ ℕ ^ σ`.  A point `x` of `ℝ ^ σ` divides
these exponents into those that pair with it to a positive number, to zero and to a negative number,
and `g` is in exactly one way a product `g₊ * g₀ * g₋` of elements of the three corresponding
subgroups.  The middle factor `g₀` is the wall-crossing transformation of the diagram at `x`.

The group is the group of formal power series with constant coefficient `1` over a ring `A` that
need not be commutative.  Every ring graded by `ℕ ^ σ` maps to these series, an element of degree
`n` going to a multiple of the monomial of exponent `n`.

## Main definitions

* `Published3.Cluster.IsWallFactorization x g a b c`: the factorisation `g = a * b * c` of `g` at
  the point `x`.
* `Published3.Cluster.positiveFactor`, `Published3.Cluster.wallFactor`,
  `Published3.Cluster.negativeFactor`: the three factors of `g` at `x`.
-/

noncomputable section

open MvPowerSeries

namespace Published3.Cluster

variable {σ A : Type*} [Ring A]

/-- The **factorisation** `g = a * b * c` of a formal power series with constant coefficient `1` at
the point `x`.  The factors have constant coefficient `1`, and the exponents `n` of their other
terms have a positive pairing `∑ i, n i * x i` with `x` for `a`, the pairing zero for `b`, and a
negative pairing for `c`.  An element of a smaller group that has such factors there has the same
factors here.

See more: ghkk-canonical-bases-cluster p.26
Convention: the group is that of all series with constant coefficient `1` over a ring, whose Lie algebra consists of all series without constant term; the order of the factors is positive, zero, negative, as on the cited page, and the other order is the factorisation at `-x`. -/
structure IsWallFactorization (x : σ → ℝ) (g a b c : MvPowerSeries σ A) : Prop where
  /-- The exponents in the first factor have positive pairing with the point. -/
  pos : a ∈ unipotentOn {n | 0 < Finsupp.linearCombination ℕ x n}
  /-- The exponents in the second factor have pairing zero with the point. -/
  zero : b ∈ unipotentOn {n | Finsupp.linearCombination ℕ x n = 0}
  /-- The exponents in the third factor have negative pairing with the point. -/
  neg : c ∈ unipotentOn {n | Finsupp.linearCombination ℕ x n < 0}
  /-- The product of the factors is the given series. -/
  eq_mul : g = a * b * c

/-- The factorisation at a point is unique. -/
theorem IsWallFactorization.unique {x : σ → ℝ} {g a b c a' b' c' : MvPowerSeries σ A}
    (h : IsWallFactorization x g a b c) (h' : IsWallFactorization x g a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have key := smul_eq_op_smul_of_mul_mul (W := A) (Finsupp.linearCombination ℕ x).toAddMonoidHom
    h.pos h.zero h.neg h'.pos h'.zero h'.neg (μ := 1) fun n => by
      rw [← h.eq_mul, ← h'.eq_mul]
      simp
  refine ⟨MvPowerSeries.ext fun n => ?_, MvPowerSeries.ext fun n => ?_,
    MvPowerSeries.ext fun n => ?_⟩
  · simpa using (key n).1
  · simpa using (key n).2.1
  · simpa using (key n).2.2

/-- Every series with constant coefficient `1` has a factorisation at every point. -/
theorem exists_isWallFactorization (x : σ → ℝ) {g : MvPowerSeries σ A}
    (hg : constantCoeff g = 1) :
    ∃ f : MvPowerSeries σ A × MvPowerSeries σ A × MvPowerSeries σ A,
      IsWallFactorization x g f.1 f.2.1 f.2.2 := by
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := exists_mul_mul_eq
    (Finsupp.linearCombination ℕ x).toAddMonoidHom hg
  exact ⟨⟨a, b, c⟩, ha, hb, hc, h⟩

/-- The **positive factor** `g₊` in the factorisation `g = g₊ * g₀ * g₋` of a series with constant
coefficient `1` at the point `x`: the exponents of its terms, apart from the constant term `1`, pair
with `x` to a positive number.

See more: ghkk-canonical-bases-cluster p.26 -/
def positiveFactor (x : σ → ℝ) (g : MvPowerSeries σ A) (hg : constantCoeff g = 1) :
    MvPowerSeries σ A :=
  (exists_isWallFactorization x hg).choose.1

/-- The **middle factor** `g₀` in the factorisation `g = g₊ * g₀ * g₋` of a series with constant
coefficient `1` at the point `x`: the exponents of its terms are orthogonal to `x`.  For general `x`
it is the wall-crossing transformation at `x` of the scattering diagram that corresponds to `g`.

See more: ghkk-canonical-bases-cluster p.26 -/
def wallFactor (x : σ → ℝ) (g : MvPowerSeries σ A) (hg : constantCoeff g = 1) :
    MvPowerSeries σ A :=
  (exists_isWallFactorization x hg).choose.2.1

/-- The **negative factor** `g₋` in the factorisation `g = g₊ * g₀ * g₋` of a series with constant
coefficient `1` at the point `x`: the exponents of its terms, apart from the constant term `1`, pair
with `x` to a negative number.

See more: ghkk-canonical-bases-cluster p.26 -/
def negativeFactor (x : σ → ℝ) (g : MvPowerSeries σ A) (hg : constantCoeff g = 1) :
    MvPowerSeries σ A :=
  (exists_isWallFactorization x hg).choose.2.2

end Published3.Cluster

end
