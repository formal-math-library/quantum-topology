/-
Totally positive elements of PGL_m(ℝ) and totally nonnegative flags.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive

/-!
# Total positivity in `PGL_m(ℝ)` and in the flag variety

A real matrix is totally positive when all its minors are positive.  This carries over to the
group `PGL_m(ℝ)`, whose totally positive elements form a semigroup, and to the complete flags of
`ℝ^m`: in the flag variety the totally nonnegative part is a closed cell on which this semigroup
acts.

## Main definitions

* `Published3.TotalPositivity.IsTotallyPositive`: an element of `PGL_m(ℝ)` is totally positive.
* `Published3.TotalPositivity.IsTotallyNonnegative`: a flag is totally nonnegative.
-/

open FockGoncharov

namespace Published3.TotalPositivity

variable {m : ℕ}

/-- The element `g` of `PGL_m(ℝ)` is *totally positive*: it is the class of an invertible matrix
all of whose minors are positive.

See more: fock-goncharov-moduli-local-systems p.13
See more: fock-goncharov-moduli-local-systems p.73
Convention: this is the part G(ℝ>0) of the real points for G = PGL_m and its standard pinning, in matrix form; other lifts of g differ by a scalar. -/
def IsTotallyPositive (g : RealPGL m) : Prop :=
  ∃ A : GL (Fin m) ℝ, (A : RealPGL m) = g ∧ (A : Matrix (Fin m) (Fin m) ℝ).IsTotallyPositive

/-- The flag `F` of `ℝ^m` is *totally nonnegative*: it has a frame `A`, a matrix whose first `k`
columns span the `k`-dimensional member of `F`, such that for every `k` the minors on the first `k`
columns are nonnegative.

See more: standard notion (Lusztig, Total positivity in reductive groups, 1994; Bloch, Karp, On two notions of
total positivity for partial flag varieties, arXiv:2206.05806, Section 1.1; Theorem 1.1 (after
Rietsch, 1998))
Convention: the group is PGL_m; the totally nonnegative part is described by its coordinates, the minors of a frame, and not as the closure of the totally positive part, which is the same set. -/
def IsTotallyNonnegative (F : RealFlag m) : Prop :=
  ∃ A : GL (Fin m) ℝ, (A : RealFlag m) = F ∧
    ∀ (k : ℕ) (hk : k ≤ m) (r : Fin k → Fin m), StrictMono r →
      0 ≤ ((A : Matrix (Fin m) (Fin m) ℝ).submatrix r (Fin.castLE hk)).det

end Published3.TotalPositivity
