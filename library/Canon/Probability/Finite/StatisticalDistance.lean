import Canon.Probability.Finite.Hashing
import Mathlib.Analysis.SpecialFunctions.Log.Base

open scoped ENNReal

noncomputable section

namespace PMF

variable {Ω S : Type*} [Fintype S]

/-- The statistical distance `Δ[p; q] = ½ ∑_{s ∈ S} |p(s) − q(s)|` between the distributions `p`
and `q` on the finite set `S`, also called the total variation distance. Random variables `X`
on `(Ω, P)` and `Y` on `(Ω', Q)` with values in `S` have statistical distance
`Δ[X; Y] = statDist (P.map X) (Q.map Y)`, which depends only on their distributions.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.8, unnumbered.
Catalogue: nt-def-statistical-distance. -/
def statDist (p q : PMF S) : ℝ :=
  2⁻¹ * ∑ s, |(p s).toReal - (q s).toReal|

/-- The conditional statistical distance `Δ[X; Y | B]` of the random variables `X` and `Y` on
`(Ω, P)`, with values in the finite set `S`, given the event `B`. It is the statistical distance
between the conditional distributions of `X` and `Y` given `B`, namely
`½ ∑_{s ∈ S} |P[X = s | B] − P[Y = s | B]|`. The hypothesis `h` says that `B` meets the support
of `P`, which is Shoup's `P[B] ≠ 0`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.62,
unnumbered definition inline.
Catalogue: nt-def-conditional-statistical-distance. -/
def condStatDist (P : PMF Ω) (B : Set Ω) (h : ∃ ω ∈ B, ω ∈ P.support) (X Y : Ω → S) : ℝ :=
  statDist (P.condDistrib B h X) (P.condDistrib B h Y)

/-- The distance `δ = ½ ∑_{s ∈ S} |p(s) − 1/|S||` of the distribution `p` on the finite set `S`
from the uniform distribution on `S`. A random variable `X` with values in `S` has distance
`distFromUniform (P.map X)` from uniform. This is the statistical distance `Δ[X; Y]` from a
random variable `Y` uniformly distributed over all of `S`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-distance-of-a-random-variable-from-uniform. -/
def distFromUniform (p : PMF S) : ℝ :=
  2⁻¹ * ∑ s, |(p s).toReal - (Fintype.card S : ℝ)⁻¹|

/-- The collision probability `β = ∑_{s ∈ S} p(s)²` of the distribution `p` on the finite set
`S`. For an independent copy `X'` of a random variable `X` with distribution `p`, this is the
probability `P[X = X']` that the two agree.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-collision-probability. -/
def collisionProb (p : PMF S) : ℝ≥0∞ :=
  ∑ s, p s ^ 2

/-- The guessing probability `γ = max {p(s) : s ∈ S}` of the distribution `p` on the finite set
`S`: the largest probability of correctly predicting the value of a random variable with
distribution `p` without observing it.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, unnumbered
definition in prose.
Catalogue: nt-def-guessing-probability. -/
def guessProb (p : PMF S) : ℝ≥0∞ :=
  Finset.univ.sup fun s => p s

/-- The min-entropy `H_∞ = log₂ (1/γ)` of the distribution `p` on the finite set `S`, where `γ`
is its guessing probability.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, p. 266, prose.
Catalogue: nt-def-min-entropy. -/
def minEntropy (p : PMF S) : ℝ :=
  Real.logb 2 p.guessProb.toReal⁻¹

/-- The Rényi entropy (of order `2`, also called the collision entropy) `H_2 = log₂ (1/β)` of the
distribution `p` on the finite set `S`, where `β` is its collision probability.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.9, p. 266, prose.
Catalogue: nt-def-r-nyi-entropy. -/
def collisionEntropy (p : PMF S) : ℝ :=
  Real.logb 2 p.collisionProb.toReal⁻¹

end PMF

namespace ProbabilityTheory

/-- The hybrid argument's chain of hybrids. Let `X = (X_1, …, X_n)` and `Y = (Y_1, …, Y_n)` be
tuples of random variables on a common sample space `Ω`, where `X_i` and `Y_i` both take values
in `S_i`. The `k`-th hybrid `Z_k = (Y_1, …, Y_k, X_{k+1}, …, X_n)` has the first `k`
coordinates from `Y` and the rest from `X`. So `Z_0` is the all-`X` tuple, `Z_n` is the all-`Y`
tuple, and `Z_k` is `Z_{k-1}` with one more coordinate of `X` replaced by the corresponding
coordinate of `Y`. The argument bounds `Δ[Z_0; Z_n]` by `∑_k Δ[Z_{k-1}; Z_k]`. The coordinates
are indexed by `Fin n`, counted from `0`, and `Z_k` is the all-`Y` tuple for every `k ≥ n`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, p. 264, prose (remark
following the proof of Theorem 8.34).
Catalogue: nt-con-hybrid-argument. -/
def hybrid {Ω : Type*} {n : ℕ} {S : Fin n → Type*} (X Y : ∀ i, Ω → S i) (k : ℕ) :
    Ω → ∀ i, S i :=
  fun ω i => if (i : ℕ) < k then Y i ω else X i ω

variable {R S T : Type*} [Fintype R] [Nonempty R] [Fintype T] [Nonempty T]

/-- The family of hash functions `{Φ_r}_{r ∈ R}` from `S` to `T` is `ε`-variationally universal.
Let `H` and `Y` be independent, with `H` uniform over `R` and `Y` uniform over `T`; they are the
coordinates of the uniform distribution on `R × T`. The two conditions are:
(1) for every `s ∈ S`, `Φ_H(s)` is uniformly distributed over `T`;
(2) for all `s ≠ s'` in `S` and all `t ∈ T`, `Δ[Φ_H(s'); Y | Φ_H(s) = t] ≤ ε`.
Under (1) the event `Φ_H(s) = t` has probability `1/|T| ≠ 0`, so condition (2) is asked for
every `t`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Exercise 8.63,
unnumbered definition inline.
Catalogue: nt-def-variationally-universal-family-of-hash-functions. -/
def IsVariationallyUniversalHashFamily (ε : ℝ) (Φ : R → S → T) : Prop :=
  (∀ s, (PMF.uniformOfFintype R).IsUniform (Function.swap Φ s) Finset.univ) ∧
    ∀ s s', s ≠ s' → ∀ t (h : ∃ ω ∈ {ω : R × T | Φ ω.1 s = t},
      ω ∈ (PMF.uniformOfFintype (R × T)).support),
      (PMF.uniformOfFintype (R × T)).condStatDist {ω | Φ ω.1 s = t} h
        (fun ω => Φ ω.1 s') Prod.snd ≤ ε

end ProbabilityTheory
