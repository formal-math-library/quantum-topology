import Canon.Probability.Finite.Expectation

open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

variable {R S T : Type*} [Fintype R] [Nonempty R] [Fintype T]

/-- The family of hash functions `{Φ_r}_{r ∈ R}` from `S` to `T` is pairwise independent: for `H`
uniform over `R`, each `Φ_H(s)` is uniformly distributed over `T`, and the family of random
variables `{Φ_H(s)}_{s ∈ S}` is pairwise independent. Equivalently,
`P[Φ_H(s) = t ∧ Φ_H(s') = t'] = 1/|T|²` for all `s ≠ s'` and all `t, t'`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-pairwise-independent-hash-family. -/
def IsPairwiseIndepHashFamily (Φ : R → S → T) : Prop :=
  (∀ s, (PMF.uniformOfFintype R).IsUniform (Function.swap Φ s) Finset.univ) ∧
    (PMF.uniformOfFintype R).PairwiseIndepFun (Function.swap Φ)

/-- The family of hash functions `{Φ_r}_{r ∈ R}` from `S` to `T` is universal: for `H` uniform
over `R`, the collision probability `P[Φ_H(s) = Φ_H(s')]` is at most `1/|T|` for all `s ≠ s'`
in `S`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-universal-hash-family. -/
def IsUniversalHashFamily (Φ : R → S → T) : Prop :=
  ∀ s s', s ≠ s' →
    (PMF.uniformOfFintype R).toOuterMeasure {r | Φ r s = Φ r s'} ≤ (Fintype.card T : ℝ≥0∞)⁻¹

/-- The family of hash functions `{Φ_r}_{r ∈ R}` from `S` to `T` is `ε`-almost universal: for
`H` uniform over `R`, `P[Φ_H(s) = Φ_H(s')] ≤ ε` for all `s ≠ s'` in `S`. A family is universal
iff it is `1/|T|`-almost universal.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-almost-universal-hash-family. -/
def IsAlmostUniversalHashFamily (ε : ℝ≥0∞) (Φ : R → S → T) : Prop :=
  ∀ s s', s ≠ s' → (PMF.uniformOfFintype R).toOuterMeasure {r | Φ r s = Φ r s'} ≤ ε

/-- The family of hash functions `{Φ_r}_{r ∈ R}` from `S` to `T` is `ε`-almost strongly
universal: for `H` uniform over `R`, each `Φ_H(s)` is uniformly distributed over `T`, and
`P[Φ_H(s) = t ∧ Φ_H(s') = t'] ≤ ε/|T|` for all `s ≠ s'` in `S` and all `t, t'` in `T`. A family
is pairwise independent iff it is `1/|T|`-almost strongly universal.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.7, unnumbered.
Catalogue: nt-def-almost-strongly-universal-hash-family. -/
def IsAlmostStronglyUniversalHashFamily (ε : ℝ≥0∞) (Φ : R → S → T) : Prop :=
  (∀ s, (PMF.uniformOfFintype R).IsUniform (Function.swap Φ s) Finset.univ) ∧
    ∀ s s', s ≠ s' → ∀ t t',
      (PMF.uniformOfFintype R).toOuterMeasure {r | Φ r s = t ∧ Φ r s' = t'} ≤
        ε / Fintype.card T

end ProbabilityTheory

namespace PMF

/-- The balls-and-bins model: the family `{X_i}_{i ∈ I}` of random variables on `(Ω, P)`, with
values in the finite set `S` of bins, has each `X_i` uniformly distributed over `S`. Ball `i`
lands in bin `X_i`. No independence among the `X_i` is required. The set `S` of bins is
non-empty as soon as there is a ball (no random variable is uniform over `∅`). The set `I` of
balls may be empty, and then every family is a balls-and-bins model, also for `S` empty.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered
(model setup).
Catalogue: nt-con-balls-into-bins. -/
def IsBallsIntoBins {Ω I S : Type*} [Fintype S] (P : PMF Ω) (X : I → Ω → S) : Prop :=
  ∀ i, P.IsUniform (X i) Finset.univ

end PMF

namespace ProbabilityTheory

variable {Ω I S : Type*}

/-- The collision event `C` of the family `{X_i}_{i ∈ I}` (balls into bins): the set of
outcomes at which two distinct balls land in the same bin, `X_i = X_j` for some `i ≠ j`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-collision-event-balls-into-bins. -/
def collisionEvent (X : I → Ω → S) : Set Ω :=
  {ω | ∃ i j, i ≠ j ∧ X i ω = X j ω}

variable [Fintype I] [DecidableEq S]

/-- The load `N_s = |{i ∈ I : X_i = s}|` of the bin `s`: the random variable counting the balls
that land in `s`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-maximum-load-balls-into-bins. -/
def binLoad (X : I → Ω → S) (s : S) : Ω → ℕ :=
  fun ω => (Finset.univ.filter fun i => X i ω = s).card

/-- The maximum bin load `M = max {N_s : s ∈ S}`: the random variable giving the largest number
of balls in any one bin. It is `0` when there are no bins.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §8.6, unnumbered.
Catalogue: nt-def-maximum-load-balls-into-bins. -/
def maxLoad [Fintype S] (X : I → Ω → S) : Ω → ℕ :=
  fun ω => Finset.univ.sup fun s => binLoad X s ω

end ProbabilityTheory
