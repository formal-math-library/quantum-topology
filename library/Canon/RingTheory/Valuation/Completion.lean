import Canon.RingTheory.Valuation.ValuedField
import Canon.AlgebraicGeometry.Adic.Spectrum

universe u v

section CauchySeries

variable {α : Type u} {β : Type v} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [Ring β]

/-- A series `Σ b_n` in a ring `β` with an absolute value `abv` is a Cauchy series if its
sequence of partial sums `∑ i ∈ Finset.range n, b i` is a Cauchy sequence for `abv` (Mathlib's
`IsCauSeq`).
Original citation: Milne, Algebraic Number Theory, §7.
See more: Conrad, Infinite series in p-adic fields, §2.
Catalogue: nt-def-cauchy-series. -/
def IsCauSeries (abv : β → α) (b : ℕ → β) : Prop :=
  IsCauSeq abv fun n => ∑ i ∈ Finset.range n, b i

/-- Unfolding: a series is a Cauchy series iff its partial sums form a Cauchy sequence.
Original citation: Milne, Algebraic Number Theory, §7.
See more: Conrad, Infinite series in p-adic fields, §2.
Catalogue: nt-def-cauchy-series. -/
@[simp] theorem isCauSeries_iff (abv : β → α) (b : ℕ → β) :
    IsCauSeries abv b ↔ IsCauSeq abv fun n => ∑ i ∈ Finset.range n, b i := Iff.rfl

end CauchySeries

section SphericallyComplete

variable {K : Type u} [Field K] [TopologicalSpace K]

/-- The absolute value `|·| : K → ℝ` makes the topological field `K` a spherically complete
nonarchimedean field: `|·|` makes `K` a nonarchimedean field (complete, nontrivial,
nonarchimedean, inducing the topology of `K`), and every decreasing sequence of closed discs
`D_0 ⊇ D_1 ⊇ ⋯`, `D_n = {x | |x - a_n| ≤ r_n}` with `r_n ≥ 0`, has nonempty intersection. This is
strictly stronger than completeness, which asks it only when the radii tend to `0`.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, §3.3, unnumbered (prose, p. 28).
Catalogue: nt-def-spherically-complete-field. -/
structure AbsoluteValue.DefinesSphericallyCompleteField (v : AbsoluteValue K ℝ) : Prop where
  /-- `|·|` makes `K` a nonarchimedean field. -/
  definesNonarchimedeanField : v.DefinesNonarchimedeanField
  /-- A decreasing sequence of closed discs of radii `r_n ≥ 0` has nonempty intersection. -/
  nonempty_iInter (a : ℕ → K) (r : ℕ → ℝ) : (∀ n, 0 ≤ r n) →
    (∀ n, {x | v (x - a (n + 1)) ≤ r (n + 1)} ⊆ {x | v (x - a n) ≤ r n}) →
    (⋂ n, {x | v (x - a n) ≤ r n}).Nonempty

variable (K) in
/-- A spherically complete field: a nonarchimedean field `K` in which every decreasing sequence of
discs `a_1 + I_1 ⊇ a_2 + I_2 ⊇ ⋯` has nonempty intersection
(`AbsoluteValue.DefinesSphericallyCompleteField` for some absolute value inducing the topology of
`K`). For example `ℂ_p` is not spherically complete, while every nonarchimedean field has a
spherically complete extension.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, §3.3, unnumbered (prose, p. 28).
Catalogue: nt-def-spherically-complete-field. -/
class IsSphericallyCompleteField : Prop where
  /-- Some absolute value makes `K` a spherically complete nonarchimedean field. -/
  exists_definesSphericallyCompleteField :
    ∃ v : AbsoluteValue K ℝ, v.DefinesSphericallyCompleteField

end SphericallyComplete
