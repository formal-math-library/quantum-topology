import Canon.RingTheory.Perfectoid.Tilt
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Teichmuller
import Mathlib.RingTheory.Valuation.Integers

noncomputable section

universe u

open scoped NNReal

variable {K : Type u} [Field K]

/-- The absolute value `|·|` exhibits the topological field `K` as a perfectoid field of residue
characteristic `p`: `|·|` makes `K` a (complete, nontrivially valued) nonarchimedean field,
`|p| < 1`, the value group `|K×|` is not discrete (for every `ε > 1` some `|x|` lies in `(1, ε)`),
and Frobenius `x ↦ xᵖ` is surjective on `K°/p`, `K° = {x | |x| ≤ 1}`: every `x ∈ K°` is
`yᵖ + p c` with `y, c ∈ K°`.
See more: Scholze, *Perfectoid spaces*, Definition 3.1.
See more: Scholze, *Perfectoid spaces*, Definition 1.2.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.1.7.
Catalogue: nt-def-perfectoid-field. -/
structure AbsoluteValue.DefinesPerfectoidField [TopologicalSpace K] (v : AbsoluteValue K ℝ)
    (p : ℕ) : Prop where
  definesNonarchimedeanField : v.DefinesNonarchimedeanField
  lt_one : v (p : K) < 1
  exists_between_one (ε : ℝ) : 1 < ε → ∃ x : K, 1 < v x ∧ v x < ε
  exists_pow_add_mul (x : K) : v x ≤ 1 →
    ∃ y c : K, v y ≤ 1 ∧ v c ≤ 1 ∧ x = y ^ p + (p : K) * c

variable (K) in
/-- A perfectoid field of residue characteristic `p` (a prime): a complete nonarchimedean field
`K` of residue characteristic `p` whose rank-one valuation is nondiscrete and on which Frobenius
is surjective on `K°/p` (`AbsoluteValue.DefinesPerfectoidField` for some absolute value
inducing the topology of `K`).
See more: Scholze, *Perfectoid spaces*, Definition 3.1.
See more: Scholze, *Perfectoid spaces*, Definition 1.2.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.1.7.
Catalogue: nt-def-perfectoid-field. -/
class IsPerfectoidField [TopologicalSpace K] (p : ℕ) : Prop where
  prime : p.Prime
  exists_definesPerfectoidField : ∃ v : AbsoluteValue K ℝ, v.DefinesPerfectoidField p

namespace PerfectoidField

variable (v : Valuation K ℝ≥0) (p : ℕ) (ϖ : v.integer)

/-- The ring `lim_Φ K°/ϖ` of the tilt: sequences `(x₀, x₁, …)` in `K°/ϖ` with `x_{n+1}ᵖ = xₙ`
(Mathlib's `Perfection`), where `K° = v.integer`. For `|p| ≤ |ϖ| < 1` it is independent of `ϖ`
and is the ring of integers `K♭°` of the tilt.
See more: Scholze, *Perfectoid spaces*, §3, prose preceding Lemma 3.4, and Lemma 3.4(i)-(iii).
Catalogue: nt-con-tilt-of-a-perfectoid-field-2. -/
def TiltIntegers : Type u :=
  Perfection (v.integer ⧸ Ideal.span {ϖ}) p

namespace TiltIntegers

/-- `lim_Φ K°/ϖ` is a ring (Frobenius is a ring map on `K°/ϖ` when `p ∈ ϖK°`).
See more: Scholze, *Perfectoid spaces*, §3, prose preceding Lemma 3.4, and Lemma 3.4(i)-(iii).
Catalogue: nt-con-tilt-of-a-perfectoid-field-2. -/
instance instCommRing [Fact p.Prime] [CharP (v.integer ⧸ Ideal.span {ϖ}) p] :
    CommRing (TiltIntegers v p ϖ) :=
  inferInstanceAs (CommRing (Perfection _ p))

/-- The inverse limit topology on `lim_Φ K°/ϖ`, each `K°/ϖ` discrete: the subspace topology from
the product of discrete spaces `ℕ → K°/ϖ`.
See more: Scholze, *Perfectoid spaces*, §3, prose preceding Lemma 3.4, and Lemma 3.4(i)-(iii).
Catalogue: nt-con-tilt-of-a-perfectoid-field-2. -/
instance instTopologicalSpace : TopologicalSpace (TiltIntegers v p ϖ) :=
  TopologicalSpace.induced (fun x : Perfection (v.integer ⧸ Ideal.span {ϖ}) p => x.1)
    (@Pi.topologicalSpace ℕ (fun _ => v.integer ⧸ Ideal.span {ϖ}) fun _ => ⊥)

/-- The `n`-th coordinate `x ↦ xₙ : lim_Φ K°/ϖ → K°/ϖ`, a ring map.
See more: Scholze, *Perfectoid spaces*, §3, prose preceding Lemma 3.4, and Lemma 3.4(i)-(iii).
Catalogue: nt-con-tilt-of-a-perfectoid-field-2. -/
def coeff [Fact p.Prime] [CharP (v.integer ⧸ Ideal.span {ϖ}) p] (n : ℕ) :
    TiltIntegers v p ϖ →+* v.integer ⧸ Ideal.span {ϖ} :=
  Perfection.coeff _ p n

/-- The sharp map `x ↦ x♯ : lim_Φ K°/ϖ → K°`, `x♯ = lim_n x̂ₙ^{pⁿ}` for lifts `x̂ₙ ∈ K°` of the
coordinates `xₙ` (Mathlib's `Perfection.teichmuller`): multiplicative, with `x♯ ≡ x₀ mod ϖ`. The
limit needs `K°` to be `ϖ`-adically complete, taken as the instance argument
`IsAdicComplete (ϖ) K°` (it holds for `K` complete and `0 < |ϖ| < 1`, e.g. `K` perfectoid).
See more: Scholze, *Perfectoid spaces*, §3, prose preceding Lemma 3.4, and Lemma 3.4(i)-(iii).
Catalogue: nt-con-tilt-of-a-perfectoid-field-2. -/
def sharp [Fact p.Prime] [CharP (v.integer ⧸ Ideal.span {ϖ}) p]
    [IsAdicComplete (Ideal.span {ϖ}) v.integer] : TiltIntegers v p ϖ →* v.integer :=
  Perfection.teichmuller p (Ideal.span {ϖ})

/-- The source's choice of `ϖ♭ ∈ lim_Φ K°/ϖ` for the tilt: `ϖ ∈ K×` and `|(ϖ♭)♯| = |ϖ|`. It
excludes `ϖ♭` nilpotent, so the tilt is never the zero ring.
See more: Scholze, *Perfectoid spaces*, §3, prose preceding Lemma 3.4, and Lemma 3.4(i)-(iii).
Catalogue: nt-con-tilt-of-a-perfectoid-field-2. -/
def IsAdmissible [Fact p.Prime] [CharP (v.integer ⧸ Ideal.span {ϖ}) p]
    [IsAdicComplete (Ideal.span {ϖ}) v.integer] (ϖflat : TiltIntegers v p ϖ) : Prop :=
  (ϖ : K) ≠ 0 ∧ v (sharp v p ϖ ϖflat : K) = v (ϖ : K)

end TiltIntegers

/-- The tilt `K♭ = (lim_Φ K°/ϖ)[(ϖ♭)⁻¹]` of `K`, for the choices `ϖ` (`|p| ≤ |ϖ| < 1`) and an
admissible `ϖ♭ ∈ lim_Φ K°/ϖ` (`ϖ ≠ 0` and `|(ϖ♭)♯| = |ϖ|`, a hypothesis argument). For `K`
perfectoid, `K♭` is a perfectoid field of characteristic `p`, independent of the choices, and
`K♭ = K` if `K` has characteristic `p`.
Not Mathlib's `Tilt`, the fraction field of `lim_Φ K°/p`.
See more: Scholze, *Perfectoid spaces*, §3, prose preceding Lemma 3.4, and Lemma 3.4(i)-(iii).
Catalogue: nt-con-tilt-of-a-perfectoid-field-2. -/
@[nolint unusedArguments]
abbrev Tilt [Fact p.Prime] [CharP (v.integer ⧸ Ideal.span {ϖ}) p]
    [IsAdicComplete (Ideal.span {ϖ}) v.integer] (ϖflat : TiltIntegers v p ϖ)
    (_hϖflat : TiltIntegers.IsAdmissible v p ϖ ϖflat) : Type u :=
  Localization.Away ϖflat

end PerfectoidField

end
