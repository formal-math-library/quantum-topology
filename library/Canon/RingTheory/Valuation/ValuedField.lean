import Canon.RingTheory.Valuation.AffinoidAlgebra
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Topology.Algebra.Valued.ValuedField

open scoped NNReal

universe u v

namespace AddValuation

variable {A : Type u} [CommRing A] (v : AddValuation A (WithTop ℝ))

/-- A valuation on the ring `A` in the sense of the source (a valuation of height `1`): a map
`v : A → ℝ ∪ {+∞}` with `v(ab) = v(a) + v(b)` and `v(a + b) ≥ min(v(a), v(b))` (Mathlib's
`AddValuation A (WithTop ℝ)`) with `v(a) = +∞` iff `a = 0`, nontrivial (some `v(a) ∉ {0, +∞}`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition A.10.
Catalogue: nt-def-valuation. -/
structure IsHeightOne : Prop where
  /-- `v(a) = +∞` exactly for `a = 0`. -/
  top_iff (a : A) : v a = ⊤ ↔ a = 0
  /-- `v` is nontrivial: some `v(a)` lies outside `{0, +∞}`. -/
  exists_ne_zero_ne_top : ∃ a : A, v a ≠ 0 ∧ v a ≠ ⊤

/-- A discrete valuation: a valuation (of height `1`) whose set of finite values `v(A) ∩ ℝ` is a
discrete subset of `ℝ`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition A.10.
Catalogue: nt-def-valuation. -/
structure IsDiscrete : Prop extends IsHeightOne v where
  /-- The set `v(A) ∩ ℝ` of finite values of `v` is discrete in `ℝ`. -/
  discreteTopology : DiscreteTopology {r : ℝ | (r : WithTop ℝ) ∈ Set.range v}

/-- The absolute value `|a| = e^{-v(a)}` defined by the valuation `v` (with `|a| = 0` when
`v(a) = +∞`), a multiplicative ultrametric Mathlib `Valuation A ℝ≥0`: `|a|` is small exactly
when `v(a)` is large.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (prose
following Definition A.10).
Catalogue: nt-def-valuation-topology. -/
noncomputable def expNeg : Valuation A ℝ≥0 where
  toFun a := if h : v a = ⊤ then 0 else (Real.exp (-(v a).untop h)).toNNReal
  map_zero' := by simp only [v.map_zero, ↓reduceDIte]
  map_one' := by
    have h1 : v 1 = ((0 : ℝ) : WithTop ℝ) := v.map_one
    simp only [h1, WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe]
    simp only [neg_zero, Real.exp_zero, Real.toNNReal_one]
  map_mul' x y := by
    simp only [v.map_mul]
    rcases eq_or_ne (v x) ⊤ with hx | hx
    · simp only [hx, top_add, ↓reduceDIte, mul_dite, mul_zero, zero_mul, dite_eq_ite, ite_self]
    rcases eq_or_ne (v y) ⊤ with hy | hy
    · simp only [hy, add_top, ↓reduceDIte, mul_zero]
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hx
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 hy
    simp only [← ha, ← hb, ← WithTop.coe_add, WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe]
    rw [← Real.toNNReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  map_add_le_max' x y := by
    have anti : ∀ s t : WithTop ℝ, s ≤ t →
        (if h : t = ⊤ then (0 : ℝ≥0) else (Real.exp (-t.untop h)).toNNReal) ≤
          (if h : s = ⊤ then (0 : ℝ≥0) else (Real.exp (-s.untop h)).toNNReal) := by
      intro s t hst
      induction t using WithTop.recTopCoe with
      | top => simp only [↓reduceDIte, zero_le]
      | coe t =>
        induction s using WithTop.recTopCoe with
        | top => exact absurd hst (by simp only [top_le_iff, WithTop.coe_ne_top,
            not_false_eq_true])
        | coe s =>
          simp only [WithTop.coe_ne_top, ↓reduceDIte, WithTop.untop_coe]
          exact Real.toNNReal_le_toNNReal
            (Real.exp_le_exp.2 (by linarith [WithTop.coe_le_coe.1 hst]))
    have hadd := v.map_add x y
    rcases le_total (v x) (v y) with h | h
    · rw [min_eq_left h] at hadd
      exact (anti _ _ hadd).trans (le_max_left _ _)
    · rw [min_eq_right h] at hadd
      exact (anti _ _ hadd).trans (le_max_right _ _)

/-- Unfolding `|a| = e^{-v(a)}`: `v.expNeg a` is `0` if `v(a) = +∞` and `e^{-v(a)}` otherwise.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (prose
following Definition A.10).
Catalogue: nt-def-valuation-topology. -/
@[simp] theorem expNeg_apply (a : A) :
    v.expNeg a = if h : v a = ⊤ then 0 else (Real.exp (-(v a).untop h)).toNNReal := rfl

/-- The valuation topology on the ring `A` with its uniformity: the topology of the additive
group in which the sets `{x | v(x) > n}` (equivalently `{x | |x| < e^{-n}}`), `n ∈ ℝ`, form a basis
of neighbourhoods of `0` (a ring topology): Mathlib's `Valued A ℝ≥0` for `|·| = e^{-v}`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (prose
following Definition A.10).
Catalogue: nt-def-valuation-topology. -/
@[instance_reducible]
noncomputable def valued : Valued A ℝ≥0 := Valued.mk' v.expNeg

/-- The valuation topology on `A`: the topology underlying `v.valued`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (prose
following Definition A.10).
Catalogue: nt-def-valuation-topology. -/
@[instance_reducible]
noncomputable def topology : TopologicalSpace A := v.valued.toUniformSpace.toTopologicalSpace

end AddValuation

/-- A valuation field (valued field): a field `K` equipped with a valuation `v` in the sense of
Definition A.10 (real-valued, additive, `v⁻¹(+∞) = {0}`, nontrivial).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition A.11.
Catalogue: nt-def-valued-field. -/
structure ValuationField (K : Type u) [Field K] where
  /-- The valuation `v : K → ℝ ∪ {+∞}`. -/
  v : AddValuation K (WithTop ℝ)
  /-- `v` is a valuation in the sense of Definition A.10: `v⁻¹(+∞) = {0}` and `v` is
  nontrivial. -/
  isHeightOne : v.IsHeightOne

namespace ValuationField

variable {K : Type u} [Field K] (F : ValuationField K)

/-- The valuation `v_a = v / v(a)` normalized at an element `a` of the maximal ideal `m_F`,
`a ≠ 0` (that is, `0 < v(a) < +∞`): the valuation equivalent to `v` with `v_a(a) = 1`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (closing
prose of the page).
Catalogue: nt-def-valuation-normalized-at-a-given-element. -/
noncomputable def valuationNormalizedAt (a : K) (ha : 0 < F.v a) (ha' : F.v a ≠ ⊤) :
    AddValuation K (WithTop ℝ) :=
  F.v.map (AddMonoidHom.mulLeft ((F.v a).untop ha')⁻¹).withTopMap rfl fun s t hst => by
    have hc : 0 ≤ (F.v a).untop ha' := by
      refine WithTop.coe_le_coe.1 ?_
      rw [WithTop.coe_untop, WithTop.coe_zero]
      exact ha.le
    induction t using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      induction s using WithTop.recTopCoe with
      | top => exact absurd hst (by simp only [top_le_iff, WithTop.coe_ne_top,
          not_false_eq_true])
      | coe s =>
        exact WithTop.coe_le_coe.2
          (mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.1 hst) (inv_nonneg.2 hc))

/-- The normalized valuation `v_F` of a complete discretely valued field `F = (K, v)`, extended to
an algebraic extension `L` of `K`: `v_F(x) = v(N_{K(x)/K}(x)) / (c · [K(x) : K])`, where `c` is the
least positive value of `v` on `K^×` (so that `v_F(K^×) = ℤ`) and `N_{K(x)/K}(x) = ± a₀` with `a₀`
the constant coefficient of the minimal polynomial of `x`. Outside the source's hypotheses the value
is junk (`⊤` at transcendental `x`; `c = 0` if `v(K^×)` is not discrete).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (prose
following Proposition A.14 / Remark A.15).
Catalogue: nt-def-normalized-valuation. -/
noncomputable def normalizedValuation (L : Type v) [Field L] [Algebra K L] (x : L) : WithTop ℝ :=
  (F.v ((minpoly K x).coeff 0)).map fun r =>
    r / (sInf {s : ℝ | 0 < s ∧ (s : WithTop ℝ) ∈ Set.range F.v} * (minpoly K x).natDegree)

/-- The completion `K̂` of the valued field `F = (K, v)`: Mathlib's `Valuation.Completion` of
`|·| = e^{-v}` (the `UniformSpace.Completion` of `WithVal`, the copy of `K` carrying the valuation
topology), with its coercion `K → K̂`, its field structure and the continuous extension
`Valued K̂ ℝ≥0` of `|·|`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (prose
following the ultrametric remark).
Catalogue: nt-con-completion-of-a-valued-field. -/
abbrev Completion : Type u := F.v.expNeg.Completion

/-- The source's `O_K̂ = lim_m O_K/(π^m)`, `π`-adic completion of `O_K = {v ≥ 0}` (source: `π ≠ 0`,
`v(π) > 0`; a unit `π` gives the zero ring, `π = 0` gives `O_K`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (prose
following the ultrametric remark).
Catalogue: nt-con-completion-of-a-valued-field. -/
def completionIntegers (π : F.v.expNeg.valuationSubring) : Type u :=
  AdicCompletion (Ideal.span {π}) F.v.expNeg.valuationSubring

/-- `lim_m O_K/(π^m)` is a commutative ring.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §A.2.1, unnumbered (prose
following the ultrametric remark).
Catalogue: nt-con-completion-of-a-valued-field. -/
noncomputable instance (π : F.v.expNeg.valuationSubring) : CommRing (F.completionIntegers π) :=
  inferInstanceAs (CommRing (AdicCompletion _ _))

/-- A local field in the sense of the source: a field `K`, complete for a discrete valuation `v`,
whose residue field `O_K/m_K` is perfect of characteristic `p > 0` (ℝ, ℂ are excluded; infinite
residue fields are allowed).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition A.16.
Catalogue: nt-def-local-field. -/
structure IsLocalField : Prop where
  /-- `K` is complete for the valuation uniformity of `v`. -/
  completeSpace : @CompleteSpace K F.v.valued.toUniformSpace
  /-- `v` is a discrete valuation. -/
  isDiscrete : F.v.IsDiscrete
  /-- The residue field `O_K/m_K` is perfect. -/
  perfectField : PerfectField (IsLocalRing.ResidueField F.v.expNeg.valuationSubring)
  /-- The residue field `O_K/m_K` has prime characteristic `p`. -/
  exists_charP :
    ∃ p : ℕ, p.Prime ∧ CharP (IsLocalRing.ResidueField F.v.expNeg.valuationSubring) p

end ValuationField
