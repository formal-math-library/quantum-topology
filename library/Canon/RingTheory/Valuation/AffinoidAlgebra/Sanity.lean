import Canon.RingTheory.Valuation.AffinoidAlgebra
import Canon.RingTheory.Valuation.AffinoidAlgebra.Widening.Agreement
import Canon.AlgebraicGeometry.Adic.Spectrum.Sanity
import Canon.Topology.Algebra.HuberRing.Sanity
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the valuation subring of a valuation on a ring

For a valuation `v` on a commutative ring `R`, write `r̄` for the image of `r ∈ R` in the fraction
field `K` of `R ⧸ supp v`. The tests show that the induced valuation of `K` is the only one
through which `v` factors, that `r̄ / s̄` lies in `R(v)` exactly when `v r ≤ v s`, that `R(v) = K`
exactly when `v` takes only the values `0` and `1`, that `R(v)` is a valuation ring of `K`, and
that on a field `R(v)` is the usual valuation subring. The examples are the `p`-adic valuation of `ℤ` (support `0`, `R(v) = ℤ_(p)`),
the valuation `f ↦ |f(0)|₂` of `ℤ[X]` (support `(X)`) and the valuation of `ℤ` that is `0` on
`pℤ` and `1` elsewhere (support `pℤ`, `R(v) = K`).
-/

namespace Valuation.FracSubringSanity

universe u v

variable {R : Type u} [CommRing R] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation R Γ₀)

/-- The image `r̄` of `r ∈ R` in the fraction field of `R ⧸ supp v`. -/
noncomputable def toFrac (r : R) : FractionRing (R ⧸ v.supp) :=
  algebraMap (R ⧸ v.supp) (FractionRing (R ⧸ v.supp)) (Ideal.Quotient.mk v.supp r)

/-- `v` factors through the induced valuation: `|r̄| = |r|`. -/
theorem onFracQuot_toFrac (r : R) : v.onFracQuot (toFrac v r) = v r := by
  unfold onFracQuot toFrac
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

/-- The map `r ↦ r̄` kills exactly the support of `v`. -/
theorem toFrac_eq_zero_iff (r : R) : toFrac v r = 0 ↔ v r = 0 := by
  unfold toFrac
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem,
    Valuation.mem_supp_iff]

/-- Every element of the fraction field of `R ⧸ supp v` is `r̄ / s̄` with `s` outside the
support. -/
theorem exists_toFrac_div (x : FractionRing (R ⧸ v.supp)) :
    ∃ r s : R, v s ≠ 0 ∧ x = toFrac v r / toFrac v s := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ v.supp) x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨r, s, fun h => ?_, rfl⟩
  have h0 : Ideal.Quotient.mk v.supp s = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Valuation.mem_supp_iff]
    exact h
  exact nonZeroDivisors.ne_zero hb h0

/-- The induced valuation of a fraction: `|r̄ / s̄| = |r| / |s|`. -/
theorem onFracQuot_div (r s : R) :
    v.onFracQuot (toFrac v r / toFrac v s) = v r / v s := by
  rw [map_div₀, onFracQuot_toFrac, onFracQuot_toFrac]

/-- The induced valuation is the only valuation of the fraction field of `R ⧸ supp v` through
which `v` factors. -/
theorem onFracQuot_unique (w : Valuation (FractionRing (R ⧸ v.supp)) Γ₀)
    (h : ∀ r, w (toFrac v r) = v r) : w = v.onFracQuot := by
  ext x
  obtain ⟨r, s, -, rfl⟩ := exists_toFrac_div v x
  rw [map_div₀, h, h, onFracQuot_div]

/-- `R(v)` consists of the elements of value at most `1`. -/
theorem mem_fracValuationSubring_iff (x : FractionRing (R ⧸ v.supp)) :
    x ∈ v.fracValuationSubring ↔ v.onFracQuot x ≤ 1 :=
  Iff.rfl

/-- A fraction `r̄ / s̄`, with `s` outside the support, lies in `R(v)` exactly when
`|r| ≤ |s|`. -/
theorem toFrac_div_mem_iff (r s : R) (hs : v s ≠ 0) :
    toFrac v r / toFrac v s ∈ v.fracValuationSubring ↔ v r ≤ v s := by
  rw [mem_fracValuationSubring_iff, onFracQuot_div, div_le_one₀ (zero_lt_iff.2 hs)]

/-- The image of `r ∈ R` lies in `R(v)` exactly when `|r| ≤ 1`. -/
theorem toFrac_mem_iff (r : R) : toFrac v r ∈ v.fracValuationSubring ↔ v r ≤ 1 := by
  rw [mem_fracValuationSubring_iff, onFracQuot_toFrac]

/-- `R(v)` is the whole fraction field exactly when `v` takes only the values `0` and `1`. -/
theorem fracValuationSubring_eq_top_iff :
    v.fracValuationSubring = ⊤ ↔ ∀ r, v r = 0 ∨ v r = 1 := by
  constructor
  · intro h r
    by_cases hr : v r = 0
    · exact Or.inl hr
    · refine Or.inr (le_antisymm ?_ ?_)
      · rw [← toFrac_mem_iff, h]
        exact Subring.mem_top _
      · have h1 : toFrac v 1 / toFrac v r ∈ v.fracValuationSubring := by
          rw [h]
          exact Subring.mem_top _
        rw [toFrac_div_mem_iff v 1 r hr, map_one] at h1
        exact h1
  · intro h
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨r, s, hs, rfl⟩ := exists_toFrac_div v x
    rw [toFrac_div_mem_iff v r s hs]
    rcases h s with h0 | h1
    · exact absurd h0 hs
    · rw [h1]
      rcases h r with h0 | h1
      · rw [h0]
        exact zero_le_one
      · exact h1.le

/-- `R(v)` is a valuation ring of the fraction field: of `x` and `x⁻¹`, one lies in it. -/
theorem mem_or_inv_mem (x : FractionRing (R ⧸ v.supp)) :
    x ∈ v.fracValuationSubring ∨ x⁻¹ ∈ v.fracValuationSubring :=
  v.onFracQuot.valuationSubring.mem_or_inv_mem x

/-- `R(v)` is the subring underlying Mathlib's valuation subring of the induced valuation. -/
theorem fracValuationSubring_eq_toSubring :
    v.fracValuationSubring = v.onFracQuot.valuationSubring.toSubring :=
  rfl

/-- The valuation attached to the subring `R(v)`, through any valuation subring of the fraction
field with `R(v)` as its subring, is equivalent to the induced valuation. -/
theorem isEquiv_valuation_fracValuationSubring
    (A : ValuationSubring (FractionRing (R ⧸ v.supp)))
    (hA : A.toSubring = v.fracValuationSubring) : v.onFracQuot.IsEquiv A.valuation := by
  have h : A = v.onFracQuot.valuationSubring := ValuationSubring.toSubring_injective hA
  rw [h]
  exact Valuation.isEquiv_valuation_valuationSubring _

/-- Equivalent valuations, possibly with different value groups, have the same fractions
`r̄ / s̄` in their subrings. -/
theorem toFrac_div_mem_iff_of_isEquiv {Γ₀' : Type*} [LinearOrderedCommGroupWithZero Γ₀']
    (w : Valuation R Γ₀') (h : v.IsEquiv w) (r s : R) (hs : v s ≠ 0) :
    toFrac v r / toFrac v s ∈ v.fracValuationSubring ↔
      toFrac w r / toFrac w s ∈ w.fracValuationSubring := by
  have hs' : w s ≠ 0 := fun h0 => hs (h.eq_zero.2 h0)
  rw [toFrac_div_mem_iff v r s hs, toFrac_div_mem_iff w r s hs']
  exact h r s

section Field

variable {K : Type u} [Field K] (w : Valuation K Γ₀)

/-- For a valuation on a field `K` the support is `0` and `x ↦ x̄` is a bijection from `K` to
the fraction field of `K ⧸ supp w`. -/
theorem toFrac_bijective_of_field : Function.Bijective (toFrac w) := by
  constructor
  · intro x y hxy
    have h2 : toFrac w (x - y) = 0 := by
      have h := sub_eq_zero.2 hxy
      unfold toFrac at h ⊢
      rw [_root_.map_sub, _root_.map_sub]
      exact h
    rw [toFrac_eq_zero_iff] at h2
    by_contra hne
    exact w.ne_zero_iff.2 (sub_ne_zero.2 hne) h2
  · intro y
    obtain ⟨r, s, hs, rfl⟩ := exists_toFrac_div w y
    refine ⟨r / s, ?_⟩
    have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
    have hs1 : toFrac w s ≠ 0 := fun h => hs ((toFrac_eq_zero_iff w s).1 h)
    rw [eq_div_iff hs1]
    unfold toFrac
    rw [← _root_.map_mul, ← _root_.map_mul, div_mul_cancel₀ _ hs0]

/-- On a field, `R(w)` corresponds under this bijection to the valuation subring
`{x : |x| ≤ 1}` of `w`. -/
theorem toFrac_mem_iff_mem_valuationSubring (x : K) :
    toFrac w x ∈ w.fracValuationSubring ↔ x ∈ w.valuationSubring := by
  rw [toFrac_mem_iff, Valuation.mem_valuationSubring_iff]

end Field

section Padic

open WithZero

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-adic valuation of a nonzero integer `a` is `exp (-ord_p a)`. -/
theorem padicValuation_apply {a : ℤ} (ha : a ≠ 0) :
    Int.padicValuation p a = exp (-(padicValInt p a : ℤ)) := by
  rw [← Rat.padicValuation_cast]
  simp [Rat.padicValuation, ha, padicValRat.of_int]

/-- The `p`-adic valuation of `ℤ` has support `0`. -/
theorem supp_padicValuation : (Int.padicValuation p).supp = ⊥ := by
  ext a
  rw [Valuation.mem_supp_iff, Int.padicValuation_eq_zero_iff, Ideal.mem_bot]

/-- For the `p`-adic valuation of `ℤ`, a fraction `ā / b̄` of nonzero integers lies in `R(v)`
exactly when `ord_p b ≤ ord_p a`: `R(v)` is the localisation `ℤ_(p)`. -/
theorem padic_div_mem_iff {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    toFrac (Int.padicValuation p) a / toFrac (Int.padicValuation p) b ∈
      (Int.padicValuation p).fracValuationSubring ↔ padicValInt p b ≤ padicValInt p a := by
  rw [toFrac_div_mem_iff _ a b (by simpa using hb), padicValuation_apply p ha,
    padicValuation_apply p hb, exp_le_exp]
  omega

/-- `1 / 3` lies in `R(v)` for the `2`-adic valuation of `ℤ`. -/
theorem one_div_three_mem_two_adic :
    toFrac (Int.padicValuation 2) 1 / toFrac (Int.padicValuation 2) 3 ∈
      (Int.padicValuation 2).fracValuationSubring := by
  rw [toFrac_div_mem_iff _ 1 3 (by simp), map_one,
    Int.padicValuation_eq_one_iff.2 (by decide)]

/-- `1 / 2` does not lie in `R(v)` for the `2`-adic valuation of `ℤ`. -/
theorem one_div_two_notMem_two_adic :
    toFrac (Int.padicValuation 2) 1 / toFrac (Int.padicValuation 2) 2 ∉
      (Int.padicValuation 2).fracValuationSubring := by
  rw [toFrac_div_mem_iff _ 1 2 (by simp), map_one]
  have h : Int.padicValuation 2 2 = exp (-1) := Int.padicValuation_self 2
  rw [h, not_le, ← exp_zero, exp_lt_exp]
  norm_num

/-- For the `2`-adic valuation of `ℤ`, `R(v)` is a proper subring of the fraction field. -/
theorem two_adic_ne_top : (Int.padicValuation 2).fracValuationSubring ≠ ⊤ := fun h =>
  one_div_two_notMem_two_adic (h ▸ Subring.mem_top _)

end Padic

section Support

open Polynomial

/-- The valuation `f ↦ |f(0)|₂` of `ℤ[X]`: the `2`-adic valuation of the constant term. -/
noncomputable def evalTwoAdic : Valuation ℤ[X] (WithZero (Multiplicative ℤ)) :=
  (Int.padicValuation 2).comap (evalRingHom 0)

/-- The value of `f ↦ |f(0)|₂` at `f`. -/
theorem evalTwoAdic_apply (f : ℤ[X]) : evalTwoAdic f = Int.padicValuation 2 (f.eval 0) :=
  rfl

/-- The support of `f ↦ |f(0)|₂` is the ideal `(X)` of `ℤ[X]`. -/
theorem supp_evalTwoAdic : evalTwoAdic.supp = Ideal.span {X} := by
  ext f
  rw [Valuation.mem_supp_iff, evalTwoAdic_apply, Int.padicValuation_eq_zero_iff,
    Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]

/-- The image of `X` in the fraction field of `ℤ[X] ⧸ (X)` is `0`. -/
theorem toFrac_evalTwoAdic_X : toFrac evalTwoAdic X = 0 := by
  rw [toFrac_eq_zero_iff, evalTwoAdic_apply, eval_X, map_zero]

/-- For `f ↦ |f(0)|₂`, the fraction `(X + 2) / (X² + 3)` lies in `R(v)`: it is `2 / 3` in the
fraction field. -/
theorem evalTwoAdic_div_mem :
    toFrac evalTwoAdic (X + 2) / toFrac evalTwoAdic (X ^ 2 + 3) ∈
      evalTwoAdic.fracValuationSubring := by
  have h3 : evalTwoAdic (X ^ 2 + 3) = 1 := by
    rw [evalTwoAdic_apply]
    simp only [eval_add, eval_pow, eval_X, eval_ofNat]
    exact Int.padicValuation_eq_one_iff.2 (by decide)
  rw [toFrac_div_mem_iff _ _ _ (by rw [h3]; exact one_ne_zero), h3]
  exact Int.padicValuation_le_one 2 _

/-- For `f ↦ |f(0)|₂`, the fraction `(X + 1) / (X² + 2)` does not lie in `R(v)`: it is `1 / 2`
in the fraction field. -/
theorem evalTwoAdic_div_notMem :
    toFrac evalTwoAdic (X + 1) / toFrac evalTwoAdic (X ^ 2 + 2) ∉
      evalTwoAdic.fracValuationSubring := by
  have h2 : evalTwoAdic (X ^ 2 + 2) = WithZero.exp (-1) := by
    rw [evalTwoAdic_apply]
    simp only [eval_add, eval_pow, eval_X, eval_ofNat]
    exact Int.padicValuation_self 2
  have h1 : evalTwoAdic (X + 1) = 1 := by
    rw [evalTwoAdic_apply]
    simp only [eval_add, eval_X, eval_one]
    exact Int.padicValuation_eq_one_iff.2 (by decide)
  rw [toFrac_div_mem_iff _ _ _ (by rw [h2]; exact WithZero.exp_ne_zero), h1, h2, not_le,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

variable (p : ℕ) [Fact p.Prime]

/-- The valuation of `ℤ` that is `0` on the multiples of `p` and `1` elsewhere: the trivial
valuation of `ℤ/p`, read on `ℤ`. -/
noncomputable def residueTrivial : Valuation ℤ (WithZero (Multiplicative ℤ)) :=
  (1 : Valuation (ZMod p) (WithZero (Multiplicative ℤ))).comap (Int.castRingHom (ZMod p))

/-- This valuation vanishes exactly on the multiples of `p`. -/
theorem residueTrivial_eq_zero_iff (n : ℤ) : residueTrivial p n = 0 ↔ (p : ℤ) ∣ n := by
  unfold residueTrivial
  rw [Valuation.comap_apply, Valuation.one_apply_eq_zero_iff, eq_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- This valuation takes only the values `0` and `1`. -/
theorem residueTrivial_eq_zero_or_one (n : ℤ) :
    residueTrivial p n = 0 ∨ residueTrivial p n = 1 := by
  unfold residueTrivial
  rw [Valuation.comap_apply, Valuation.one_apply_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Its support is the ideal `pℤ`. -/
theorem supp_residueTrivial : (residueTrivial p).supp = Ideal.span {(p : ℤ)} := by
  ext n
  rw [Valuation.mem_supp_iff, residueTrivial_eq_zero_iff, Ideal.mem_span_singleton]

/-- For this valuation `R(v)` is the whole fraction field of `ℤ ⧸ pℤ`. -/
theorem fracValuationSubring_residueTrivial : (residueTrivial p).fracValuationSubring = ⊤ :=
  (fracValuationSubring_eq_top_iff _).2 (residueTrivial_eq_zero_or_one p)

end Support

end Valuation.FracSubringSanity

/-!
# Tests for affinoid algebras over a nonarchimedean field

An affinoid `k`-algebra is a Huber pair `(R, R⁺)` with a continuous structure map `k → R`. The tests
show that the underlying ring is a Tate ring and a Tate `k`-algebra in the source's words, that
`R⁺` lies in the power-bounded elements, and which subrings occur as `R⁺`. The example is
`(ℚ_p, ℤ_p)`, whose `R⁺` is forced; `(ℚ_p, ℚ_p)` and the discrete `ℚ_p` are not affinoid.
-/

namespace AffinoidAlgebraSanity

open Filter Topology Pointwise

universe u v

section Affinoid

variable {k : Type u} [Field k] [TopologicalSpace k] [IsNonarchimedeanField k] {R : Type v}
  [CommRing R] [TopologicalSpace R] [Algebra k R]

/-- Property: the underlying ring of an affinoid `k`-algebra is a Tate ring; the image of a
topologically nilpotent unit of `k` is one of `R`. -/
theorem isTateRing (P : AffinoidAlgebra k R) : IsTateRing R := by
  obtain ⟨ϖ, hϖ0, hϖ⟩ := PrintedTateAlgebra.exists_ne_zero_isTopologicallyNilpotent (k := k)
  refine { toIsHuberRing := P.isHuberRing, exists_isPseudoUniformizer :=
    ⟨algebraMap k R ϖ, (isUnit_iff_ne_zero.2 hϖ0).map _, ?_⟩ }
  have h := (P.continuous_algebraMap.tendsto 0).comp hϖ
  rw [map_zero] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, map_pow]

/-- Property: the underlying ring is a Tate `k`-algebra in the source's words: some subring `R₀`
has the sets `a R₀`, `a ∈ k^×`, as a basis of open neighbourhoods of `0`. -/
theorem isTateAlgebra (P : AffinoidAlgebra k R) : PrintedTateAlgebra.IsTateAlgebra k R :=
  PrintedTateAlgebra.isTateAlgebra_of_affinoidAlgebra P

/-- Property: `R⁺` consists of power-bounded elements in the source's sense, whichever subring
`R₀` defines the topology. -/
theorem plus_subset_powerBoundedIn (P : AffinoidAlgebra k R) {R₀ : Subring R}
    (hR₀ : (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a => a • (R₀ : Set R))) :
    (P.plus : Set R) ⊆ PrintedTateAlgebra.powerBoundedIn k R₀ := by
  rw [← PrintedTateAlgebra.powerBounded_eq hR₀]
  exact P.isRingOfIntegralElements.2.2

/-- Characterisation: a subring `S` is the `R⁺` of an affinoid `k`-algebra structure on `R` exactly
when `R` is a Tate `k`-algebra and `S` is open, integrally closed and contained in `R°`. -/
theorem exists_plus_eq_iff (S : Subring R) :
    (∃ P : AffinoidAlgebra k R, P.plus = S) ↔
      PrintedTateAlgebra.IsTateAlgebra k R ∧ (S : Set R) ⊆ powerBounded R ∧
        IsOpen (S : Set R) ∧ IsIntegrallyClosedIn S R := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨isTateAlgebra P, P.isRingOfIntegralElements.2.2, P.isRingOfIntegralElements.1,
      P.isRingOfIntegralElements.2.1⟩
  · rintro ⟨hT, hpb, ho, hic⟩
    obtain ⟨hH, hc⟩ := PrintedTateAlgebra.isHuberRing_and_continuous_iff_isTateAlgebra.2 hT
    exact ⟨⟨⟨hH, S, ho, hic, hpb⟩, hc⟩, rfl⟩

end Affinoid

section PadicAffinoid

variable (p : ℕ) [Fact p.Prime]

attribute [local instance] isNonarchimedeanField_padic

/-- Example: `(ℚ_p, ℤ_p)` is an affinoid `ℚ_p`-algebra. -/
noncomputable def padicAffinoid : AffinoidAlgebra ℚ_[p] ℚ_[p] where
  toHuberPair := PadicInt.huberPair p
  continuous_algebraMap := continuous_id

/-- Value: its ring of integral elements is `ℤ_p`. -/
theorem padicAffinoid_plus : (padicAffinoid p).plus = PadicInt.subring p := rfl

/-- Value: `ℤ_p` is the only choice of `R⁺` making `ℚ_p` an affinoid `ℚ_p`-algebra: an open
subring of power-bounded elements contains `p^n ℤ_p` and `ℤ`, hence `ℤ_p`. -/
theorem plus_eq_padicInt (P : AffinoidAlgebra ℚ_[p] ℚ_[p]) : P.plus = PadicInt.subring p :=
  HuberRingSanity.subring_eq_padicInt_of_isOpen_of_isBounded P.isRingOfIntegralElements.1
    (HuberRingSanity.isBounded_of_subset
      (P.isRingOfIntegralElements.2.2.trans HuberRingSanity.powerBounded_padic.subset)
      HuberRingSanity.isBounded_padicInt)

/-- Non-instance: `(ℚ_p, ℚ_p)` is not an affinoid `ℚ_p`-algebra, as `1 / p` is not
power-bounded. -/
theorem plus_ne_top (P : AffinoidAlgebra ℚ_[p] ℚ_[p]) : P.plus ≠ ⊤ := fun h => by
  have h1 : (p : ℚ_[p])⁻¹ ∈ PadicInt.subring p := by
    rw [← plus_eq_padicInt p P, h]
    exact Subring.mem_top _
  rw [PadicInt.mem_subring_iff, norm_inv, Padic.norm_p, inv_inv] at h1
  exact absurd h1 (not_le.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt))

/-- Non-instance: `ℚ_p` with the discrete topology is a Huber ring with ring of integral elements
`ℚ_p`, but it is not an affinoid `ℚ_p`-algebra for any `R⁺`, because `ℚ_p → ℚ_p` is not continuous
into the discrete topology: it is not a Tate `ℚ_p`-algebra. -/
theorem isEmpty_affinoidAlgebra_discrete :
    Nonempty (@HuberPair ℚ_[p] _ ⊥) ∧ IsEmpty (@AffinoidAlgebra ℚ_[p] _ _ ℚ_[p] _ ⊥ _ _) := by
  refine ⟨@HuberRingSanity.nonempty_huberPair_of_discreteTopology ℚ_[p] _ ⊥
    (@DiscreteTopology.mk ℚ_[p] ⊥ rfl), ⟨fun P => ?_⟩⟩
  have hc : @Continuous ℚ_[p] ℚ_[p] _ ⊥ id :=
    @AffinoidAlgebra.continuous_algebraMap ℚ_[p] _ _ ℚ_[p] _ ⊥ _ _ P
  have ho : IsOpen ({0} : Set ℚ_[p]) := continuous_def.1 hc {0} trivial
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  obtain ⟨n, hn⟩ := (ht.eventually (ho.mem_nhds rfl)).exists
  exact pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero) hn

end PadicAffinoid

end AffinoidAlgebraSanity
