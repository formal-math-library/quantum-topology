import Mathlib.FieldTheory.RatFunc.AsPolynomial

noncomputable section

namespace QuantumGroup

open Polynomial IsDedekindDomain

variable (k : Type*) [Field k]

/-- The ring `A` of a crystal base: the subring of `k(q) = RatFunc k` of rational functions
without pole at `q = 0`, that is, of `q`-adic valuation at most `1` (the ring of integers of the
valuation of `RatFunc k` at the prime `(q)` of `k[q]`). The source has `k = ℚ`; here `k` is any
field, and the printed ring is `crystalBaseRing ℚ`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
def crystalBaseRing : Subring (RatFunc k) :=
  ((idealX k).valuation (RatFunc k)).integer

variable {k}

/-- Membership in `A`: the `q`-adic valuation is at most `1`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem mem_crystalBaseRing_iff (f : RatFunc k) :
    f ∈ crystalBaseRing k ↔ (idealX k).valuation (RatFunc k) f ≤ 1 :=
  Iff.rfl

/-- A quotient `p / r` of polynomials with `r(0) ≠ 0` (no pole at `q = 0`) lies in `A`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem div_mem_crystalBaseRing (p r : k[X]) (hr : r.eval 0 ≠ 0) :
    algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) r ∈ crystalBaseRing k := by
  rw [mem_crystalBaseRing_iff, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]
  have hr1 : (idealX k).intValuation r = 1 := by
    rw [HeightOneSpectrum.intValuation_eq_one_iff, idealX_span,
      Ideal.mem_span_singleton, X_dvd_iff, coeff_zero_eq_eval_zero]
    exact hr
  rw [hr1, div_one]
  exact (idealX k).intValuation_le_one p

/-- Every element of `A` is a quotient `p / r` of polynomials with `r(0) ≠ 0`: with
`div_mem_crystalBaseRing`, `A` is exactly the set of rational functions without pole at `q = 0`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem exists_div_of_mem_crystalBaseRing {f : RatFunc k} (hf : f ∈ crystalBaseRing k) :
    ∃ p r : k[X], r.eval 0 ≠ 0 ∧
      f = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) r := by
  refine ⟨f.num, f.denom, ?_, (RatFunc.num_div_denom f).symm⟩
  intro h0
  have hXd : X ∣ f.denom := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact h0
  have hXn : ¬ X ∣ f.num := fun hXn =>
    not_isUnit_X ((RatFunc.isCoprime_num_denom f).isUnit_of_dvd' hXn hXd)
  rw [mem_crystalBaseRing_iff, ← RatFunc.num_div_denom f, map_div₀,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap] at hf
  have hn : (idealX k).intValuation f.num = 1 := by
    rw [HeightOneSpectrum.intValuation_eq_one_iff, idealX_span, Ideal.mem_span_singleton]
    exact hXn
  have hd : (idealX k).intValuation f.denom < 1 := by
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem, idealX_span, Ideal.mem_span_singleton]
    exact hXd
  have hd0 : (idealX k).intValuation f.denom ≠ 0 :=
    (idealX k).intValuation_ne_zero _ (RatFunc.denom_ne_zero f)
  rw [hn] at hf
  have h1 : 1 ≤ (idealX k).intValuation f.denom := by
    have := mul_le_mul_left hf ((idealX k).intValuation f.denom)
    rwa [div_mul_cancel₀ _ hd0, one_mul] at this
  exact absurd hd (not_lt.mpr h1)

/-- `A` is the set of rational functions without pole at `q = 0`: `f ∈ A` if and only if
`f = p / r` for polynomials `p`, `r` with `r(0) ≠ 0`.
See more: Kashiwara, Saito, *Geometric construction of crystal bases*, §2.2, pdf p. 4.
Catalogue: qt-def-crystal-base-ring-a. -/
theorem mem_crystalBaseRing_iff_exists_div (f : RatFunc k) :
    f ∈ crystalBaseRing k ↔ ∃ p r : k[X], r.eval 0 ≠ 0 ∧
      f = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) r := by
  refine ⟨exists_div_of_mem_crystalBaseRing, ?_⟩
  rintro ⟨p, r, hr, rfl⟩
  exact div_mem_crystalBaseRing p r hr

end QuantumGroup
