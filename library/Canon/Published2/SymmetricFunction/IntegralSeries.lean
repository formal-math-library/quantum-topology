import Canon.Published2.SymmetricFunction.IntegralForm
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Symmetric series with coefficients in a subring

The completion of the ring of symmetric functions consists of the series in the power sums.  Those
with coefficients in a subring are the limits of symmetric functions with coefficients in this
subring.

## Main definitions

* `Published2.SymmetricFunction.integralSeries O`: the symmetric series with coefficients in `O`.
-/

noncomputable section

namespace Published2.SymmetricFunction

variable {ι K : Type*} [CommRing K] [Algebra ℚ K]

/-- The ring of *symmetric series with coefficients in `O`* of the variables of the families `xⁱ`,
the completion of the ring of symmetric functions with coefficients in `O`: the series in the power
sums that agree on every finite set of monomials with a symmetric function with coefficients in `O`.
For finitely many families they are the infinite sums `∑ c_A ∏ s_(A i)(xⁱ)` with coefficients `c_A`
in `O`.

See more: liu-peng-proof-labastida-marino p.2
See more: standard textbooks
Convention: the variable with the index `(i, m)` stands for the power sum `p_(m+1)(xⁱ)`. -/
def integralSeries (O : Subring K) : Subring (MvPowerSeries (ι × ℕ) K) where
  carrier := {G | ∀ s : Finset (ι × ℕ →₀ ℕ), ∃ F ∈ integralForm O,
    ∀ n ∈ s, F.coeff n = MvPowerSeries.coeff n G}
  zero_mem' _ := ⟨0, zero_mem _, fun _ _ => by simp⟩
  one_mem' _ := ⟨1, one_mem _, fun n _ => by rw [← MvPolynomial.coe_one, MvPolynomial.coeff_coe]⟩
  add_mem' {G H} hG hH s := by
    obtain ⟨F, hF, h⟩ := hG s
    obtain ⟨E, hE, h'⟩ := hH s
    exact ⟨F + E, add_mem hF hE, fun n hn => by simp [h n hn, h' n hn]⟩
  neg_mem' {G} hG s := by
    obtain ⟨F, hF, h⟩ := hG s
    exact ⟨-F, neg_mem hF, fun n hn => by rw [MvPolynomial.coeff_neg, h n hn, map_neg]⟩
  mul_mem' {G H} hG hH s := by
    classical
    set t := s.biUnion fun n => (Finset.antidiagonal n).image Prod.fst ∪
      (Finset.antidiagonal n).image Prod.snd
    obtain ⟨F, hF, h⟩ := hG t
    obtain ⟨E, hE, h'⟩ := hH t
    refine ⟨F * E, mul_mem hF hE, fun n hn => ?_⟩
    rw [MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [h x.1, h' x.2]
    · exact Finset.mem_biUnion.2
        ⟨n, hn, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
    · exact Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩

end Published2.SymmetricFunction
