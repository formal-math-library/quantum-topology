import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.RootOfUnity
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.Series

/-!
# From the expansion of a reduced sum to that of the values

The values of a knot are a power of `q = exp (2π i / N)` times a reduced sum or its complex
conjugate.  So an expansion of the sum at the rate `V` is one of the values at the rate `V` or
`conj V`.

## Main results

* `VolumeConjecture.Expansion.HasExpansion.exists_root_zpow_mul`
* `VolumeConjecture.Expansion.HasExpansion.exists_root_zpow_mul_conj`
-/

noncomputable section

open Filter Asymptotics Finset Complex
open Canon.QuantumDilog (root)
open scoped Real ComplexConjugate

namespace VolumeConjecture.Expansion

variable {s : ℕ → ℂ} {V : ℂ} {a : ℕ → ℂ}

/-- A power of `q` times the sum has an expansion at the same rate. -/
theorem HasExpansion.exists_root_zpow_mul
    (h : HasExpansion (fun N : ℕ => s N / (exp (N * V) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a)
    (h0 : a 0 ≠ 0) (c : ℤ) :
    ∃ (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ ∀ d : ℕ,
      (fun N : ℕ => root N ^ c * s N / (exp (N * V) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
          (1 + ∑ i ∈ Icc 1 d, κ i * (2 * π * I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  obtain ⟨p, hp0, hp⟩ := exists_hasExpansion_comp_inv
    (G := fun w => exp (c * (2 * π * I) * w)) (by fun_prop)
  have he : HasExpansion (fun N : ℕ => root N ^ c * s N /
      (exp (N * V) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) _ :=
    (hp.mul h).congr' (Eventually.of_forall fun N => by
      simp only [Canon.QuantumDilog.root, ← exp_int_mul, div_eq_mul_inv]
      ring_nf)
  obtain ⟨w, κ, hw, hexp⟩ := he.exists_kashaevForms (by simp [hp0, h0])
  exact ⟨w, κ, hw, fun d => (hexp d).1⟩

/-- A power of `q` times the conjugate of the sum has an expansion at the conjugate rate. -/
theorem HasExpansion.exists_root_zpow_mul_conj
    (h : HasExpansion (fun N : ℕ => s N / (exp (N * V) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) a)
    (h0 : a 0 ≠ 0) (c : ℤ) :
    ∃ (w : ℂ) (κ : ℕ → ℂ), w ≠ 0 ∧ ∀ d : ℕ,
      (fun N : ℕ => root N ^ c * conj (s N) /
          (exp (N * conj V) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * w) -
          (1 + ∑ i ∈ Icc 1 d, κ i * (2 * π * I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹ := by
  have h' : HasExpansion (fun N : ℕ => conj (s N) /
      (exp (N * conj V) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) _ :=
    h.conjugate.congr' (Eventually.of_forall fun N => by
      show conj (s N / (exp (N * V) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ))) = _
      rw [map_div₀, map_mul, ← exp_conj, map_mul, map_natCast, conj_ofReal])
  exact h'.exists_root_zpow_mul (by simp [h0]) c

end VolumeConjecture.Expansion

end
