import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredBracketKink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyGaussSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket

/-!
# The divisors of the surgery invariants

The Kirby coloured bracket of a curl is a quadratic Gauss sum, so at every admissible root of
unity neither of the divisors of `θ_p` vanishes.
-/

noncomputable section

namespace Canon.LinkDiagram

open LaurentPolynomial

/-- The bracket of the positive curl in the colour `i`. -/
theorem coloredBracket_curl (i : ℕ) :
    (curl.coloredBracket fun _ => (i : ℤ)) =
      C ((i : ℤ).negOnePow : ℤ) * T ((i : ℤ) * i + 2 * i) * unknotColourValue i := by
  have hknot : curl.IsKnotDiagram := show curl.numComponents = 1 by decide +kernel
  have he : curl.IsErasure {(0 : Fin 1)} (circles 1).toUnorientedDiagram fun x => x.elim0 :=
    ⟨fun x => x.elim0, fun c => ⟨fun ⟨x, _⟩ => x.elim0,
      fun h => absurd (Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) c 0)) h⟩,
      fun x => x.1.elim0, by decide +kernel⟩
  rw [coloredBracket_eq_of_isKink hknot
      (show curl.IsKink (0 : Fin 1) 0 by show _ = _; decide +kernel) he,
    show curl.sign (0 : Fin 1) = 1 by decide +kernel, one_mul, coloredBracket_circle,
    unknotColourValue, ← Polynomial.Chebyshev.map_S (LaurentPolynomial.C (R := ℤ)),
    Polynomial.eval_map]

/-- The Kirby coloured bracket of the positive curl. -/
theorem kirbyBracket_curl (N : ℕ) : curl.kirbyBracket N = ∑ i ∈ Finset.range N,
    C ((i : ℤ).negOnePow : ℤ) * T ((i : ℤ) * i + 2 * i) * unknotColourValue i ^ 2 := by
  have := curl_subsingleton
  let _ : Unique curl.Component :=
    uniqueOfSubsingleton (curl.componentAt (⟨0, by decide⟩, true))
  rw [kirbyBracket, ← (Equiv.funUnique curl.Component (Fin N)).symm.sum_comp,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [coloredBracket_curl]
  ring

/-- The positive curl's divisor is a quadratic Gauss sum. -/
theorem bracketEval_kirbyBracket_curl (a : ℂˣ) (N : ℕ) :
    bracketEval a (curl.kirbyBracket N) = ∑ i ∈ Finset.range N,
      (-(a : ℂ)) ^ (i ^ 2 + 2 * i) * qInt (a ^ 2) ((i : ℤ) + 1) ^ 2 := by
  rw [kirbyBracket_curl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hq : bracketEval a (bracketQInt ((i : ℤ) + 1)) = qInt (a ^ 2) ((i : ℤ) + 1) := by
    rw [bracketQInt, map_qInt]
    congr 1
    ext
    simp [bracketEval]
  rw [map_mul, map_mul, map_pow, unknotColourValue_eq, map_mul, map_pow, map_neg, map_one, hq,
    bracketEval_T, show bracketEval a (C ((i : ℤ).negOnePow : ℤ)) = (((i : ℤ).negOnePow : ℤ) : ℂ)
      from LaurentPolynomial.eval₂_C _ _ _, Int.coe_negOnePow_natCast,
    show (i : ℤ) * i + 2 * i = ((i ^ 2 + 2 * i : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    neg_pow (a : ℂ)]
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow, one_mul,
    show (-1 : ℂ) ^ (i ^ 2 + 2 * i) = (-1) ^ i from neg_one_pow_congr (by simp [parity_simps])]

/-- At a primitive `2p`-th root of unity, `p ≥ 3`, the Kirby coloured bracket of neither curl
vanishes. -/
theorem bracketEval_kirbyBracket_curl_ne_zero {p : ℕ} {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) :
    bracketEval a (curl.kirbyBracket ((p - 1) / 2)) ≠ 0 ∧
      bracketEval a (curl.mirror.kirbyBracket ((p - 1) / 2)) ≠ 0 := by
  refine ⟨by rw [bracketEval_kirbyBracket_curl]; exact kirbyGaussSum_ne_zero ha hp, ?_⟩
  rw [kirbyBracket_mirror, bracketEval_invert, bracketEval_kirbyBracket_curl]
  exact kirbyGaussSum_ne_zero (by simpa using ha.inv) hp

/-- If `z` is a primitive `4r`-th root of unity, so is `-z`. -/
theorem isPrimitiveRoot_neg {r : ℕ} {z : ℂˣ} (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : 1 ≤ r) :
    IsPrimitiveRoot ((-z : ℂˣ) : ℂ) (2 * (2 * r)) := by
  have h2 : (z : ℂ) ^ (2 * r) = -1 :=
    (hz.pow (by omega) (show 4 * r = 2 * r * 2 by ring)).eq_neg_one_of_two_right
  rw [← mul_assoc, show 2 * 2 * r = 4 * r by ring, Units.val_neg,
    show -(z : ℂ) = (z : ℂ) ^ (2 * r + 1) by rw [pow_succ, h2]; ring]
  exact hz.pow_of_coprime _ (Nat.Coprime.symm (Nat.coprime_iff_gcd_eq_one.2 (by
    rw [show 4 * r = 2 * (2 * r) by ring]
    exact Nat.Coprime.mul_left (by simp) (by simp))))

/-- At a primitive `4r`-th root `z`, `r ≥ 2`, neither divisor of `τ_ζ` vanishes. -/
theorem bracketEval_kirbyJones_curl_ne_zero {r : ℕ} {z : ℂˣ}
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : 2 ≤ r) :
    bracketEval z (curl.kirbyJones r) ≠ 0 ∧ bracketEval z (curl.mirror.kirbyJones r) ≠ 0 := by
  have hK' := KnotExample.curlMirror_isProjectionOf_curlKnot
  have hK := hK'.mirror
  rw [mirror_mirror] at hK
  have hneg := isPrimitiveRoot_neg hz (by omega)
  rw [hK.bracketEval_kirbyJones, hK'.bracketEval_kirbyJones,
    show r - 1 = (2 * r - 1) / 2 by omega]
  exact bracketEval_kirbyBracket_curl_ne_zero hneg (by omega)

end Canon.LinkDiagram
