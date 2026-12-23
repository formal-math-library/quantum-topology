import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyDivisors
import Canon.Other.Proofs.QuantumInvariant.WRT.Pair

/-!
# The constants of the invariants of pairs

For `p ≥ 3` and a primitive `2p`-th root of unity `a` the normalisations `η` and `κ` of the
invariants of pairs are non-zero: `κ` is a multiple of a quadratic Gauss sum, over all colours for
even `p` and over the even ones, which have the same sum, for odd `p`.
-/

noncomputable section

open Finset

namespace Canon

variable {p : ℕ} {a : ℂˣ}

/-- The kink term of the colour `n` as a multiple of the summand of the Kirby bracket. -/
theorem kinkTerm_colour (a : ℂˣ) (n : ℕ) :
    kinkTerm a ((n : ℤ) + 1) = -(a : ℂ) * ((a : ℂ) ^ 2 - (((a : ℂ) ^ 2))⁻¹) ^ 2 *
      ((-(a : ℂ)) ^ (n ^ 2 + 2 * n) * qInt (a ^ 2) ((n : ℤ) + 1) ^ 2) := by
  have h := sub_mul_qNat (a ^ 2) (n + 1)
  have hq : qInt (a ^ 2) ((n : ℤ) + 1) = qNat (a ^ 2) (n + 1) := by
    rw [qInt, if_pos (by omega)]; congr 1
  push_cast at h
  rw [hq, kinkTerm, show (((n : ℤ) + 1)) ^ 2 = ((n ^ 2 + 2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, show 2 * ((n : ℤ) + 1) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, pow_mul, ← inv_pow, ← h, pow_succ]
  ring

/-- A sum over `0, …, 2N` split by parity. -/
theorem sum_range_two_mul_add_one (f : ℕ → ℂ) (N : ℕ) :
    ∑ j ∈ range (2 * N + 1), f j =
      f 0 + ∑ i ∈ range N, (f (2 * i + 1) + f (2 * i + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ _ N]
    ring

/-- For odd `p` the odd kink terms and the first half of all of them have the same sum. -/
theorem sum_kinkTerm_odd (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) (hodd : Odd p) :
    ∑ i ∈ range ((p - 1) / 2), kinkTerm a ((2 * i : ℕ) + 1) =
      ∑ i ∈ range ((p - 1) / 2), kinkTerm a ((i : ℤ) + 1) := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  rw [two_mul_sum_kinkTerm ha hp]
  obtain ⟨N, rfl⟩ := hodd
  have hrefl : ∀ i ∈ range N, kinkTerm a ((2 * (N - 1 - i) + 2 : ℕ) : ℤ) =
      kinkTerm a ((2 * i : ℕ) + 1) := fun i hi => by
    rw [Finset.mem_range] at hi
    rw [← kinkTerm_neg ((2 * i : ℕ) + 1 : ℤ),
      ← periodic_kinkTerm ha (by omega) (-(((2 * i : ℕ) : ℤ) + 1))]
    congr 1
    omega
  rw [sum_range_two_mul_add_one (fun j => kinkTerm a j), Finset.sum_add_distrib,
    show ((2 * N + 1) - 1) / 2 = N by omega, ← Finset.sum_range_reflect
      (fun i => kinkTerm a ((2 * i + 2 : ℕ) : ℤ)) N, Finset.sum_congr rfl hrefl]
  simp [kinkTerm]
  ring

namespace LinkDiagram

/-- The evaluated bracket of the positive curl in the colour `n`, times that of the unknot. -/
theorem bracketEval_curl_colour (a : ℂˣ) (n : ℕ) :
    bracketEval a (unknotColourValue n * curl.coloredBracket fun _ => (n : ℤ)) =
      (-(a : ℂ)) ^ (n ^ 2 + 2 * n) * qInt (a ^ 2) ((n : ℤ) + 1) ^ 2 := by
  have h := bracketEval_kirbyBracket_curl a (n + 1)
  rw [kirbyBracket_curl, Finset.sum_range_succ, map_add, ← kirbyBracket_curl,
    bracketEval_kirbyBracket_curl, Finset.sum_range_succ, add_right_inj] at h
  rw [← h, coloredBracket_curl]
  congr 1
  ring

/-- The bracket of the positive curl with its component coloured by the Kirby colour at `p`. -/
theorem bracketEval_pairBracket_curl (p : ℕ) (a : ℂˣ) :
    bracketEval a (curl.pairBracket p Finset.univ) = ∑ i ∈ range ((p - 1) / 2),
      (-(a : ℂ)) ^ (bhmvColour p i ^ 2 + 2 * bhmvColour p i) *
        qInt (a ^ 2) ((bhmvColour p i : ℤ) + 1) ^ 2 := by
  have := curl_subsingleton
  let _ : Unique curl.Component :=
    uniqueOfSubsingleton (curl.componentAt (⟨0, by decide⟩, true))
  let e : (Finset.univ : Finset curl.Component) ≃ curl.Component :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  rw [pairBracket, ← ((Equiv.arrowCongr e (Equiv.refl _)).trans
      (Equiv.funUnique curl.Component (Fin ((p - 1) / 2)))).symm.sum_comp, map_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← bracketEval_curl_colour]
  simp [e, Subsingleton.elim _ (default : curl.Component)]

/-- The constant `η` is non-zero. -/
theorem eta_ne_zero (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) : so3Eta p a ≠ 0 :=
  div_ne_zero (sq_sub_inv_sq_ne_zero ha hp)
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (by omega : 0 < p)))))

/-- The constant `κ` as a multiple of a quadratic Gauss sum. -/
theorem bhmvKappa_eq (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) :
    bhmvKappa p a =
      (a : ℂ) ^ (-3 : ℤ) * gaussPeriodSum (-a) p / (Complex.I * Real.sqrt p) := by
  set w : ℂ := (a : ℂ) ^ 2 - ((a : ℂ) ^ 2)⁻¹ with hw
  have hw0 : w ≠ 0 := sq_sub_inv_sq_ne_zero ha hp
  have hsum : -(a : ℂ) * w ^ 2 * bracketEval a (curl.pairBracket p Finset.univ) =
      ((a : ℂ) ^ (-4 : ℤ) - 1) * gaussPeriodSum (-a) p := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
    rw [← mul_assoc 2 (_ - 1) _, ← sum_kinkTerm ha (by omega), ← two_mul_sum_kinkTerm ha hp,
      bracketEval_pairBracket_curl, Finset.mul_sum,
      Finset.sum_congr rfl fun i _ => (kinkTerm_colour a (bhmvColour p i)).symm]
    rcases Nat.even_or_odd p with he | ho
    · simp [bhmvColour, he]
    · rw [← sum_kinkTerm_odd ha hp ho]
      simp [bhmvColour, Nat.not_even_iff_odd.2 ho]
  have h4 : ((a : ℂ) ^ (-4 : ℤ) - 1) * w = -(a : ℂ) * w ^ 2 * (a : ℂ) ^ (-3 : ℤ) := by
    rw [hw, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    field_simp
    ring
  rw [bhmvKappa, so3Eta, ← hw, div_mul_eq_mul_div]
  congr 1
  refine mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 a.ne_zero) (pow_ne_zero 2 hw0)) ?_
  linear_combination w * hsum + gaussPeriodSum (-a) p * h4

/-- The constant `κ` is non-zero. -/
theorem bhmvKappa_ne_zero (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) (hp : 3 ≤ p) :
    bhmvKappa p a ≠ 0 := by
  rw [bhmvKappa_eq ha hp]
  exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ a.ne_zero) (gaussPeriodSum_ne_zero ha (by omega)))
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (by omega : 0 < p)))))

end LinkDiagram

end Canon
