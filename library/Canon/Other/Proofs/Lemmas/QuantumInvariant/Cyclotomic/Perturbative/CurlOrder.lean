import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.PrimeOrder
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyKappa

/-!
# The order at `ω - 1` of the divisors of `τ_ζ`

Let `r` be an odd prime and `z = ι ω` with `ι² = -1` and `ω` a primitive `r`-th root of unity.
The quadratic Gauss sums over `2 r` residues at `z` and `z⁻¹` are multiples of
`(ω - 1) ^ ((r - 1) / 2)` by the estimate on sums over residues, and their product is `2 r`. So
the Kirby coloured curls at `z` divide `2 (ω - 1) ^ ((r - 3) / 2)` among algebraic integers.

## Main results

* `Canon.Perturbative.exists_bracketEval_kirbyJones_curls_mul_eq`
-/

noncomputable section

open Finset LaurentPolynomial Canon.KnotPolynomial

namespace Canon.Perturbative

variable {r : ℕ} {ω ι z : ℂˣ}

/-- A sum of `ω ^ ((2 j + c) ^ 2)` over a period is a multiple of `(ω - 1) ^ ((r - 1) / 2)`. -/
theorem exists_sum_zpow_sq_eq_sub_one_pow_mul (hr : r.Prime) (hω : IsPrimitiveRoot (ω : ℂ) r)
    (c : ℤ) : ∃ w : ℂ, IsIntegral ℤ w ∧
      ∑ j ∈ range r, (ω : ℂ) ^ ((2 * (j : ℤ) + c) ^ 2) = ((ω : ℂ) - 1) ^ ((r - 1) / 2) * w := by
  have hlin : DegreeLT 2 fun v : Fin 1 → ℤ => ((2 * v 0 + c : ℤ) : ℚ) := by
    convert ((degreeLT_two_addMonoidHom
      ((Int.castAddHom ℚ).comp (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0))).const_mul 2).add
        ((degreeLT_one_const (c : ℚ)).mono one_le_two) using 1
    funext v
    simp
  have hquad : DegreeLT 3 fun v : Fin 1 → ℤ => (((2 * v 0 + c) ^ 2 : ℤ) : ℚ) := by
    convert hlin.pow 2 using 1
    funext v
    simp
  obtain ⟨w, hw, e⟩ := exists_sum_bracketEval_eq_sub_one_pow_mul (k := (r - 1) / 2) hr hω
    (G := fun t : Fin 1 → ℕ => T ((2 * (t 0 : ℤ) + c) ^ 2)) (hasExcess_rescale_exp hquad)
    (fun n => by rw [expSubst_T]; simp [expUnit]) (by
      have := hr.one_le
      omega)
  refine ⟨w, hw, e.symm.trans (sum_bij' (fun t _ => t 0) (fun j _ _ => j) ?_ ?_ ?_ ?_ ?_) |>.symm⟩
  · exact fun t ht => Fintype.mem_piFinset.1 ht 0
  · exact fun j hj => Fintype.mem_piFinset.2 fun _ => hj
  · exact fun t _ => funext fun i => congrArg t (Subsingleton.elim 0 i)
  · exact fun j _ => rfl
  · exact fun t _ => bracketEval_T ω _

/-- The Gauss sum over `2 r` residues at `ι ω` is a multiple of `(ω - 1) ^ ((r - 1) / 2)`. -/
theorem exists_gaussPeriodSum_eq_sub_one_pow_mul (hr : r.Prime)
    (hω : IsPrimitiveRoot (ω : ℂ) r) (hι : (ι : ℂ) ^ 2 = -1) :
    ∃ w : ℂ, IsIntegral ℤ w ∧
      gaussPeriodSum (ι * ω) (2 * r) = ((ω : ℂ) - 1) ^ ((r - 1) / 2) * w := by
  obtain ⟨w₀, hw₀, e₀⟩ := exists_sum_zpow_sq_eq_sub_one_pow_mul hr hω 0
  obtain ⟨w₁, hw₁, e₁⟩ := exists_sum_zpow_sq_eq_sub_one_pow_mul hr hω 1
  have hι4 : (ι : ℂ) ^ (4 : ℤ) = 1 := by
    rw [zpow_ofNat, pow_mul (ι : ℂ) 2 2, hι]
    norm_num
  have hιint : IsIntegral ℤ (ι : ℂ) :=
    IsIntegral.of_pow zero_lt_two (by rw [hι]; exact isIntegral_one.neg)
  have hsplit : ∀ (f : ℕ → ℂ) (n : ℕ),
      ∑ k ∈ range (2 * n), f k = ∑ j ∈ range n, f (2 * j) + ∑ j ∈ range n, f (2 * j + 1) := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
      ring
  refine ⟨w₀ + (ι : ℂ) * w₁, hw₀.add (hιint.mul hw₁), ?_⟩
  rw [gaussPeriodSum, hsplit, mul_add, ← e₀, mul_left_comm, ← e₁, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)
  · push_cast
    rw [mul_zpow, add_zero, show (2 * (j : ℤ)) ^ 2 = 4 * (j : ℤ) ^ 2 by ring,
      zpow_mul (ι : ℂ), hι4, one_zpow, one_mul]
  · push_cast
    rw [mul_zpow]
    congr 1
    rw [show (2 * (j : ℤ) + 1) ^ 2 = 4 * ((j : ℤ) ^ 2 + j) + 1 by ring,
      zpow_add_one₀ ι.ne_zero, zpow_mul, hι4, one_zpow, one_mul]

/-- The Kirby coloured positive curl at `z` times `z (z⁴ - 1)` is minus a Gauss sum. -/
theorem bracketEval_kirbyJones_curl_mul (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) (hr : 2 ≤ r) :
    bracketEval z (LinkDiagram.curl.kirbyJones r) * ((z : ℂ) * ((z : ℂ) ^ 4 - 1)) =
      -gaussPeriodSum z (2 * r) := by
  have hK := KnotExample.curlMirror_isProjectionOf_curlKnot.mirror
  rw [LinkDiagram.mirror_mirror] at hK
  have ha := LinkDiagram.isPrimitiveRoot_neg hz (by omega)
  have h := two_mul_sum_kinkTerm ha (by omega)
  rw [sum_kinkTerm ha (by omega), neg_neg, show (2 * r - 1) / 2 = r - 1 by omega] at h
  rw [hK.bracketEval_kirbyJones, LinkDiagram.bracketEval_kirbyBracket_curl]
  simp only [kinkTerm_colour, ← mul_sum] at h
  simp only [Units.val_neg, neg_neg] at h ⊢
  set S := ∑ i ∈ range (r - 1), (z : ℂ) ^ (i ^ 2 + 2 * i) * qInt ((-z) ^ 2) ((i : ℤ) + 1) ^ 2
  have h4 : (z : ℂ) ^ 4 - 1 ≠ 0 :=
    sub_ne_zero.2 (hz.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  rw [neg_sq, zpow_neg, zpow_ofNat, show (-(z : ℂ)) ^ 4 = (z : ℂ) ^ 4 by ring] at h
  refine mul_right_cancel₀ h4 ?_
  have h0 : (z : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ z.ne_zero
  field_simp at h
  linear_combination h

/-- At `ι ω` the Kirby coloured positive curl divides `2 (ω - 1) ^ ((r - 3) / 2)`. -/
theorem exists_bracketEval_kirbyJones_curl_mul_eq (hr : r.Prime) (hr2 : r ≠ 2)
    (hω : IsPrimitiveRoot (ω : ℂ) r) (hι : (ι : ℂ) ^ 2 = -1)
    (hz : IsPrimitiveRoot ((ι * ω : ℂˣ) : ℂ) (4 * r)) :
    ∃ w : ℂ, IsIntegral ℤ w ∧ bracketEval (ι * ω) (LinkDiagram.curl.kirbyJones r) * w =
      2 * ((ω : ℂ) - 1) ^ ((r - 3) / 2) := by
  obtain ⟨h, rfl⟩ := hr.odd_of_ne_two hr2
  have hh : 1 ≤ h := by have := hr.two_le; omega
  obtain ⟨u, hu⟩ := exists_units_natCast_eq_sub_one_pow hr hω
  obtain ⟨w', hw', e'⟩ := exists_gaussPeriodSum_eq_sub_one_pow_mul hr
    (ω := ω⁻¹) (ι := ι⁻¹) (by simpa using hω.inv) (by simp [hι, inv_neg])
  have hG := gaussPeriodSum_mul_inv (LinkDiagram.isPrimitiveRoot_neg hz (by omega)) (by omega)
  have hC := bracketEval_kirbyJones_curl_mul hz (by omega)
  rw [neg_neg, mul_inv_rev, mul_comm ω⁻¹, e'] at hG
  set π : ℂ := (ω : ℂ) - 1 with hπ
  set S := bracketEval (ι * ω) (LinkDiagram.curl.kirbyJones (2 * h + 1))
  set G := gaussPeriodSum (ι * ω) (2 * (2 * h + 1))
  have hι4 : (ι : ℂ) ^ 4 = 1 := by rw [pow_mul (ι : ℂ) 2 2, hι]; norm_num
  have hωi := hω.isIntegral hr.pos
  have hωi' : IsIntegral ℤ ((ω⁻¹ : ℂˣ) : ℂ) := by simpa using hω.inv.isIntegral hr.pos
  have hinv : ((ω⁻¹ : ℂˣ) : ℂ) - 1 = -((ω⁻¹ : ℂˣ) : ℂ) * π := by
    rw [hπ, mul_sub, mul_one, neg_mul, Units.inv_mul]
    ring
  refine ⟨-(((ι * ω : ℂˣ) : ℂ) * (∑ i ∈ range 4, (ω : ℂ) ^ i) *
    ((-((ω⁻¹ : ℂˣ) : ℂ)) ^ h * w') * ((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ)),
    (((((hz.isIntegral (by omega)).mul (IsIntegral.sum _ fun i _ => hωi.pow i)).mul
      ((hωi'.neg.pow h).mul hw')).mul ((u⁻¹ : _ˣ) : integralClosure ℤ ℂ).2).neg), ?_⟩
  rw [show (2 * h + 1 - 3) / 2 = h - 1 by omega]
  rw [show (2 * h + 1 - 1) / 2 = h by omega, hinv, mul_pow] at hG
  rw [show (2 * h + 1 - 1) = 2 * h by omega] at hu
  push_cast at hC hG hu ⊢
  rw [mul_pow, hι4, one_mul] at hC
  have hgeom := geom_sum_mul (ω : ℂ) 4
  have hπ0 : π ≠ 0 := sub_ne_zero.2 (hω.ne_one (by omega))
  have huv : ((u : integralClosure ℤ ℂ) : ℂ) *
      (((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ) : ℂ) = 1 := by
    exact_mod_cast congrArg Subtype.val u.mul_inv
  refine mul_left_cancel₀ (pow_ne_zero (h + 1) hπ0) ?_
  have e : π ^ (h + 1) * π ^ (h - 1) = π ^ (2 * h) := by rw [← pow_add]; congr 1; omega
  rw [mul_left_comm (π ^ (h + 1)) 2, e, pow_succ]
  linear_combination (-(π ^ h * (-((ω : ℂ))⁻¹) ^ h * w' *
      (((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ) : ℂ))) * hC +
    (((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ) : ℂ) * hG +
    2 * (((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ) : ℂ) * hu +
    2 * π ^ (2 * h) * huv +
    (-(S * (ι : ℂ) * (ω : ℂ) * (-((ω : ℂ))⁻¹) ^ h * π ^ h * w' *
      (((u⁻¹ : (integralClosure ℤ ℂ)ˣ) : integralClosure ℤ ℂ) : ℂ))) * hgeom

/-- At `ι ω` either Kirby coloured curl divides `2 (ω - 1) ^ ((r - 3) / 2)`. -/
theorem exists_bracketEval_kirbyJones_curls_mul_eq (hr : r.Prime) (hr2 : r ≠ 2)
    (hω : IsPrimitiveRoot (ω : ℂ) r) (hι : (ι : ℂ) ^ 2 = -1)
    (hz : IsPrimitiveRoot ((ι * ω : ℂˣ) : ℂ) (4 * r)) :
    (∃ w : ℂ, IsIntegral ℤ w ∧ bracketEval (ι * ω) (LinkDiagram.curl.kirbyJones r) * w =
      2 * ((ω : ℂ) - 1) ^ ((r - 3) / 2)) ∧
    ∃ w : ℂ, IsIntegral ℤ w ∧ bracketEval (ι * ω) (LinkDiagram.curl.mirror.kirbyJones r) * w =
      2 * ((ω : ℂ) - 1) ^ ((r - 3) / 2) := by
  refine ⟨exists_bracketEval_kirbyJones_curl_mul_eq hr hr2 hω hι hz, ?_⟩
  obtain ⟨w, hw, e⟩ := exists_bracketEval_kirbyJones_curl_mul_eq hr hr2 (ω := ω⁻¹) (ι := ι⁻¹)
    (by simpa using hω.inv) (by simp [hι, inv_neg])
    (by simpa [mul_comm] using hz.inv)
  have hinv : bracketEval (ι * ω) (LinkDiagram.curl.mirror.kirbyJones r) =
      bracketEval (ι⁻¹ * ω⁻¹) (LinkDiagram.curl.kirbyJones r) := by
    rw [← mul_inv, (LinkDiagram.bracketEval_kirbyJones_curls r _).1,
      (LinkDiagram.bracketEval_kirbyJones_curls r _).2]
    simp only [inv_pow, qNat_inv, Units.val_inv_eq_inv_val, inv_zpow']
  refine ⟨(-(ω : ℂ)) ^ ((r - 3) / 2) * w, ((hω.isIntegral hr.pos).neg.pow _).mul hw, ?_⟩
  rw [hinv, mul_left_comm, e, ← mul_assoc, mul_comm _ (2 : ℂ), mul_assoc, ← mul_pow,
    Units.val_inv_eq_inv_val]
  congr 2
  field_simp [ω.ne_zero]
  ring

end Canon.Perturbative

end
