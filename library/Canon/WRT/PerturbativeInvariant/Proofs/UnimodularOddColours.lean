/-
The invariant at odd levels of algebraically split links with framings one or minus one.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.ColourSum
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.OddColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket

/-!
# Unimodular split links at odd levels

At a primitive `4r`-th root of unity, `r` odd, the colours `i` and `r - 2 - i` have the same
weight in the cyclotomic expansion up to one factor that depends on the framing alone. So for an
algebraically split link with framings `±1` the ratio over all colours, the invariant `τ_r`, is
the ratio over the colours of odd dimension.

## Main results

* `Canon.cyclotomicBasis_reflect`: the symmetry of the basis.
* `Canon.LinkDiagram.wrtValue_eq_oddColourValue`: the equality of the two ratios.
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon

variable {r : ℕ} {z : ℂˣ} (hz : IsPrimitiveRoot (z : ℂ) (4 * r))

include hz in
/-- The square of the variable has the power `r` equal to `-1`. -/
theorem sq_pow_eq_neg_one (hr : 0 < r) : ((z ^ 2 : ℂˣ) : ℂ) ^ r = -1 := by
  rw [Units.val_pow_eq_pow_val, ← pow_mul]
  exact (hz.pow (by omega) (show 4 * r = 2 * r * 2 by ring)).eq_neg_one_of_two_right

include hz in
/-- Brace numbers are symmetric about `r / 2`. -/
theorem qBrace_reflect (hr : 0 < r) (x : ℤ) : qBrace (z ^ 2) ((r : ℤ) - x) = qBrace (z ^ 2) x := by
  have h : (((z ^ 2 : ℂˣ) ^ (r : ℤ) : ℂˣ) : ℂ) = -1 := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, sq_pow_eq_neg_one hz hr]
  have h' : (((z ^ 2 : ℂˣ) ^ (-(r : ℤ)) : ℂˣ) : ℂ) = -1 := by
    rw [zpow_neg, Units.val_inv_eq_inv_val, h]
    norm_num
  simp only [qBrace, sub_eq_add_neg (r : ℤ) x, neg_add, neg_neg, zpow_add, Units.val_mul, h, h']
  ring

include hz in
/-- Quantum integers are symmetric about `r / 2`. -/
theorem qNat_reflect (hr : 2 ≤ r) {m : ℕ} (hm : m ≤ r) :
    qNat (z ^ 2) (r - m) = qNat (z ^ 2) m := by
  refine mul_left_cancel₀ (b := qNat (z ^ 2) (r - m))
    (show ((z ^ 2 : ℂˣ) : ℂ) - (((z ^ 2)⁻¹ : ℂˣ) : ℂ) ≠ 0 by
      simpa [qBrace] using qBrace_one_ne_zero hz hr) ?_
  rw [← qBrace_natCast, ← qBrace_natCast, Nat.cast_sub hm, qBrace_reflect hz (by omega)]

include hz in
/-- **The basis is symmetric** in the colour, below the degrees in which the divisible
coefficients vanish. -/
theorem cyclotomicBasis_reflect (hr : 2 ≤ r) {k i : ℕ} (hk : 2 * k + 1 < r) (hi : i ≤ r - 2) :
    cyclotomicBasis (z ^ 2) k (r - 2 - i) = cyclotomicBasis (z ^ 2) k i := by
  have hne : qBraceProd (z ^ 2) (2 * k + 1 : ℕ) (2 * k + 1) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun j hj => ?_
    rw [← Nat.cast_sub (mem_range.1 hj).le]
    intro h
    rw [qBrace_natCast] at h
    have hord : IsPrimitiveRoot ((z ^ 2 : ℂˣ) : ℂ) (2 * r) := by
      rw [Units.val_pow_eq_pow_val]
      exact hz.pow (by omega) (by ring)
    have hj' := mem_range.1 hj
    rw [← qBrace_natCast, qBrace, sub_eq_zero, zpow_neg, Units.val_inv_eq_inv_val,
      zpow_natCast, Units.val_pow_eq_pow_val] at h
    have h2 : ((z ^ 2 : ℂˣ) : ℂ) ^ (2 * (2 * k + 1 - j)) = 1 := by
      rw [two_mul, pow_add]
      nth_rw 1 [h]
      exact inv_mul_cancel₀ (pow_ne_zero _ (Units.ne_zero _))
    have hle := Nat.le_of_dvd (by omega) (hord.dvd_of_pow_eq_one _ h2)
    omega
  have habs : ∀ n : ℕ, cyclotomicBasis (z ^ 2) k n *
      qBraceProd (z ^ 2) (2 * k + 1 : ℕ) (2 * k + 1) =
      qBraceProd (z ^ 2) ((n : ℤ) + k + 1) (2 * k + 1) * qBraceProd (z ^ 2) k k := fun n => by
    rw [cyclotomicBasis, show (n : ℤ) + k + 1 = ((n + k + 1 : ℕ) : ℤ) by push_cast; ring,
      qBraceProd_eq_qChoose_mul _ ((n + k + 1 : ℕ) : ℤ), qChoose_natCast]
    ring
  refine mul_right_cancel₀ hne ?_
  rw [habs, habs]
  congr 1
  rw [qBraceProd, qBraceProd, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [show ((r - 2 - i : ℕ) : ℤ) + k + 1 - ((2 * k + 1 - 1 - j : ℕ) : ℤ) =
      (r : ℤ) - ((i : ℤ) + k + 1 - j) by omega, qBrace_reflect hz (by omega)]

/-- The summand of the Kirby colour with a twist `w` on the basis element `k`, at the colour
`i`. -/
def kirbyTerm (z : ℂˣ) (w : ℤ) (k i : ℕ) : ℂ :=
  qNat (z ^ 2) (i + 1) * ((z : ℂ) ^ (w * ((i : ℤ) * (i + 2))) * cyclotomicBasis (z ^ 2) k i)

/-- The sum over all colours. -/
def kirbySum (r : ℕ) (z : ℂˣ) (w : ℤ) (k : ℕ) : ℂ :=
  ∑ i ∈ range (r - 1), kirbyTerm z w k i

/-- The sum over the colours of odd dimension. -/
def evenKirbySum (r : ℕ) (z : ℂˣ) (w : ℤ) (k : ℕ) : ℂ :=
  ∑ c ∈ range ((r - 1) / 2), kirbyTerm z w k (2 * c)

include hz in
/-- **The sum over all colours is a multiple of that over the colours of odd dimension.** -/
theorem kirbySum_eq (ho : Odd r) (hr : 2 ≤ r) {w : ℤ} (hw : Odd w) {k : ℕ} (hk : 2 * k + 1 < r) :
    kirbySum r z w k = (1 - (z : ℂ) ^ (w * (r : ℤ) ^ 2)) * evenKirbySum r z w k := by
  obtain ⟨M, rfl⟩ := ho
  have hsplit : ∀ (f : ℕ → ℂ) (n : ℕ), ∑ i ∈ range (2 * n), f i =
      ∑ c ∈ range n, (f (2 * c) + f (2 * c + 1)) := fun f n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, add_assoc]
  rw [kirbySum, evenKirbySum, show 2 * M + 1 - 1 = 2 * M by omega,
    show 2 * M / 2 = M by omega, hsplit, sum_add_distrib,
    ← sum_range_reflect (fun c => kirbyTerm z w k (2 * c + 1)) M, sub_mul, one_mul, mul_sum,
    sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun c hc => ?_)
  have hc' := mem_range.1 hc
  set r := 2 * M + 1
  rw [show 2 * (M - 1 - c) + 1 = r - 2 - 2 * c by omega, kirbyTerm, kirbyTerm,
    show r - 2 - 2 * c + 1 = r - (2 * c + 1) by omega, qNat_reflect hz hr (by omega),
    cyclotomicBasis_reflect hz hr hk (by omega)]
  have hneg : (z : ℂ) ^ (-(2 * (r : ℤ) * w * (2 * c + 1))) = -1 := by
    rw [show -(2 * (r : ℤ) * w * (2 * c + 1)) = ((2 * r : ℕ) : ℤ) * (-(w * (2 * c + 1))) by
        push_cast; ring, zpow_mul, zpow_natCast,
      (hz.pow (by omega) (show 4 * r = 2 * r * 2 by ring)).eq_neg_one_of_two_right]
    exact Odd.neg_one_zpow (hw.mul (odd_two_mul_add_one (c : ℤ))).neg
  rw [show w * (((r - 2 - 2 * c : ℕ) : ℤ) * (((r - 2 - 2 * c : ℕ) : ℤ) + 2)) =
      w * (((2 * c : ℕ) : ℤ) * (((2 * c : ℕ) : ℤ) + 2)) + w * (r : ℤ) ^ 2 +
        -(2 * (r : ℤ) * w * (2 * c + 1)) by
    rw [show ((r - 2 - 2 * c : ℕ) : ℤ) = (r : ℤ) - 2 - 2 * c by omega]; push_cast; ring,
    zpow_add₀ z.ne_zero, zpow_add₀ z.ne_zero, hneg]
  ring

/-- The brackets of the curls over the colours of odd dimension. -/
theorem bracketEval_evenKirbyBracket_curls (r : ℕ) (z : ℂˣ) :
    bracketEval z (LinkDiagram.curl.evenKirbyBracket r) = evenKirbySum r z 1 0 ∧
      bracketEval z (LinkDiagram.curl.mirror.evenKirbyBracket r) = evenKirbySum r z (-1) 0 := by
  classical
  have := LinkDiagram.curl_subsingleton
  let _ : Unique LinkDiagram.curl.Component := uniqueOfSubsingleton
    (LinkDiagram.curl.componentAt (⟨0, by decide⟩, true))
  have h : ∀ u : ℂˣ, bracketEval u (LinkDiagram.curl.evenKirbyBracket r) =
      evenKirbySum r u 1 0 := fun u => by
    rw [LinkDiagram.evenKirbyBracket, map_sum, evenKirbySum, ← Fin.sum_univ_eq_sum_range,
      ← (Equiv.funUnique LinkDiagram.curl.Component (Fin ((r - 1) / 2))).symm.sum_comp]
    refine sum_congr rfl fun c _ => ?_
    simp only [Fintype.prod_unique, Equiv.funUnique_symm_apply, uniqueElim_const]
    rw [show (fun _ : LinkDiagram.curl.Component => 2 * (((c : ℕ) : ℤ))) =
        fun _ => (((2 * (c : ℕ)) : ℕ) : ℤ) from funext fun _ => by push_cast; rfl,
      LinkDiagram.coloredBracket_curl, kirbyTerm, OhtsukiGauss.cyclotomicBasis_zero_eq,
      Int.negOnePow_even _ (by simp), Units.val_one, map_one, one_mul, unknotColourValue_eq,
      (even_two_mul (c : ℕ)).neg_one_pow, one_mul, map_mul, map_mul, bracketEval_T,
      ← Nat.cast_add_one, bracketEval_bracketQInt, one_mul]
    rw [show ((2 * (c : ℕ) : ℕ) : ℤ) * ((2 * (c : ℕ) : ℕ) : ℤ) + 2 * ((2 * (c : ℕ) : ℕ) : ℤ) =
      ((2 * (c : ℕ) : ℕ) : ℤ) * (((2 * (c : ℕ) : ℕ) : ℤ) + 2) by ring]
  refine ⟨h z, ?_⟩
  rw [LinkDiagram.evenKirbyBracket_mirror, bracketEval_invert, h, evenKirbySum, evenKirbySum]
  refine sum_congr rfl fun c _ => ?_
  rw [kirbyTerm, kirbyTerm, OhtsukiGauss.cyclotomicBasis_zero_eq,
    OhtsukiGauss.cyclotomicBasis_zero_eq, inv_pow, qNat_inv, Units.val_inv_eq_inv_val, inv_zpow',
    neg_one_mul, one_mul]

/-- A power with a sum as exponent. -/
theorem zpow_sum_eq_prod {ι : Type*} (z : ℂˣ) (e : ι → ℤ) (s : Finset ι) :
    (z : ℂ) ^ ∑ i ∈ s, e i = ∏ i ∈ s, (z : ℂ) ^ e i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [sum_cons, prod_cons, zpow_add₀ z.ne_zero, ih]

namespace LinkDiagram

/-- The bracket over all colours through the expansion. -/
theorem bracketEval_kirbyJones_eq_sum_kirbySum {D : LinkDiagram} {u : D.Component → ℤˣ} {N : ℕ}
    {c : (D.Component → ℕ) → ℤ[T;T⁻¹]} (hN : r - 1 ≤ N) (hc : D.HasCyclotomicExpansion u N c)
    (z : ℂˣ) :
    bracketEval z (D.kirbyJones r) = ∑ p ∈ Fintype.piFinset fun _ => range N,
      bracketEval (z ^ 2) (c p) * ∏ x, kirbySum r z (u x) (p x) := by
  classical
  simp only [kirbyJones, map_sum, map_mul, map_prod, kirbySum, ← Fin.sum_univ_eq_sum_range,
    Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun n => ?_
  rw [hc (fun x => n x) fun x => by have := (n x).2; omega, map_mul, bracketEval_T,
    bracketEval_quantumSquare, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_mul, map_prod, zpow_sum_eq_prod z]
  simp only [bracketEval_cyclotomicBasis, ← Nat.cast_add_one, bracketEval_bracketQInt, kirbyTerm,
    prod_mul_distrib]
  ring

/-- The bracket over the colours of odd dimension through the expansion. -/
theorem bracketEval_evenKirbyBracket_eq_sum_evenKirbySum {D : LinkDiagram}
    {u : D.Component → ℤˣ} {N : ℕ} {c : (D.Component → ℕ) → ℤ[T;T⁻¹]} (hN : r - 1 ≤ N)
    (hc : D.HasCyclotomicExpansion u N c) (z : ℂˣ) :
    bracketEval z (D.evenKirbyBracket r) = ∑ p ∈ Fintype.piFinset fun _ => range N,
      bracketEval (z ^ 2) (c p) * ∏ x, evenKirbySum r z (u x) (p x) := by
  classical
  simp only [evenKirbyBracket, map_sum, evenKirbySum, ← Fin.sum_univ_eq_sum_range,
    Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun n => ?_
  have hcol : D.coloredBracket (fun x => 2 * ((n x : ℕ) : ℤ)) =
      D.framedColoredJones fun x => 2 * (n x : ℕ) + 1 := by
    rw [framedColoredJones, show (∏ x, ((((((2 * (n x : ℕ) + 1 : ℕ) : ℤ)) - 1) *
        (D.selfWrithe x + 1)).negOnePow : ℤ)) = 1 from prod_eq_one fun x _ => by
      rw [Int.negOnePow_even _ (by simp), Units.val_one]]
    simp
  rw [hcol, hc (fun x => 2 * (n x : ℕ)) fun x => by have := (n x).2; omega, map_mul, map_prod,
    map_mul, bracketEval_T, bracketEval_quantumSquare, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_mul, map_prod, zpow_sum_eq_prod z]
  simp only [bracketEval_cyclotomicBasis, unknotColourValue_eq, (even_two_mul _).neg_one_pow,
    one_mul, ← Nat.cast_add_one, bracketEval_bracketQInt, kirbyTerm, prod_mul_distrib]
  ring

include hz in
/-- **`τ_r` is the ratio over the colours of odd dimension** for algebraically split links with
framings `±1`, at odd `r`. -/
theorem wrtValue_eq_oddColourValue {D : LinkDiagram} (hr : 3 ≤ r) (ho : Odd r)
    {u : D.Component → ℤˣ} (hu : D.doubledLinkingMatrix = Matrix.diagonal fun i => 2 * (u i : ℤ))
    {c : (D.Component → ℕ) → ℤ[T;T⁻¹]} (hc : D.HasCyclotomicExpansion u (r - 1) c)
    (hdiv : ∀ p i, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p i + 1 : ℕ) (p i) *
      qNat (isUnit_T (R := ℤ) 1).unit (p i + 1) ∣ c p) :
    D.wrtValue r z = D.oddColourValue r z := by
  classical
  set κ : ℤ → ℂ := fun w => 1 - (z : ℂ) ^ (w * (r : ℤ) ^ 2) with hκ
  have hκne : ∀ w : ℤˣ, κ w ≠ 0 := fun w h => by
    rw [hκ, sub_eq_zero, eq_comm] at h
    have hdvd := (hz.zpow_eq_one_iff_dvd _).1 h
    have h2 : ((4 * r : ℕ) : ℤ).natAbs ∣ ((w : ℤ) * (r : ℤ) ^ 2).natAbs :=
      Int.natAbs_dvd_natAbs.2 hdvd
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_pow,
      Int.natAbs_natCast, sq] at h2
    have h4 : 4 ∣ r := Nat.dvd_of_mul_dvd_mul_right (by omega) h2
    obtain ⟨m, hm⟩ := ho
    omega
  have hsum : ∀ (w : ℤˣ) (k : ℕ), 2 * k + 1 < r →
      kirbySum r z w k = κ w * evenKirbySum r z w k := fun w k hk =>
    kirbySum_eq hz ho (by omega) (by rcases Int.units_eq_one_or w with rfl | rfl <;> simp) hk
  have hJ : bracketEval z (D.kirbyJones r) =
      (∏ x, κ (u x)) * bracketEval z (D.evenKirbyBracket r) := by
    rw [bracketEval_kirbyJones_eq_sum_kirbySum le_rfl hc,
      bracketEval_evenKirbyBracket_eq_sum_evenKirbySum le_rfl hc, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : ∃ i, r ≤ 2 * p i + 1
    · obtain ⟨i, hi⟩ := hp
      simp [bracketEval_eq_zero_of_dvd hz (by omega) hi (hdiv p i)]
    · push Not at hp
      rw [prod_congr rfl fun x _ => hsum (u x) (p x) (hp x), prod_mul_distrib]
      ring
  obtain ⟨hC₁, hC₂⟩ := bracketEval_kirbyJones_curls r z
  obtain ⟨hE₁, hE₂⟩ := bracketEval_evenKirbyBracket_curls r z
  have hF : ∀ w : ℤ, ∑ i ∈ range (r - 1),
      qNat (z ^ 2) (i + 1) ^ 2 * (z : ℂ) ^ (w * ((i : ℤ) * (i + 2))) = kirbySum r z w 0 :=
    fun w => sum_congr rfl fun i _ => by
      rw [kirbyTerm, OhtsukiGauss.cyclotomicBasis_zero_eq]
      ring
  have hC₁' : bracketEval z (curl.kirbyJones r) =
      κ 1 * bracketEval z (curl.evenKirbyBracket r) := by
    have h := hsum 1 0 (by omega)
    rw [hC₁, hE₁]
    simpa [← hF, one_mul] using h
  have hC₂' : bracketEval z (curl.mirror.kirbyJones r) =
      κ (-1) * bracketEval z (curl.mirror.evenKirbyBracket r) := by
    have h := hsum (-1) 0 (by omega)
    rw [hC₂, hE₂]
    simpa [← hF, neg_one_mul] using h
  obtain ⟨hpos, hneg⟩ := indices_of_diagonal hu
  have hprod : ∏ x, κ (u x) = κ 1 ^ D.positiveIndex * κ (-1) ^ D.negativeIndex := by
    rw [← prod_filter_mul_prod_filter_not univ fun i => u i = 1, hpos, hneg,
      Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    congr 1
    · rw [prod_congr rfl fun i hi => show κ (u i) = κ 1 by rw [(mem_filter.1 hi).2, Units.val_one],
        prod_const]
      congr 2
      ext i
      rcases Int.units_eq_one_or (u i) with h | h <;> simp [h]
    · rw [prod_congr rfl fun i hi => show κ (u i) = κ (-1) by
          rw [(Int.units_eq_one_or (u i)).resolve_left (mem_filter.1 hi).2, Units.val_neg,
            Units.val_one], prod_const]
      congr 2
      ext i
      rcases Int.units_eq_one_or (u i) with h | h <;> simp [h]
  rw [wrtValue, if_neg (by omega), oddColourValue, hJ, hC₁', hC₂', mul_pow, mul_pow, hprod,
    mul_mul_mul_comm, mul_div_mul_left]
  exact mul_ne_zero (pow_ne_zero _ (by simpa using hκne 1))
    (pow_ne_zero _ (by simpa using hκne (-1)))

end LinkDiagram

end Canon

end
