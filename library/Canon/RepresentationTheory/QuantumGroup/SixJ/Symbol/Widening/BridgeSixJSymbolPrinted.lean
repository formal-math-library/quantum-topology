import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol.Widening.Agreement

namespace QuantumGroup

open Finset

/-- For `r ≥ 3`, `q` a `2r`-th root of unity with `q²` a primitive `r`-th root (as assumed on
p. 8), an admissible 6-tuple `(i, j, k, l, m, n)` of colours of level `r` (the triples
`(i, j, k)`, `(j, l, n)`, `(i, m, n)`, `(k, l, m)` admissible, as on p. 8), and the half-sums
of the source,
`T₁ = (i+j+k)/2`, `T₂ = (i+m+n)/2`, `T₃ = (j+l+n)/2`, `T₄ = (k+l+m)/2`, `Q₁ = (i+j+l+m)/2`,
`Q₂ = (i+k+l+n)/2`, `Q₃ = (j+k+m+n)/2`, written with the halving of `ℕ`:
(1) each halving is exact (twice the half-sum is the sum);
(2) `max T ≤ min Q`;
(3) for every `z` with `max T ≤ z ≤ min Q`, no factorial `[z − T_a]!`, `[Q_b − z]!` vanishes;
(4) `sixJSymbol q i j k l m n` is
`∑_{z = max T}^{min Q} (−1)^z [z+1]! / (∏_a [z − T_a]! ∏_b [Q_b − z]!)`, where `[n]!` is
the product of the quotients `(q^s − q^{−s}) / (q − q^{−1})`, `s = 1, …, n`, and
the differences are taken in the integers (a negative `d` is read as `0`; on the range none is).
The source gives this formula for the 6j-symbol on p. 22.
The factorials of (3) have arguments at most `r − 2`, and `[s] ≠ 0` for `0 < s < r` since `q²`
is a primitive `r`-th root. The numerator `[z+1]!` may vanish (at `z ≥ r − 1`), and that is no
denominator. The condition `q^{2r} = 1` is carried as printed and not used by the proof.
See more: detcherry-kalfagianni-yang-tv-volume, §A, unnumbered, p. 22. -/
theorem sixJSymbol_eq_printed (r : ℕ) (q : ℂˣ) (hr : 3 ≤ r)
    (_hq2r : (q : ℂ) ^ (2 * r) = 1) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) (i j k l m n : ℕ)
    (h₁ : IsAdmissibleColorTriple r i j k) (h₂ : IsAdmissibleColorTriple r j l n)
    (h₃ : IsAdmissibleColorTriple r i m n) (h₄ : IsAdmissibleColorTriple r k l m) :
    let P : ℕ → ℂ := fun s => ∏ t ∈ range s,
      ((q : ℂ) ^ ((t : ℤ) + 1) - (q : ℂ) ^ (-((t : ℤ) + 1))) / ((q : ℂ) - (q : ℂ)⁻¹)
    let F : ℤ → ℂ := fun d => P d.toNat
    let T : Fin 4 → ℕ := ![(i + j + k) / 2, (i + m + n) / 2, (j + l + n) / 2, (k + l + m) / 2]
    let Q : Fin 3 → ℕ := ![(i + j + l + m) / 2, (i + k + l + n) / 2, (j + k + m + n) / 2]
    (2 * T 0 = i + j + k ∧ 2 * T 1 = i + m + n ∧ 2 * T 2 = j + l + n ∧ 2 * T 3 = k + l + m ∧
      2 * Q 0 = i + j + l + m ∧ 2 * Q 1 = i + k + l + n ∧ 2 * Q 2 = j + k + m + n) ∧
    max (max (T 0) (T 1)) (max (T 2) (T 3)) ≤ min (Q 0) (min (Q 1) (Q 2)) ∧
    (∀ z ∈ Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2))),
      (∀ a, F ((z : ℤ) - T a) ≠ 0) ∧ ∀ b, F ((Q b : ℤ) - z) ≠ 0) ∧
    sixJSymbol q i j k l m n =
      ∑ z ∈ Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2))),
        (-1) ^ z * P (z + 1) / ((∏ a, F ((z : ℤ) - T a)) * ∏ b, F ((Q b : ℤ) - z)) := by
  intro P F T Q
  have hq1 : (q : ℂ) ^ 2 ≠ 1 := sq_ne_one_of_isPrimitiveRoot q r hr hq
  have hP : ∀ s, P s = balancedFactorial q s := fun s =>
    (balancedFactorial_eq_prod_zpow_sub_div q hq1 s).symm
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have h0 : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    intro h
    apply hq1
    have e : (q : ℂ) = (q : ℂ)⁻¹ := sub_eq_zero.1 h
    calc (q : ℂ) ^ 2 = (q : ℂ) * (q : ℂ)⁻¹ := by rw [sq]; nth_rewrite 2 [e]; rfl
      _ = 1 := mul_inv_cancel₀ hx
  have hnum : ∀ s : ℕ, 0 < s → s < r → (q : ℂ) ^ (s : ℤ) - (q : ℂ) ^ (-(s : ℤ)) ≠ 0 := by
    intro s hs hsr h
    have e : (q : ℂ) ^ s = ((q : ℂ) ^ s)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      exact sub_eq_zero.1 h
    have h2 : ((q : ℂ) ^ 2) ^ s = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, sq]
      nth_rewrite 2 [e]
      exact mul_inv_cancel₀ (pow_ne_zero _ hx)
    exact absurd (Nat.le_of_dvd hs (hq.dvd_of_pow_eq_one s h2)) (by omega)
  have hPne : ∀ s, s < r → P s ≠ 0 := by
    intro s hs
    simp only [P]
    rw [prod_ne_zero_iff]
    intro t ht
    rw [mem_range] at ht
    refine div_ne_zero ?_ h0
    have := hnum (t + 1) (by omega) (by omega)
    push_cast at this
    exact this
  obtain ⟨c₁, c₂, c₃, t₁, t₂, t₃, ⟨p₁, hp₁⟩, b₁⟩ := h₁
  obtain ⟨-, c₄, c₆, t₄, t₅, t₆, ⟨p₂, hp₂⟩, b₂⟩ := h₂
  obtain ⟨-, c₅, -, t₇, t₈, t₉, ⟨p₃, hp₃⟩, b₃⟩ := h₃
  obtain ⟨-, -, -, t₁₀, t₁₁, t₁₂, ⟨p₄, hp₄⟩, b₄⟩ := h₄
  simp only [levelColors, mem_range] at c₁ c₂ c₃ c₄ c₅ c₆
  have hT0 : T 0 = (i + j + k) / 2 := rfl
  have hT1 : T 1 = (i + m + n) / 2 := rfl
  have hT2 : T 2 = (j + l + n) / 2 := rfl
  have hT3 : T 3 = (k + l + m) / 2 := rfl
  have hQ0 : Q 0 = (i + j + l + m) / 2 := rfl
  have hQ1 : Q 1 = (i + k + l + n) / 2 := rfl
  have hQ2 : Q 2 = (j + k + m + n) / 2 := rfl
  have hTQ : ∀ a b, T a ≤ Q b ∧ Q b ≤ T a + (r - 2) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [T, Q] <;> omega
  have hzT : ∀ z ∈ Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2))),
      (∀ a, T a ≤ z) ∧ ∀ b, z ≤ Q b := by
    intro z hz
    rw [mem_Icc] at hz
    refine ⟨fun a => le_trans ?_ hz.1, fun b => le_trans hz.2 ?_⟩
    · fin_cases a <;> simp
    · fin_cases b <;> simp
  have hF : ∀ x y : ℕ, y ≤ x → F ((x : ℤ) - y) = balancedFactorial q (x - y) := by
    intro x y hxy
    simp only [F]
    rw [show ((x : ℤ) - y).toNat = x - y by omega, hP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hT0, hT1, hT2, hT3, hQ0, hQ1, hQ2]
    omega
  · simp only [max_le_iff, le_min_iff]
    and_intros <;> exact (hTQ _ _).1
  · intro z hz
    obtain ⟨hzT', hzQ'⟩ := hzT z hz
    refine ⟨fun a => ?_, fun b => ?_⟩
    · rw [hF z (T a) (hzT' a), ← hP]
      apply hPne
      have := (hTQ a 0).2
      have := hzQ' 0
      omega
    · rw [hF (Q b) z (hzQ' b), ← hP]
      apply hPne
      have := (hTQ 0 b).2
      have := hzT' 0
      omega
  · have hR : racahFaceSum i j k l m n = T := rfl
    have hR' : racahQuadSum i j k l m n = Q := rfl
    simp only [sixJSymbol, racahSum, hR, hR']
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨hzT', hzQ'⟩ := hzT z hz
    rw [hP, prod_congr rfl fun a _ => hF z (T a) (hzT' a),
      prod_congr rfl fun b _ => hF (Q b) z (hzQ' b)]

end QuantumGroup

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
