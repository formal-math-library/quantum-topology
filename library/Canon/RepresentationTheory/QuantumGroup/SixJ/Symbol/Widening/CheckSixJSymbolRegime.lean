import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol.Widening.Agreement

noncomputable section

open Finset

namespace QuantumGroup.SixJSymbolRegime

/-- Off the source's regime the Racah sum can be empty: the triple `(2, 0, 0)` fails the triangle
inequality `2 ≤ 0 + 0`, so it is admissible at no level, and at the 6-tuple `(2, 0, 0, 0, 0, 0)`
the half-sums, none truncated here, give `max T = 1 > min Q = 0`, so that the sum is `0` for every
`fact`.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem racahSum_off_regime :
    (∀ r, ¬ IsAdmissibleColorTriple r 2 0 0) ∧ ∀ fact : ℕ → ℂ, racahSum fact 2 0 0 0 0 0 = 0 := by
  refine ⟨fun r h => ?_, fun fact => ?_⟩
  · obtain ⟨-, -, -, -, h2, -⟩ := h
    exact absurd h2 (by decide)
  · simp [racahSum, racahFaceSum, racahQuadSum]

/-- On the source's regime the Racah sum is the printed sum: for an admissible 6-tuple
`(i, j, k, l, m, n)` of colours of level `r` and the printed half-sums `T₁ = (i+j+k)/2`,
`T₂ = (i+m+n)/2`, `T₃ = (j+l+n)/2`, `T₄ = (k+l+m)/2`, `Q₁ = (i+j+l+m)/2`, `Q₂ = (i+k+l+n)/2`,
`Q₃ = (j+k+m+n)/2` taken exactly (by their doubles),
`racahSum fact i j k l m n` is
`∑_{z = max T}^{min Q} (−1)^z fact(z+1) / (∏_a F(z − T_a) ∏_b F(Q_b − z))`, with the
differences taken in the integers (`F d = fact d.toNat`, a negative `d` read as `0`; on the
range none is negative). The admissibility is carried as printed and not used by the proof.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem racahSum_eq_printed (r : ℕ) (fact : ℕ → ℂ) (i j k l m n : ℕ)
    (_h₁ : IsAdmissibleColorTriple r i j k) (_h₂ : IsAdmissibleColorTriple r j l n)
    (_h₃ : IsAdmissibleColorTriple r i m n) (_h₄ : IsAdmissibleColorTriple r k l m)
    (T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℕ) (e₁ : 2 * T₁ = i + j + k) (e₂ : 2 * T₂ = i + m + n)
    (e₃ : 2 * T₃ = j + l + n) (e₄ : 2 * T₄ = k + l + m) (f₁ : 2 * Q₁ = i + j + l + m)
    (f₂ : 2 * Q₂ = i + k + l + n) (f₃ : 2 * Q₃ = j + k + m + n) :
    let F : ℤ → ℂ := fun d => fact d.toNat
    let T : Fin 4 → ℕ := ![T₁, T₂, T₃, T₄]
    let Q : Fin 3 → ℕ := ![Q₁, Q₂, Q₃]
    racahSum fact i j k l m n =
      ∑ z ∈ Icc (max (max T₁ T₂) (max T₃ T₄)) (min Q₁ (min Q₂ Q₃)),
        (-1) ^ z * fact (z + 1) / ((∏ a, F ((z : ℤ) - T a)) * ∏ b, F ((Q b : ℤ) - z)) := by
  intro F T Q
  have hF : ∀ x y : ℕ, F ((x : ℤ) - y) = fact (x - y) := by
    intro x y
    simp only [F]
    rw [show ((x : ℤ) - y).toNat = x - y by omega]
  have hT : racahFaceSum i j k l m n = T := by
    funext a
    fin_cases a <;> simp [racahFaceSum, T] <;> omega
  have hQ : racahQuadSum i j k l m n = Q := by
    funext b
    fin_cases b <;> simp [racahQuadSum, Q] <;> omega
  simp only [racahSum, hT, hQ, hF]
  rfl

/-- Off the source's regime the bare `6j`-symbol takes a value of its own: at the 6-tuple
`(1, 0, 0, 0, 0, 0)`, admissible at no level (its face `(1, 0, 0)` has an odd sum), the truncated
half-sums are all `0`, the range is `{0}`, and the symbol is `[1]! = 1` for every unit `q`.
Catalogue: qt-def-quantum-6j-symbol-4. -/
theorem sixJSymbol_off_regime :
    (∀ r, ¬ IsAdmissibleColorTriple r 1 0 0) ∧ ∀ q : ℂˣ, sixJSymbol q 1 0 0 0 0 0 = 1 := by
  refine ⟨fun r h => ?_, fun q => ?_⟩
  · obtain ⟨-, -, -, -, -, -, he, -⟩ := h
    exact absurd he (by decide)
  · simp [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, balancedFactorial, balancedInt,
      Fin.prod_univ_three, Fin.prod_univ_four]

/-- Off Costantino's regime the triangle coefficient takes a value of its own: `(½, 0, 0)` is no
admissible triple of `ℕ/2` (its sum `½` is no natural), and
there the floors give
`Δ(½, 0, 0) = ([0]! [0]! [0]! / [1]!)^{1/2} = 1` for every unit `v`.
Catalogue: qt-def-quantum-triangle-tetrahedral-net-coefficient-b0-b1-b2. -/
theorem spinTriangleCoefficient_off_regime :
    (∀ s : ℕ, (s : ℚ) ≠ 1 / 2 + 0 + 0) ∧ ∀ v : ℂˣ, spinTriangleCoefficient v (1 / 2) 0 0 = 1 := by
  refine ⟨fun s h => ?_, fun v => ?_⟩
  · have h2 : ((2 * s : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by push_cast; linarith
    have h3 : 2 * s = 1 := by exact_mod_cast h2
    omega
  · have e1 : ⌊(1 / 2 : ℚ) + 0 - 0⌋₊ = 0 := by norm_num [Nat.floor_eq_zero]
    have e2 : ⌊(0 : ℚ) + 0 - 1 / 2⌋₊ = 0 := by norm_num [Nat.floor_eq_zero]
    have e3 : ⌊(1 / 2 : ℚ) + 0 + 0⌋₊ = 0 := by norm_num [Nat.floor_eq_zero]
    rw [spinTriangleCoefficient, e1, e2, e3]
    simp [balancedFactorial, balancedInt]

/-- On Costantino's regime the triangle coefficient is the printed one in his own quantum
integers: for an admissible triple `(b₀, b₁, b₂)` of `ℕ/2`, that is naturals `x, y, w, s` with
`x = b₀ + b₁ − b₂`, `y = b₀ + b₂ − b₁`, `w = b₁ + b₂ − b₀`, `s = b₀ + b₁ + b₂`, and
`v = q^{1/2}` with `v² ≠ 1`, `Δ(b₀, b₁, b₂) = ([x]! [y]! [w]! / [s+1]!)^{1/2}` (the principal
root), where `[n]! = [1] ⋯ [n]`, `[n] = {n}/{1}` and `{n} = −√-1 (q^{n/2} − q^{−n/2})`, that is
`{n} = −√-1 (vⁿ − v⁻ⁿ)`.
Catalogue: qt-def-quantum-triangle-tetrahedral-net-coefficient-b0-b1-b2. -/
theorem spinTriangleCoefficient_eq_printed (v : ℂˣ) (hv : (v : ℂ) ^ 2 ≠ 1) (b₀ b₁ b₂ : ℚ)
    (x y w s : ℕ) (hx : (x : ℚ) = b₀ + b₁ - b₂) (hy : (y : ℚ) = b₀ + b₂ - b₁)
    (hw : (w : ℚ) = b₁ + b₂ - b₀) (hs : (s : ℚ) = b₀ + b₁ + b₂) :
    let br : ℤ → ℂ := fun n => -Complex.I * ((v : ℂ) ^ n - (v : ℂ) ^ (-n))
    let P : ℕ → ℂ := fun n => ∏ t ∈ range n, br ((t : ℤ) + 1) / br 1
    spinTriangleCoefficient v b₀ b₁ b₂ = (P x * P y * P w / P (s + 1)) ^ (1 / 2 : ℂ) := by
  intro br P
  have hP : ∀ n, P n = balancedFactorial v n := by
    intro n
    rw [balancedFactorial_eq_prod_zpow_sub_div v hv n]
    refine prod_congr rfl fun t _ => ?_
    simp only [br]
    rw [mul_div_mul_left _ _ (neg_ne_zero.2 Complex.I_ne_zero), zpow_one, zpow_neg_one]
  rw [spinTriangleCoefficient, ← hx, ← hy, ← hw, ← hs, Nat.floor_natCast, Nat.floor_natCast,
    Nat.floor_natCast, Nat.floor_natCast, hP, hP, hP, hP]

/-- Off Costantino's regime his `6j`-symbol takes a value of its own: `(½, 0, 0, 0, 0, 0)` is no
admissible 6-tuple of `ℕ/2` (its face `(½, 0, 0)` has the sum `½`), and there the four `Δ` are `1`,
the sign is `(√-1)^{-1} = −√-1` and the Racah sum at the
doubles, exact here, `(1, 0, 0, 0, 0, 0)` is `1`, so the symbol is `−√-1` for every unit `v`.
Catalogue: qt-def-quantum-6j-symbol-2. -/
theorem spinSixJSymbol_off_regime :
    (∀ s : ℕ, (s : ℚ) ≠ 1 / 2 + 0 + 0) ∧
      ∀ v : ℂˣ, spinSixJSymbol v (1 / 2) 0 0 0 0 0 = -Complex.I := by
  refine ⟨spinTriangleCoefficient_off_regime.1, fun v => ?_⟩
  have hΔ := spinTriangleCoefficient_off_regime.2 v
  have hΔ0 : spinTriangleCoefficient v 0 0 0 = 1 := by
    simp [spinTriangleCoefficient, balancedFactorial, balancedInt]
  have e1 : ⌊(2 : ℚ) * (1 / 2 + 0 + 0 + 0 + 0 + 0)⌋ = 1 := by norm_num
  have e2 : ⌊(2 : ℚ) * (1 / 2)⌋₊ = 1 := by norm_num
  have e3 : ⌊(2 : ℚ) * 0⌋₊ = 0 := by norm_num
  rw [spinSixJSymbol, hΔ, hΔ0, e1, e2, e3, (sixJSymbol_off_regime.2 v), zpow_neg_one,
    Complex.inv_I]
  ring

end QuantumGroup.SixJSymbolRegime
