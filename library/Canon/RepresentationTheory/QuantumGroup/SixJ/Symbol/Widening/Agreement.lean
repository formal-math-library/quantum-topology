import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot


namespace QuantumGroup

open Finset

theorem racahSum_turaevViro_eq_zeta_mul_sixJSymbol (r a₁ a₂ a₃ a₄ a₅ a₆ : ℕ) (hr : 3 ≤ r)
    (e₁ : Even (a₁ + a₂ + a₃)) (e₂ : Even (a₁ + a₅ + a₆)) (e₃ : Even (a₂ + a₄ + a₆))
    (e₄ : Even (a₃ + a₄ + a₅)) :
    racahSum (fun n => (turaevViroZeta r : ℂ) ^ n * balancedFactorial (turaevViroRoot r) n)
        a₁ a₂ a₃ a₄ a₅ a₆ =
      (turaevViroZeta r : ℂ) * sixJSymbol (turaevViroRoot r) a₁ a₂ a₃ a₄ a₅ a₆ := by
  have hζ' : (turaevViroZeta r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr).ne'
  obtain ⟨k₁, hk₁⟩ := e₁
  obtain ⟨k₂, hk₂⟩ := e₂
  obtain ⟨k₃, hk₃⟩ := e₃
  obtain ⟨k₄, hk₄⟩ := e₄
  have hT0 : racahFaceSum a₁ a₂ a₃ a₄ a₅ a₆ 0 = (a₁ + a₂ + a₃) / 2 := rfl
  have hT1 : racahFaceSum a₁ a₂ a₃ a₄ a₅ a₆ 1 = (a₁ + a₅ + a₆) / 2 := rfl
  have hT2 : racahFaceSum a₁ a₂ a₃ a₄ a₅ a₆ 2 = (a₂ + a₄ + a₆) / 2 := rfl
  have hT3 : racahFaceSum a₁ a₂ a₃ a₄ a₅ a₆ 3 = (a₃ + a₄ + a₅) / 2 := rfl
  have hQ0 : racahQuadSum a₁ a₂ a₃ a₄ a₅ a₆ 0 = (a₁ + a₂ + a₄ + a₅) / 2 := rfl
  have hQ1 : racahQuadSum a₁ a₂ a₃ a₄ a₅ a₆ 1 = (a₁ + a₃ + a₄ + a₆) / 2 := rfl
  have hQ2 : racahQuadSum a₁ a₂ a₃ a₄ a₅ a₆ 2 = (a₂ + a₃ + a₅ + a₆) / 2 := rfl
  set ζ : ℂ := (turaevViroZeta r : ℂ)
  set F := balancedFactorial (turaevViroRoot r)
  have step : ∀ (z A B : ℕ) (N P₁ P₂ : ℂ), A + B = z →
      (-1) ^ z * (ζ ^ (z + 1) * N) / (ζ ^ A * P₁ * (ζ ^ B * P₂)) =
        ζ * ((-1) ^ z * N / (P₁ * P₂)) := by
    intro z A B N P₁ P₂ h
    rw [show ζ ^ A * P₁ * (ζ ^ B * P₂) = ζ ^ z * (P₁ * P₂) by rw [← h, pow_add]; ring,
      show (-1) ^ z * (ζ ^ (z + 1) * N) = ζ ^ z * (ζ * ((-1) ^ z * N)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero _ hζ'), mul_div_assoc]
  unfold sixJSymbol racahSum
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_Icc, hT0, hT1, hT2, hT3, hQ0, hQ1, hQ2] at hz
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  refine step z _ _ _ _ _ ?_
  have d₁ : (a₁ + a₂ + a₃) / 2 = k₁ := by omega
  have d₂ : (a₁ + a₅ + a₆) / 2 = k₂ := by omega
  have d₃ : (a₂ + a₄ + a₆) / 2 = k₃ := by omega
  have d₄ : (a₃ + a₄ + a₅) / 2 = k₄ := by omega
  have hsum : k₁ + k₂ + k₃ + k₄ =
      (a₁ + a₂ + a₄ + a₅) / 2 + (a₁ + a₃ + a₄ + a₆) / 2 + (a₂ + a₃ + a₅ + a₆) / 2 := by
    omega
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, hT0, hT1, hT2, hT3, hQ0, hQ1, hQ2,
    d₁, d₂, d₃, d₄]
  simp only [d₁, d₂, d₃, d₄, max_le_iff, le_min_iff] at hz
  generalize (a₁ + a₂ + a₄ + a₅) / 2 = q₀ at hz hsum ⊢
  generalize (a₁ + a₃ + a₄ + a₆) / 2 = q₁ at hz hsum ⊢
  generalize (a₂ + a₃ + a₅ + a₆) / 2 = q₂ at hz hsum ⊢
  obtain ⟨⟨⟨l₁, l₂⟩, l₃, l₄⟩, u₀, u₁, u₂⟩ := hz
  zify [l₁, l₂, l₃, l₄, u₀, u₁, u₂] at hsum ⊢
  linarith

theorem turaevViroSixJSymbol_eq_I_pow_mul_sixJSymbol_of_three_le (r a₁ a₂ a₃ a₄ a₅ a₆ : ℕ)
    (hr : 3 ≤ r) (h₁ : IsAdmissibleTuraevViroTriple r a₁ a₂ a₃)
    (h₂ : IsAdmissibleTuraevViroTriple r a₂ a₄ a₆) (h₃ : IsAdmissibleTuraevViroTriple r a₁ a₅ a₆)
    (h₄ : IsAdmissibleTuraevViroTriple r a₃ a₄ a₅) :
    let Δ' : ℕ → ℕ → ℕ → ℂ := fun a b c =>
      (balancedFactorial (turaevViroRoot r) ((a + b - c) / 2) *
        balancedFactorial (turaevViroRoot r) ((b + c - a) / 2) *
          balancedFactorial (turaevViroRoot r) ((a + c - b) / 2) /
            balancedFactorial (turaevViroRoot r) ((a + b + c) / 2 + 1)) ^ (1 / 2 : ℂ)
    turaevViroSixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ =
      Complex.I ^ (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) *
        (Δ' a₁ a₂ a₃ * Δ' a₂ a₄ a₆ * Δ' a₁ a₅ a₆ * Δ' a₃ a₄ a₅) *
          sixJSymbol (turaevViroRoot r) a₁ a₂ a₃ a₄ a₅ a₆ := by
  intro Δ'
  have hζ' : (turaevViroZeta r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr).ne'
  have ev : ∀ {a}, a ∈ turaevViroColors r → Even a := fun h => (mem_filter.1 h).2
  obtain ⟨c₁, c₂, c₃, -, s₁, s₂, s₃⟩ := h₁
  obtain ⟨-, c₄, c₆, -, s₄, s₅, s₆⟩ := h₂
  obtain ⟨-, c₅, -, -, s₇, s₈, s₉⟩ := h₃
  obtain ⟨-, -, -, -, s₁₀, s₁₁, s₁₂⟩ := h₄
  have E₁ : Even (a₁ + a₂ + a₃) := ((ev c₁).add (ev c₂)).add (ev c₃)
  have E₂ : Even (a₂ + a₄ + a₆) := ((ev c₂).add (ev c₄)).add (ev c₆)
  have E₃ : Even (a₁ + a₅ + a₆) := ((ev c₁).add (ev c₅)).add (ev c₆)
  have E₄ : Even (a₃ + a₄ + a₅) := ((ev c₃).add (ev c₄)).add (ev c₅)
  rw [turaevViroSixJSymbol,
    racahSum_turaevViro_eq_zeta_mul_sixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ hr E₁ E₃ E₂ E₄,
    triangleCoefficient_turaevViroRoot r a₁ a₂ a₃,
    triangleCoefficient_turaevViroRoot r a₂ a₄ a₆,
    triangleCoefficient_turaevViroRoot r a₁ a₅ a₆,
    triangleCoefficient_turaevViroRoot r a₃ a₄ a₅]
  simp only [Δ']
  field_simp

theorem turaevViroSixJSymbol_eq_I_pow_mul_sixJSymbol (r a₁ a₂ a₃ a₄ a₅ a₆ : ℕ)
    (hr : 3 ≤ r) (_hodd : Odd r) (h₁ : IsAdmissibleTuraevViroTriple r a₁ a₂ a₃)
    (h₂ : IsAdmissibleTuraevViroTriple r a₂ a₄ a₆) (h₃ : IsAdmissibleTuraevViroTriple r a₁ a₅ a₆)
    (h₄ : IsAdmissibleTuraevViroTriple r a₃ a₄ a₅) :
    let Δ' : ℕ → ℕ → ℕ → ℂ := fun a b c =>
      (balancedFactorial (turaevViroRoot r) ((a + b - c) / 2) *
        balancedFactorial (turaevViroRoot r) ((b + c - a) / 2) *
          balancedFactorial (turaevViroRoot r) ((a + c - b) / 2) /
            balancedFactorial (turaevViroRoot r) ((a + b + c) / 2 + 1)) ^ (1 / 2 : ℂ)
    turaevViroSixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ =
      Complex.I ^ (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) *
        (Δ' a₁ a₂ a₃ * Δ' a₂ a₄ a₆ * Δ' a₁ a₅ a₆ * Δ' a₃ a₄ a₅) *
          sixJSymbol (turaevViroRoot r) a₁ a₂ a₃ a₄ a₅ a₆ :=
  turaevViroSixJSymbol_eq_I_pow_mul_sixJSymbol_of_three_le r a₁ a₂ a₃ a₄ a₅ a₆ hr h₁ h₂ h₃ h₄

theorem balancedInt_eq_zpow_sub_div (q : ℂˣ) (hq : (q : ℂ) ^ 2 ≠ 1) (n : ℤ) :
    balancedInt q n = ((q : ℂ) ^ n - (q : ℂ) ^ (-n)) / ((q : ℂ) - (q : ℂ)⁻¹) := by
  have h0 : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    intro h
    apply hq
    have hx : (q : ℂ) ≠ 0 := q.ne_zero
    have : (q : ℂ) = (q : ℂ)⁻¹ := sub_eq_zero.1 h
    calc (q : ℂ) ^ 2 = (q : ℂ) * (q : ℂ)⁻¹ := by rw [sq]; nth_rewrite 2 [this]; rfl
      _ = 1 := mul_inv_cancel₀ hx
  rw [eq_div_iff h0, mul_comm, sub_inv_mul_balancedInt_eq_zpow_sub]

theorem sq_ne_one_of_isPrimitiveRoot (q : ℂˣ) (r : ℕ) (hr : 3 ≤ r)
    (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) : (q : ℂ) ^ 2 ≠ 1 :=
  hq.ne_one (by omega)

theorem balancedInt_eq_zpow_sub_div_of_isPrimitiveRoot (q : ℂˣ) (r : ℕ) (hr : 3 ≤ r)
    (_hq2r : (q : ℂ) ^ (2 * r) = 1) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) (n : ℤ) :
    balancedInt q n = ((q : ℂ) ^ n - (q : ℂ) ^ (-n)) / ((q : ℂ) - (q : ℂ)⁻¹) :=
  balancedInt_eq_zpow_sub_div q (sq_ne_one_of_isPrimitiveRoot q r hr hq) n

theorem balancedFactorial_eq_prod_zpow_sub_div (q : ℂˣ) (hq : (q : ℂ) ^ 2 ≠ 1) (n : ℕ) :
    balancedFactorial q n = ∏ s ∈ range n,
      ((q : ℂ) ^ ((s : ℤ) + 1) - (q : ℂ) ^ (-((s : ℤ) + 1))) / ((q : ℂ) - (q : ℂ)⁻¹) := by
  unfold balancedFactorial
  refine prod_congr rfl fun s _ => ?_
  rw [← balancedInt_eq_zpow_sub_div q hq]

theorem racahFaceSum_le_racahQuadSum_of_admissible (r i j k l m n : ℕ)
    (h₁ : IsAdmissibleColorTriple r i j k) (h₂ : IsAdmissibleColorTriple r j l n)
    (h₃ : IsAdmissibleColorTriple r i m n) (h₄ : IsAdmissibleColorTriple r k l m) :
    2 * racahFaceSum i j k l m n 0 = i + j + k ∧ 2 * racahFaceSum i j k l m n 1 = i + m + n ∧
      2 * racahFaceSum i j k l m n 2 = j + l + n ∧ 2 * racahFaceSum i j k l m n 3 = k + l + m ∧
      2 * racahQuadSum i j k l m n 0 = i + j + l + m ∧
      2 * racahQuadSum i j k l m n 1 = i + k + l + n ∧
      2 * racahQuadSum i j k l m n 2 = j + k + m + n ∧
      ∀ a b, racahFaceSum i j k l m n a ≤ racahQuadSum i j k l m n b := by
  obtain ⟨-, -, -, t₁, t₂, t₃, ⟨p₁, hp₁⟩, -⟩ := h₁
  obtain ⟨-, -, -, t₄, t₅, t₆, ⟨p₂, hp₂⟩, -⟩ := h₂
  obtain ⟨-, -, -, t₇, t₈, t₉, ⟨p₃, hp₃⟩, -⟩ := h₃
  obtain ⟨-, -, -, t₁₀, t₁₁, t₁₂, ⟨p₄, hp₄⟩, -⟩ := h₄
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a b => ?_⟩
  · simp only [racahFaceSum]; simp; omega
  · simp only [racahFaceSum]; simp; omega
  · simp only [racahFaceSum]; simp; omega
  · simp only [racahFaceSum]; simp; omega
  · simp only [racahQuadSum]; simp; omega
  · simp only [racahQuadSum]; simp; omega
  · simp only [racahQuadSum]; simp; omega
  · fin_cases a <;> fin_cases b <;> simp [racahFaceSum, racahQuadSum] <;> omega

theorem tetrahedralCoefficient_eq_printed (r : ℕ) (q : ℂˣ) (hr : 3 ≤ r)
    (_hq2r : (q : ℂ) ^ (2 * r) = 1) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) (i j k l m n : ℕ)
    (_h₁ : IsAdmissibleColorTriple r i j k) (_h₂ : IsAdmissibleColorTriple r j l n)
    (_h₃ : IsAdmissibleColorTriple r i m n) (_h₄ : IsAdmissibleColorTriple r k l m)
    (T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℕ) (e₁ : 2 * T₁ = i + j + k) (e₂ : 2 * T₂ = i + m + n)
    (e₃ : 2 * T₃ = j + l + n) (e₄ : 2 * T₄ = k + l + m) (f₁ : 2 * Q₁ = i + j + l + m)
    (f₂ : 2 * Q₂ = i + k + l + n) (f₃ : 2 * Q₃ = j + k + m + n) :
    let P : ℕ → ℂ := fun n => ∏ t ∈ range n,
      ((q : ℂ) ^ ((t : ℤ) + 1) - (q : ℂ) ^ (-((t : ℤ) + 1))) / ((q : ℂ) - (q : ℂ)⁻¹)
    let F : ℤ → ℂ := fun d => P d.toNat
    let T : Fin 4 → ℕ := ![T₁, T₂, T₃, T₄]
    let Q : Fin 3 → ℕ := ![Q₁, Q₂, Q₃]
    tetrahedralCoefficient q i j k l m n =
      (∏ a, ∏ b, F ((Q b : ℤ) - T a)) / (P i * P j * P k * P l * P m * P n) *
        ∑ z ∈ Icc (max (max T₁ T₂) (max T₃ T₄)) (min Q₁ (min Q₂ Q₃)),
          (-1) ^ z * P (z + 1) / ((∏ a, F ((z : ℤ) - T a)) * ∏ b, F ((Q b : ℤ) - z)) := by
  intro P F T Q
  have hP : ∀ n, P n = balancedFactorial q n := fun n =>
    (balancedFactorial_eq_prod_zpow_sub_div q (sq_ne_one_of_isPrimitiveRoot q r hr hq) n).symm
  have hF : ∀ x y : ℕ, F ((x : ℤ) - y) = balancedFactorial q (x - y) := by
    intro x y
    simp only [F]
    rw [show ((x : ℤ) - y).toNat = x - y by omega, hP]
  have hT : racahFaceSum i j k l m n = T := by
    funext a
    fin_cases a <;> simp [racahFaceSum, T] <;> omega
  have hQ : racahQuadSum i j k l m n = Q := by
    funext b
    fin_cases b <;> simp [racahQuadSum, Q] <;> omega
  simp only [tetrahedralCoefficient, sixJSymbol, racahSum, hT, hQ, hF, hP]
  rfl

theorem tetrahedralCoefficient_two_zero_zero_zero_zero_zero (q : ℂˣ) :
    tetrahedralCoefficient q 2 0 0 0 0 0 = 0 := by
  simp [tetrahedralCoefficient, sixJSymbol, racahSum, racahFaceSum, racahQuadSum]

theorem trihedralCoefficient_eq_printed (r : ℕ) (q : ℂˣ) (hr : 3 ≤ r)
    (_hq2r : (q : ℂ) ^ (2 * r) = 1) (hq : IsPrimitiveRoot ((q : ℂ) ^ 2) r) (i j k : ℕ)
    (_h : IsAdmissibleColorTriple r i j k) (s x y w : ℕ) (hs : 2 * s = i + j + k)
    (hx : 2 * (x : ℤ) = i + j - k) (hy : 2 * (y : ℤ) = j + k - i) (hw : 2 * (w : ℤ) = k + i - j) :
    let P : ℕ → ℂ := fun n => ∏ t ∈ range n,
      ((q : ℂ) ^ ((t : ℤ) + 1) - (q : ℂ) ^ (-((t : ℤ) + 1))) / ((q : ℂ) - (q : ℂ)⁻¹)
    trihedralCoefficient q i j k =
      (-1 : ℂ) ^ (-(s : ℤ)) * (P x * P y * P w * P (s + 1)) / (P i * P j * P k) := by
  intro P
  have hP : ∀ n, P n = balancedFactorial q n := fun n =>
    (balancedFactorial_eq_prod_zpow_sub_div q (sq_ne_one_of_isPrimitiveRoot q r hr hq) n).symm
  have e1 : (i + j + k) / 2 = s := by omega
  have e2 : (i + j - k) / 2 = x := by omega
  have e3 : (j + k - i) / 2 = y := by omega
  have e4 : (k + i - j) / 2 = w := by omega
  simp only [hP, trihedralCoefficient, e1, e2, e3, e4, zpow_neg, zpow_natCast, ← inv_pow,
    inv_neg_one]
  ring

theorem trihedralCoefficient_one_zero_zero (q : ℂˣ) : trihedralCoefficient q 1 0 0 = 1 := by
  simp [trihedralCoefficient, balancedFactorial, balancedInt]

end QuantumGroup
