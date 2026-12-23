/-
The local identities of the reduced weights of the cyclic state sum.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Basic
import Canon.Lemmas.SpineCalculus.Dilogarithm.NegativePentagon
import Canon.Lemmas.StatementNotions.QuantumHyperbolic.RootShift

/-!
# Local identities of reduced weights

The weights of the cyclic state sum see the charges modulo `N` and carry the power `q 2 ^ p` in
place of the scalar of the charges.  They satisfy the pentagon identity with the factor
`r 13 ^ (2p)` of the edge that appears, and the lune and bubble relations with the factor
`q 2 ^ (2p)` of the two edges of that type.  A common sign of the three roots of a tetrahedron
changes a weight by that sign to the power `p`.

## Main results

* `SpineCalculus.TetComplex.phaseEq_cyclicSum_of_sq_eq`: their choice changes a sum by a phase.
* `SpineCalculus.Dilogarithm.reducedEntry_pentagon`: the pentagon identity.
* `SpineCalculus.Dilogarithm.reducedEntry_orthogonal`, `reducedEntry_bubble`: lune and bubble.
-/

noncomputable section

open Finset QuantumHyperbolic
open scoped Classical

namespace SpineCalculus.Dilogarithm

variable {N : ℕ}

variable [NeZero N]

omit [NeZero N] in
/-- The scalar of integral charges through the two ratios. -/
theorem chargeScalar_eq_ratio (q : Fin 3 → ℂ) (c₀ c₁ : ℤ) :
    chargeScalar N q c₀ c₁ =
      ((q 1 / -(q 2)) ^ (-c₁) * (q 0 / -(q 2)) ^ (-c₀)) ^ (N / 2) := by
  rw [chargeScalar, neg_div (q 2) (q 1), div_neg, ← inv_zpow' (q 0 / -(q 2)), inv_div]

/-- The pentagon identity of the kernels: five tetrahedra of one sign, charges modulo `N`. -/
theorem chargeKernel_pentagon (hN : Odd N) (P : Prop) [Decidable P] {q : Fin 5 → Fin 3 → ℂ}
    {u v : Fin 5 → ℂ} (hqu : ∀ t, q t 1 / -(q t 2) = u t) (hqv : ∀ t, q t 0 / -(q t 2) = v t)
    (hc : ∀ t, u t ^ N + v t ^ N = 1) (hu : ∀ t, u t ≠ 0) (hv : ∀ t, v t ≠ 0)
    (hu1 : u 1 = u 0 * u 2) (hu3 : u 3 = u 2 * u 4) (hv0 : v 0 = u 4 * v 1)
    (hv4 : v 4 = u 0 * v 3) (hv2 : v 2 = v 1 * v 3) {A B : Fin 5 → ZMod N}
    (hA1 : A 1 = A 2 + A 0) (hA3 : A 3 = A 4 + A 2) (hB1 : B 1 = B 0 + A 4)
    (hB3 : B 3 = B 4 + A 0) (hB2 : B 2 = B 1 + B 3) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β γ ε φ δ : ZMod N,
      ∑ m, ∑ n, ∑ k, chargeKernel N P (q 4) (A 4) (B 4) α β m n *
          chargeKernel N P (q 2) (A 2) (B 2) m γ ε k * chargeKernel N P (q 0) (A 0) (B 0) n k φ δ =
        ξ * ∑ g, chargeKernel N P (q 1) (A 1) (B 1) β γ g δ *
          chargeKernel N P (q 3) (A 3) (B 3) α g ε φ := by
  let x : Fin 5 → ℤ := fun t => ((A t).val : ℤ)
  let y : Fin 5 → ℤ := fun t => ((B t).val : ℤ)
  let a : Fin 5 → ℤ := ![x 0, x 2 + x 0, x 2, x 4 + x 2, x 4]
  let b : Fin 5 → ℤ := ![y 0, y 0 + x 4, (y 0 + x 4) + (y 4 + x 0), y 4 + x 0, y 4]
  have hA : ∀ t, ((a t : ℤ) : ZMod N) = A t := by
    intro t; fin_cases t <;> simp [a, x, hA1, hA3]
  have hB : ∀ t, ((b t : ℤ) : ZMod N) = B t := by
    intro t; fin_cases t <;> simp [b, x, y, hB1, hB2, hB3]
  obtain ⟨ξ, hξ, h⟩ : ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β γ ε φ δ : ZMod N,
      ∑ m, ∑ n, ∑ k, dilogEntry N P (q 4) (a 4) (b 4) α β m n *
          dilogEntry N P (q 2) (a 2) (b 2) m γ ε k * dilogEntry N P (q 0) (a 0) (b 0) n k φ δ =
        ξ * ∑ g, dilogEntry N P (q 1) (a 1) (b 1) β γ g δ *
          dilogEntry N P (q 3) (a 3) (b 3) α g ε φ := by
    by_cases hP : P
    · simp only [dilogEntry_congr (show P ↔ True from iff_true_intro hP)]
      exact dilogEntry_pentagon hN hqu hqv hc hu hv hu1 hu3 hv0 hv4 hv2 rfl rfl rfl rfl rfl
    · simp only [dilogEntry_congr (show P ↔ False from iff_false_intro hP)]
      exact dilogEntry_pentagon_neg hN hqu hqv hc hu hv hu1 hu3 hv0 hv4 hv2 rfl rfl rfl rfl rfl
  refine ⟨ξ, hξ, fun α β γ ε φ δ => ?_⟩
  let f : Fin 5 → ℂ := fun t => chargeScalar N (q t) (a t) (b t)
  have hf : f 4 * f 2 * f 0 = f 1 * f 3 := by
    simp only [f, chargeScalar_eq_ratio, hqu, hqv, ← mul_pow]
    congr 1
    simp only [hv4, hv0, hv2, hu1, hu3, a, b, Matrix.cons_val, neg_add, mul_zpow,
      zpow_add₀ (hu _), zpow_add₀ (hv _)]
    ring
  have h0 : f 1 * f 3 ≠ 0 := by
    simp only [f, chargeScalar_eq_ratio, hqu, hqv]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ (hu _)) (zpow_ne_zero _ (hv _))))
      (pow_ne_zero _ (mul_ne_zero (zpow_ne_zero _ (hu _)) (zpow_ne_zero _ (hv _))))
  have e := h α β γ ε φ δ
  simp only [dilogEntry, hA, hB] at e
  refine mul_left_cancel₀ h0 ?_
  calc _ = ∑ m, ∑ n, ∑ k, f 4 * chargeKernel N P (q 4) (A 4) (B 4) α β m n *
        (f 2 * chargeKernel N P (q 2) (A 2) (B 2) m γ ε k) *
        (f 0 * chargeKernel N P (q 0) (A 0) (B 0) n k φ δ) := by
        simp only [← hf, mul_sum]
        exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun k _ => by ring
    _ = _ := by
        rw [e]
        simp only [mul_sum]
        exact sum_congr rfl fun g _ => by simp only [f]; ring

/-- A factor of the roots comes out of a reduced weight as its `p`-th power. -/
theorem reducedEntry_smul (P : Prop) [Decidable P] {l : ℂ} (hl : l ≠ 0) (q : Fin 3 → ℂ)
    (A B α β γ δ : ZMod N) :
    reducedEntry N P (fun i => l * q i) A B α β γ δ =
      l ^ (N / 2) * reducedEntry N P q A B α β γ δ := by
  rw [reducedEntry, reducedEntry, chargeKernel_smul P hl, mul_pow, mul_assoc]

/-- The pentagon identity of the reduced weights: the powers of the numbers `r j k`, `j < k`,
satisfy the relations of Plücker, and the factor is the power of the one on the edge `13` that
appears. -/
theorem reducedEntry_pentagon (hN : Odd N) (P : Prop) [Decidable P] {r : Fin 5 → Fin 5 → ℂ}
    (hr : ∀ j k, j < k → r j k ≠ 0)
    (hplucker : ∀ i j k l, i < j → j < k → k < l →
      (r i j * r k l) ^ N + (r j k * r i l) ^ N = (r i k * r j l) ^ N)
    {A B : Fin 5 → ZMod N} (hA1 : A 1 = A 2 + A 0) (hA3 : A 3 = A 4 + A 2)
    (hB1 : B 1 = B 0 + A 4) (hB3 : B 3 = B 4 + A 0) (hB2 : B 2 = B 1 + B 3) :
    ∃ ξ : ℂ, ξ ^ N = 1 ∧ ∀ α β γ ε φ δ : ZMod N,
      let E := fun i j k l : Fin 5 => reducedEntry N P
        ![-(r i j * r k l), -(r j k * r i l), r i k * r j l]
      ∑ m, ∑ n, ∑ k, E 0 1 2 3 (A 4) (B 4) α β m n * E 0 1 3 4 (A 2) (B 2) m γ ε k *
          E 1 2 3 4 (A 0) (B 0) n k φ δ =
        ξ * r 1 3 ^ (2 * (N / 2)) *
          ∑ g, E 0 2 3 4 (A 1) (B 1) β γ g δ * E 0 1 2 4 (A 3) (B 3) α g ε φ := by
  let I : Fin 5 → Fin 4 → Fin 5 :=
    ![![1, 2, 3, 4], ![0, 2, 3, 4], ![0, 1, 3, 4], ![0, 1, 2, 4], ![0, 1, 2, 3]]
  let q : Fin 5 → Fin 3 → ℂ := fun t => ![-(r (I t 0) (I t 1) * r (I t 2) (I t 3)),
    -(r (I t 1) (I t 2) * r (I t 0) (I t 3)), r (I t 0) (I t 2) * r (I t 1) (I t 3)]
  have hlt : ∀ t (j k : Fin 4), j < k → I t j < I t k := by decide
  have hne : ∀ t i, q t i ≠ 0 := fun t i => by
    have h : ∀ a b c d : Fin 4, a < b → c < d → r (I t a) (I t b) * r (I t c) (I t d) ≠ 0 :=
      fun a b c d hab hcd => mul_ne_zero (hr _ _ (hlt t a b hab)) (hr _ _ (hlt t c d hcd))
    fin_cases i <;> simp [q, h]
  have hr' : ∀ j k, j < k → r j k ≠ 0 := hr
  obtain ⟨η, hη, hK⟩ := chargeKernel_pentagon hN P (q := q) (u := fun t => q t 1 / -(q t 2))
    (v := fun t => q t 0 / -(q t 2)) (fun _ => rfl) (fun _ => rfl) (fun t => by
      rw [div_pow, div_pow, ← add_div, hN.neg_pow,
        div_eq_one_iff_eq (neg_ne_zero.2 (pow_ne_zero _ (hne t 2)))]
      simp only [q, Matrix.cons_val, hN.neg_pow]
      linear_combination -hplucker _ _ _ _ (hlt t 0 1 (by decide)) (hlt t 1 2 (by decide))
        (hlt t 2 3 (by decide)))
    (fun t => div_ne_zero (hne t 1) (neg_ne_zero.2 (hne t 2)))
    (fun t => div_ne_zero (hne t 0) (neg_ne_zero.2 (hne t 2)))
    (by
      simp [q, I]
      field_simp [hr' 0 3 (by decide), hr' 1 3 (by decide), hr' 1 4 (by decide),
        hr' 2 4 (by decide)])
    (by
      simp [q, I]
      field_simp [hr' 0 2 (by decide), hr' 0 3 (by decide), hr' 1 3 (by decide),
        hr' 1 4 (by decide)])
    (by
      simp [q, I]
      field_simp [hr' 0 2 (by decide), hr' 0 3 (by decide), hr' 1 3 (by decide),
        hr' 2 4 (by decide)])
    (by
      simp [q, I]
      field_simp [hr' 0 2 (by decide), hr' 1 3 (by decide), hr' 1 4 (by decide),
        hr' 2 4 (by decide)])
    (by
      simp [q, I]
      field_simp [hr' 0 3 (by decide), hr' 2 4 (by decide), hr' 0 2 (by decide),
        hr' 1 4 (by decide)])
    hA1 hA3 hB1 hB3 hB2
  refine ⟨η, hη, fun α β γ ε φ δ => ?_⟩
  let X : Fin 5 → ℂ := fun t => q t 2 ^ (N / 2)
  have hX : X 4 * X 2 * X 0 = r 1 3 ^ (2 * (N / 2)) * (X 1 * X 3) := by
    rw [pow_mul]
    simp only [X, ← mul_pow]
    congr 1
    simp [q, I]
    ring
  intro E
  have hE4 : ∀ x y, E 0 1 2 3 x y = reducedEntry N P (q 4) x y := fun x y => rfl
  have hE2 : ∀ x y, E 0 1 3 4 x y = reducedEntry N P (q 2) x y := fun x y => rfl
  have hE0 : ∀ x y, E 1 2 3 4 x y = reducedEntry N P (q 0) x y := fun x y => rfl
  have hE1 : ∀ x y, E 0 2 3 4 x y = reducedEntry N P (q 1) x y := fun x y => rfl
  have hE3 : ∀ x y, E 0 1 2 4 x y = reducedEntry N P (q 3) x y := fun x y => rfl
  simp only [hE4, hE2, hE0, hE1, hE3, reducedEntry]
  calc _ = X 4 * X 2 * X 0 * ∑ m, ∑ n, ∑ k, chargeKernel N P (q 4) (A 4) (B 4) α β m n *
        chargeKernel N P (q 2) (A 2) (B 2) m γ ε k *
        chargeKernel N P (q 0) (A 0) (B 0) n k φ δ := by
        simp only [mul_sum]
        exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun k _ => by
          simp only [X]; ring
    _ = _ := by
        rw [hK, hX]
        simp only [mul_sum]
        exact sum_congr rfl fun g _ => by simp only [X]; ring

/-- The lune relation of the reduced weights: opposite signs and charges give, along two faces,
the power of the root of the two edges of the third type. -/
theorem reducedEntry_orthogonal (hN : Odd N) {P P' : Prop} [Decidable P] [Decidable P']
    (hP : P' ↔ ¬ P) {q : Fin 3 → ℂ} (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0)
    (h : ∀ i, q i ≠ 0) (A B : ZMod N) :
    (∀ α β α' β', ∑ γ, ∑ δ,
      reducedEntry N P q A B α β γ δ * reducedEntry N P' q (-A) (-B) α' β' γ δ =
        if α = α' ∧ β = β' then q 2 ^ (2 * (N / 2)) else 0) ∧
    ∀ γ δ γ' δ', ∑ α, ∑ β,
      reducedEntry N P q A B α β γ δ * reducedEntry N P' q (-A) (-B) α β γ' δ' =
        if γ = γ' ∧ δ = δ' then q 2 ^ (2 * (N / 2)) else 0 := by
  set a : ℤ := ((A.val : ℕ) : ℤ) with ha
  set b : ℤ := ((B.val : ℕ) : ℤ) with hb
  have hA : (a : ZMod N) = A := by simp [ha]
  have hB : (b : ZMod N) = B := by simp [hb]
  have hf : chargeScalar N q a b * chargeScalar N q (-a) (-b) = 1 :=
    chargeScalar_mul_neg (h 0) (h 1) (h 2)
  have key : ∀ α β γ δ α' β' γ' δ',
      reducedEntry N P q A B α β γ δ * reducedEntry N P' q (-A) (-B) α' β' γ' δ' =
        q 2 ^ (2 * (N / 2)) *
          (dilogEntry N P q a b α β γ δ * dilogEntry N P' q (-a) (-b) α' β' γ' δ') := by
    intro α β γ δ α' β' γ' δ'
    rw [dilogEntry, dilogEntry, Int.cast_neg, Int.cast_neg, hA, hB, reducedEntry, reducedEntry,
      two_mul, pow_add]
    linear_combination (-(q 2 ^ (N / 2)) * q 2 ^ (N / 2) * chargeKernel N P q A B α β γ δ *
      chargeKernel N P' q (-A) (-B) α' β' γ' δ') * hf
  have orth : (∀ α β α' β', ∑ γ, ∑ δ,
        dilogEntry N P q a b α β γ δ * dilogEntry N P' q (-a) (-b) α' β' γ δ =
          if α = α' ∧ β = β' then 1 else 0) ∧
      ∀ γ δ γ' δ', ∑ α, ∑ β,
        dilogEntry N P q a b α β γ δ * dilogEntry N P' q (-a) (-b) α β γ' δ' =
          if γ = γ' ∧ δ = δ' then 1 else 0 := by
    by_cases hp : P
    · exact ⟨dilogEntry_orthogonal_upper hN hq (h 0) (h 1) (h 2) hp (fun e => hP.1 e hp),
        dilogEntry_orthogonal_lower hN hq (h 0) (h 1) (h 2) hp (fun e => hP.1 e hp)⟩
    · have up := dilogEntry_orthogonal_upper (c₀ := -a) (c₁ := -b) hN hq (h 0) (h 1) (h 2)
        (hP.2 hp) hp
      have low := dilogEntry_orthogonal_lower (c₀ := -a) (c₁ := -b) hN hq (h 0) (h 1) (h 2)
        (hP.2 hp) hp
      simp only [neg_neg] at up low
      exact ⟨fun α β α' β' => by simpa only [mul_comm, eq_comm] using up α' β' α β,
        fun γ δ γ' δ' => by simpa only [mul_comm, eq_comm] using low γ' δ' γ δ⟩
  simp only [key, ← mul_sum, orth.1, orth.2, mul_ite, mul_one, mul_zero, implies_true, and_self]

/-- The bubble relation of the reduced weights: along three faces the factor gets one more
`N`. -/
theorem reducedEntry_bubble (hN : Odd N) {P P' : Prop} [Decidable P] [Decidable P']
    (hP : P' ↔ ¬ P) {q : Fin 3 → ℂ} (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0)
    (h : ∀ i, q i ≠ 0) (A B : ZMod N) :
    (∀ β β', ∑ α, ∑ γ, ∑ δ,
      reducedEntry N P q A B α β γ δ * reducedEntry N P' q (-A) (-B) α β' γ δ =
        if β = β' then N * q 2 ^ (2 * (N / 2)) else 0) ∧
    (∀ α α', ∑ β, ∑ γ, ∑ δ,
      reducedEntry N P q A B α β γ δ * reducedEntry N P' q (-A) (-B) α' β γ δ =
        if α = α' then N * q 2 ^ (2 * (N / 2)) else 0) ∧
    (∀ γ γ', ∑ δ, ∑ α, ∑ β,
      reducedEntry N P q A B α β γ δ * reducedEntry N P' q (-A) (-B) α β γ' δ =
        if γ = γ' then N * q 2 ^ (2 * (N / 2)) else 0) ∧
    ∀ δ δ', ∑ γ, ∑ α, ∑ β,
      reducedEntry N P q A B α β γ δ * reducedEntry N P' q (-A) (-B) α β γ δ' =
        if δ = δ' then N * q 2 ^ (2 * (N / 2)) else 0 := by
  obtain ⟨h₁, h₂⟩ := reducedEntry_orthogonal hN hP hq h A B
  refine ⟨fun β β' => ?_, fun α α' => ?_, fun γ γ' => ?_, fun δ δ' => ?_⟩
  all_goals
    simp only [h₁, h₂, true_and, and_true]
    split_ifs <;> simp

end SpineCalculus.Dilogarithm

namespace SpineCalculus.TetComplex

open Dilogarithm

variable {K : TetComplex} {N : ℕ} [NeZero N]

/-- Two choices of signs of the roots of the tetrahedra, both with powers of sum zero, give sums
equal up to a phase. -/
theorem phaseEq_cyclicSum_of_sq_eq (hN : Odd N) (ℓ : K.Tet → Equiv.Perm (Fin 4)) (r : K.Edge → ℂ)
    {q q' : K.Tet → Fin 3 → ℂ} (hne : ∀ t i, q t i ≠ 0) (hsq : ∀ t i, q' t i ^ 2 = q t i ^ 2)
    (hq : ∀ t, q t 0 ^ N + q t 1 ^ N + q t 2 ^ N = 0)
    (hq' : ∀ t, q' t 0 ^ N + q' t 1 ^ N + q' t 2 ^ N = 0)
    (c : K.Tet → Fin 4 → Fin 4 → ZMod N) :
    PhaseEq N (K.cyclicSum N ℓ r q' c) (K.cyclicSum N ℓ r q c) := by
  choose s hs hqs using fun t => eq_mul_of_sq_eq hN (hne t) (hsq t) (hq t) (hq' t)
  have hs2 : ∀ t, s t ^ 2 = 1 := fun t => by
    have h := hsq t 0
    rw [hqs t 0, mul_pow] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 (hne t 0)) (h.trans (one_mul _).symm)
  refine (PhaseEq.refl _).mul ⟨∏ t, s t ^ (N / 2), ?_, ?_⟩
  · rw [← prod_pow]
    refine prod_eq_one fun t _ => ?_
    rw [← pow_mul, show N / 2 * (2 * N) = 2 * (N / 2 * N) by ring, pow_mul, hs2, one_pow]
  · rw [cyclicContraction, cyclicContraction, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    rw [cyclicWeight, funext (hqs t)]
    exact reducedEntry_smul _ (hs t) _ _ _ _ _ _ _

end SpineCalculus.TetComplex

end
