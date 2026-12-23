import Canon.Other.Proofs.Lemmas.TQFT.Surface.PotentialExamples.Saddles
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Four circles with a threefold symmetry

Holes at the cube roots of unity in a disc, with strengths `1, 2, 2` of logarithmic poles: two
saddles separated by a regular value, on a bordism which a rotation makes invariant under a cyclic
permutation of three of its circles.

## Main results

* `exists_symmetric_three_one`: three circles to one;
* `exists_symmetric_one_three`: one circle to three.
-/

open Set Filter CategoryTheory Canon.Manifold
open scoped Manifold Topology ContDiff

noncomputable section

namespace Canon.TQFT

/-- There is a primitive third root of unity on the circle. -/
theorem exists_circle_sq_add_self : ∃ ζ : Circle, (ζ : ℂ) ^ 2 + ζ + 1 = 0 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2
    (Complex.norm_eq_one_of_pow_eq_one h.pow_eq_one (by norm_num))⟩, ?_⟩
  have := h.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at this
  linear_combination this

/-- The bounds on `√21` and on the two saddle values of the symmetric potential. -/
theorem symmetric_saddle_values {x₁ x₂ : ℝ} (h₁ : x₁ = (1 - √21) / 10)
    (h₂ : x₂ = (1 + √21) / 10) :
    (0 < |x₁ - 1| * (x₁ ^ 2 + x₁ + 1) ^ 2 ∧ |x₁ - 1| * (x₁ ^ 2 + x₁ + 1) ^ 2 < 1) ∧
      1 < |x₂ - 1| * (x₂ ^ 2 + x₂ + 1) ^ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 21 by norm_num)
  have hlo : (4.58 : ℝ) < √21 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : √21 < 4.59 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have e₁ : x₁ ^ 2 + x₁ + 1 = 6 / 5 * (x₁ + 1) := by rw [h₁]; nlinarith
  have e₂ : x₂ ^ 2 + x₂ + 1 = 6 / 5 * (x₂ + 1) := by rw [h₂]; nlinarith
  have a₁ : |x₁ - 1| = 1 - x₁ := by rw [abs_of_neg (by linarith)]; ring
  have a₂ : |x₂ - 1| = 1 - x₂ := by rw [abs_of_neg (by linarith)]; ring
  rw [e₁, e₂, a₁, a₂]
  refine ⟨⟨mul_pos (by linarith) (pow_pos (by linarith) 2), ?_⟩, ?_⟩
  · calc (1 - x₁) * (6 / 5 * (x₁ + 1)) ^ 2 ≤ 1.4 * (6 / 5 * 0.66) ^ 2 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (sq_nonneg _)
          (by norm_num)
      _ < 1 := by norm_num
  · calc (1 : ℝ) < 0.44 * (6 / 5 * 1.55) ^ 2 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
          (sq_nonneg _) (by linarith)

/-- The symmetric potential with either sign on discs with three holes at the cube roots of
unity, for the holes on the side given by the sign. -/
theorem exists_symmetric_function {p q : ℕ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (c : Fin p → Option (Fin 3)) (d : Fin q → Option (Fin 3))
    (h : Function.Bijective (Sum.elim c d))
    (hc : ∀ i, 0 < (c i).elim (-(5 * s)) ![s, 2 * s, 2 * s])
    (hd : ∀ j, (d j).elim (-(5 * s)) ![s, 2 * s, 2 * s] < 0) :
    ∃ (D : HoledDisc 3) (ζ : Circle) (f : (D.bordism c d h).carrier → ℝ) (t : ℝ),
      (∀ i, (ζ : ℂ) * D.centre i = D.centre (i + 1)) ∧
      IsAdaptedMorseFunction (collarModel 1) f (D.bordism c d h).inBoundary
        (D.bordism c d h).outBoundary ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ t) ∧
      (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧ f x₁ < t ∧ t < f x₂) ∧
      ∀ x, IsCriticalPoint (collarModel 1) f x → ¬IsLocalMax f x ∧ ¬IsLocalMin f x := by
  obtain ⟨ζ, hζ⟩ := exists_circle_sq_add_self
  set a : Fin 3 → ℂ := ![1, (ζ : ℂ), (ζ : ℂ) ^ 2]
  set w : Fin 3 → ℝ := ![s, 2 * s, 2 * s]
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hζ3 : (ζ : ℂ) ^ 3 = 1 := by linear_combination ((ζ : ℂ) - 1) * hζ
  have hζ1 : (ζ : ℂ) ≠ 1 := fun h1 ↦ by rw [h1] at hζ; norm_num at hζ
  have hζ2 : (ζ : ℂ) ^ 2 ≠ 1 := fun h1 ↦ hζ1 (by linear_combination hζ3 - (ζ : ℂ) * h1)
  have hζ12 : (ζ : ℂ) ≠ (ζ : ℂ) ^ 2 := fun h1 ↦ hζ1 (mul_left_cancel₀ (show (ζ : ℂ) ≠ 0 by simp)
    (by linear_combination -h1))
  have ha : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hζ1 hij).elim | exact (hζ1 hij.symm).elim | exact (hζ2 hij).elim |
        exact (hζ2 hij.symm).elim | exact (hζ12 hij).elim | exact (hζ12 hij.symm).elim
  have hw : ∀ i, w i ≠ 0 := by intro i; fin_cases i <;> simp [w, hs0]
  have hsum : ∑ i, w i = 5 * s := by simp [w, Fin.sum_univ_three]; ring
  have hpair : ∀ z : ℂ, (z - ζ) * (z - (ζ : ℂ) ^ 2) = z ^ 2 + z + 1 := fun z ↦ by
    linear_combination -z * hζ + hζ3
  have hrange : ∀ z, z ∉ range a ↔ z - 1 ≠ 0 ∧ z - ζ ≠ 0 ∧ z - (ζ : ℂ) ^ 2 ≠ 0 := fun z ↦ by
    simp [a, sub_eq_zero]
    tauto
  set x₁ : ℝ := (1 - √21) / 10 with h₁
  set x₂ : ℝ := (1 + √21) / 10 with h₂
  have hvals := symmetric_saddle_values h₁ h₂
  have hreal : ∀ x : ℝ, 0 < |x - 1| * (x ^ 2 + x + 1) ^ 2 →
      (x : ℂ) ∉ range a ∧ logSum a w x = s * Real.log (|x - 1| * (x ^ 2 + x + 1) ^ 2) := by
    intro x hx
    have hq : (0 : ℝ) < x ^ 2 + x + 1 := by nlinarith [sq_nonneg (2 * x + 1)]
    have hx1 : |x - 1| ≠ 0 := fun h0 ↦ by simp [h0] at hx
    have hab : ‖(x : ℂ) - ζ‖ * ‖(x : ℂ) - (ζ : ℂ) ^ 2‖ = x ^ 2 + x + 1 := by
      rw [← norm_mul, hpair]
      norm_cast
      exact abs_of_pos hq
    have hne : ‖(x : ℂ) - ζ‖ ≠ 0 ∧ ‖(x : ℂ) - (ζ : ℂ) ^ 2‖ ≠ 0 :=
      mul_ne_zero_iff.1 (hab.symm ▸ hq.ne')
    refine ⟨(hrange _).2 ⟨?_, norm_ne_zero_iff.1 hne.1, norm_ne_zero_iff.1 hne.2⟩, ?_⟩
    · exact_mod_cast abs_ne_zero.1 hx1
    · have h1 : ‖(x : ℂ) - 1‖ = |x - 1| := by norm_cast
      simp only [logSum, Fin.sum_univ_three, a, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h1]
      rw [Real.log_mul hx1 (pow_ne_zero 2 hq.ne'), Real.log_pow, ← hab,
        Real.log_mul hne.1 hne.2]
      push_cast
      ring
  obtain ⟨hr₁, hv₁⟩ := hreal x₁ hvals.1.1
  obtain ⟨hr₂, hv₂⟩ := hreal x₂ (one_pos.trans hvals.2)
  have hl₁ := Real.log_neg hvals.1.1 hvals.1.2
  have hl₂ := Real.log_pos hvals.2
  obtain ⟨z₁, z₂, hz, hz₁, hz₂⟩ : ∃ z₁ z₂ : ℝ, (∀ z : ℂ,
      z = z₁ ∨ z = z₂ ↔ z = x₁ ∨ z = x₂) ∧ logSum a w z₁ < 0 ∧ 0 < logSum a w z₂ := by
    rcases hs with rfl | rfl
    · exact ⟨x₁, x₂, fun z ↦ Iff.rfl, by linarith, by linarith⟩
    · exact ⟨x₂, x₁, fun z ↦ or_comm, by linarith, by linarith⟩
  have hs21 : ((√21 : ℝ) : ℂ) ^ 2 = 21 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hfac : ∀ z : ℂ, (s : ℂ) * (5 * z ^ 2 - z - 1) = 5 * s * ((z - x₁) * (z - x₂)) := fun z ↦ by
    simp only [h₁, h₂]
    push_cast
    linear_combination (s : ℂ) / 20 * hs21
  have hzero : ∀ z : ℂ, (s : ℂ) * (5 * z ^ 2 - z - 1) = 0 ↔ z = z₁ ∨ z = z₂ := fun z ↦ by
    rw [hz, hfac]
    simp [hs0, sub_eq_zero]
  have hza : ∀ z : ℂ, z = z₁ ∨ z = z₂ → z ∉ range a := fun z hz' ↦ by
    rcases (hz z).1 hz' with rfl | rfl <;> assumption
  have hder : ∀ z : ℂ, z = z₁ ∨ z = z₂ → (s : ℂ) * (10 * z - 1) ≠ 0 := fun z hz' ↦ by
    refine mul_ne_zero (by simpa using hs0) ?_
    rcases (hz z).1 hz' with rfl | rfl
    · rw [show (10 : ℂ) * x₁ - 1 = -(√21 : ℝ) by rw [h₁]; push_cast; ring]
      simp
    · rw [show (10 : ℂ) * x₂ - 1 = (√21 : ℝ) by rw [h₂]; push_cast; ring]
      simp
  obtain ⟨r₁, hr, key⟩ := exists_saddle_function (p := p) (q := q) ha hw
    (hsum.symm ▸ mul_ne_zero (by norm_num) hs0)
    (N := fun z ↦ (s : ℂ) * (5 * z ^ 2 - z - 1)) (N' := fun z ↦ (s : ℂ) * (10 * z - 1))
    (Q := fun z ↦ (z - 1) * ((z - ζ) * (z - (ζ : ℂ) ^ 2))) (z₁ := z₁) (z₂ := z₂)
    (fun z hz' ↦ by
      obtain ⟨n₁, n₂, n₃⟩ := (hrange z).1 hz'
      simp only [logSumSlope, Fin.sum_univ_three, a, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      push_cast
      field_simp
      linear_combination (-3 * (s : ℂ) * z + 2 * s) * hζ + (s : ℂ) * hζ3)
    (fun z hz' ↦ by
      obtain ⟨n₁, n₂, n₃⟩ := (hrange z).1 hz'
      exact mul_ne_zero n₁ (mul_ne_zero n₂ n₃))
    (by fun_prop)
    (fun z ↦ by
      have := ((((hasDerivAt_id z).pow 2).const_mul (5 : ℂ)).sub (hasDerivAt_id z)).sub_const 1
      refine (this.const_mul (s : ℂ)).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat]
      ring)
    hzero (hza _ (.inl rfl)) (hza _ (.inr rfl)) (hder _ (.inl rfl)) (hder _ (.inr rfl))
    hz₁ hz₂ (sub_one_lt _) (lt_add_one _) one_pos
  obtain ⟨D, hD, hDr, hDR⟩ := exists_holedDisc ha hr
  obtain ⟨f, α, β, -, hf, ht, hreg, htwo, hsad, -⟩ := key D hD hDr hDR c d h
    (fun i ↦ hsum.symm ▸ hc i) (fun j ↦ hsum.symm ▸ hd j)
  refine ⟨D, ζ, f, _, fun i ↦ ?_, hf, ht, hreg, htwo, hsad⟩
  fin_cases i <;> simp [hD, a, pow_two]
  linear_combination hζ3

/-- There is a bordism from three circles to one with two saddles on either side of a regular
value, unchanged by a cyclic permutation of the incoming circles. -/
theorem exists_symmetric_three_one :
    ∃ (W : Bordism (circlePower 3).manifold (circlePower 1).manifold) (f : W.carrier → ℝ) (t : ℝ)
      (ρ : (circlePower 3).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower 3).manifold.carrier)
      (hρ : _),
      IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ t) ∧
      (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧ f x₁ < t ∧ t < f x₂) ∧
      (∀ x, IsCriticalPoint (collarModel 1) f x → ¬IsLocalMax f x ∧ ¬IsLocalMin f x) ∧
      (∀ i u, ρ (circlePowerIncl 3 i u) ∈ range (circlePowerIncl 3 (i + 1))) ∧
      Bord.ofDiffeomorph ρ hρ ≫ Bord.homMk (X := circlePower 3) (Y := circlePower 1) W =
        Bord.homMk W := by
  obtain ⟨D, ζ, f, t, hrot, hf, ht, hreg, htwo, hsad⟩ := exists_symmetric_function 1 (.inl rfl)
    (p := 3) (q := 1) some (fun _ ↦ none : Fin 1 → Option (Fin 3))
    (by decide) (fun i ↦ by fin_cases i <;> simp) (fun _ ↦ by norm_num)
  obtain ⟨ρ, hρ, τ, hτ, hρi, -, hrel⟩ := D.exists_rotation_relation some
    (fun _ ↦ none : Fin 1 → Option (Fin 3)) (by decide)
    (ζ := ζ) (π := Equiv.addRight 1) (σ := Equiv.addRight 1) (σ' := Equiv.refl _) hrot
    (fun _ ↦ rfl) fun _ ↦ rfl
  refine ⟨_, f, t, ρ, hρ, hf, ht, hreg, htwo, hsad, hρi, hrel.trans ?_⟩
  rw [ofDiffeomorph_circlePower_one τ hτ, Category.comp_id]

/-- There is a bordism from one circle to three with two saddles on either side of a regular
value, unchanged by a cyclic permutation of the outgoing circles. -/
theorem exists_symmetric_one_three :
    ∃ (W : Bordism (circlePower 1).manifold (circlePower 3).manifold) (f : W.carrier → ℝ) (t : ℝ)
      (ρ : (circlePower 3).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circlePower 3).manifold.carrier)
      (hρ : _),
      IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary ∧
      t ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, IsCriticalPoint (collarModel 1) f x → f x ≠ t) ∧
      (∃ x₁ x₂, {x | IsCriticalPoint (collarModel 1) f x} = {x₁, x₂} ∧ f x₁ < t ∧ t < f x₂) ∧
      (∀ x, IsCriticalPoint (collarModel 1) f x → ¬IsLocalMax f x ∧ ¬IsLocalMin f x) ∧
      (∀ i u, ρ (circlePowerIncl 3 i u) ∈ range (circlePowerIncl 3 (i + 1))) ∧
      Bord.homMk (X := circlePower 1) (Y := circlePower 3) W ≫ Bord.ofDiffeomorph ρ hρ =
        Bord.homMk W := by
  obtain ⟨D, ζ, f, t, hrot, hf, ht, hreg, htwo, hsad⟩ := exists_symmetric_function (-1) (.inr rfl)
    (p := 1) (q := 3) (fun _ ↦ none : Fin 1 → Option (Fin 3)) some
    (by decide) (fun _ ↦ by norm_num) (fun i ↦ by fin_cases i <;> simp)
  obtain ⟨τ, hτ, ρ, hρ, -, hρi, hrel⟩ := D.exists_rotation_relation
    (fun _ ↦ none : Fin 1 → Option (Fin 3)) some (by decide)
    (ζ := ζ) (π := Equiv.addRight 1) (σ := Equiv.refl _) (σ' := Equiv.addRight 1) hrot
    (fun _ ↦ rfl) fun _ ↦ rfl
  refine ⟨_, f, t, ρ, hρ, hf, ht, hreg, htwo, hsad, hρi, hrel.symm.trans ?_⟩
  rw [ofDiffeomorph_circlePower_one τ hτ, Category.id_comp]

end Canon.TQFT
