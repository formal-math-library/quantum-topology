import Canon.Lemmas.Links2.Winding.Basic
import Canon.Published2.Winding.Polygon

/-!
# Tests for the winding number of a polygon

About a point off the polygon it is the winding number of a path that runs round the polygon, and so
an integer. The regular star polygon `{n/k}` winds `k` times about its centre, in particular a
pentagram twice, and a square run through clockwise minus once. A polygon does not wind about a
point that a line separates from it.
-/

namespace Published2.WindingTests

open Winding
open scoped unitInterval Real

/-- A closed path that runs through the edges of the polygon one after the other, each with the same
time, has the winding number of the polygon. -/
theorem polygonWindingNumber_eq_windingNumber {n : ℕ} (P : Polygon ℂ n) {q : ℂ}
    (γ : C(I, {z : ℂ // z ≠ q})) (hn : 0 < n)
    (hγ : ∀ (i : Fin n) (s t : I), (t : ℝ) = (i + s) / n → (γ t : ℂ) = P.edgePath ℝ i (s : ℝ)) :
    polygonWindingNumber P q = windingNumber q γ := by
  obtain ⟨θ, hθ⟩ := exists_polar γ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let f : ℕ → ℝ := fun i => θ (Set.projIcc 0 1 zero_le_one (i / n : ℝ))
  have hmem : ∀ (i : Fin n) (s : I), ((i : ℝ) + s) / n ∈ I := fun i s =>
    ⟨by have := s.2.1; positivity, (div_le_one hn').2 (by
      have h₁ : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      linarith [s.2.2])⟩
  have key : ∀ i : Fin n, Complex.arg ((P (finRotate n i) - q) / (P i - q)) = f (i + 1) - f i := by
    intro i
    have h₁ := windingNumber_segment (q := q) (a := P i) (b := P (finRotate n i))
      (γ := γ.comp ⟨fun s => ⟨(i + s) / n, hmem i s⟩, by fun_prop⟩) fun s => hγ i s _ rfl
    rw [windingNumber_eq_of_polar (θ := fun s => θ ⟨(i + s) / n, hmem i s⟩) (by fun_prop)
      fun s => hθ _] at h₁
    have h₂ := (div_left_inj' (by positivity : 2 * π ≠ 0)).1 h₁
    rw [← h₂]
    have e₀ : Set.projIcc 0 1 zero_le_one ((i : ℝ) / n) = ⟨(i + (0 : I)) / n, hmem i 0⟩ := by
      rw [Set.projIcc_of_mem zero_le_one (by simpa using hmem i 0)]
      ext; simp
    have e₁ : Set.projIcc 0 1 zero_le_one ((i + 1 : ℕ) / n : ℝ) =
      ⟨(i + (1 : I)) / n, hmem i 1⟩ := by
      rw [Set.projIcc_of_mem zero_le_one (by simpa using hmem i 1)]
      ext; simp
    simp only [f, e₀, e₁]
  rw [polygonWindingNumber, windingNumber_eq_of_polar θ.continuous hθ]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => key i, Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i),
    Finset.sum_range_sub]
  simp [f, hn'.ne', Set.projIcc_right, Set.projIcc_left]

/-- The winding number of a polygon about a point that is none of its vertices is an integer. -/
theorem exists_polygonWindingNumber_eq_int {n : ℕ} (P : Polygon ℂ n) {q : ℂ} (hq : ∀ i, P i ≠ q) :
    ∃ k : ℤ, polygonWindingNumber P q = k := by
  have h₀ : ∀ i, P i - q ≠ 0 := fun i => sub_ne_zero.2 (hq i)
  set A : ℝ := ∑ i, Complex.arg ((P (finRotate n i) - q) / (P i - q)) with hA
  have h₁ : Circle.exp A = 1 := by
    ext
    have h : ∀ i, Complex.exp (Complex.arg ((P (finRotate n i) - q) / (P i - q)) * Complex.I) =
        ((P (finRotate n i) - q) / ‖P (finRotate n i) - q‖) / ((P i - q) / ‖P i - q‖) := fun i => by
      have e := Complex.norm_mul_exp_arg_mul_I ((P (finRotate n i) - q) / (P i - q))
      have n₁ : (‖P i - q‖ : ℂ) ≠ 0 := by simpa using h₀ i
      have n₂ : (‖P (finRotate n i) - q‖ : ℂ) ≠ 0 := by simpa using h₀ (finRotate n i)
      rw [norm_div, Complex.ofReal_div] at e
      have := h₀ i
      field_simp at e ⊢
      exact e
    rw [Circle.coe_exp, hA, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      Finset.prod_congr rfl fun i _ => h i, Finset.prod_div_distrib,
      Equiv.prod_comp (finRotate n) fun i => (P i - q) / (‖P i - q‖ : ℂ), div_self, Circle.coe_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (h₀ i) (by simpa using h₀ i)
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h₁
  refine ⟨k, ?_⟩
  rw [polygonWindingNumber, ← hA, hk, mul_div_cancel_right₀ _ (by positivity)]

/-- The regular star polygon `{n/k}` with `2 k < n`, which joins every `k`-th of `n` equally spaced
points of a circle, winds `k` times about the centre: a convex polygon once, a pentagram twice. -/
theorem polygonWindingNumber_star {n k : ℕ} (h : 2 * k < n) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    polygonWindingNumber
      (⟨fun i : Fin n => c + r * Complex.exp (2 * π * k * i / n * Complex.I)⟩ :
        Polygon ℂ n) c = k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  have key : ∀ i : Fin (m + 1), Complex.arg ((c + r * Complex.exp (2 * π * k *
      (finRotate (m + 1) i : ℕ) / (m + 1 : ℕ) * Complex.I) - c) / (c + r * Complex.exp (2 * π * k *
        (i : ℕ) / (m + 1 : ℕ) * Complex.I) - c)) = 2 * π * k / (m + 1 : ℕ) := by
    intro i
    have e : Complex.exp (2 * π * k * (finRotate (m + 1) i : ℕ) / (m + 1 : ℕ) * Complex.I) =
        Complex.exp (2 * π * k * (i : ℕ) / (m + 1 : ℕ) * Complex.I) *
          Complex.exp ((2 * π * k / (m + 1 : ℕ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · congr 1
        rw [finRotate_of_lt (by simp)]
        push_cast
        ring
      · rw [finRotate_last]
        refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
        push_cast at hm ⊢
        simp only [Fin.val_zero, Nat.cast_zero]
        field_simp
        ring
    rw [add_sub_cancel_left, add_sub_cancel_left, e, mul_div_mul_left _ _ hr',
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), Complex.arg_exp_mul_I, toIocMod_eq_self]
    have h₁ : (2 * k : ℝ) < (m + 1 : ℕ) := by exact_mod_cast h
    have h₂ : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    constructor
    · have : 0 ≤ 2 * π * k / (m + 1 : ℕ) := by positivity
      linarith [Real.pi_pos]
    · rw [div_le_iff₀ h₂]
      nlinarith [Real.pi_pos]
  rw [polygonWindingNumber, Finset.sum_congr rfl fun i _ =>
    key i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := Real.pi_ne_zero
  field_simp

/-- The square with the vertices `1`, `i`, `-1`, `-i` winds once about its centre. -/
theorem polygonWindingNumber_square :
    polygonWindingNumber (⟨![1, Complex.I, -1, -Complex.I]⟩ : Polygon ℂ 4) 0 = 1 := by
  have := Real.pi_ne_zero
  simp [polygonWindingNumber, Fin.sum_univ_four, neg_div, div_neg]
  field_simp
  norm_num

/-- With its vertices in the opposite order the square winds minus once about its centre. -/
theorem polygonWindingNumber_clockwise :
    polygonWindingNumber (⟨![1, -Complex.I, -1, Complex.I]⟩ : Polygon ℂ 4) 0 = -1 := by
  have := Real.pi_ne_zero
  simp [polygonWindingNumber, Fin.sum_univ_four, neg_div, div_neg]
  field_simp
  norm_num

/-- A polygon does not wind about a point that a line separates from it. -/
theorem polygonWindingNumber_eq_zero {n : ℕ} (P : Polygon ℂ n) {q u : ℂ}
    (h : ∀ i, 0 < ((P i - q) / u).re) : polygonWindingNumber P q = 0 := by
  have hu : u ≠ 0 ∨ n = 0 := by
    rcases n with - | n
    · exact Or.inr rfl
    · exact Or.inl fun h₀ => by simpa [h₀] using h 0
  have key : ∀ i, Complex.arg ((P (finRotate n i) - q) / (P i - q)) =
      Complex.arg ((P (finRotate n i) - q) / u) - Complex.arg ((P i - q) / u) := by
    intro i
    have hu : u ≠ 0 := hu.resolve_right fun h₀ => (h₀ ▸ i).elim0
    have h₁ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h i)))
    have h₂ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (h (finRotate n i))))
    have h₀ : ∀ i, (P i - q) / u ≠ 0 := fun i h₀ => by simpa [h₀] using h i
    rw [← div_div_div_cancel_right₀ hu, ← Complex.arg_coe_angle_toReal_eq_arg,
      Complex.arg_div_coe_angle (h₀ _) (h₀ i), ← Real.Angle.coe_sub,
        Real.Angle.toReal_coe_eq_self_iff]
    constructor <;> linarith
  rw [polygonWindingNumber, Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate n) fun i => Complex.arg ((P i - q) / u), sub_self, zero_div]

end Published2.WindingTests
