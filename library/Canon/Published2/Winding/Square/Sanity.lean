import Canon.Lemmas.Links2.Winding.Square
import Canon.Published2.Winding.Square

/-!
# Tests for the index of a vector field around a square

The index is an integer, it is zero for a field without zeros in the whole square, and it adds up
when two fields are multiplied as complex numbers. The field that points away from the centre has
index one, its mirror image index minus one.
-/

namespace Published2.WindingTests

open Winding
open scoped unitInterval Real

/-- A continuous field without zeros on the whole square has index zero. -/
theorem squareIndex_eq_zero (w : C(Fin 2 → I, {z : ℂ // z ≠ 0})) :
    squareIndex (w.comp ⟨Subtype.val, continuous_subtype_val⟩) = 0 := by
  obtain ⟨L, hL⟩ := exists_log_homotopy (w.comp ⟨fun p : I × I => ![p.1, p.2], by fun_prop⟩)
  rw [squareIndex_eq_of_exp (l₀ := fun t => L (t, 0)) (l₁ := fun t => L (1, t))
    (l₂ := fun t => L (t, 1)) (l₃ := fun t => L (0, t)) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun _ => hL _) (fun _ => hL _) (fun _ => hL _) (fun _ => hL _)]
  simp

/-- The index is an integer. -/
theorem exists_squareIndex_eq_int (v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})) :
    ∃ k : ℤ, squareIndex v = k := by
  obtain ⟨l₀, h₀⟩ := exists_log (v.comp ⟨fun t => ⟨![t, 0], 1, Or.inl rfl⟩, by fun_prop⟩)
  obtain ⟨l₁, h₁⟩ := exists_log (v.comp ⟨fun t => ⟨![1, t], 0, Or.inr rfl⟩, by fun_prop⟩)
  obtain ⟨l₂, h₂⟩ := exists_log (v.comp ⟨fun t => ⟨![t, 1], 1, Or.inr rfl⟩, by fun_prop⟩)
  obtain ⟨l₃, h₃⟩ := exists_log (v.comp ⟨fun t => ⟨![0, t], 0, Or.inl rfl⟩, by fun_prop⟩)
  have e : Complex.exp ((l₀ 1 - l₀ 0) + (l₁ 1 - l₁ 0) - (l₂ 1 - l₂ 0) - (l₃ 1 - l₃ 0)) = 1 := by
    have c₀ := (v ⟨![0, 0], 0, Or.inl rfl⟩).2
    have c₁ := (v ⟨![1, 0], 0, Or.inr rfl⟩).2
    have c₂ := (v ⟨![1, 1], 0, Or.inr rfl⟩).2
    have c₃ := (v ⟨![0, 1], 0, Or.inl rfl⟩).2
    simp only [Complex.exp_add, Complex.exp_sub, h₀, h₁, h₂, h₃]
    change (v ⟨![1, 0], 0, Or.inr rfl⟩ : ℂ) / v ⟨![0, 0], 0, Or.inl rfl⟩ *
      (v ⟨![1, 1], 0, Or.inr rfl⟩ / v ⟨![1, 0], 0, Or.inr rfl⟩) /
      (v ⟨![1, 1], 0, Or.inr rfl⟩ / v ⟨![0, 1], 0, Or.inl rfl⟩) /
      (v ⟨![0, 1], 0, Or.inl rfl⟩ / v ⟨![0, 0], 0, Or.inl rfl⟩) = 1
    field_simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 e
  refine ⟨k, ?_⟩
  rw [squareIndex_eq_of_exp l₀.continuous l₁.continuous l₂.continuous l₃.continuous h₀ h₁ h₂ h₃, hk]
  have := Real.pi_ne_zero
  simp

/-- The index of the product of two fields, as complex valued functions, is the sum of their
indices. -/
theorem squareIndex_mul {u v w : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})}
    (h : ∀ p, (u p : ℂ) = v p * w p) : squareIndex u = squareIndex v + squareIndex w := by
  have hl : ∀ (v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})),
      ∃ l₀ l₁ l₂ l₃ : C(I, ℂ), (∀ t, Complex.exp (l₀ t) = v ⟨![t, 0], 1, Or.inl rfl⟩) ∧
        (∀ t, Complex.exp (l₁ t) = v ⟨![1, t], 0, Or.inr rfl⟩) ∧
        (∀ t, Complex.exp (l₂ t) = v ⟨![t, 1], 1, Or.inr rfl⟩) ∧
        ∀ t, Complex.exp (l₃ t) = v ⟨![0, t], 0, Or.inl rfl⟩ := fun v => by
    obtain ⟨l₀, h₀⟩ := exists_log (v.comp ⟨fun t => ⟨![t, 0], 1, Or.inl rfl⟩, by fun_prop⟩)
    obtain ⟨l₁, h₁⟩ := exists_log (v.comp ⟨fun t => ⟨![1, t], 0, Or.inr rfl⟩, by fun_prop⟩)
    obtain ⟨l₂, h₂⟩ := exists_log (v.comp ⟨fun t => ⟨![t, 1], 1, Or.inr rfl⟩, by fun_prop⟩)
    obtain ⟨l₃, h₃⟩ := exists_log (v.comp ⟨fun t => ⟨![0, t], 0, Or.inl rfl⟩, by fun_prop⟩)
    exact ⟨l₀, l₁, l₂, l₃, h₀, h₁, h₂, h₃⟩
  obtain ⟨a₀, a₁, a₂, a₃, ha₀, ha₁, ha₂, ha₃⟩ := hl v
  obtain ⟨b₀, b₁, b₂, b₃, hb₀, hb₁, hb₂, hb₃⟩ := hl w
  rw [squareIndex_eq_of_exp a₀.continuous a₁.continuous a₂.continuous a₃.continuous ha₀ ha₁ ha₂ ha₃,
    squareIndex_eq_of_exp b₀.continuous b₁.continuous b₂.continuous b₃.continuous hb₀ hb₁ hb₂ hb₃,
    squareIndex_eq_of_exp (l₀ := fun t => a₀ t + b₀ t) (l₁ := fun t => a₁ t + b₁ t)
      (l₂ := fun t => a₂ t + b₂ t) (l₃ := fun t => a₃ t + b₃ t) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (fun t => by rw [Complex.exp_add, ha₀, hb₀, h])
      (fun t => by rw [Complex.exp_add, ha₁, hb₁, h])
      (fun t => by rw [Complex.exp_add, ha₂, hb₂, h])
      (fun t => by rw [Complex.exp_add, ha₃, hb₃, h])]
  simp only [Complex.sub_im, Complex.add_im]
  ring

/-- The index of a field that is affine along each side is given by the angles between its values at
the corners `(0, 0)`, `(1, 0)`, `(1, 1)` and `(0, 1)`. -/
theorem squareIndex_affine {v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})} {a b c d : ℂ}
    (h₀ : ∀ t : I, (v ⟨![t, 0], 1, Or.inl rfl⟩ : ℂ) = AffineMap.lineMap a b (t : ℝ))
    (h₁ : ∀ t : I, (v ⟨![1, t], 0, Or.inr rfl⟩ : ℂ) = AffineMap.lineMap b c (t : ℝ))
    (h₂ : ∀ t : I, (v ⟨![t, 1], 1, Or.inr rfl⟩ : ℂ) = AffineMap.lineMap d c (t : ℝ))
    (h₃ : ∀ t : I, (v ⟨![0, t], 0, Or.inl rfl⟩ : ℂ) = AffineMap.lineMap a d (t : ℝ)) :
    squareIndex v = (Complex.arg (b / a) + Complex.arg (c / b) - Complex.arg (c / d) -
      Complex.arg (d / a)) / (2 * π) := by
  rw [squareIndex_eq_of_paths
    (γ₀ := v.comp ⟨fun t => ⟨![t, 0], 1, Or.inl rfl⟩, by fun_prop⟩)
    (γ₁ := v.comp ⟨fun t => ⟨![1, t], 0, Or.inr rfl⟩, by fun_prop⟩)
    (γ₂ := v.comp ⟨fun t => ⟨![t, 1], 1, Or.inr rfl⟩, by fun_prop⟩)
    (γ₃ := v.comp ⟨fun t => ⟨![0, t], 0, Or.inl rfl⟩, by fun_prop⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    windingNumber_segment h₀, windingNumber_segment h₁, windingNumber_segment h₂,
    windingNumber_segment h₃]
  simp only [sub_zero]
  ring

/-- The field that points away from the centre of the square has index one. -/
theorem squareIndex_centre {v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})}
    (h : ∀ p : Cube.boundary (Fin 2), (v p : ℂ) =
      2 * ((p : Fin 2 → I) 0 : ℝ) - 1 + (2 * ((p : Fin 2 → I) 1 : ℝ) - 1) * Complex.I) :
    squareIndex v = 1 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [squareIndex_affine (a := -1 - Complex.I) (b := 1 - Complex.I) (c := 1 + Complex.I)
    (d := -1 + Complex.I)]
  · have e₁ : (1 - Complex.I) / (-1 - Complex.I) = Complex.I := by
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
      linear_combination hI
    have e₂ : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
      linear_combination hI
    have e₃ : (1 + Complex.I) / (-1 + Complex.I) = -Complex.I := by
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
      linear_combination hI
    have e₄ : (-1 + Complex.I) / (-1 - Complex.I) = -Complex.I := by
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
      linear_combination -hI
    rw [e₁, e₂, e₃, e₄, Complex.arg_I, Complex.arg_neg_I]
    have := Real.pi_ne_zero
    field_simp
    ring
  all_goals
    intro t
    rw [h, AffineMap.lineMap_apply_module]
    simp
    ring

/-- The mirror image of that field, which points inwards on two opposite sides and outwards on the
others, has index minus one. -/
theorem squareIndex_saddle {v : C(Cube.boundary (Fin 2), {z : ℂ // z ≠ 0})}
    (h : ∀ p : Cube.boundary (Fin 2), (v p : ℂ) =
      2 * ((p : Fin 2 → I) 0 : ℝ) - 1 - (2 * ((p : Fin 2 → I) 1 : ℝ) - 1) * Complex.I) :
    squareIndex v = -1 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [squareIndex_affine (a := -1 + Complex.I) (b := 1 + Complex.I) (c := 1 - Complex.I)
    (d := -1 - Complex.I)]
  · have e₁ : (1 + Complex.I) / (-1 + Complex.I) = -Complex.I := by
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
      linear_combination hI
    have e₂ : (1 - Complex.I) / (1 + Complex.I) = -Complex.I := by
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
      linear_combination hI
    have e₃ : (1 - Complex.I) / (-1 - Complex.I) = Complex.I := by
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
      linear_combination hI
    have e₄ : (-1 - Complex.I) / (-1 + Complex.I) = Complex.I := by
      rw [div_eq_iff (fun h => by simpa using congrArg Complex.im h)]
      linear_combination -hI
    rw [e₁, e₂, e₃, e₄, Complex.arg_I, Complex.arg_neg_I]
    have := Real.pi_ne_zero
    field_simp
    ring
  all_goals
    intro t
    rw [h, AffineMap.lineMap_apply_module]
    simp
    ring

end Published2.WindingTests
