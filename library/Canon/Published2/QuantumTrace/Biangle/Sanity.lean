import Canon.Lemmas.Links2.VertexModel.Bracket
import Canon.Published2.QuantumTrace.Biangle
import Canon.QuantumTrace.Trace

/-!
# Tests of the vertex model of the biangle
-/

namespace Published2.QuantumTraceBiangleTests

open _root_.Published2.QuantumTrace Skein Diagram VertexModel

variable {R : Type*} [CommRing R] (w : Rˣ)

/-- Value. The weights of a maximum. -/
theorem capWeight_values :
    capWeight w (-1) 1 = w ∧ capWeight w 1 (-1) = -(w : R) ^ 5 ∧ ∀ ε, capWeight w ε ε = (0 : R) :=
  ⟨rfl, rfl, fun _ => if_pos rfl⟩

/-- Link. The arcs with both ends on the top edge have the value of the arcs in an ideal triangle
with both ends on one side. -/
theorem capWeight_inv (ε₁ ε₂ : ℤˣ) : capWeight w⁻¹ ε₁ ε₂ = IsQuantumTrace.returnValue w ε₁ ε₂ := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · rfl
  · show -(↑w⁻¹ : R) ^ 5 = -((w⁻¹ ^ 5 : Rˣ) : R)
    rw [Units.val_pow_eq_pow_val]
  · rfl
  · rfl

/-- Property. The values `α` and `β` of the arcs with both ends on the top edge satisfy the
equations `α² + β² = A⁵ + A` and `α β = -A³` for `A = w⁻²`. -/
theorem capWeight_equations :
    capWeight w⁻¹ 1 (-1) ^ 2 + capWeight w⁻¹ (-1) 1 ^ 2 = ((↑(w⁻¹ ^ 2) : R) ^ 5 + ↑(w⁻¹ ^ 2)) ∧
      capWeight w⁻¹ 1 (-1) * capWeight w⁻¹ (-1) 1 = -(↑(w⁻¹ ^ 2) : R) ^ 3 := by
  obtain ⟨h₁, h₂, -⟩ := capWeight_values w⁻¹
  rw [h₁, h₂, Units.val_pow_eq_pow_val]
  constructor <;> ring

theorem crossWeight_one (x y : Fin 2 → ℤˣ) :
    crossWeight w 1 x y = (↑w⁻¹ : R) ^ 2 * (if x = y then 1 else 0) +
      (w : R) ^ 2 * (capWeight w⁻¹ (x 1) (x 0) * capWeight w (y 0) (y 1)) := by
  have h₁ : w ^ (-2 * ((1 : ℤˣ) : ℤ)) = w⁻¹ ^ 2 := by simp [zpow_neg]
  have h₂ : w ^ (2 * ((1 : ℤˣ) : ℤ)) = w ^ 2 := by simp
  rw [crossWeight, h₁, h₂, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

theorem crossWeight_neg_one (x y : Fin 2 → ℤˣ) :
    crossWeight w (-1) x y = (w : R) ^ 2 * (if x = y then 1 else 0) +
      (↑w⁻¹ : R) ^ 2 * (capWeight w⁻¹ (x 1) (x 0) * capWeight w (y 0) (y 1)) := by
  have h₁ : w ^ (-2 * ((-1 : ℤˣ) : ℤ)) = w ^ 2 := by simp
  have h₂ : w ^ (2 * ((-1 : ℤˣ) : ℤ)) = w⁻¹ ^ 2 := by simp [zpow_neg]
  rw [crossWeight, h₁, h₂, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- Value. The weights of the crossing whose strand from the bottom left to the top right passes
over. -/
theorem crossWeight_values :
    crossWeight w 1 ![1, 1] ![1, 1] = (↑w⁻¹ : R) ^ 2 ∧
    crossWeight w 1 ![-1, -1] ![-1, -1] = (↑w⁻¹ : R) ^ 2 ∧
    crossWeight w 1 ![-1, 1] ![-1, 1] = (0 : R) ∧
    crossWeight w 1 ![1, -1] ![1, -1] = (↑w⁻¹ : R) ^ 2 - (w : R) ^ 6 ∧
    crossWeight w 1 ![-1, 1] ![1, -1] = (w : R) ^ 2 ∧
    crossWeight w 1 ![1, -1] ![-1, 1] = (w : R) ^ 2 := by
  have h : (w : R) * ↑w⁻¹ = 1 := w.mul_inv
  obtain ⟨a₁, a₂, a₀⟩ := capWeight_values w
  obtain ⟨b₁, b₂, b₀⟩ := capWeight_values w⁻¹
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [crossWeight_one]
  · simp [a₀, b₀]
  · simp [a₀, b₀]
  · simp [a₁, b₂]
    linear_combination -((↑w⁻¹ : R) ^ 2 * ((w * ↑w⁻¹) ^ 2 + w * ↑w⁻¹ + 1)) * h
  · simp [a₂, b₁]
    linear_combination -(w : R) ^ 6 * h
  · simp [a₂, b₂]
    linear_combination (w : R) ^ 2 * ((w * ↑w⁻¹) ^ 4 + (w * ↑w⁻¹) ^ 3 + (w * ↑w⁻¹) ^ 2 + w * ↑w⁻¹ + 1) * h
  · simp [a₁, b₁]

/-- Property. A crossing has the weight zero unless its top and its bottom ends have equally many
states `+`. -/
theorem crossWeight_eq_zero (s : ℤˣ) {x y : Fin 2 → ℤˣ} (h : (x 0 : ℤ) + x 1 ≠ y 0 + y 1) :
    crossWeight w s x y = (0 : R) := by
  have hxy : x ≠ y := fun e => h (by rw [e])
  rw [crossWeight, if_neg hxy, mul_zero, zero_add]
  have h' : x 1 = x 0 ∨ y 0 = y 1 := by
    revert h
    generalize x 0 = a, x 1 = b, y 0 = c, y 1 = d
    revert a b c d
    decide
  rcases h' with e | e <;> rw [e] <;> simp [capWeight]

/-- Property. The vertex model is regular, so that its operators are invariants of framed
tangles. -/
theorem isRegular_biangleModel : (biangleModel w).IsRegular := by
  have h : (w : R) * ↑w⁻¹ = 1 := w.mul_inv
  obtain ⟨a₁, a₂, a₀⟩ := capWeight_values w
  obtain ⟨b₁, b₂, b₀⟩ := capWeight_values w⁻¹
  refine isRegular_of_bracket (A := w⁻¹ ^ 2) (fun a b c d => ?_) (fun a b c d => ?_) ?_ ?_
  · refine (crossWeight_one w _ _).trans ?_
    simp [funext_iff, biangleModel]
  · refine (crossWeight_neg_one w _ _).trans ?_
    simp [funext_iff, biangleModel]
  · ext a c
    have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    rw [Matrix.mul_apply, hu, Finset.sum_pair (by decide)]
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or c with rfl | rfl <;>
      simp [biangleModel, a₁, a₂, a₀, b₁, b₂, b₀]
    linear_combination ((w * ↑w⁻¹ : R) ^ 4 + (w * ↑w⁻¹) ^ 3 + (w * ↑w⁻¹) ^ 2 + w * ↑w⁻¹ + 1) * h
  · have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    rw [hu, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp [biangleModel, a₁, a₂, a₀, b₁, b₂, b₀]
    linear_combination -((w : R) ^ 4 + (↑w⁻¹ : R) ^ 4) * h

/-- Value. A circle has the value `-A² - A⁻²`. -/
theorem operator_circle :
    (biangleModel w).operator [[.max], [.min]] 0 0 (by decide) =
      (-(↑(w⁻¹ ^ 2) : R) ^ 2 - (↑(w ^ 2) : R) ^ 2) • 1 := by
  obtain ⟨a₁, a₂, a₀⟩ := capWeight_values w
  obtain ⟨b₁, b₂, b₀⟩ := capWeight_values w⁻¹
  have h : (w : R) * ↑w⁻¹ = 1 := w.mul_inv
  refine ((biangleModel w).operator_two (n := 2) (by decide) (by decide)).trans ?_
  ext x y
  simp [operator_apply, stateSum_singleton, Matrix.mul_apply, rowWeight, pieceWeight_max,
    pieceWeight_min, Elementary.ends, sum_fin_two, Matrix.one_apply, funext_iff, biangleModel,
    a₁, a₂, a₀, b₁, b₂, b₀]
  linear_combination -((w : R) ^ 4 + (↑w⁻¹ : R) ^ 4) * h

/-- Value. A curl at the crossing whose strand from the bottom left to the top right passes over is
`-A³` times a vertical strand. -/
theorem operator_curl :
    (biangleModel w).operator [[.id, .max], [.crossPos, .id], [.id, .min]] 1 1 (by decide) =
      (-(↑(w⁻¹ ^ 2) : R) ^ 3) • 1 := by
  obtain ⟨a₁, a₂, a₀⟩ := capWeight_values w
  obtain ⟨b₁, b₂, b₀⟩ := capWeight_values w⁻¹
  have h : (w : R) * ↑w⁻¹ = 1 := w.mul_inv
  refine ((biangleModel w).operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).trans ?_
  ext x y
  simp only [operator_apply, stateSum_singleton, Matrix.mul_apply, rowWeight, pieceWeight_id,
    Elementary.ends, sum_fin_three]
  rcases Int.units_eq_one_or (x 0) with hx | hx <;> rcases Int.units_eq_one_or (y 0) with hy | hy <;>
    simp [Matrix.one_apply, funext_iff, biangleModel, crossWeight_one, hx, hy, pieceWeight_max,
      pieceWeight_min, pieceWeight_crossPos, a₁, a₂, a₀, b₁, b₂, b₀]
  all_goals linear_combination ((w : R) ^ 5 * (↑w⁻¹ : R) ^ 3 * ((w * ↑w⁻¹) ^ 2 + w * ↑w⁻¹ + 1) -
    (↑w⁻¹ : R) ^ 6) * h

end Published2.QuantumTraceBiangleTests
