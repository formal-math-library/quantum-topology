import Canon.Lemmas.Links2.VertexModel.Bracket
import Canon.Published2.BracketModel
import Canon.Published2.VertexModel.Sanity

/-!
# Tests for the vertex model of the Kauffman bracket

The model is regular, a circle and a curl have the values of the Kauffman bracket, and for a square
root `u` of `-1` the weights are those of the vertex model of the Jones polynomial.  The unit `u`
does not matter for diagrams with as many ends at the top as at the bottom.
-/

namespace Published2.BracketModelSanity

open Diagram VertexModel BracketModel

variable {k : Type*} [CommRing k] (u A : kˣ)

/-- A strand can be straightened: the weights of the minima and of the maxima are inverse matrices.
-/
theorem sum_minimumWeight_mul_maximumWeight (a c : Bool) :
    ∑ b, minimumWeight u A a b * maximumWeight u A b c = if a = c then 1 else 0 := by
  cases a <;> cases c <;> simp [minimumWeight, maximumWeight, mul_mul_mul_comm (↑u⁻¹ : k)]

/-- The two labels of a minimum are different. -/
theorem minimumWeight_self (a : Bool) : minimumWeight u A a a = 0 := by
  cases a <;> rfl

/-- The weight of a maximum below a minimum does not depend on the unit `u`. -/
theorem minimumWeight_mul_maximumWeight (a b c d : Bool) :
    minimumWeight u A a b * maximumWeight u A c d =
      minimumWeight 1 A a b * maximumWeight 1 A c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [minimumWeight, maximumWeight, mul_mul_mul_comm (↑u⁻¹ : k)]

/-- The operators respect the moves of framed tangles. -/
theorem isRegular_model : (model u A).IsRegular := by
  refine isRegular_of_bracket (A := A) (fun a b c d => rfl) (fun a b c d => rfl) ?_ ?_
  · ext a b
    cases a <;> cases b <;>
      simp [model, minimumWeight, maximumWeight, Matrix.mul_apply, mul_mul_mul_comm (↑u⁻¹ : k)]
  · simp [model, minimumWeight, maximumWeight]
    linear_combination (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) * u.mul_inv

/-- The weight of a positive crossing of two strands with one label. -/
theorem weight_crossPos_self (a : Bool) : (model u A).weight .crossPos ![a, a] ![a, a] = A := by
  show (A : k) * (if a = a ∧ a = a then 1 else 0) +
    ↑A⁻¹ * (minimumWeight u A a a * maximumWeight u A a a) = A
  simp [minimumWeight_self]

/-- The weights of the crossings are those of the vertex model of the Jones polynomial. -/
theorem weight_crossPos (a b c d : Bool) :
    (model u A).weight .crossPos ![a, b] ![c, d] = VertexModelSanity.crossing A a b c d := by
  show (A : k) * _ + ↑A⁻¹ * (minimumWeight u A a b * maximumWeight u A c d) = _
  rw [minimumWeight_mul_maximumWeight]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [minimumWeight, maximumWeight, VertexModelSanity.crossing]
  ring

/-- For a square root `u` of `-1` the weights of the minima are those of the vertex model of the
Jones polynomial. -/
theorem minimumWeight_eq (hu : (u : k) ^ 2 = -1) (a b : Bool) :
    minimumWeight u A a b = VertexModelSanity.extremum A u a b := by
  have h : (↑u⁻¹ : k) = -u := by linear_combination (↑u⁻¹ : k) * hu - (u : k) * u.mul_inv
  cases a <;> cases b <;> simp [minimumWeight, VertexModelSanity.extremum, h]

/-- For a square root `u` of `-1` the weights of the maxima are the same as those of the minima. -/
theorem maximumWeight_eq (a b : Bool) :
    maximumWeight u A a b = VertexModelSanity.extremum A u a b := by
  cases a <;> cases b <;> simp [maximumWeight, VertexModelSanity.extremum]

/-! ### The unit `u` -/

/-- The exponent of `u` in the weights of an elementary piece. -/
def turning : Elementary → ℤ
  | .max => 1
  | .min => -1
  | _ => 0

/-- The weights of the pieces for `u` and for `1`. -/
theorem pieceWeight_model (e : Elementary) (x y : List Bool) :
    (model u A).pieceWeight e x y = ↑(u ^ turning e) * (model 1 A).pieceWeight e x y := by
  by_cases h : x.length = e.ends true ∧ y.length = e.ends false
  · obtain ⟨hx, hy⟩ := h
    obtain ⟨x, rfl⟩ : ∃ z : Fin (e.ends true) → Bool, List.ofFn z = x :=
      hx ▸ ⟨x.get, List.ofFn_get x⟩
    obtain ⟨y, rfl⟩ : ∃ z : Fin (e.ends false) → Bool, List.ofFn z = y :=
      hy ▸ ⟨y.get, List.ofFn_get y⟩
    rw [pieceWeight_ofFn, pieceWeight_ofFn]
    cases e
    · simp [turning, model, ofWeights]
    · simp [turning, model, ofWeights, minimumWeight_mul_maximumWeight u]
    · simp [turning, model, ofWeights, minimumWeight_mul_maximumWeight u]
    · have h (a b : Bool) : maximumWeight u A a b = ↑(u ^ (1 : ℤ)) * maximumWeight 1 A a b := by
        cases a <;> cases b <;> simp [maximumWeight]
      exact h _ _
    · have h (a b : Bool) : minimumWeight u A a b = ↑(u ^ (-1 : ℤ)) * minimumWeight 1 A a b := by
        cases a <;> cases b <;> simp [minimumWeight]
      exact h _ _
  · rw [pieceWeight_eq_zero _ h, pieceWeight_eq_zero _ h, mul_zero]

/-- The weights of the rows for `u` and for `1`. -/
theorem rowWeight_model (s : List Elementary) (x y : List Bool) :
    (model u A).rowWeight s x y = ↑(u ^ (s.map turning).sum) * (model 1 A).rowWeight s x y := by
  induction s generalizing x y with
  | nil => simp [rowWeight]
  | cons e s ih =>
    rw [rowWeight, rowWeight, ih, pieceWeight_model, List.map_cons, List.sum_cons, zpow_add,
      Units.val_mul, mul_mul_mul_comm]

/-- The state sums for `u` and for `1`. -/
theorem stateSum_model (w : List (List Elementary)) (x y : List Bool) :
    (model u A).stateSum w x y =
      ↑(u ^ (w.map fun s => (s.map turning).sum).sum) * (model 1 A).stateSum w x y := by
  induction w generalizing x with
  | nil => simp [stateSum]
  | cons s w ih =>
    simp only [stateSum, ih, rowWeight_model u, List.map_cons, List.sum_cons, zpow_add,
      Units.val_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_mul_mul_comm _ _ _ _

/-- **The unit `u` does not matter for links**, and for tangle diagrams with as many ends at the top
as at the bottom. -/
theorem operator_model {w : List (List Elementary)} {n : ℕ} (h : IsSliced w n n) :
    (model u A).operator w n n h = (model 1 A).operator w n n h := by
  have h₁ (e : Elementary) : 2 * turning e = e.ends false - e.ends true := by cases e <;> rfl
  have h₂ (s : List Elementary) :
      2 * (s.map turning).sum = simpleEnds s false - simpleEnds s true := by
    induction s with
    | nil => rfl
    | cons e s ih =>
      have := h₁ e
      simp only [simpleEnds, List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      linarith
  have h₃ {b t : ℕ} {w : List (List Elementary)} (h : IsSliced w b t) :
      2 * (w.map fun s => (s.map turning).sum).sum = (b : ℤ) - t := by
    induction w generalizing t with
    | nil =>
      obtain rfl : b = t := h
      simp
    | cons s w ih =>
      obtain ⟨rfl, h⟩ := h
      have := h₂ s
      have := ih h
      rw [List.map_cons, List.sum_cons]
      linarith
  have h₄ : (w.map fun s => (s.map turning).sum).sum = 0 := by
    have := h₃ h
    omega
  ext x y
  rw [operator_apply, operator_apply, stateSum_model, h₄, zpow_zero, Units.val_one, one_mul]

/-! ### Values -/

/-- A circle has the value `-A² - A⁻²`. -/
theorem operator_circle :
    (model u A).operator [[.max], [.min]] 0 0 (by decide) =
      (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) • 1 := by
  rw [operator_model]
  refine ((model 1 A).operator_two (n := 2) (by decide) (by decide)).trans ?_
  ext x y
  simp [operator_apply, stateSum_singleton, Matrix.mul_apply, rowWeight, pieceWeight_max,
    pieceWeight_min, Elementary.ends, sum_fin_two, Matrix.one_apply, funext_iff, model,
    minimumWeight, maximumWeight]
  ring

/-- A curl is `-A³` times a vertical strand. -/
theorem operator_curl :
    (model u A).operator [[.id, .max], [.crossPos, .id], [.id, .min]] 1 1 (by decide) =
      (-(A : k) ^ 3) • 1 := by
  have hA : (A : k) * ↑A⁻¹ = 1 := A.mul_inv
  rw [operator_model]
  refine ((model 1 A).operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).trans ?_
  ext x y
  simp only [operator_apply, stateSum_singleton, Matrix.mul_apply, rowWeight, pieceWeight_id,
    Elementary.ends, sum_fin_three]
  cases hx : x 0 <;> cases hy : y 0 <;>
    simp [Matrix.one_apply, funext_iff, model, minimumWeight, maximumWeight, hx, hy,
      pieceWeight_max, pieceWeight_min, pieceWeight_crossPos]
  · linear_combination ↑A⁻¹ * (A * ↑A⁻¹ + 1) * hA
  · ring

end Published2.BracketModelSanity
