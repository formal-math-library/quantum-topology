/-
Tests for vertex models of link diagrams.
-/
import Canon.Lemmas.Links2.VertexModel.Bracket
import Canon.Published2.VertexModel
import Mathlib.Data.Complex.Basic

/-!
# Tests for vertex models of link diagrams

* The operator of a single piece has the weights of the piece as its entries, vertical strands have
  the identity, products of diagrams have the products of the operators, and diagrams side by side
  their tensor products.
* The vertex model of the Jones polynomial with `A = q^(1/4)` gives `-A² - A⁻²` to a circle and
  `-A³` to a curl.  It is regular.
* In a regular vertex model the two sides of a move can replace each other in every diagram.
* Vertex models that are not regular: one for each of the first two moves that respects all moves
  but this one.
-/

namespace Published2.VertexModelSanity

universe u v

open Diagram VertexModel

section Operators

variable {S : Type u} {k : Type v} [DecidableEq S] [CommSemiring k] [Fintype S]
  (M : VertexModel S k)

omit [Fintype S] in
/-- Value: the entries of the operator of a maximum beside a vertical strand. -/
theorem simpleOperator_max_id (a b c d : S) :
    M.simpleOperator [.max, .id] ![a] ![b, c, d] =
      M.weight .max ![] ![b, c] * if a = d then 1 else 0 := by
  refine (M.simpleOperator_apply [.max, .id] ![a] ![b, c, d]).trans ?_
  change M.rowWeight [.max, .id] [a] [b, c, d] = _
  simp [rowWeight, Elementary.ends, pieceWeight_max, pieceWeight_id]

/-- Property: the operator of a diagram with a single row is the operator of the row. -/
theorem operator_row (s : List Elementary)
    (h : IsSliced [s] (simpleEnds s false) (simpleEnds s true)) :
    M.operator [s] (simpleEnds s false) (simpleEnds s true) h = M.simpleOperator s := by
  ext x y
  rw [operator_apply, stateSum_singleton, simpleOperator_apply]

/-- Value: the operator of a single elementary piece has its weights as entries. -/
theorem operator_piece (e : Elementary) (h : IsSliced [[e]] (e.ends false) (e.ends true)) :
    M.operator [[e]] (e.ends false) (e.ends true) h = M.weight e := by
  ext x y
  rw [operator_apply, stateSum_singleton, rowWeight, rowWeight, if_pos, mul_one,
    List.take_of_length_le, List.take_of_length_le, pieceWeight_ofFn] <;> simp

/-- Property: the operator of vertical strands is the identity. -/
theorem operator_vertical (n : ℕ) (h : IsSliced [List.replicate n .id] n n) :
    M.operator [List.replicate n .id] n n h = 1 := by
  ext x y
  rw [operator_apply]
  exact (M.stateSum_replicate_id 1 List.length_ofFn _).trans
    (if_congr List.ofFn_injective.eq_iff rfl rfl)

/-- Property: the operator of a product of two diagrams is the product of their operators. -/
theorem operator_product {w w' : List (List Elementary)} {b n t : ℕ} (h : IsSliced w n t)
    (h' : IsSliced w' b n) (h'' : IsSliced (w ++ w') b t) :
    M.operator (w ++ w') b t h'' = M.operator w n t h * M.operator w' b n h' :=
  M.operator_append h h'

/-- Property: the operator of two diagrams side by side is the tensor product of their operators. -/
theorem operator_beside {w w' : List (List Elementary)} {b b' t t' : ℕ} (hw : w.length = w'.length)
    (h : IsSliced w b t) (h' : IsSliced w' b' t')
    (h'' : IsSliced (List.zipWith (· ++ ·) w w') (b + b') (t + t')) (x : Fin t → S)
    (x' : Fin t' → S) (y : Fin b → S) (y' : Fin b' → S) :
    M.operator (List.zipWith (· ++ ·) w w') (b + b') (t + t') h'' (Fin.append x x')
        (Fin.append y y') =
      M.operator w b t h x y * M.operator w' b' t' h' x' y' := by
  rw [operator_apply, operator_apply, operator_apply, List.ofFn_fin_append, List.ofFn_fin_append]
  exact M.stateSum_zipWith hw (by rwa [List.length_ofFn, List.length_ofFn])

/-- Property: the two sides of the move that exchanges the heights of two rows `s` and `s'` far from
each other have the same operator in every vertex model. -/
theorem operator_heights (s s' : List Elementary) {b b' t t' : ℕ} (h : IsSliced [s] b t)
    (h' : IsSliced [s'] b' t')
    (h₁ : IsSliced [s ++ List.replicate t' .id, List.replicate b .id ++ s'] (b + b') (t + t'))
    (h₂ : IsSliced [List.replicate t .id ++ s', s ++ List.replicate b' .id] (b + b') (t + t')) :
    M.operator [s ++ List.replicate t' .id, List.replicate b .id ++ s'] (b + b') (t + t') h₁ =
      M.operator [List.replicate t .id ++ s', s ++ List.replicate b' .id] (b + b') (t + t') h₂ := by
  have v (n : ℕ) : IsSliced [List.replicate n .id] n n := isSliced_replicate_id 1 n
  ext x y
  obtain ⟨⟨x, x'⟩, rfl⟩ := (Fin.appendEquiv t t').surjective x
  obtain ⟨⟨y, y'⟩, rfl⟩ := (Fin.appendEquiv b b').surjective y
  refine (operator_beside M (w := [s, List.replicate b .id]) (w' := [List.replicate t' .id, s']) rfl
    (isSliced_append h (v b)) (isSliced_append (v t') h') h₁ x x' y y').trans (Eq.trans ?_
    (operator_beside M (w := [List.replicate t .id, s]) (w' := [s', List.replicate b' .id]) rfl
      (isSliced_append (v t) h) (isSliced_append h' (v b')) h₂ x x' y y').symm)
  rw [M.operator_two h (v b), M.operator_two (v t') h', M.operator_two (v t) h,
    M.operator_two h' (v b'), operator_vertical, operator_vertical, operator_vertical,
    operator_vertical, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Property: in a regular vertex model the two sides of a move have the same operator wherever they
stand in a diagram.  Here the second move is made between the diagrams `u` above and `v` below, with
`l` vertical strands on the left and `r` on the right. -/
theorem operator_move_two (hM : M.IsRegular) {l r b t : ℕ} {u v : List (List Elementary)}
    (hu : IsSliced u (l + 2 + r) t) (hv : IsSliced v b (l + 2 + r))
    (h : IsSliced (u ++ (whisker l r [[.crossPos], [.crossNeg]] ++ v)) b t)
    (h' : IsSliced (u ++ v) b t) :
    M.operator (u ++ (whisker l r [[.crossPos], [.crossNeg]] ++ v)) b t h =
      M.operator (u ++ v) b t h' :=
  M.operator_replace (w' := []) (hw' := rfl) (hM.move_two.1.trans rfl) hu hv

end Operators

section Jones

variable {k : Type v} [CommRing k]

/-- The weights of the maxima and minima in the vertex model of the Jones polynomial. -/
def extremum (A : kˣ) (i : k) : Bool → Bool → k
  | true, false => -i * A
  | false, true => i * ↑A⁻¹
  | _, _ => 0

/-- The weights of the crossings in the vertex model of the Jones polynomial. -/
def crossing (A : kˣ) : Bool → Bool → Bool → Bool → k
  | true, true, true, true => A
  | false, false, false, false => A
  | true, false, false, true => ↑A⁻¹
  | false, true, true, false => ↑A⁻¹
  | false, true, false, true => A - ↑A⁻¹ ^ 3
  | _, _, _, _ => 0

/-- Example: the vertex model of the Jones polynomial.  The labels `true` and `false` are the signs
`+` and `-`, the number `A` is `q^(1/4)`, and `i` is a square root of `-1`. -/
def jones (A : kˣ) (i : k) : VertexModel Bool k :=
  ofWeights (extremum A i) (extremum A i) (crossing A) fun a b c d => crossing A⁻¹ b a d c

variable {A : kˣ} {i : k}

/-- Value: a circle has the value `-A² - A⁻²`. -/
theorem operator_jones_circle (hi : i ^ 2 = -1) :
    (jones A i).operator [[.max], [.min]] 0 0 (by decide) =
      (-(A : k) ^ 2 - (↑A⁻¹ : k) ^ 2) • 1 := by
  refine ((jones A i).operator_two (n := 2) (by decide) (by decide)).trans ?_
  ext x y
  simp [operator_apply, stateSum_singleton, Matrix.mul_apply, rowWeight, pieceWeight_max,
    pieceWeight_min, Elementary.ends, sum_fin_two, Matrix.one_apply, funext_iff, jones, extremum]
  linear_combination ((A : k) ^ 2 + (↑A⁻¹ : k) ^ 2) * hi

/-- Value: a curl is `-A³` times a vertical strand. -/
theorem operator_jones_curl (hi : i ^ 2 = -1) :
    (jones A i).operator [[.id, .max], [.crossPos, .id], [.id, .min]] 1 1 (by decide) =
      (-(A : k) ^ 3) • 1 := by
  refine ((jones A i).operator_three (n := 3) (m := 3) (by decide) (by decide) (by decide)).trans ?_
  ext x y
  simp only [operator_apply, stateSum_singleton, Matrix.mul_apply, rowWeight, pieceWeight_id,
    Elementary.ends, sum_fin_three]
  cases hx : x 0 <;> cases hy : y 0 <;>
    simp [Matrix.one_apply, funext_iff, jones, extremum, crossing, hx, hy, pieceWeight_max,
      pieceWeight_min, pieceWeight_crossPos]
  · linear_combination (A : k) ^ 3 * hi - i ^ 2 * A * ↑A⁻¹ ^ 2 * A.mul_inv
  · linear_combination (A : k) ^ 3 * hi

/-- Example: the vertex model of the Jones polynomial is regular. -/
theorem isRegular_jones (hi : i ^ 2 = -1) : (jones A i).IsRegular := by
  have hA : (A : k) * ↑A⁻¹ = 1 := A.mul_inv
  refine isRegular_of_bracket (A := A) (fun a b c d => ?_) (fun a b c d => ?_) ?_ ?_
  · cases a <;> cases b <;> cases c <;> cases d <;> simp [jones, extremum, crossing]
    · linear_combination -(↑A⁻¹ : k) ^ 3 * hi
    · linear_combination (↑A⁻¹ : k) * hi + ↑A⁻¹ * i ^ 2 * hA
    · linear_combination (↑A⁻¹ : k) * hi + ↑A⁻¹ * i ^ 2 * hA
    · linear_combination -(A : k) * hi - A * i ^ 2 * hA
  · cases a <;> cases b <;> cases c <;> cases d <;> simp [jones, extremum, crossing]
    · linear_combination -(↑A⁻¹ : k) * hi - ↑A⁻¹ * i ^ 2 * hA
    · linear_combination (A : k) * hi + A * i ^ 2 * hA
    · linear_combination (A : k) * hi + A * i ^ 2 * hA
    · linear_combination -(A : k) ^ 3 * hi
  · ext a b
    cases a <;> cases b <;> simp [jones, extremum, Matrix.mul_apply]
    · linear_combination -hi - i ^ 2 * hA
    · linear_combination -hi - i ^ 2 * hA
  · simp [jones, extremum]
    linear_combination ((A : k) ^ 2 + (↑A⁻¹ : k) ^ 2) * hi

end Jones

/-- Non-example: the strands keep their labels at crossings, and the weight of a maximum depends on
the order of its two labels. -/
def unbalanced : VertexModel Bool (ZMod 5) :=
  ofWeights (fun a b => if a = b then 0 else if a then 2 else 1)
    (fun a b => if a = b then 0 else if a then 1 else 3)
    (fun a b c d => if a = d ∧ b = c then 1 else 0) fun a b c d => if a = d ∧ b = c then 1 else 0

/-- Non-example: the value of a curl depends on its side. -/
theorem not_isRegular_unbalanced : ¬ unbalanced.IsRegular := fun h => by
  have := h.move_one.1
  revert this
  decide

/-- Non-example: all crossings have the weight `0`, and the two ends of a maximum or a minimum have
the same label. -/
def uncrossed : VertexModel Bool (ZMod 2) :=
  ofWeights (fun a b => if a = b then 1 else 0) (fun a b => if a = b then 1 else 0)
    (fun _ _ _ _ => 0) fun _ _ _ _ => 0

/-- Non-example: two crossings do not cancel when their weights vanish. -/
theorem not_isRegular_uncrossed : ¬ uncrossed.IsRegular := fun h => by
  have := h.move_two.1
  revert this
  decide

end Published2.VertexModelSanity
