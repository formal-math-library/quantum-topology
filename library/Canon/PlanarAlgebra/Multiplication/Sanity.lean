/-
Tests for the multiplication tangle.
-/
import Canon.PlanarAlgebra.Multiplication
import Canon.PlanarAlgebra.Basic
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.Lemmas.PlanarAlgebra.TensorOperations

/-!
# Tests for the multiplication tangle

The tests check `PlanarAlgebraB.TangleB.multiplication` against the multiplication tangle `M_k`
of the source.

* The picture: `M_k` is given by two slices, the disc `D1` above the disc `D2`, with no cup and
  no cap; its internal discs are `D1` and `D2`, once each; with both discs replaced by vertical
  strings it becomes the identity tangle, in every tensor evaluation.
* The product: with labels `x` and `y` put on `D1` and `D2`, the tangle is the stacking of the
  boxes `x` and `y`; its tensor evaluation is the product of the matrices of `x` and `y`, and its
  image in any general planar algebra is the product of the images of the two boxes.
* What it is not: it is not the empty tangle, nor a tangle with one disc; for `k ≥ 1` it is not
  the tangle with `D2` above `D1`, while for `k = 0` the two discs have no strings and may
  exchange heights.
* The tangle drawn in the source, `k = 5`.
-/

namespace PlanarAlgebraB

namespace MultiplicationSanity

universe u v w

open MultiplicationDisc

/-- The labels `x` on the disc `D1` and `y` on the disc `D2`. -/
def assign {L : ℕ → Type u} {k : ℕ} (x y : L k) : ∀ j, MultiplicationDisc k j → L j
  | _, ⟨0, rfl⟩ => x
  | _, ⟨1, rfl⟩ => y

/-- The two slices of the multiplication tangle fit between `k` and `k` end points. -/
theorem valid_word (k : ℕ) :
    Valid false k [(Slice.box 0 upper : Slice (MultiplicationDisc k)), Slice.box 0 lower] k := by
  refine ⟨⟨Nat.le_of_eq (Nat.zero_add k), rfl⟩, ⟨?_, rfl⟩, ?_⟩
  · show 0 + k ≤ k - k + k
    omega
  · show k - k + k - k + k = k
    omega

/-! ### The picture -/

/-- The multiplication tangle is the class of two slices: the box `D1` above the box `D2`, both
with no string on their left; there is no cup and no cap. -/
theorem multiplication_eq_ofWord (k : ℕ) :
    TangleB.multiplication k =
      TangleB.ofWord [Slice.box 0 upper, Slice.box 0 lower] (valid_word k) :=
  rfl

/-- The internal discs of the multiplication tangle are `D1` and `D2`, once each. -/
theorem labels_multiplication (k : ℕ) :
    (TangleB.multiplication k).labels =
      {(⟨k, upper⟩ : Sigma (MultiplicationDisc k)), ⟨k, lower⟩} :=
  rfl

/-- The multiplication tangle has exactly two internal discs. -/
theorem card_labels_multiplication (k : ℕ) : (TangleB.multiplication k).labels.card = 2 :=
  rfl

section Tensor

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I]

/-- The tensor evaluation of the multiplication tangle is the product of the matrix of `D1` and
the matrix of `D2`, in this order. -/
theorem eval_multiplication (k : ℕ)
    (τ : ∀ j, MultiplicationDisc k j → Matrix (Fin j → I) (Fin j → I) K) :
    Tensor.eval τ (TangleB.multiplication k) = τ k upper * τ k lower := by
  rw [TangleB.multiplication, Tensor.eval_mul, Tensor.eval_box, Tensor.eval_box]

/-- The strings of the multiplication tangle are vertical and none is closed: when both discs
evaluate to the identity matrix, as `k` vertical strings do, so does the tangle. -/
theorem eval_multiplication_of_one (k : ℕ)
    (τ : ∀ j, MultiplicationDisc k j → Matrix (Fin j → I) (Fin j → I) K)
    (h₁ : τ k upper = 1) (h₂ : τ k lower = 1) : Tensor.eval τ (TangleB.multiplication k) = 1 := by
  rw [eval_multiplication, h₁, h₂, one_mul]

end Tensor

/-! ### The product -/

/-- With the labels `x` on `D1` and `y` on `D2`, the multiplication tangle is the box `x` stacked
above the box `y`: their product in the monoid of tangles. -/
theorem relabel_multiplication {L : ℕ → Type u} {k : ℕ} (x y : L k) :
    TangleB.relabel (assign x y) (TangleB.multiplication k) = TangleB.box x * TangleB.box y :=
  rfl

/-- The tensor evaluation of the multiplication tangle with `x` on `D1` and `y` on `D2` is the
product of the matrices of `x` and `y`. -/
theorem eval_relabel_multiplication {K : Type*} [CommRing K] {I : Type*} [Fintype I]
    [DecidableEq I] {L : ℕ → Type u} (τ : ∀ j, L j → Matrix (Fin j → I) (Fin j → I) K) {k : ℕ}
    (x y : L k) :
    Tensor.eval τ (TangleB.relabel (assign x y) (TangleB.multiplication k)) = τ k x * τ k y := by
  rw [relabel_multiplication, Tensor.eval_mul, Tensor.eval_box, Tensor.eval_box]

/-- In a general planar algebra the multiplication tangle gives the product: the image of the
tangle with `x` on `D1` and `y` on `D2` is the product of the images of the boxes `x` and
`y`. -/
theorem toFun_relabel_multiplication {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v}
    [∀ k, Ring (P k)] [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}
    (Φ : Presentation K L P incl) {k : ℕ} (x y : L k) :
    Φ.toFun k (MonoidAlgebra.of K _ (TangleB.relabel (assign x y) (TangleB.multiplication k))) =
      Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box x)) *
        Φ.toFun k (MonoidAlgebra.of K _ (TangleB.box y)) := by
  rw [relabel_multiplication, map_mul, map_mul]

/-- The product given by the multiplication tangle is associative: putting the tangle of `x` and
`y` above the box `z` is putting the box `x` above the tangle of `y` and `z`. -/
theorem relabel_multiplication_assoc {L : ℕ → Type u} {k : ℕ} (x y z : L k) :
    TangleB.relabel (assign x y) (TangleB.multiplication k) * TangleB.box z =
      TangleB.box x * TangleB.relabel (assign y z) (TangleB.multiplication k) := by
  rw [relabel_multiplication, relabel_multiplication, mul_assoc]

/-! ### What the multiplication tangle is not -/

/-- The multiplication tangle is not the empty tangle of `k` vertical strings. -/
theorem multiplication_ne_one (k : ℕ) : TangleB.multiplication k ≠ 1 := by
  intro h
  have h' : (2 : ℕ) = 0 := congrArg (fun T => (TangleB.labels T).card) h
  exact absurd h' (by decide)

/-- The multiplication tangle is not the tangle with the single disc `D1`. -/
theorem multiplication_ne_box_upper (k : ℕ) : TangleB.multiplication k ≠ TangleB.box upper := by
  intro h
  have h' : (2 : ℕ) = 1 := congrArg (fun T => (TangleB.labels T).card) h
  exact absurd h' (by decide)

/-- The multiplication tangle is not the tangle with the single disc `D2`. -/
theorem multiplication_ne_box_lower (k : ℕ) : TangleB.multiplication k ≠ TangleB.box lower := by
  intro h
  have h' : (2 : ℕ) = 1 := congrArg (fun T => (TangleB.labels T).card) h
  exact absurd h' (by decide)

/-- Matrices for the two discs that do not commute, for `k ≥ 1`: the matrix units between the
two constant colourings with two colours. -/
def units (k : ℕ) : ∀ j, MultiplicationDisc k j → Matrix (Fin j → Bool) (Fin j → Bool) ℤ
  | _, ⟨0, _⟩ => Matrix.single (fun _ => false) (fun _ => true) 1
  | _, ⟨1, _⟩ => Matrix.single (fun _ => true) (fun _ => false) 1

/-- For `k ≥ 1` the order of the discs matters: the tangle with `D2` above `D1` is not the
multiplication tangle. -/
theorem box_lower_mul_box_upper_ne_multiplication {k : ℕ} (hk : 0 < k) :
    TangleB.box lower * TangleB.box upper ≠ TangleB.multiplication k := by
  intro h
  have h' := congrArg (Tensor.eval (units k)) h
  rw [eval_multiplication, Tensor.eval_mul, Tensor.eval_box, Tensor.eval_box] at h'
  have hu : units k k upper = Matrix.single (fun _ => false) (fun _ => true) 1 := rfl
  have hl : units k k lower = Matrix.single (fun _ => true) (fun _ => false) 1 := rfl
  rw [hu, hl, Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one] at h'
  have h'' := congrFun (congrFun h' (fun _ => false)) (fun _ => false)
  have hne : (fun _ : Fin k => true) ≠ fun _ => false := fun e =>
    Bool.noConfusion (congrFun e ⟨0, hk⟩)
  rw [Matrix.single_apply_same, Matrix.single_apply_of_ne _ _ _ _ _ (fun e => hne e.1)] at h''
  exact zero_ne_one h''

/-- For `k = 0` the two discs have no strings and may exchange heights: the tangle with `D2`
above `D1` is the multiplication tangle. -/
theorem box_lower_mul_box_upper_eq_multiplication_zero :
    TangleB.box lower * TangleB.box upper = TangleB.multiplication 0 :=
  (TangleB.ofWord_eq_of_step (valid_word 0) _
    ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inl ⟨Slice.box 0 upper, Sum.inr ⟨0, lower⟩, 0, rfl, rfl⟩)⟩).symm

/-! ### The tangle drawn in the source: `k = 5` -/

/-- The multiplication tangle for `k = 5`: two discs with five marked points above and five
below, `D1` above `D2`. -/
theorem multiplication_five :
    TangleB.multiplication 5 =
      TangleB.ofWord [Slice.box 0 upper, Slice.box 0 lower] (by decide) :=
  rfl

/-- For `k = 5` the tangle with `D2` above `D1` is not the multiplication tangle. -/
theorem box_lower_mul_box_upper_ne_multiplication_five :
    TangleB.box lower * TangleB.box upper ≠ TangleB.multiplication 5 :=
  box_lower_mul_box_upper_ne_multiplication (by decide)

end MultiplicationSanity

end PlanarAlgebraB
