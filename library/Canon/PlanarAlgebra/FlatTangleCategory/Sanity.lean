/-
Tests for the Temperley-Lieb category of flat tangles.
-/
import Canon.PlanarAlgebra.FlatTangleCategory
import Canon.PlanarAlgebra.Operations
import Canon.Lemmas.PlanarAlgebra.EmptyTangle
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.Lemmas.PlanarAlgebra.TensorOperations

/-!
# Tests for the Temperley-Lieb category of flat tangles

The tests check `PlanarAlgebraB.flatTangleCat` against the category `TL` of the source.

* The data: a morphism from `n` to `m` is a tangle with `2 m` end points on its top edge and
  `2 n` on its bottom edge; the identity of `n` is the tangle without cups and caps, the `2 n`
  vertical arcs; the composite of `a` and `b` is `b` stacked on top of `a`, on lists of slices
  the list of `b` followed by the list of `a`.
* Flat tangles: a morphism has no box, and between any two objects there is a morphism.
* Examples: the arc with two upper end points, the arc with two lower end points, their two
  composites, the circle and the turn-back; a zigzag next to a vertical arc is the identity.
* Isotopy keeps circles: the circle is not the empty tangle, two circles are not one circle, and
  the turn-back is not the identity.
* The degenerate case: the identity of the object `0` is the empty tangle.
-/

namespace PlanarAlgebraB

namespace FlatTangleSanity

open CategoryTheory

/-- The natural number `n` as an object of the category of flat tangles. -/
def obj (n : ℕ) : flatTangleCat :=
  n

/-! ### The data -/

/-- A morphism from `n` to `m` is a tangle without boxes with `2 m` end points on its top edge
and `2 n` end points on its bottom edge. -/
theorem hom_eq (n m : ℕ) : (obj n ⟶ obj m) = TangleB NoLabel false (2 * m) (2 * n) :=
  rfl

/-- The identity of `n` is the tangle with no cup and no cap: `2 n` vertical arcs. -/
theorem id_eq (n : ℕ) : 𝟙 (obj n) = TangleB.ofWord [] rfl :=
  rfl

/-- The composite of `a` and `b` is `b` stacked on top of `a`. -/
theorem comp_eq {n m p : ℕ} (a : obj n ⟶ obj m) (b : obj m ⟶ obj p) :
    a ≫ b = TangleB.comp b a :=
  rfl

/-- The morphism from `n` to `m` of a list of slices that fits between `2 m` upper and `2 n`
lower end points. -/
def ofSlices {n m : ℕ} (w : List (Slice NoLabel)) (h : Valid false (2 * m) w (2 * n)) :
    obj n ⟶ obj m :=
  TangleB.ofWord w h

/-- On lists of slices, read from top to bottom, the composite of `a` and `b` is the list of `b`
followed by the list of `a`. -/
theorem ofSlices_comp_ofSlices {n m p : ℕ} (w w' : List (Slice NoLabel))
    (h : Valid false (2 * m) w (2 * n)) (h' : Valid false (2 * p) w' (2 * m)) :
    ofSlices w h ≫ ofSlices w' h' = ofSlices (w' ++ w) (h'.append h) :=
  rfl

/-! ### Flat tangles -/

/-- A morphism is a flat tangle: it has no box. -/
theorem labels_eq_zero {n m : ℕ} (a : obj n ⟶ obj m) : TangleB.labels a = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x => x.2.elim

/-- Between any two objects there is a morphism: `m` arcs with both ends on the upper line above
`n` arcs with both ends on the lower line. -/
theorem nonempty_hom (n m : ℕ) : Nonempty (obj n ⟶ obj m) := by
  have h : Valid (L := NoLabel) false (2 * m)
      ((List.range m).reverse.map Slice.cup ++ (List.range n).map Slice.cap) (2 * n) := by
    have h₁ := valid_cups (L := NoLabel) false 0 m
    have h₂ := valid_caps (L := NoLabel) false 0 n
    rw [show 0 + (m + m) = 2 * m by omega] at h₁
    rw [show 0 + (n + n) = 2 * n by omega] at h₂
    exact h₁.append h₂
  exact ⟨ofSlices _ h⟩

/-! ### Examples -/

/-- The arc with both ends on the upper line, a morphism from `0` to `1`. -/
def upperArc : obj 0 ⟶ obj 1 :=
  ofSlices [Slice.cup 0] (by decide)

/-- The arc with both ends on the lower line, a morphism from `1` to `0`. -/
def lowerArc : obj 1 ⟶ obj 0 :=
  ofSlices [Slice.cap 0] (by decide)

/-- The circle, an endomorphism of `0`. -/
def circle : obj 0 ⟶ obj 0 :=
  ofSlices [Slice.cap 0, Slice.cup 0] (by decide)

/-- The turn-back, an endomorphism of `1`: an arc with both ends on the upper line above an arc
with both ends on the lower line. -/
def turnBack : obj 1 ⟶ obj 1 :=
  ofSlices [Slice.cup 0, Slice.cap 0] (by decide)

/-- The lower arc stacked on the upper arc is the circle. -/
theorem upperArc_comp_lowerArc : upperArc ≫ lowerArc = circle :=
  rfl

/-- The upper arc stacked on the lower arc is the turn-back. -/
theorem lowerArc_comp_upperArc : lowerArc ≫ upperArc = turnBack :=
  rfl

/-- A zigzag next to a vertical arc is isotopic to two vertical arcs: it is the identity of
`1`. -/
theorem zigzag_eq_id :
    (ofSlices [Slice.cap 0, Slice.cup 1] (by decide) : obj 1 ⟶ obj 1) = 𝟙 (obj 1) :=
  TangleB.ofWord_eq_of_step _ _ ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩

/-! ### Isotopy keeps circles -/

/-- The circle is not the empty tangle. -/
theorem circle_ne_id : circle ≠ 𝟙 (obj 0) := by
  intro h
  have h' := (TangleB.ofWord_eq_one_iff (L := NoLabel) (s := false)
    (w := [Slice.cap 0, Slice.cup 0]) (by decide)).1 h
  exact List.cons_ne_nil _ _ h'

/-- Two circles are not one circle. -/
theorem circle_comp_circle_ne_circle : circle ≫ circle ≠ circle := by
  intro h
  have hv : Valid (L := NoLabel) false 0 [Slice.cap 0, Slice.cup 0] 0 := by decide
  have h0 : TangleB.comp (TangleB.ofWord _ hv) (TangleB.ofWord _ hv) = TangleB.ofWord _ hv := h
  have e := Tensor.eval_loop_at (K := ℤ) (I := Bool) (fun _ (x : NoLabel _) => x.elim)
    (Nat.le_refl 0) hv
  have h' := congrArg (Tensor.eval (K := ℤ) (I := Bool) (fun _ (x : NoLabel _) => x.elim)) h0
  rw [Tensor.eval_comp, e, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul] at h'
  have h'' := congrFun (congrFun h' Fin.elim0) Fin.elim0
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, Fintype.card_bool] at h''
  norm_num at h''
  exact absurd h'' (by decide)

/-- The turn-back is not the identity of `1`. -/
theorem turnBack_ne_id : turnBack ≠ 𝟙 (obj 1) := by
  intro h
  have h0 : (TangleB.jonesE 2 1 : TangleB NoLabel false 2 2) = 1 := h
  have h' := congrArg (Tensor.eval (K := ℤ) (I := Bool) (fun _ (x : NoLabel _) => x.elim)) h0
  rw [Tensor.eval_one] at h'
  exact Tensor.eval_jonesE_ne_one (K := ℤ) (fun _ (x : NoLabel _) => x.elim) Bool.false_ne_true
    (Nat.le_refl 1) (Nat.le_refl 2) h'

/-! ### The degenerate case -/

/-- The identity of the object `0` is the empty flat tangle. -/
theorem id_zero : 𝟙 (obj 0) = (TangleB.ofWord [] rfl : TangleB NoLabel false 0 0) :=
  rfl

end FlatTangleSanity

end PlanarAlgebraB
