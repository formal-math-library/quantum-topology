/-
Tests for the saddles between two smoothings and for their maps.
-/
import Canon.Khovanov.BasepointAction
import Canon.Khovanov.RankTwo
import Canon.Lemmas.Khovanov.Incidence
import Canon.Published3.Khovanov.SaddleMap
import Mathlib.Data.Matrix.Mul
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for saddle maps

The saddle that merges two circles is the product of the algebra and the one that splits a circle
is its comultiplication.  For a link diagram the smoothings at the two ends of an edge of the cube
differ by a saddle at the crossing that changes, and the matrix of that saddle is the edge map of
the cube.  The action of `X` at a marked point satisfies the equation of `X`, and for `h = t = 0` it
is the action of a base point on the Khovanov complex.
-/

namespace Published3

namespace Smoothing

namespace SaddleMapSanity

open KhovanovB Diagram
open scoped TensorProduct QuadraticAlgebra

variable {P : Type*}

/-! ### Saddles -/

/-- Example. Two circles, with one point on each, merge into one. -/
theorem isSaddle_two_circles : IsSaddle (⊥ : Setoid Bool) ⊤ false true := by
  left
  refine ⟨fun h => Bool.false_ne_true h, fun u v => ?_⟩
  simp only [Setoid.top_def, Setoid.bot_def]
  revert u v
  decide

/-- Example. One circle, with two points on it, splits into two. -/
theorem isSaddle_one_circle : IsSaddle (⊤ : Setoid Bool) ⊥ false true :=
  isSaddle_two_circles.symm

/-- Non-example. A smoothing does not differ from itself by a saddle. -/
theorem not_isSaddle_self (r : Setoid P) (p q : P) : ¬ IsSaddle r r p q := by
  rintro (⟨h, H⟩ | ⟨h, H⟩) <;>
    exact h ((H p q).2 (Or.inr (Or.inl ⟨r.refl' p, r.refl' q⟩)))

/-- Non-example. Three circles do not merge into one by a saddle. -/
theorem not_isSaddle_three_circles (p q : Fin 3) : ¬ IsSaddle (⊥ : Setoid (Fin 3)) ⊤ p q := by
  rintro (⟨h, H⟩ | ⟨h, H⟩)
  · have key : ∀ u v : Fin 3, u = v ∨ (u = p ∧ v = q) ∨ (u = q ∧ v = p) := fun u v =>
      (H u v).1 trivial
    clear H h
    revert p q
    decide
  · exact h trivial

/-- Property. A saddle read backwards is a saddle at the same points, and the two points may be
exchanged. -/
theorem isSaddle_symm {r s : Setoid P} {p q : P} (H : IsSaddle r s p q) :
    IsSaddle s r p q ∧ IsSaddle r s q p := by
  refine ⟨H.symm, H.imp ?_ ?_⟩ <;>
    exact fun h => ⟨fun h' => h.1 (Setoid.symm' _ h'), fun u v => by rw [h.2 u v, or_comm (a := _ ∧ _)]⟩

/-- Value. A merge lowers the number of circles by one. -/
theorem card_of_isMerge [Finite P] {r s : Setoid P} {p q : P} (H : IsMerge r s p q) :
    Nat.card (Quotient r) = Nat.card (Quotient s) + 1 := by
  classical
  have hle : ∀ u v, r u v → s u v := fun u v h => (H.2 u v).2 (Or.inl h)
  -- the circles of `r` other than the one through `q` are the circles of `s`
  let φ : {x : Quotient r // x ≠ Quotient.mk r q} → Quotient s := fun x =>
    Quotient.map' id hle x.1
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      induction x using Quotient.inductionOn with | _ u
      induction y using Quotient.inductionOn with | _ v
      have huv : s u v := Quotient.exact hxy
      rcases (H.2 u v).1 huv with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact Subtype.ext (Quotient.sound h)
      · exact absurd (Quotient.sound h) hy
      · exact absurd (Quotient.sound h) hx
    · intro y
      induction y using Quotient.inductionOn with | _ u
      by_cases hu : r u q
      · refine ⟨⟨Quotient.mk r p, fun h => H.1 (Quotient.exact h)⟩, Quotient.sound ?_⟩
        exact (H.2 p u).2 (Or.inr (Or.inl ⟨r.refl' p, hu⟩))
      · exact ⟨⟨Quotient.mk r u, fun h => hu (Quotient.exact h)⟩, rfl⟩
  have _ : Fintype (Quotient r) := Fintype.ofFinite _
  have hcard : Fintype.card {x : Quotient r // x ≠ Quotient.mk r q} =
      Fintype.card (Quotient r) - 1 := Set.card_ne_eq _
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, hcard]
  exact (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨Quotient.mk r q⟩)).symm

/-- Example. In the cube of smoothings of a link diagram the smoothings at the two ends of an edge
differ by a saddle at the crossing that changes: the two strands of either smoothing there pass
through the darts `0` and `2` of the crossing. -/
theorem isSaddle_edge (D : PD) (s : D.State) (c : D.Crossing) (hs : s c = false) :
    IsSaddle (Setoid.ker (D.circleOf s)) (Setoid.ker (D.circleOf (Function.update s c true)))
      (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) := by
  have h := CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs) s _ c hs
    rfl
  refine h.imp ?_ ?_ <;>
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun u v => (h3 u v).trans ?_⟩
    simp only [Setoid.ker_def]
    constructor
    · rintro (h | ⟨h | h, h' | h'⟩)
      · exact Or.inl h
      · exact Or.inl (h.trans h'.symm)
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
      · exact Or.inl (h.trans h'.symm)
    · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl h, Or.inr h'⟩
      · exact Or.inr ⟨Or.inr h, Or.inl h'⟩

/-! ### The map of a saddle -/

universe u

variable {R : Type u} [CommRing R] (h t : R)

/-- The basis `1`, `X` of the algebra `A`. -/
noncomputable def basisElement (a : Bool) : QuadraticAlgebra R t h := if a then ω else 1

/-- The labelling of two circles, with one point on each, by the labels `a` and `b`. -/
def two (a b : Bool) : Quotient (⊥ : Setoid Bool) → Bool :=
  fun C => Quotient.liftOn C (fun i => cond i b a) fun i j (h : i = j) => by rw [h]

/-- The labelling of one circle, with two points on it, by the label `a`. -/
def one (a : Bool) : Quotient (⊤ : Setoid Bool) → Bool := fun _ => a

/-- Value. The saddle that merges two circles is the product of the algebra. -/
theorem saddleMatrix_merge (a b : Bool) :
    basisElement h t a * basisElement h t b =
      ∑ c, saddleMatrix h t isSaddle_two_circles (two a b) (one c) • basisElement h t c := by
  have hne : ¬ (⊥ : Setoid Bool) false true := fun h => Bool.false_ne_true h
  have hM : ∀ c, saddleMatrix h t isSaddle_two_circles (two a b) (one c) =
      rankTwoMulCoeff h t a b c := by
    intro c
    rw [saddleMatrix, Matrix.of_apply, if_pos, if_neg hne]
    · rfl
    · rintro (_ | _) h1 h2
      · exact absurd (Setoid.refl' _ _) h1
      · exact absurd (Setoid.refl' _ _) h2
  simp only [hM, Fintype.sum_bool]
  cases a <;> cases b <;>
    simp [basisElement, rankTwoMulCoeff, QuadraticAlgebra.omega_mul_omega_eq_add, Algebra.smul_def,
      add_comm]

/-- Value. The saddle that splits a circle is the comultiplication of the algebra. -/
theorem saddleMatrix_split (a : Bool) :
    rankTwoComul h t (basisElement h t a) =
      ∑ b, ∑ c, saddleMatrix h t isSaddle_one_circle (one a) (two b c) •
        (basisElement h t b ⊗ₜ[R] basisElement h t c) := by
  have hM : ∀ b c, saddleMatrix h t isSaddle_one_circle (one a) (two b c) =
      rankTwoComulCoeff h t a b c := by
    intro b c
    rw [saddleMatrix, Matrix.of_apply, if_pos, if_pos (show (⊤ : Setoid Bool) false true from trivial)]
    · rfl
    · exact fun u h1 => absurd trivial h1
  simp only [hM, Fintype.sum_bool]
  cases a
  · simp [basisElement, rankTwoComulCoeff, rankTwoComul]
    module
  · simp [basisElement, rankTwoComulCoeff, rankTwoComul]

/-- Value. When two circles merge, the labels `1` and `X` give `X`. -/
theorem saddleMatrix_one_X (H : IsSaddle (⊥ : Setoid Bool) ⊤ false true)
    (x : Quotient (⊥ : Setoid Bool) → Bool) (h0 : x (Quotient.mk _ false) = false)
    (h1 : x (Quotient.mk _ true) = true) : saddleMatrix (3 : ℤ) 5 H x (fun _ => true) = 1 := by
  have hne : ¬ (⊥ : Setoid Bool) false true := fun h => Bool.false_ne_true h
  rw [saddleMatrix, Matrix.of_apply, if_pos, if_neg hne, h0, h1]
  · rfl
  · rintro (_ | _) h1 h2
    · exact absurd (Setoid.refl' _ _) h1
    · exact absurd (Setoid.refl' _ _) h2

/-- Value. When a circle with the label `1` splits, the two labels `1` get the coefficient `-h`. -/
theorem saddleMatrix_split_one (H : IsSaddle (⊤ : Setoid Bool) ⊥ false true) :
    saddleMatrix (3 : ℤ) 5 H (fun _ => false) (fun _ => false) = -3 := by
  rw [saddleMatrix, Matrix.of_apply, if_pos fun _ _ _ => rfl,
    if_pos (show (⊤ : Setoid Bool) false true from trivial)]
  rfl

/-- Property. The label of a circle that the saddle does not touch is kept. -/
theorem saddleMatrix_eq_zero {r s : Setoid P} {p q : P} (H : IsSaddle r s p q) {u : P}
    (hp : ¬ r u p) (hq : ¬ r u q) (x : Quotient r → Bool) (y : Quotient s → Bool)
    (hne : y (Quotient.mk s u) ≠ x (Quotient.mk r u)) : saddleMatrix h t H x y = 0 := by
  rw [saddleMatrix, Matrix.of_apply, if_neg fun h => hne (h u hp hq)]

/-- Property. In the cube of smoothings of a link diagram the matrix of the saddle at the crossing
that changes is the map of the edge, for every rank two system: the labellings of the circles of a
state are read as labellings of the classes of arcs. -/
theorem saddleMatrix_edge (D : PD) (s : D.State) (c : D.Crossing) (hs : s c = false)
    (x : D.Circle s → Bool) (y : D.Circle (Function.update s c true) → Bool) :
    rankTwoEdgeCoeff h t D c ⟨s, x⟩ ⟨Function.update s c true, y⟩ =
      saddleMatrix h t (isSaddle_edge D s c hs) (fun C => x (Setoid.kerLift (D.circleOf s) C))
        fun C => y (Setoid.kerLift (D.circleOf (Function.update s c true)) C) := by
  have key := isSaddle_edge D s c hs
  rw [rankTwoEdgeCoeff, saddleMatrix, Matrix.of_apply]
  refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ ?_ rfl
  · constructor
    · rintro ⟨-, -, hd, hl⟩ (u | l) h1 h2
      · induction u using Quotient.inductionOn with | _ d
        exact hd d h1 h2
      · exact hl l
    · exact fun H => ⟨hs, rfl, fun d h1 h2 => H (D.edgeOf d) h1 h2, fun l =>
        H (Sum.inr l) (D.dartCircle_ne_loopCircle s _ l).symm (D.dartCircle_ne_loopCircle s _ l).symm⟩
  · by_cases he : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
    · have hne : D.dartCircle (Function.update s c true) (c, 0) ≠
          D.dartCircle (Function.update s c true) (c, 2) :=
        (key.resolve_left fun H => H.1 he).1
      rw [if_neg fun H => H.1 he, if_pos ⟨he, hne⟩, if_pos]
      · rfl
      · exact he
    · have heq : D.dartCircle (Function.update s c true) (c, 0) =
          D.dartCircle (Function.update s c true) (c, 2) := by
        refine ((key.resolve_right fun H => he ?_).2 _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact (H.2 _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [if_pos ⟨he, heq⟩, if_neg]
      · rfl
      · exact he

/-! ### The action of a marked point -/

/-- Value. A marked point on a single circle turns the label `1` into `X`. -/
theorem markedPointMatrix_one :
    markedPointMatrix (3 : ℤ) 5 (⊤ : Setoid Unit) () (fun _ => false) (fun _ => true) = 1 := by
  rw [markedPointMatrix, Matrix.of_apply, if_pos]
  · rfl
  · exact fun _ h => absurd trivial h

/-- Value. A marked point on the first of two circles does not change the label of the second. -/
theorem markedPointMatrix_two_circles :
    markedPointMatrix (3 : ℤ) 5 (⊥ : Setoid Bool) false (fun _ => false) (fun _ => true) = 0 := by
  rw [markedPointMatrix, Matrix.of_apply, if_neg]
  exact fun h => Bool.false_ne_true (h true fun h' => Bool.false_ne_true (Eq.symm h')).symm

/-- The matrix of a marked point, with the condition on the labels away from its circle written as
an update of the labelling. -/
theorem markedPointMatrix_apply (r : Setoid P) [Fintype (Quotient r)] [DecidableEq (Quotient r)]
    (e : P) (x y : Quotient r → Bool) :
    markedPointMatrix h t r e x y =
      if y = Function.update x (Quotient.mk r e) (y (Quotient.mk r e)) then
        rankTwoMulCoeff h t true (x (Quotient.mk r e)) (y (Quotient.mk r e)) else 0 := by
  rw [markedPointMatrix, Matrix.of_apply]
  refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ rfl rfl
  constructor
  · intro H
    funext C
    induction C using Quotient.inductionOn with | _ u
    by_cases hu : r u e
    · rw [Quotient.sound hu, Function.update_self]
    · rw [Function.update_of_ne fun h => hu (Quotient.exact h), H u hu]
  · intro H u hu
    rw [H, Function.update_of_ne fun h => hu (Quotient.exact h)]

/-- Property. The action `M` of `X` satisfies the equation of `X`, that is `M² = h M + t`. -/
theorem markedPointMatrix_sq (r : Setoid P) [Fintype (Quotient r)] [DecidableEq (Quotient r)]
    (e : P) :
    markedPointMatrix h t r e * markedPointMatrix h t r e =
      h • markedPointMatrix h t r e + t • 1 := by
  ext x y
  -- the only labellings that contribute differ from `x` at the circle of `e` at most
  have hsum : (markedPointMatrix h t r e * markedPointMatrix h t r e) x y =
      ∑ b, rankTwoMulCoeff h t true (x (Quotient.mk r e)) b *
        markedPointMatrix h t r e (Function.update x (Quotient.mk r e) b) y := by
    rw [Matrix.mul_apply]
    refine (Finset.sum_of_injOn (Function.update x (Quotient.mk r e))
      (Function.update_injective x _).injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun z _ hz => ?_) fun b _ => ?_).symm
    · rw [markedPointMatrix_apply, if_neg, zero_mul]
      exact fun h => hz ⟨_, Finset.mem_coe.2 (Finset.mem_univ _), h.symm⟩
    · rw [markedPointMatrix_apply h t r e x, Function.update_self, if_pos rfl]
  rw [hsum, Fintype.sum_bool]
  simp only [Matrix.add_apply, Matrix.smul_apply, markedPointMatrix_apply, Function.update_self,
    Function.update_idem, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : y = Function.update x (Quotient.mk r e) (y (Quotient.mk r e))
  · have hx : x = y ↔ x (Quotient.mk r e) = y (Quotient.mk r e) :=
      ⟨fun h => congrFun h _, fun h => by rw [hxy, ← h, Function.update_eq_self]⟩
    simp only [if_pos hxy, hx]
    cases x (Quotient.mk r e) <;> cases y (Quotient.mk r e) <;> simp [rankTwoMulCoeff]
  · have hx : x ≠ y := fun h => hxy (by rw [h, Function.update_eq_self])
    simp [if_neg hxy, hx]

/-- Property. For `h = t = 0` the action of a marked point on the arc `a` is the action of `a` as a
base point of the Khovanov complex. -/
theorem basepointMap_eq (D : PD) (s : D.State) (a : D.Edge) (x y : D.Circle s → Bool) :
    basepointMap R D a (Pi.single ⟨s, x⟩ 1) ⟨s, y⟩ =
      markedPointMatrix (0 : R) 0 (Setoid.ker (D.circleOf s)) a
        (fun C => x (Setoid.kerLift (D.circleOf s) C))
        fun C => y (Setoid.kerLift (D.circleOf s) C) := by
  rw [basepointMap_apply, markedPointMatrix, Matrix.of_apply]
  have hiff : (⟨s, Function.update y (D.circleOf s a) false⟩ : EnhancedState D) = ⟨s, x⟩ ↔
      (∀ u, ¬ Setoid.ker (D.circleOf s) u a → y (D.circleOf s u) = x (D.circleOf s u)) ∧
        x (D.circleOf s a) = false := by
    rw [EnhancedState.mk.injEq]
    constructor
    · rintro ⟨-, h⟩
      rw [← eq_of_heq h]
      exact ⟨fun u hu => (Function.update_of_ne hu _ _).symm, Function.update_self ..⟩
    · rintro ⟨h, h'⟩
      refine ⟨rfl, heq_of_eq (funext fun C => ?_)⟩
      obtain ⟨u, rfl⟩ := D.circleOf_surjective s C
      by_cases hu : D.circleOf s u = D.circleOf s a
      · rw [hu, Function.update_self, h']
      · rw [Function.update_of_ne hu, h u hu]
  rw [Pi.single_apply]
  by_cases hC : ∀ u, ¬ Setoid.ker (D.circleOf s) u a → y (D.circleOf s u) = x (D.circleOf s u)
  · refine Eq.trans ?_ (if_pos hC).symm
    rw [if_congr (hiff.trans (and_iff_right hC)) rfl rfl]
    change (if y (D.circleOf s a) = true then _ else _) =
      rankTwoMulCoeff 0 0 true (x (D.circleOf s a)) (y (D.circleOf s a))
    cases x (D.circleOf s a) <;> cases y (D.circleOf s a) <;> simp [rankTwoMulCoeff]
  · refine Eq.trans ?_ (if_neg hC).symm
    rw [if_neg fun h => hC (hiff.1 h).1, ite_self]

end SaddleMapSanity

end Smoothing

end Published3
