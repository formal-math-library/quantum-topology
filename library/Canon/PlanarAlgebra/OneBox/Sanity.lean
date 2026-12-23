/-
Tests for the planar algebra on 1-boxes.
-/
import Canon.PlanarAlgebra.OneBox
import Canon.Lemmas.PlanarAlgebra.ChargeTensor
import Canon.Lemmas.PlanarAlgebra.PresentedAct
import Canon.Lemmas.PlanarAlgebra.ClosureCyclic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Tests for the planar algebra on 1-boxes

The tests check `PlanarAlgebraB.oneBoxPlanar` against the planar algebra `P^A` of the source.

* The relations: the label of a box is linear, the box `b` above the box `a` is the box
  `b * a`, the box `1` is the plain string, and a closed string with one box `a` is `tr a` in
  an unshaded and in a shaded region.
* Consequences: the boxes on one string give a homomorphism of algebras from `A` to the first
  algebra; a closed string is the scalar `tr 1` in both shadings, and on two strings the cup
  above the cap has square `tr 1` times itself, the relation of Temperley and Lieb with loop
  parameter `tr 1`.
* Two strings: on the first string the box `a₁` above the box `a₂` is the box `a₁ * a₂`, and
  on the second string, which runs downwards, the box `b₁` above the box `b₂` is the box
  `b₂ * b₁`: the rule `(a₁ ⊗ b₁)(a₂ ⊗ b₂) = a₁ a₂ ⊗ b₂ b₁` of the source.
* A functional that is not a trace: `tr (a * b)` and `tr (b * a)` agree as scalars of the
  algebra of closed tangles, which is therefore zero unless `tr (a * b) = tr (b * a)`.
* Matrix models: a representation of `A` by matrices whose trace is `tr` extends to all levels.
* Example: for the rational matrices of size two with their trace no level is zero, the
  scalars and the matrix algebra are faithfully in the algebras of closed tangles and of
  tangles on one string, the order of the product of two boxes cannot be reversed, and the
  closed string is the scalar `2` and no other.
-/

namespace PlanarAlgebraB

namespace OneBoxSanity

universe u w

open Presented

section General

variable (K : Type w) [Field K] (A : Type u) [Ring A] [Algebra K A] (tr : A →ₗ[K] K)

/-- The class of a tangle in the `n`-th algebra of the planar algebra on `1`-boxes. -/
noncomputable def cls (n : ℕ) (T : TangleB (oneBoxLabels A) false n n) : oneBoxPlanar K A tr n :=
  Presented.mk K (oneBoxRelations K A tr) n (MonoidAlgebra.of K _ T)

/-- The class of a product of tangles is the product of their classes. -/
theorem cls_mul (n : ℕ) (S T : TangleB (oneBoxLabels A) false n n) :
    cls K A tr n (S * T) = cls K A tr n S * cls K A tr n T := by
  show Presented.mk K (oneBoxRelations K A tr) n (MonoidAlgebra.of K _ (S * T)) =
    Presented.mk K (oneBoxRelations K A tr) n (MonoidAlgebra.of K _ S) *
      Presented.mk K (oneBoxRelations K A tr) n (MonoidAlgebra.of K _ T)
  rw [map_mul, map_mul]

/-- The class of the tangle of straight strings is the unit. -/
theorem cls_one (n : ℕ) : cls K A tr n 1 = 1 := by
  show Presented.mk K (oneBoxRelations K A tr) n (MonoidAlgebra.of K _ 1) = 1
  rw [map_one, map_one]

/-! ### The relations -/

/-- Linearity: the box labelled `c • a + b` is `c` times the box labelled `a` plus the box
labelled `b`. -/
theorem cls_oneBox_smul_add (c : K) (a b : A) :
    cls K A tr 1 (oneBox A (c • a + b)) =
      c • cls K A tr 1 (oneBox A a) + cls K A tr 1 (oneBox A b) := by
  have h := mk_eq_zero_of_mem K (oneBoxRelations K A tr)
    (r := MonoidAlgebra.of K _ (oneBox A (c • a + b)) - c • MonoidAlgebra.of K _ (oneBox A a) -
      MonoidAlgebra.of K _ (oneBox A b)) (Or.inl ⟨c, a, b, rfl⟩)
  rw [map_sub, map_sub, map_smul, sub_sub, sub_eq_zero] at h
  exact h

/-- Multiplication: the box labelled `b` above the box labelled `a` is the box labelled
`b * a`. -/
theorem cls_oneBox_mul (a b : A) :
    cls K A tr 1 (oneBox A b) * cls K A tr 1 (oneBox A a) = cls K A tr 1 (oneBox A (b * a)) := by
  have h := mk_eq_zero_of_mem K (oneBoxRelations K A tr)
    (r := MonoidAlgebra.of K _ (oneBox A b * oneBox A a) - MonoidAlgebra.of K _ (oneBox A (b * a)))
    (Or.inr (Or.inl ⟨a, b, rfl⟩))
  rw [map_sub, sub_eq_zero] at h
  rw [← cls_mul]
  exact h

/-- Unit: the box labelled `1` is the plain string. -/
theorem cls_oneBox_one : cls K A tr 1 (oneBox A 1) = 1 := by
  have h := mk_eq_zero_of_mem K (oneBoxRelations K A tr)
    (r := MonoidAlgebra.of K _ (oneBox A 1) - 1) (Or.inr (Or.inr (Or.inl rfl)))
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h

/-- Trace, in an unshaded region: the closed string with one box labelled `a` is `tr a`. -/
theorem cls_closeRight_oneBox (a : A) :
    cls K A tr 0 (oneBox A a).closeRight = algebraMap K (oneBoxPlanar K A tr 0) (tr a) := by
  have h := mk_eq_zero_of_mem K (oneBoxRelations K A tr)
    (r := MonoidAlgebra.of K _ (oneBox A a).closeRight - algebraMap K _ (tr a))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))))
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h
  exact h

/-- Trace, in a shaded region: the closed string with one box labelled `a`, on the right of a
straight string, is `tr a` times that string. -/
theorem cls_capLeft_oneBox (a : A) :
    cls K A tr 1 (oneBox A a).capLeft = algebraMap K (oneBoxPlanar K A tr 1) (tr a) := by
  have h := mk_eq_zero_of_mem K (oneBoxRelations K A tr)
    (r := MonoidAlgebra.of K _ (oneBox A a).capLeft - algebraMap K _ (tr a))
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))))
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h
  exact h

/-! ### Consequences: the boxes form a copy of the algebra, and a closed string is `tr 1` -/

/-- The boxes on one string give a homomorphism of algebras from `A` to the first algebra. -/
theorem exists_algHom_oneBox :
    ∃ φ : A →ₐ[K] oneBoxPlanar K A tr 1, ∀ a, φ a = cls K A tr 1 (oneBox A a) := by
  have hadd : ∀ a b : A, cls K A tr 1 (oneBox A (a + b)) =
      cls K A tr 1 (oneBox A a) + cls K A tr 1 (oneBox A b) := by
    intro a b
    have h := cls_oneBox_smul_add K A tr 1 a b
    rwa [one_smul, one_smul] at h
  have hzero : cls K A tr 1 (oneBox A (0 : A)) = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  have hsmul : ∀ (c : K) (a : A), cls K A tr 1 (oneBox A (c • a)) =
      c • cls K A tr 1 (oneBox A a) := by
    intro c a
    have h := cls_oneBox_smul_add K A tr c a 0
    rwa [add_zero, hzero, add_zero] at h
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun a => cls K A tr 1 (oneBox A a)
      map_add' := hadd
      map_smul' := hsmul } (cls_oneBox_one K A tr) fun a b => ?_, fun a => rfl⟩
  exact (cls_oneBox_mul K A tr b a).symm

/-- A closed string in an unshaded region is the scalar `tr 1`: the loop parameter is
`δ = tr 1`. -/
theorem cls_closeRight_one :
    cls K A tr 0 (TangleB.closeRight 1) = algebraMap K (oneBoxPlanar K A tr 0) (tr 1) := by
  have h1 : Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ (oneBox A 1)) =
      Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ 1) :=
    (cls_oneBox_one K A tr).trans (cls_one K A tr 1).symm
  have h := congrArg (Presented.closeRight K (oneBoxRelations K A tr) 0) h1
  rw [closeRight_mk_of, closeRight_mk_of] at h
  exact h.symm.trans (cls_closeRight_oneBox K A tr 1)

/-- A closed string in a shaded region, on the right of a straight string, is the scalar
`tr 1` as well. -/
theorem cls_capLeft_one :
    cls K A tr 1 (TangleB.capLeft 1) = algebraMap K (oneBoxPlanar K A tr 1) (tr 1) := by
  obtain ⟨B, hB⟩ := AnnularTangle.exists_act_eq_capLeft (L := oneBoxLabels A) 0
  obtain ⟨F, hF⟩ := Presented.exists_act K (oneBoxRelations K A tr) B
  have h1 : Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ (oneBox A 1)) =
      Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ 1) :=
    (cls_oneBox_one K A tr).trans (cls_one K A tr 1).symm
  have h := congrArg F h1
  rw [hF, hF, hB, hB] at h
  exact h.symm.trans (cls_capLeft_oneBox K A tr 1)

omit [Ring A] in
/-- The annular tangle that puts a closed tangle between the cup and the cap on two strings. -/
theorem exists_act_cup_cap :
    ∃ B : AnnularTangle (oneBoxLabels A) 0 2,
      B.act (TangleB.closeRight 1) = TangleB.jonesE 2 1 * TangleB.jonesE 2 1 ∧
        B.act 1 = TangleB.jonesE 2 1 := by
  have hv : Valid (L := Holed (oneBoxLabels A)) false 2
      [Slice.cup 0, (0, Sum.inr ⟨0, none⟩), Slice.cap 0] 2 ∧
      holes (L := oneBoxLabels A) [Slice.cup 0, (0, Sum.inr ⟨0, none⟩), Slice.cap 0] = [0] :=
    ⟨⟨Nat.le_refl 2, ⟨Nat.le_refl 0, rfl⟩, Nat.le_refl 0, rfl⟩, rfl⟩
  refine ⟨AnnularTangle.ofWord _ hv, ?_, ?_⟩
  · unfold TangleB.jonesE
    rw [dif_pos (by decide)]
    exact congrArg (Quot.mk _) (Subtype.ext rfl)
  · unfold TangleB.jonesE
    rw [dif_pos (by decide)]
    exact congrArg (Quot.mk _) (Subtype.ext rfl)

/-- The relation of Temperley and Lieb with the loop parameter `tr 1`: on two strings, the cup
above the cap has square `tr 1` times itself. -/
theorem cls_jonesE_mul_self :
    cls K A tr 2 (TangleB.jonesE 2 1) * cls K A tr 2 (TangleB.jonesE 2 1) =
      tr 1 • cls K A tr 2 (TangleB.jonesE 2 1) := by
  obtain ⟨B, hB, hB'⟩ := exists_act_cup_cap A
  obtain ⟨F, hF⟩ := Presented.exists_act K (oneBoxRelations K A tr) B
  have h1 : Presented.mk K (oneBoxRelations K A tr) 0
      (MonoidAlgebra.of K _ (TangleB.closeRight 1)) =
      tr 1 • Presented.mk K (oneBoxRelations K A tr) 0
        (MonoidAlgebra.of K _ (1 : TangleB (oneBoxLabels A) false 0 0)) := by
    have e := cls_closeRight_one K A tr
    rw [Algebra.algebraMap_eq_smul_one, ← cls_one K A tr 0] at e
    exact e
  have h := congrArg F h1
  rw [map_smul, hF, hF, hB, hB'] at h
  rw [← cls_mul]
  exact h

/-! ### Two strings: the order of the product on the second string is reversed -/

omit [Ring A] in
/-- A box fits on a stretch of the second string that is turned upwards between a cap and a
cup. -/
theorem valid_boxSecond (b : A) :
    Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.box 2 (k := 1) b, Slice.cup 1] 2 := by
  simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]

/-- The tangle on two strings whose second string carries one box labelled `b`.  The second
string runs downwards; the box, which has an unshaded region on its left, sits on a stretch of
it that is turned upwards between a cap and a cup. -/
def boxSecond (b : A) : TangleB (oneBoxLabels A) false 2 2 :=
  TangleB.ofWord [Slice.cap 2, Slice.box 2 (k := 1) b, Slice.cup 1] (valid_boxSecond A b)

omit [Ring A] in
/-- Two boxes on the second string, `b₁` met first from the top edge, are isotopic to one
upward stretch of the second string with `b₂` above `b₁`: the stretch between the two boxes is
pulled straight. -/
theorem boxSecond_mul_boxSecond (b₁ b₂ : A)
    (h : Valid (L := oneBoxLabels A) false 2
      [Slice.cap 2, Slice.box 2 (k := 1) b₂, Slice.box 2 (k := 1) b₁, Slice.cup 1] 2) :
    boxSecond A b₁ * boxSecond A b₂ = TangleB.ofWord _ h := by
  have h0 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.box 2 (k := 1) b₁,
      Slice.cup 1, Slice.cap 2, Slice.box 2 (k := 1) b₂, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have h1 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.box 2 (k := 1) b₁,
      Slice.cap 4, Slice.cup 1, Slice.box 2 (k := 1) b₂, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have h2 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.box 2 (k := 1) b₁,
      Slice.cap 4, Slice.box 4 (k := 1) b₂, Slice.cup 1, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have h3 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.cap 4,
      Slice.box 2 (k := 1) b₁, Slice.box 4 (k := 1) b₂, Slice.cup 1, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have h4 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.cap 2,
      Slice.box 2 (k := 1) b₁, Slice.box 4 (k := 1) b₂, Slice.cup 1, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have h5 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.cap 2,
      Slice.box 2 (k := 1) b₁, Slice.box 4 (k := 1) b₂, Slice.cup 3, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have h6 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.cap 2,
      Slice.box 4 (k := 1) b₂, Slice.box 2 (k := 1) b₁, Slice.cup 3, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have h7 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.box 2 (k := 1) b₂,
      Slice.cap 2, Slice.box 2 (k := 1) b₁, Slice.cup 3, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have h8 : Valid (L := oneBoxLabels A) false 2 [Slice.cap 2, Slice.box 2 (k := 1) b₂,
      Slice.cap 2, Slice.cup 3, Slice.box 2 (k := 1) b₁, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have e0 : boxSecond A b₁ * boxSecond A b₂ = TangleB.ofWord _ h0 := rfl
  rw [e0]
  refine (TangleB.ofWord_eq_of_step h0 h1 ⟨[Slice.cap 2, Slice.box 2 (k := 1) b₁],
    [Slice.box 2 (k := 1) b₂, Slice.cup 1], [Slice.cup 1, Slice.cap 2], [Slice.cap 4, Slice.cup 1],
    rfl, rfl, Or.inr (Or.inl ⟨Slice.cup 1, Sum.inl true, 1, rfl, rfl⟩)⟩).trans ?_
  refine (TangleB.ofWord_eq_of_step h1 h2 ⟨[Slice.cap 2, Slice.box 2 (k := 1) b₁, Slice.cap 4],
    [Slice.cup 1], [Slice.cup 1, Slice.box 2 (k := 1) b₂], [Slice.box 4 (k := 1) b₂, Slice.cup 1],
    rfl, rfl, Or.inr (Or.inl ⟨Slice.cup 1, Sum.inr ⟨1, b₂⟩, 1, rfl, rfl⟩)⟩).trans ?_
  refine (TangleB.ofWord_eq_of_step h2 h3 ⟨[Slice.cap 2],
    [Slice.box 4 (k := 1) b₂, Slice.cup 1, Slice.cup 1], [Slice.box 2 (k := 1) b₁, Slice.cap 4],
    [Slice.cap 4, Slice.box 2 (k := 1) b₁], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.box 2 (k := 1) b₁, Sum.inl true, 1, rfl, rfl⟩)⟩).trans ?_
  refine (TangleB.ofWord_eq_of_step h3 h4 ⟨[],
    [Slice.box 2 (k := 1) b₁, Slice.box 4 (k := 1) b₂, Slice.cup 1, Slice.cup 1],
    [Slice.cap 2, Slice.cap 4], [Slice.cap 2, Slice.cap 2], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cap 2, Sum.inl true, 0, rfl, rfl⟩)⟩).trans ?_
  refine (TangleB.ofWord_eq_of_step h4 h5 ⟨[Slice.cap 2, Slice.cap 2, Slice.box 2 (k := 1) b₁,
    Slice.box 4 (k := 1) b₂], [], [Slice.cup 1, Slice.cup 1], [Slice.cup 3, Slice.cup 1], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cup 1, Sum.inl false, 0, rfl, rfl⟩)⟩).trans ?_
  refine (TangleB.ofWord_eq_of_step h5 h6 ⟨[Slice.cap 2, Slice.cap 2], [Slice.cup 3, Slice.cup 1],
    [Slice.box 2 (k := 1) b₁, Slice.box 4 (k := 1) b₂],
    [Slice.box 4 (k := 1) b₂, Slice.box 2 (k := 1) b₁], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.box 2 (k := 1) b₁, Sum.inr ⟨1, b₂⟩, 1, rfl, rfl⟩)⟩).trans ?_
  refine (TangleB.ofWord_eq_of_step h6 h7 ⟨[Slice.cap 2],
    [Slice.box 2 (k := 1) b₁, Slice.cup 3, Slice.cup 1], [Slice.cap 2, Slice.box 4 (k := 1) b₂],
    [Slice.box 2 (k := 1) b₂, Slice.cap 2], rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cap 2, Sum.inr ⟨1, b₂⟩, 0, rfl, rfl⟩)⟩).trans ?_
  refine (TangleB.ofWord_eq_of_step h7 h8 ⟨[Slice.cap 2, Slice.box 2 (k := 1) b₂, Slice.cap 2],
    [Slice.cup 1], [Slice.box 2 (k := 1) b₁, Slice.cup 3], [Slice.cup 3, Slice.box 2 (k := 1) b₁],
    rfl, rfl, Or.inr (Or.inl ⟨Slice.box 2 (k := 1) b₁, Sum.inl false, 0, rfl, rfl⟩)⟩).trans ?_
  exact TangleB.ofWord_eq_of_step h8 h ⟨[Slice.cap 2, Slice.box 2 (k := 1) b₂],
    [Slice.box 2 (k := 1) b₁, Slice.cup 1], [Slice.cap 2, Slice.cup 3], [], rfl, rfl,
    Or.inl ⟨⟨2, Or.inl rfl⟩, rfl⟩⟩

/-- On the second string the product is taken in the opposite order: the box `b₁` above the box
`b₂` is the box `b₂ * b₁`, as in the rule `(a₁ ⊗ b₁)(a₂ ⊗ b₂) = a₁ a₂ ⊗ b₂ b₁` of the source for
the tangles on two straight strings. -/
theorem cls_boxSecond_mul (b₁ b₂ : A) :
    cls K A tr 2 (boxSecond A b₁) * cls K A tr 2 (boxSecond A b₂) =
      cls K A tr 2 (boxSecond A (b₂ * b₁)) := by
  have hv : Valid (L := Holed (oneBoxLabels A)) false 2
      [Slice.cap 2, (2, Sum.inr ⟨1, none⟩), Slice.cup 1] 2 ∧
      holes (L := oneBoxLabels A) [Slice.cap 2, (2, Sum.inr ⟨1, none⟩), Slice.cup 1] = [1] :=
    ⟨⟨Nat.le_refl 2, ⟨(Nat.le_refl 3).step, rfl⟩, (Nat.le_refl 3).step, rfl⟩, rfl⟩
  have hw : Valid (L := oneBoxLabels A) false 2
      [Slice.cap 2, Slice.box 2 (k := 1) b₂, Slice.box 2 (k := 1) b₁, Slice.cup 1] 2 := by
    simp [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.box, Slice.top, Slice.bot, shade]
  have hB1 : (AnnularTangle.ofWord _ hv).act (oneBox A b₂ * oneBox A b₁) = TangleB.ofWord _ hw :=
    rfl
  have hB2 : (AnnularTangle.ofWord _ hv).act (oneBox A (b₂ * b₁)) = boxSecond A (b₂ * b₁) := rfl
  obtain ⟨F, hF⟩ := Presented.exists_act K (oneBoxRelations K A tr) (AnnularTangle.ofWord _ hv)
  have h1 : Presented.mk K (oneBoxRelations K A tr) 1
      (MonoidAlgebra.of K _ (oneBox A b₂ * oneBox A b₁)) =
      Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ (oneBox A (b₂ * b₁))) :=
    (cls_mul K A tr 1 _ _).trans (cls_oneBox_mul K A tr b₁ b₂)
  have h := congrArg F h1
  rw [hF, hF, hB1, hB2] at h
  rw [← cls_mul, boxSecond_mul_boxSecond A b₁ b₂ hw]
  exact h

/-- On the first of two strings the product is taken as on one string: the box `a₁` above the
box `a₂` is the box `a₁ * a₂`. -/
theorem cls_addStrand_oneBox_mul (a₁ a₂ : A) :
    cls K A tr 2 (oneBox A a₁).addStrand * cls K A tr 2 (oneBox A a₂).addStrand =
      cls K A tr 2 (oneBox A (a₁ * a₂)).addStrand := by
  have h0 : Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ (oneBox A a₁)) *
      Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ (oneBox A a₂)) =
      Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ (oneBox A (a₁ * a₂))) :=
    cls_oneBox_mul K A tr a₂ a₁
  have h := congrArg (Presented.incl K (oneBoxRelations K A tr) 1) h0
  rw [map_mul, incl_mk_of_tangle, incl_mk_of_tangle, incl_mk_of_tangle] at h
  exact h

/-! ### A functional that is not a trace gives nothing -/

/-- Two boxes on a closed string may be read starting from either: `tr (a * b)` and
`tr (b * a)` are the same scalar of the algebra of closed tangles. -/
theorem sub_smul_one_eq_zero (a b : A) :
    (tr (a * b) - tr (b * a)) • (1 : oneBoxPlanar K A tr 0) = 0 := by
  have key : ∀ x y : A, cls K A tr 0 (oneBox A x * oneBox A y).closeRight =
      algebraMap K (oneBoxPlanar K A tr 0) (tr (x * y)) := by
    intro x y
    have h1 : Presented.mk K (oneBoxRelations K A tr) 1
        (MonoidAlgebra.of K _ (oneBox A x * oneBox A y)) =
        Presented.mk K (oneBoxRelations K A tr) 1 (MonoidAlgebra.of K _ (oneBox A (x * y))) :=
      (cls_mul K A tr 1 _ _).trans (cls_oneBox_mul K A tr y x)
    have h := congrArg (Presented.closeRight K (oneBoxRelations K A tr) 0) h1
    rw [closeRight_mk_of, closeRight_mk_of] at h
    exact h.trans (cls_closeRight_oneBox K A tr (x * y))
  have hc : (oneBox A a * oneBox A b).closeRight = (oneBox A b * oneBox A a).closeRight :=
    TangleB.closure_mul_comm (k := 1) (oneBox A a) (oneBox A b)
  have h := key a b
  rw [hc, key b a] at h
  rw [sub_smul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, h, sub_self]

/-- If `tr` is not a trace, the algebra of closed tangles is zero: the source's hypothesis
`tr (a * b) = tr (b * a)` is needed for the planar algebra not to collapse. -/
theorem subsingleton_of_ne {a b : A} (h : tr (a * b) ≠ tr (b * a)) :
    Subsingleton (oneBoxPlanar K A tr 0) := by
  have h0 := sub_smul_one_eq_zero K A tr a b
  have h1 : (1 : oneBoxPlanar K A tr 0) = 0 := by
    have := congrArg (fun y => (tr (a * b) - tr (b * a))⁻¹ • y) h0
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 h)] using this
  exact subsingleton_of_zero_eq_one h1.symm

end General

/-! ### Matrix models -/

section Model

variable (K : Type w) [Field K] (A : Type u) [Ring A] [Algebra K A] (tr : A →ₗ[K] K)

/-- The matrices of the labels, for the colourings by a set `I` of colours: the matrix `ρ a`
for the box labelled `a`. -/
def boxMatrix {I : Type} (ρ : A → Matrix (Fin 1 → I) (Fin 1 → I) K) :
    ∀ k, oneBoxLabels A k → Matrix (Fin k → I) (Fin k → I) K
  | 1, a => ρ a
  | 0, x => nomatch x
  | _ + 2, x => nomatch x

/-- A representation of `A` by matrices whose trace is `tr` extends to the planar algebra on
`1`-boxes: every level maps to the matrices on the colourings of its end points, the class of
a tangle going to the sum over all colourings of its strings of the products of the entries of
the matrices of its boxes. -/
theorem exists_algHom_matrix {I : Type} [Fintype I] [DecidableEq I]
    (ρ : A →ₐ[K] Matrix (Fin 1 → I) (Fin 1 → I) K) (hρ : ∀ a, Matrix.trace (ρ a) = tr a)
    (n : ℕ) :
    ∃ g : oneBoxPlanar K A tr n →ₐ[K] Matrix (Fin n → I) (Fin n → I) K,
      ∀ T, g (cls K A tr n T) = Tensor.eval (boxMatrix K A ρ) T := by
  obtain ⟨g, hg⟩ := exists_algHom_chargeTensor K (oneBoxRelations K A tr) 1 (boxMatrix K A ρ)
    (by
      rintro j r (⟨c, a, b, h⟩ | ⟨a, b, h⟩ | h | ⟨a, h⟩ | ⟨a, h⟩)
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        obtain rfl := eq_of_heq h
        unfold oneBox
        rw [map_sub, map_sub, map_smul, Tensor.chargeToFun_of_box, Tensor.chargeToFun_of_box,
          Tensor.chargeToFun_of_box]
        show ρ (c • a + b) - c • ρ a - ρ b = 0
        rw [map_add, map_smul]
        abel
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        obtain rfl := eq_of_heq h
        unfold oneBox
        rw [map_sub, map_mul, map_mul, Tensor.chargeToFun_of_box, Tensor.chargeToFun_of_box,
          Tensor.chargeToFun_of_box]
        show ρ b * ρ a - ρ (b * a) = 0
        rw [map_mul, sub_self]
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        obtain rfl := eq_of_heq h
        unfold oneBox
        rw [map_sub, map_one, Tensor.chargeToFun_of_box]
        show ρ 1 - 1 = 0
        rw [map_one, sub_self]
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        obtain rfl := eq_of_heq h
        unfold oneBox
        rw [map_sub, Tensor.chargeToFun_of_closeRight_box, AlgHom.commutes, Units.val_one,
          one_mul]
        show algebraMap K _ (Matrix.trace (ρ a)) - _ = 0
        rw [hρ, sub_self]
      · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        obtain rfl := eq_of_heq h
        unfold oneBox
        rw [map_sub, Tensor.chargeToFun_of_capLeft_box, AlgHom.commutes, inv_one, Units.val_one,
          one_mul]
        show algebraMap K _ (Matrix.trace (ρ a)) - _ = 0
        rw [hρ, sub_self]) n
  refine ⟨g, fun T => ?_⟩
  show g (Presented.mk K (oneBoxRelations K A tr) n (MonoidAlgebra.of K _ T)) = _
  rw [hg, Tensor.chargeToFun_of, one_zpow, Units.val_one, one_smul]

end Model

/-! ### Example: the matrices of size two with their trace -/

section Example

/-- The algebra of rational matrices of size two. -/
abbrev M₂ : Type :=
  Matrix (Fin 2) (Fin 2) ℚ

/-- The trace of a matrix of size two, as a linear functional. -/
abbrev trM : M₂ →ₗ[ℚ] ℚ :=
  Matrix.traceLinearMap (Fin 2) ℚ ℚ

/-- The matrices of size two as matrices on the colourings of one point by two colours. -/
def rep : M₂ →ₐ[ℚ] Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℚ :=
  (Matrix.reindexAlgEquiv ℚ ℚ (Equiv.funUnique (Fin 1) (Fin 2)).symm).toAlgHom

theorem rep_injective : Function.Injective rep :=
  (Matrix.reindexAlgEquiv ℚ ℚ (Equiv.funUnique (Fin 1) (Fin 2)).symm).injective

theorem trace_rep (a : M₂) : Matrix.trace (rep a) = trM a := by
  show ∑ i : Fin 1 → Fin 2, a ((Equiv.funUnique (Fin 1) (Fin 2)).symm.symm i)
    ((Equiv.funUnique (Fin 1) (Fin 2)).symm.symm i) = ∑ j : Fin 2, a j j
  exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm.symm fun j => a j j

/-- For the matrices of size two with their trace, the boxes on one string are a faithful copy
of the matrix algebra in the first algebra. -/
theorem cls_oneBox_injective :
    Function.Injective fun a : M₂ => cls ℚ M₂ trM 1 (oneBox M₂ a) := by
  obtain ⟨g, hg⟩ := exists_algHom_matrix ℚ M₂ trM rep trace_rep 1
  intro a b h
  have h1 := congrArg g h
  rw [hg, hg] at h1
  unfold oneBox at h1
  rw [Tensor.eval_box, Tensor.eval_box] at h1
  exact rep_injective h1

/-- For the matrices of size two with their trace, no level of the planar algebra on
`1`-boxes is zero. -/
theorem one_ne_zero (n : ℕ) : (1 : oneBoxPlanar ℚ M₂ trM n) ≠ 0 := by
  obtain ⟨g, -⟩ := exists_algHom_matrix ℚ M₂ trM rep trace_rep n
  intro h
  have h1 := congrArg g h
  rw [map_one, map_zero] at h1
  exact _root_.one_ne_zero h1

/-- The scalars are faithfully in the algebra of closed tangles. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap ℚ (oneBoxPlanar ℚ M₂ trM 0)) := by
  obtain ⟨g, -⟩ := exists_algHom_matrix ℚ M₂ trM rep trace_rep 0
  intro x y h
  have h1 := congrArg g h
  rw [AlgHom.commutes, AlgHom.commutes] at h1
  exact (algebraMap ℚ (Matrix (Fin 0 → Fin 2) (Fin 0 → Fin 2) ℚ)).injective h1

/-- The order of the product: the box `a` above the box `b` is not the box `b * a` in
general. -/
theorem cls_oneBox_mul_ne :
    cls ℚ M₂ trM 1 (oneBox M₂ !![0, 1; 0, 0]) * cls ℚ M₂ trM 1 (oneBox M₂ !![0, 0; 1, 0]) ≠
      cls ℚ M₂ trM 1 (oneBox M₂ (!![0, 0; 1, 0] * !![0, 1; 0, 0])) := by
  rw [cls_oneBox_mul]
  intro h
  have h1 := congrFun (congrFun (cls_oneBox_injective h) 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- The closed string is the scalar `2`, the trace of the unit matrix, and no other scalar. -/
theorem cls_closeRight_one_ne (c : ℚ) (hc : c ≠ 2) :
    cls ℚ M₂ trM 0 (TangleB.closeRight 1) ≠ algebraMap ℚ (oneBoxPlanar ℚ M₂ trM 0) c := by
  rw [cls_closeRight_one]
  intro h
  have h1 := algebraMap_injective h
  apply hc
  rw [← h1]
  norm_num [Matrix.trace, Fin.sum_univ_two]

end Example

end OneBoxSanity

end PlanarAlgebraB
