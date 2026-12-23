import Canon.Published2.RightAngledCoxeter
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Right-angled reflection groups of the hyperbolic plane

The reflections in lines of the hyperbolic plane, some of which are perpendicular, define an action
of a right-angled Coxeter group.  An example are the lines of the sides of a hexagon with right
angles.

## Main definitions

* `Published2.Hyperbolic.OrientedLine`: the oriented lines of the upper half-plane.
* `Published2.Hyperbolic.OrientedLine.reflection`: the reflection in a line.
* `Published2.Hyperbolic.OrientedLine.IsPerpendicular`: perpendicular lines.
* `Published2.Hyperbolic.rightAngledAction`: the action of a right-angled Coxeter group.
-/

noncomputable section

open UpperHalfPlane Matrix
open scoped MatrixGroups

namespace Published2.Hyperbolic

/-- An **oriented line** of the hyperbolic plane, in the upper half-plane, given by the coefficients
of its equation `a |z|² - 2 b Re z + c = 0`, normalised by `b² - a c = 1`.  For `a ≠ 0` it is a
half-circle around a real number, for `a = 0` a vertical half-line.  On its positive side the left
side of the equation is positive.

See more: standard textbooks
Convention: the orientation is the choice of a positive side; the coefficients `a`, `b`, `c` and their negatives give the same line, with its two sides exchanged. -/
structure OrientedLine where
  (a b c : ℝ)
  eq_one : b ^ 2 - a * c = 1

namespace OrientedLine

/-- The matrix of the reflection in a line. -/
private def toGL (L : OrientedLine) : GL (Fin 2) ℝ :=
  .mkOfDetNeZero !![L.b, -L.c; L.a, -L.b] (by rw [det_fin_two_of]; linarith [L.eq_one])

/-- The reflection in a line is an involution. -/
private theorem toGL_smul_smul (L : OrientedLine) (z : ℍ) : L.toGL • L.toGL • z = z := by
  have h : L.toGL * L.toGL = 1 := by
    have h := L.eq_one
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toGL, Matrix.mul_apply] <;> linarith
  rw [← mul_smul, h, one_smul]

/-- The reflection in a line is an isometry. -/
private theorem isometry_toGL (L : OrientedLine) : Isometry fun z : ℍ => L.toGL • z := by
  let B : SL(2, ℝ) := ⟨!![-L.b, -L.c; -L.a, -L.b], by rw [det_fin_two_of]; linarith [L.eq_one]⟩
  have hB : L.toGL = SpecialLinearGroup.mapGL ℝ B * J := by
    refine Units.ext ?_
    change !![L.b, -L.c; L.a, -L.b] = !![-L.b, -L.c; -L.a, -L.b] * !![-1, 0; 0, 1]
    simp
  have hJ : Isometry fun z : ℍ => J • z := Isometry.of_dist_eq fun z w => by
    have him (z : ℍ) : (J • z).im = z.im := by simpa using congrArg Complex.im (coe_J_smul z)
    rw [dist_eq, dist_eq, him, him, coe_J_smul, coe_J_smul, dist_neg_neg, Complex.dist_conj_conj]
  have h : (fun z : ℍ => L.toGL • z) = (fun z : ℍ => B • z) ∘ fun z => J • z := by
    ext z
    rw [hB, mul_smul]
    rfl
  rw [h]
  exact (isometry_smul ℍ B).comp hJ

/-- The **reflection** of the hyperbolic plane in the line `a |z|² - 2 b Re z + c = 0`, the isometry
`z ↦ (b z̄ - c) / (a z̄ - b)` of the upper half-plane.

See more: standard textbooks -/
def reflection (L : OrientedLine) : ℍ ≃ᵢ ℍ where
  toFun z := L.toGL • z
  invFun z := L.toGL • z
  left_inv := L.toGL_smul_smul
  right_inv := L.toGL_smul_smul
  isometry_toFun := L.isometry_toGL

/-- Two lines are **perpendicular** when they cross at a right angle: the coefficients satisfy
`2 b b' = a c' + a' c`.

See more: standard textbooks -/
def IsPerpendicular (L L' : OrientedLine) : Prop := 2 * L.b * L'.b = L.a * L'.c + L'.a * L.c

/-- The reflections in perpendicular lines commute. -/
private theorem IsPerpendicular.reflection_mul_sq {L L' : OrientedLine} (h : L.IsPerpendicular L') :
    (L.reflection * L'.reflection) ^ 2 = 1 := by
  have h1 := L.eq_one
  have h2 := L'.eq_one
  rw [IsPerpendicular] at h
  have h3 : L.toGL * L'.toGL * (L.toGL * L'.toGL) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toGL, Matrix.mul_apply]
    · linear_combination (L.b * L'.b - L.c * L'.a) * h - (L'.b ^ 2 - L'.a * L'.c) * h1 - h2
    · linear_combination (L.c * L'.b - L.b * L'.c) * h
    · linear_combination (L.a * L'.b - L.b * L'.a) * h
    · linear_combination (L.b * L'.b - L.a * L'.c) * h - (L'.b ^ 2 - L'.a * L'.c) * h1 - h2
  ext z : 1
  rw [sq]
  change L.toGL • L'.toGL • L.toGL • L'.toGL • z = z
  rw [← mul_smul, ← mul_smul, ← mul_smul, mul_assoc, h3, UpperHalfPlane.neg_smul, one_smul]

end OrientedLine

variable {S W : Type*} [Group W] {G : SimpleGraph S}

open Classical in
/-- The reflections of a right-angled reflection group satisfy the Coxeter relations. -/
private theorem isLiftable_reflection {L : S → OrientedLine}
    (hL : ∀ s t, G.Adj s t → (L s).IsPerpendicular (L t)) :
    (RightAngledCoxeter.coxeterMatrix G).IsLiftable fun s => (L s).reflection := by
  intro s t
  simp only [RightAngledCoxeter.coxeterMatrix]
  split_ifs with h h'
  · rw [h, pow_one]
    exact IsometryEquiv.ext (L t).toGL_smul_smul
  · exact (hL s t h').reflection_mul_sq
  · exact pow_zero _

/-- The action on the hyperbolic plane of a **right-angled reflection group**: for lines `L_s`,
which are perpendicular for adjacent vertices `s`, `t` of a graph `G`, the right-angled Coxeter
group of `G` acts on the upper half-plane by isometries, the generator `s` as the reflection in
`L_s`.  The orientations of the lines play no part.  An example are the sides of a hexagon with
right angles, for the cycle with six vertices.

See more: standard textbooks -/
def rightAngledAction (cs : CoxeterSystem (RightAngledCoxeter.coxeterMatrix G) W)
    (L : S → OrientedLine) (hL : ∀ s t, G.Adj s t → (L s).IsPerpendicular (L t)) : W →* (ℍ ≃ᵢ ℍ) :=
  cs.lift ⟨fun s => (L s).reflection, isLiftable_reflection hL⟩

end Published2.Hyperbolic

end
