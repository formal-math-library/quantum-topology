/-
Tests for Whitney rectangles, their classes, multiplicities and index, and for holomorphic
rectangles.
-/
import Canon.FloerAnalysis.Triangle.Sanity
import Canon.Lemmas.Published5.ConcurrentLines
import Canon.Lemmas.Published5.TorusSquare
import Canon.Published5.HolomorphicRectangle

/-!
# Tests for `Published5.IsWhitneyRectangle` and the notions on it

* Heights: the fourth vertices are the points of the open arc between `-1` and `i`, each of one
  height; `moveDown` and `vertexTurn` in the coordinates of the strip.
* Classes: the edges as arcs; the vertices lie where neighbouring subsets meet; constant rectangles;
  rectangles with two equal neighbouring subsets are triangles with a marked point; one class
  between convex subsets; the two bigons are different classes; each class is represented in every
  height, and there by rectangles that are homotopic; over one point the classes are Mathlib's `π₂`.
* Multiplicity: exactly one at every point off the curves; on the torus of two angles one inside the
  square and zero beside it; that of the class, not of the vertices; none at a vertex.
* Index: exactly one for crossing families of curves in every dimension; zero for every class with
  the corners of the square on the torus; in the symmetric square one and `-3` for constant
  rectangles in the two orders.  It is the expected dimension with the height counted: at a common
  point of four lines in the order of their angles it is one, and the holomorphic rectangles are the
  constant ones of all heights.
* Moduli: the inclusion of the disk is holomorphic between four arcs of the circle for exactly one
  height; the structures at the height of the rectangle and at the point of the disk count;
  smoothness inside is asked; a rectangle is in one class only.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Complex Metric Set
open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel FloerAnalysis

namespace Published5

namespace RectangleSanity

/-! ### The fourth vertex -/

/-- The other form. The fourth vertex in coordinates. -/
theorem fourthVertex_eq (h : ℝ) :
    fourthVertex h = ⟨-(Real.cosh (π * h))⁻¹, Real.tanh (π * h)⟩ := by
  have h1 := Real.cosh_pos (π * h / 2)
  have h2 : Real.cosh (π * h) = Real.cosh (π * h / 2) ^ 2 + Real.sinh (π * h / 2) ^ 2 := by
    rw [← Real.cosh_two_mul]; ring_nf
  have h3 : Real.sinh (π * h) = 2 * Real.sinh (π * h / 2) * Real.cosh (π * h / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have h4 := Real.cosh_sq (π * h / 2)
  have h5 : 0 < Real.cosh (π * h / 2) ^ 2 + Real.sinh (π * h / 2) ^ 2 := by positivity
  rw [fourthVertex_eq_arcPoint, arcPoint_eq, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    h2, h3]
  apply Complex.ext <;> simp only <;> field_simp
  linarith

/-- Property. Every conformal structure occurs once: the points of the open arc between `-1` and `i`
are the fourth vertices, each for exactly one height. -/
theorem existsUnique_fourthVertex {z : ℂ} :
    (∃! h, 0 < h ∧ fourthVertex h = z) ↔ ‖z‖ = 1 ∧ z.re < 0 ∧ 0 < z.im := by
  constructor
  · rintro ⟨h, ⟨hh, rfl⟩, -⟩
    exact fourthVertex_mem hh
  · rintro ⟨hz, hre, him⟩
    have hsq : ∀ {w : ℂ}, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := fun {w} hw => by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at this
      nlinarith
    have h1 : z.im ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by nlinarith [hsq hz]⟩
    have h2 : 0 < Real.artanh z.im / π := div_pos (Real.artanh_pos ⟨him, h1.2⟩) Real.pi_pos
    have h3 : (fourthVertex (Real.artanh z.im / π)).im = z.im := by
      rw [fourthVertex_eq, mul_div_cancel₀ _ Real.pi_ne_zero, Real.tanh_artanh h1]
    refine ⟨Real.artanh z.im / π, ⟨h2, Complex.ext ?_ h3⟩, ?_⟩
    · obtain ⟨f1, f2, -⟩ := fourthVertex_mem h2
      have h4 := hsq f1
      have h5 := hsq hz
      rw [h3] at h4
      have h6 : ((fourthVertex (Real.artanh z.im / π)).re - z.re) *
        ((fourthVertex (Real.artanh z.im / π)).re + z.re) = 0 := by nlinarith
      rcases mul_eq_zero.1 h6 with h | h <;> linarith
    · rintro h ⟨-, rfl⟩
      rw [fourthVertex_eq]
      simp only [Real.artanh_tanh]
      field_simp

/-- The map `moveDown` in the coordinates of the strip. -/
theorem moveDown_stripPoint (h : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    moveDown h (stripPoint p) = stripPoint (p.1, p.2 - h) := by
  have hne : ∀ t : ℝ, Complex.exp (I * π * (p.1 + I * t)) + I ≠ 0 := fun t => by
    have := exp_pi_I_mul_add_I_ne_zero (w := p.1 + I * t) (by simpa using hp.1.1)
      (by simpa using hp.1.2)
    rwa [show (π : ℂ) * I * (p.1 + I * t) = I * π * (p.1 + I * t) by ring] at this
  have h1 := hne p.2
  have h2 := hne (p.2 - h)
  have hE : Complex.exp (I * π * (p.1 + I * ((p.2 - h : ℝ) : ℂ))) =
      (Real.exp (π * h / 2) * Real.exp (π * h / 2) : ℝ) *
        Complex.exp (I * π * (p.1 + I * p.2)) := by
    rw [← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(π * h) : ℂ) * I_mul_I
  have hc : Real.tanh (π * h / 2) = (Real.exp (π * h / 2) * Real.exp (π * h / 2) - 1) /
      (Real.exp (π * h / 2) * Real.exp (π * h / 2) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have := Real.exp_pos (π * h / 2)
    field_simp
  rw [hE] at h2
  rw [moveDown, stripPoint, stripPoint, hE, hc]
  have h3 : 0 < Real.exp (π * h / 2) * Real.exp (π * h / 2) := by positivity
  generalize Real.exp (π * h / 2) * Real.exp (π * h / 2) = E at h2 h3 ⊢
  generalize Complex.exp (I * π * (p.1 + I * p.2)) = w at h1 h2 ⊢
  have h4 : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : E + 1 ≠ 0)
  have e1 : -I * (w - I) / (w + I) - I * ((E - 1) / (E + 1) : ℝ) =
      -I * (2 * (E * w - I)) / ((E + 1) * (w + I)) := by
    push_cast
    field_simp
    ring
  have e2 : 1 + I * ((E - 1) / (E + 1) : ℝ) * (-I * (w - I) / (w + I)) =
      2 * (E * w + I) / ((E + 1) * (w + I)) := by
    push_cast
    field_simp
    linear_combination (-(E - 1) * (w - I)) * I_mul_I
  rw [e1, e2]
  field_simp

/-- The map `vertexTurn` carries the fourth vertex to `-i`; for height zero it is `z ↦ i z`. -/
theorem vertexTurn_fourthVertex (h : ℝ) :
    vertexTurn h (fourthVertex h) = -I ∧ ∀ z, vertexTurn 0 z = I * z := by
  refine ⟨?_, fun z => by simp [vertexTurn, moveDown]⟩
  rw [vertexTurn, fourthVertex, moveDown_stripPoint h ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩]
  have := fourthVertex_eq 0
  simp only [fourthVertex] at this
  simp only [sub_self, this]
  simp [Complex.ext_iff]

/-! ### Classes -/

section Classes

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ Tδ : Set X} {x y v w : X} {h : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The four vertices as points of the disk. -/
theorem coe_vertices (hh : 0 < h) : (circlePt (-(π / 2)) : ℂ) = -I ∧ (circlePt π : ℂ) = -1 ∧
    (circlePt (fourthVertex h).arg : ℂ) = fourthVertex h ∧ (circlePt (π / 2) : ℂ) = I := by
  obtain ⟨e1, e2, e3⟩ := TriangleSanity.coe_vertices
  exact ⟨e1, e2, (coe_circlePt _).trans (exp_arg_fourthVertex hh).1, e3⟩

/-- The other form. In terms of the points `exp (i θ)`: the vertices have the angles `-π / 2`, `π`,
`arg (fourthVertex h)` and `π / 2`, and the subsets carry the angles between them. -/
theorem arcs_of_isWhitneyRectangle (hu : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u) :
    (u (circlePt (-(π / 2))) = x ∧ u (circlePt π) = y ∧ u (circlePt (fourthVertex h).arg) = v ∧
      u (circlePt (π / 2)) = w) ∧
      (∀ θ ∈ Icc (-(π / 2)) (π / 2), u (circlePt θ) ∈ Tα) ∧
      (∀ θ ∈ Icc (π / 2) (fourthVertex h).arg, u (circlePt θ) ∈ Tδ) ∧
      (∀ θ ∈ Icc (fourthVertex h).arg π, u (circlePt θ) ∈ Tγ) ∧
      ∀ θ ∈ Icc π (3 * π / 2), u (circlePt θ) ∈ Tβ := by
  obtain ⟨hh, ⟨hx, hy, hv, hw⟩, ha, hr⟩ := hu
  obtain ⟨e1, e2, e3, e4⟩ := coe_vertices hh
  obtain ⟨t1, t2⟩ := arg_fourthVertex_mem hh
  have e5 := (exp_arg_fourthVertex hh).2
  have hπ := Real.pi_pos
  have hre : ∀ θ ∈ Icc (π / 2) (3 * π / 2), (circlePt θ : ℂ).re ≤ 0 := fun θ hθ => by
    rw [re_circlePt]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
  refine ⟨⟨hx _ e1, hy _ e2, hv _ e3, hw _ e4⟩, fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ => ?_,
    fun θ hθ => ?_⟩
  · exact ha _ (norm_circlePt θ) (by rw [re_circlePt]; exact Real.cos_nonneg_of_mem_Icc hθ)
  · refine (hr _ (norm_circlePt θ) (hre θ ⟨hθ.1, by linarith [hθ.2]⟩)).2.2 ?_
    rw [im_circlePt, ← e5]
    exact sin_le_sin_of_le hθ.1 hθ.2 t2.le
  · refine (hr _ (norm_circlePt θ) (hre θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).2.1 ?_ ?_
    · rw [im_circlePt]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) hθ.2
    · rw [im_circlePt, ← e5]
      exact sin_le_sin_of_le t1.le hθ.1 hθ.2
  · refine (hr _ (norm_circlePt θ) (hre θ ⟨by linarith [hθ.1], hθ.2⟩)).1 ?_
    rw [im_circlePt, ← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2]) (by linarith [hθ.1])

/-- Property. The vertices lie where the subsets of neighbouring edges meet. -/
theorem mem_inter_of_isWhitneyRectangle (hu : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tβ ∩ Tγ ∧ v ∈ Tγ ∩ Tδ ∧ w ∈ Tα ∩ Tδ := by
  obtain ⟨⟨hx, hy, hv, hw⟩, ha, he, hc, hb⟩ := arcs_of_isWhitneyRectangle hu
  obtain ⟨t1, t2⟩ := arg_fourthVertex_mem hu.1
  have hπ := Real.pi_pos
  have e : circlePt (3 * π / 2) = circlePt (-(π / 2)) :=
    Subtype.ext (coe_circlePt_three_pi_div_two.trans coe_circlePt_neg_pi_div_two.symm)
  exact ⟨⟨hx ▸ ha _ ⟨le_rfl, by linarith⟩, hx ▸ e ▸ hb _ ⟨by linarith, le_rfl⟩⟩,
    ⟨hy ▸ hb _ ⟨le_rfl, by linarith⟩, hy ▸ hc _ ⟨t2.le, le_rfl⟩⟩,
    ⟨hv ▸ hc _ ⟨le_rfl, t2.le⟩, hv ▸ he _ ⟨t1.le, le_rfl⟩⟩,
    ⟨hw ▸ ha _ ⟨by linarith, le_rfl⟩, hw ▸ he _ ⟨le_rfl, t1.le⟩⟩⟩

/-- Example and non-example. A constant map is a rectangle exactly when the height is positive, the
four vertices are its value and this lies in all four subsets. -/
theorem isWhitneyRectangle_const_iff (p : X) :
    IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w (ContinuousMap.const (closedBall (0 : ℂ) 1) p) ↔
      0 < h ∧ (x = p ∧ y = p ∧ v = p ∧ w = p) ∧ p ∈ Tα ∧ p ∈ Tβ ∧ p ∈ Tγ ∧ p ∈ Tδ := by
  constructor
  · intro hu
    obtain ⟨⟨hx, hy, hv, hw⟩, -⟩ := arcs_of_isWhitneyRectangle hu
    obtain ⟨⟨h1, h2⟩, -, ⟨h3, h4⟩, -⟩ := mem_inter_of_isWhitneyRectangle hu
    simp only [ContinuousMap.const_apply] at hx hy hv hw
    exact ⟨hu.1, ⟨hx.symm, hy.symm, hv.symm, hw.symm⟩, hx ▸ h1, hx ▸ h2, hv ▸ h3, hv ▸ h4⟩
  · rintro ⟨hh, ⟨rfl, rfl, rfl, rfl⟩, h1, h2, h3, h4⟩
    exact ⟨hh, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ => h1,
      fun _ _ _ => ⟨fun _ => h2, fun _ _ => h3, fun _ => h4⟩⟩

/-- Link with triangles. When the third and fourth subsets are equal a rectangle is a Whitney
triangle with a marked point on the third edge. -/
theorem isWhitneyRectangle_self_iff (hh : 0 < h) :
    IsWhitneyRectangle h Tα Tβ Tγ Tγ x y v w u ↔
      IsWhitneyTriangle Tα Tβ Tγ x y w u ∧ u (circlePt (fourthVertex h).arg) = v := by
  obtain ⟨-, -, e3, -⟩ := coe_vertices hh
  constructor
  · intro hu
    refine ⟨⟨hu.2.1.1, hu.2.1.2.1, hu.2.1.2.2.2, hu.2.2.1,
      fun z hz hr hi => (hu.2.2.2 z hz hr).1 hi, fun z hz hr hi => ?_⟩, hu.2.1.2.2.1 _ e3⟩
    rcases le_total (z : ℂ).im (fourthVertex h).im with hj | hj
    · exact (hu.2.2.2 z hz hr).2.1 hi hj
    · exact (hu.2.2.2 z hz hr).2.2 hj
  · rintro ⟨⟨hx, hy, hw, ha, hb, hc⟩, hv⟩
    refine ⟨hh, ⟨hx, hy, fun z hz => ?_, hw⟩, ha, fun z hz hr => ⟨hb z hz hr,
      fun hi _ => hc z hz hr hi, fun hi => hc z hz hr ((fourthVertex_mem hh).2.2.le.trans hi)⟩⟩
    rwa [show z = circlePt (fourthVertex h).arg from Subtype.ext (hz.trans e3.symm)]

/-- Value. Between convex subsets of a vector space there is one class at most. -/
theorem subsingleton_rectangleClass_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {A B C D : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C) (hD : Convex ℝ D) (x y v w : E) :
    Subsingleton (RectangleClass A B C D x y v w) := by
  refine ⟨fun φ ψ => ?_⟩
  induction φ using Quotient.ind with
  | _ r =>
  induction ψ using Quotient.ind with
  | _ r' =>
  obtain ⟨⟨h, u⟩, hu⟩ := r
  obtain ⟨⟨k, u'⟩, hu'⟩ := r'
  have hh : 0 < h := hu.1
  have hk : 0 < k := hu'.1
  rw [← mk_slide (h := ⟨h, hh⟩) (k := ⟨k, hk⟩) hu']
  have hs := IsWhitneyRectangle.slide (h := ⟨h, hh⟩) (k := ⟨k, hk⟩) hu'
  refine (rectangleClass_mk_eq_iff (h := ⟨h, hh⟩) hu hs).2
    ⟨{ toHomotopy := ContinuousMap.Homotopy.affine _ _, prop' := fun t => ?_ }⟩
  generalize u'.comp (slide ⟨h, hh⟩ ⟨k, hk⟩) = u' at hs
  have hl : ∀ {S : Set E}, Convex ℝ S → ∀ z, u z ∈ S → u' z ∈ S →
      (ContinuousMap.Homotopy.affine u u').curry t z ∈ S := fun hS z h h' =>
    hS.lineMap_mem h h' t.2
  have hp : ∀ {p : E} z, u z = p → u' z = p →
      (ContinuousMap.Homotopy.affine u u').curry t z = p := fun z h h' =>
    (congrArg₂ (fun a b => AffineMap.lineMap a b (t : ℝ)) h h').trans
      (AffineMap.lineMap_same_apply _ _)
  exact ⟨hh, ⟨fun z hz => hp z (hu.2.1.1 z hz) (hs.2.1.1 z hz),
    fun z hz => hp z (hu.2.1.2.1 z hz) (hs.2.1.2.1 z hz),
    fun z hz => hp z (hu.2.1.2.2.1 z hz) (hs.2.1.2.2.1 z hz),
    fun z hz => hp z (hu.2.1.2.2.2 z hz) (hs.2.1.2.2.2 z hz)⟩,
    fun z hz hr => hl hA z (hu.2.2.1 z hz hr) (hs.2.2.1 z hz hr),
    fun z hz hr => ⟨fun hi => hl hB z ((hu.2.2.2 z hz hr).1 hi) ((hs.2.2.2 z hz hr).1 hi),
      fun hi hj => hl hC z ((hu.2.2.2 z hz hr).2.1 hi hj) ((hs.2.2.2 z hz hr).2.1 hi hj),
      fun hj => hl hD z ((hu.2.2.2 z hz hr).2.2 hj) ((hs.2.2.2 z hz hr).2.2 hj)⟩⟩

end Classes

/-! ### Rectangles of different heights and different classes -/

section Heights

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ Tδ : Set X} {x y v w : X}

/-- Property. The conformal structure does not matter for the classes: each class has a
representative of each height, and two rectangles of one height have one class exactly when they are
homotopic through rectangles of this height. -/
theorem exists_representative {h : ℝ} (hh : 0 < h) (φ : RectangleClass Tα Tβ Tγ Tδ x y v w) :
    ∃ (u : C(closedBall (0 : ℂ) 1, X)) (hu : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u),
      Quotient.mk _ ⟨(h, u), hu⟩ = φ ∧ ∀ (u' : C(closedBall (0 : ℂ) 1, X))
        (hu' : IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w u'), Quotient.mk _ ⟨(h, u'), hu'⟩ = φ ↔
          ContinuousMap.HomotopicWith u' u (IsWhitneyRectangle h Tα Tβ Tγ Tδ x y v w) := by
  induction φ using Quotient.ind with
  | _ r =>
    obtain ⟨⟨k, u⟩, hu⟩ := r
    have hk : 0 < k := hu.1
    have hs := IsWhitneyRectangle.slide (h := ⟨h, hh⟩) (k := ⟨k, hk⟩) hu
    have e := mk_slide (h := ⟨h, hh⟩) (k := ⟨k, hk⟩) hu
    exact ⟨_, hs, e, fun u' hu' => by
      rw [← e]; exact rectangleClass_mk_eq_iff (h := ⟨h, hh⟩) hu' hs⟩

/-- The two bigons between the unit circle and the imaginary axis are rectangles of every height:
the last two vertices before `i` lie on the axis. -/
theorem isWhitneyRectangle_bigons {h : ℝ} (hh : 0 < h) :
    IsWhitneyRectangle h (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} {z : ℂ | z.re = 0}
        {z : ℂ | z.re = 0} (-I) 0 (I * (fourthVertex h).im) I rightBigon ∧
      IsWhitneyRectangle h (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} {z : ℂ | z.re = 0}
        {z : ℂ | z.re = 0} (-I) 0 (I * (fourthVertex h).im) I leftBigon := by
  have hr : rightBigon (circlePt (fourthVertex h).arg) = I * (fourthVertex h).im := by
    rw [rightBigon_apply, (coe_vertices hh).2.2.1, max_eq_right (fourthVertex_mem hh).2.1.le]
    simp [mul_comm]
  refine ⟨(isWhitneyRectangle_self_iff hh).2 ⟨TriangleSanity.isWhitneyTriangle_bigons.1, hr⟩,
    (isWhitneyRectangle_self_iff hh).2 ⟨TriangleSanity.isWhitneyTriangle_bigons.2, ?_⟩⟩
  rw [leftBigon_apply, hr]
  simp

/-- Value. The two bigons are different classes of rectangles: the subsets matter along a path of
rectangles, not only the vertices. -/
theorem rectangleClass_bigons_ne :
    (Quotient.mk _ ⟨(1, rightBigon), (isWhitneyRectangle_bigons one_pos).1⟩ :
      RectangleClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} {z : ℂ | z.re = 0} {z : ℂ | z.re = 0}
        (-I) 0 (I * (fourthVertex 1).im) I) ≠
      Quotient.mk _ ⟨(1, leftBigon), (isWhitneyRectangle_bigons one_pos).2⟩ := by
  intro h
  obtain ⟨F⟩ := (rectangleClass_mk_eq_iff (h := ⟨1, mem_Ioi.2 one_pos⟩) _ _).1 h
  exact TriangleSanity.triangleClass_bigons_ne ((Polygon.triangleClass_mk_eq_iff _ _).2
    ⟨{ toHomotopy := F.toHomotopy,
       prop' := fun t => ((isWhitneyRectangle_self_iff one_pos).1 (F.prop t)).1 }⟩)

/-- Value. So there are at least two classes between the circle and the axis, although the plane is
convex. -/
theorem not_subsingleton_rectangleClass_bigons :
    ¬ Subsingleton (RectangleClass (sphere (0 : ℂ) 1) {z : ℂ | z.re = 0} {z : ℂ | z.re = 0}
      {z : ℂ | z.re = 0} (-I) 0 (I * (fourthVertex 1).im) I) :=
  fun h => rectangleClass_bigons_ne (h.elim _ _)

/-- Link with Mathlib. When the four subsets are one point, the classes are the second homotopy
group of the space: a rectangle is composed with a homeomorphism of the square to the disk. -/
theorem rectangleClass_equiv_homotopyGroup (x : X) :
    ∃ (e : (Fin 2 → unitInterval) ≃ₜ closedBall (0 : ℂ) 1)
      (F : RectangleClass {x} {x} {x} {x} x x x x ≃ HomotopyGroup (Fin 2) X x),
      ∀ (r : WhitneyRectangle {x} {x} {x} {x} x x x x) (g : GenLoop (Fin 2) X x),
        (∀ s, g s = r.1.2 (e s)) → F (Quotient.mk _ r) = Quotient.mk _ g := by
  obtain ⟨e, F, hF⟩ := TriangleSanity.triangleClass_equiv_homotopyGroup x
  have ht : ∀ {r : ℝ × C(closedBall (0 : ℂ) 1, X)},
      IsWhitneyRectangle r.1 {x} {x} {x} {x} x x x x r.2 →
        IsWhitneyTriangle {x} {x} {x} x x x r.2 :=
    fun hr => ((isWhitneyRectangle_self_iff hr.1).1 hr).1
  have hr : ∀ {u : C(closedBall (0 : ℂ) 1, X)}, IsWhitneyTriangle {x} {x} {x} x x x u →
      ∀ {h : ℝ}, 0 < h → IsWhitneyRectangle h {x} {x} {x} {x} x x x x u := fun {u} hu h hh =>
    (isWhitneyRectangle_self_iff hh).2 ⟨hu, (arcs_of_isWhitneyRectangle
      ((isWhitneyRectangle_self_iff hh).2 ⟨hu, rfl⟩)).2.2.2.1 _ ⟨le_rfl,
        (arg_fourthVertex_mem hh).2.le⟩⟩
  let G : RectangleClass {x} {x} {x} {x} x x x x ≃ TriangleClass {x} {x} {x} x x x :=
    { toFun := Quotient.lift (fun r => Quot.mk _ ⟨r.1.2, ht r.2⟩) fun r r' ⟨γ⟩ => by
        have h := homotopicWith_of_path (G := fun t => (γ t).1.2)
          (continuous_snd.comp (continuous_subtype_val.comp γ.continuous)) fun t => ht (γ t).2
        simp only [γ.source, γ.target] at h
        exact (Polygon.triangleClass_mk_eq_iff _ _).2 h
      invFun := Quot.lift (fun u => Quotient.mk _ ⟨(1, u.1), hr u.2 one_pos⟩) fun u u' h => by
        obtain ⟨H⟩ := h
        exact (rectangleClass_mk_eq_iff (h := ⟨1, mem_Ioi.2 one_pos⟩) _ _).2
          ⟨{ toHomotopy := H.toHomotopy, prop' := fun t => hr (H.prop t) one_pos }⟩
      left_inv := fun φ => by
        induction φ using Quotient.ind with
        | _ r =>
          obtain ⟨⟨h, u⟩, hu⟩ := r
          have : PathConnectedSpace (Ioi (0 : ℝ)) := isPathConnected_iff_pathConnectedSpace.1
            ((convex_Ioi 0).isPathConnected ⟨1, mem_Ioi.2 one_pos⟩)
          exact Quotient.sound ((PathConnectedSpace.joined (⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ))
            ⟨h, hu.1⟩).map (f := fun k : Ioi (0 : ℝ) => (⟨(k, u), hr (ht hu) k.2⟩ :
              WhitneyRectangle {x} {x} {x} {x} x x x x)) (Continuous.subtype_mk
                (continuous_subtype_val.prodMk continuous_const) _))
      right_inv := fun ψ => by
        induction ψ using Quot.ind with
        | _ u => rfl }
  exact ⟨e, G.trans F, fun r g hg => hF r.1.2 (ht r.2) g hg⟩

end Heights

/-! ### Multiplicities -/

section Multiplicity

open TriangleModel AngleTorus

/-- The homotopy classes of rectangles on the torus of two angles between the circles of second
angle `0`, first angle `0`, second angle `π` and first angle `π`. -/
abbrev TorusRectangleClass : Type _ :=
  RectangleClass (torus fun k => range (level 0 k)) (torus fun k => range (column 0 k))
    (torus fun k => range (level π k)) (torus fun k => range (column π k)) (torusPt 0)
    (torusPt (π * I)) (torusPt (π * (1 + I))) (torusPt π)

/-- Example. The square between the four circles is a rectangle of every height. -/
theorem isWhitneyRectangle_square {h : ℝ} (hh : 0 < h) :
    IsWhitneyRectangle h (torus fun k => range (level 0 k)) (torus fun k => range (column 0 k))
      (torus fun k => range (level π k)) (torus fun k => range (column π k)) (torusPt 0)
      (torusPt (π * I)) (torusPt (π * (1 + I))) (torusPt π)
      ((torusSym.toHomeomorph : C(Fin 1 → AngleTorus,
        SymmetricProductSpace AngleTorus 1)).comp (onTorus (squareDisk (fourthVertex h)))) := by
  obtain ⟨f1, f2, f3⟩ := fourthVertex_mem hh
  have hc := onTorus_square_corners f1 f2 f3
  have hm := fun (k : Fin 1) z hz => onTorus_square_mem (k := k) (z := z) f1 f2 f3 hz
  exact ⟨hh, ⟨fun z hz => congrArg SymmetricProductSpace.mk ((hc z).1 hz),
    fun z hz => congrArg SymmetricProductSpace.mk ((hc z).2.1 hz),
    fun z hz => congrArg SymmetricProductSpace.mk ((hc z).2.2.1 hz),
    fun z hz => congrArg SymmetricProductSpace.mk ((hc z).2.2.2 hz)⟩,
    fun z hz hr => ⟨_, fun k => (hm k z hz).1 hr, rfl⟩,
    fun z hz hr => ⟨fun hi => ⟨_, fun k => (hm k z hz).2.1 hi, rfl⟩,
      fun hi hj => ⟨_, fun k => (hm k z hz).2.2.1 hr hi hj, rfl⟩,
      fun hj => ⟨_, fun k => (hm k z hz).2.2.2 hj, rfl⟩⟩⟩

/-- The class of the square. -/
def squareClass : TorusRectangleClass :=
  Quotient.mk _ ⟨(1, _), isWhitneyRectangle_square one_pos⟩

/-- Property in every dimension. At a point off the curves every class has exactly one
multiplicity. -/
theorem existsUnique_multiplicity {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c e : Fin d → Set S} {p : S}
    (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k) (hpc : ∀ k, p ∉ c k) (hpe : ∀ k, p ∉ e k)
    {x y v w : SymmetricProductSpace S d}
    (φ : RectangleClass (torus a) (torus b) (torus c) (torus e) x y v w) :
    ∃! n, IsRectangleMultiplicity p φ n :=
  existsUnique_isRectangleMultiplicity hpa hpb hpc hpe φ

/-- The points of the square with inner second coordinate are off the four circles. -/
theorem notMem_circles {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) (h1 : r ≠ 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (k : Fin 1) : (proj (π * ⟨r, s⟩) ∉ range (level 0 k) ∧ proj (π * ⟨r, s⟩) ∉ range (level π k)) ∧
      proj (π * ⟨r, s⟩) ∉ range (column 0 k) ∧ proj (π * ⟨r, s⟩) ∉ range (column π k) := by
  have key : ∀ {a b : ℝ}, |a - b| < 2 → Circle.exp (π * a) = Circle.exp (π * b) → a = b := by
    intro a b h e
    have := (proj_pi_mul_eq_iff (a := a) (b := b) (by simpa using h) (by simp)).1
      (Prod.ext (by simpa [proj, AngleTorus.mk] using e) (by simp [proj, AngleTorus.mk]))
    exact_mod_cast this
  have e2 : (proj (π * ⟨r, s⟩)).2 = Circle.exp (π * s) := by simp [proj, AngleTorus.mk]
  have e1 : (proj (π * ⟨r, s⟩)).1 = Circle.exp (π * r) := by simp [proj, AngleTorus.mk]
  simp only [mem_range_level, mem_range_column, e1, e2]
  obtain ⟨r0, r2⟩ := hr
  obtain ⟨s0, s1⟩ := hs
  refine ⟨⟨fun h => s0.ne' (key (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [h, mul_zero])),
    fun h => s1.ne (key (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [h, mul_one]))⟩,
    fun h => r0.ne' (key (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [h, mul_zero])),
    fun h => h1 (key (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [h, mul_one]))⟩

/-- Values. The class of the square has multiplicity one at the points inside, and zero at the
points on its right, and no other numbers. -/
theorem isRectangleMultiplicity_squareClass_iff {r s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {n : ℤ} :
    (r ∈ Ioo (0 : ℝ) 1 →
      (IsRectangleMultiplicity (proj (π * ⟨r, s⟩)) squareClass n ↔ n = 1)) ∧
      (r ∈ Ioo (1 : ℝ) 2 →
        (IsRectangleMultiplicity (proj (π * ⟨r, s⟩)) squareClass n ↔ n = 0)) := by
  obtain ⟨f1, f2, f3⟩ := fourthVertex_mem one_pos
  have key : ∀ {m : ℤ}, r ∈ Ioo (0 : ℝ) 2 → r ≠ 1 → HasMultiplicity (fun p : Fin 1 → ℂ => p)
      ⟨r, s⟩ (planeDisk (squareDisk (fourthVertex 1))) m →
      (IsRectangleMultiplicity (proj (π * ⟨r, s⟩)) squareClass n ↔ n = m) := by
    intro m hr h1 h
    have hm : IsRectangleMultiplicity (proj (π * ⟨r, s⟩)) squareClass m :=
      ⟨_, rfl, (ComplexTransport.hasMultiplicity_comp_iff torusSym.toHomeomorph.injective
        (fun _ => rfl) _ _ m).2 (hasMultiplicity_onTorus (fun z => squareMap_mem_Icc _ _)
          ⟨by linarith [hr.1], hr.2⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ h)⟩
    have hoff := notMem_circles hr h1 hs
    exact ⟨fun h => (existsUnique_multiplicity (fun k => (hoff k).1.1) (fun k => (hoff k).2.1)
      (fun k => (hoff k).1.2) (fun k => (hoff k).2.2) _).unique h hm, fun h => h ▸ hm⟩
  exact ⟨fun hr => key ⟨hr.1, by linarith [hr.2]⟩ hr.2.ne
      ((hasMultiplicity_square_one f1 f2 f3 hr hs).2 rfl),
    fun hr => key ⟨by linarith [hr.1], hr.2⟩ hr.1.ne'
      ((hasMultiplicity_square_zero (Or.inl fun h => h.2.not_gt hr.1)).2 rfl)⟩

/-- Values. The class of the square avoids a basepoint on its right and no basepoint inside; with no
basepoint every class is `w`-free. -/
theorem isWFreeRectangle_squareClass :
    IsWFreeRectangle ![proj (π * ⟨3 / 2, 1 / 2⟩)] squareClass ∧
      ¬ IsWFreeRectangle ![proj (π * ⟨3 / 2, 1 / 2⟩), proj (π * ⟨1 / 2, 1 / 2⟩)] squareClass ∧
      IsWFreeRectangle ![] squareClass := by
  have key := fun (r : ℝ) n => isRectangleMultiplicity_squareClass_iff (r := r) (s := 1 / 2)
    (by norm_num) (n := n)
  refine ⟨fun i n => ?_, fun h => ?_, fun i => i.elim0⟩
  · rw [Subsingleton.elim i 0]
    exact (key _ n).2 (by norm_num)
  · exact one_ne_zero ((h 1 1).1 (((key _ 1).1 (by norm_num)).2 rfl))

/-- Non-example. No class is `w`-free when a basepoint is one of the points of its first vertex:
there it has no multiplicity. -/
theorem not_isWFreeRectangle_of_vertex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} {Tα Tβ Tγ Tδ : Set (SymmetricProductSpace S d)}
    {p : Fin d → S} {y v w : SymmetricProductSpace S d} {b : Fin k → S} {i : Fin k} {l : Fin d}
    (h : p l = b i) (φ : RectangleClass Tα Tβ Tγ Tδ (SymmetricProductSpace.mk p) y v w) :
    (∀ n, ¬ IsRectangleMultiplicity (b i) φ n) ∧ ¬ IsWFreeRectangle b φ :=
  ⟨fun _ => not_isRectangleMultiplicity_of_vertex h φ, fun hw =>
    not_isRectangleMultiplicity_of_vertex h φ ((hw i 0).2 rfl)⟩

/-- Rectangles in the plane and in its first symmetric product correspond. -/
theorem isWhitneyRectangle_symDisk_iff {A B C D : Set ℂ} {x y v w : ℂ} {h : ℝ}
    {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    IsWhitneyRectangle h (torus (single A)) (torus (single B)) (torus (single C))
      (torus (single D)) (pt x) (pt y) (pt v) (pt w) (symDisk u) ↔
        IsWhitneyRectangle h A B C D x y v w u := by
  have hp : ∀ a b : ℂ, pt a = pt b ↔ a = b := fun a b =>
    ⟨fun h => congrFun (TorusModel.mk_injective h) 0, congrArg pt⟩
  simp only [IsWhitneyRectangle, symDisk_apply, hp]
  simp only [pt, mk_mem_torus_single_iff]

/-- The classes of rectangles between the unit circle and the imaginary axis in the first symmetric
product of the plane. -/
abbrev BigonRectangleClass : Type _ :=
  RectangleClass (torus (single (sphere (0 : ℂ) 1))) (torus (single {z : ℂ | z.re = 0}))
    (torus (single {z : ℂ | z.re = 0})) (torus (single {z : ℂ | z.re = 0})) (pt (-I)) (pt 0)
    (pt (I * (fourthVertex 1).im)) (pt I)

/-- Value. The multiplicity is that of the class: at `1 / 2` the class of the right bigon has
multiplicity one and that of the left bigon, with the same vertices, does not. -/
theorem isRectangleMultiplicity_bigons :
    IsRectangleMultiplicity (1 / 2 : ℂ) (Quotient.mk _ ⟨(1, _),
        isWhitneyRectangle_symDisk_iff.2 (isWhitneyRectangle_bigons one_pos).1⟩ :
        BigonRectangleClass) 1 ∧
      ¬ IsRectangleMultiplicity (1 / 2 : ℂ) (Quotient.mk _ ⟨(1, _),
        isWhitneyRectangle_symDisk_iff.2 (isWhitneyRectangle_bigons one_pos).2⟩ :
        BigonRectangleClass) 1 := by
  refine ⟨⟨_, rfl, hasMultiplicity_symDisk_iff.2
    ((hasMultiplicity_rightBigon_iff (by norm_num) (by norm_num)).2 rfl)⟩, fun h => ?_⟩
  have h0 : HasMultiplicity SymmetricProductSpace.mk (1 / 2 : ℂ) (symDisk leftBigon) 0 :=
    hasMultiplicity_symDisk_iff.2
      ((hasMultiplicity_leftBigon_iff_of_notMem (Or.inl (by norm_num))).2 rfl)
  have hB : ∀ k, (1 / 2 : ℂ) ∉ single {z : ℂ | z.re = 0} k := fun _ e => by simp [single] at e
  exact one_ne_zero ((existsUnique_multiplicity (a := single (sphere (0 : ℂ) 1))
    (fun _ e => by simpa using mem_sphere_zero_iff_norm.1 e) hB hB hB _).unique h ⟨_, rfl, h0⟩)

end Multiplicity

/-! ### Index -/

/-- Property in every dimension. For families of disjoint curves that cross in the order of the
edges every class has exactly one index. -/
theorem existsUnique_index {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b c e : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
    (he : CurveFamily.IsCurveFamily e) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hce : CurveFamily.Crosses c e) (hae : CurveFamily.Crosses a e)
    {x y v w : SymmetricProductSpace S d}
    (φ : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y v w) :
    ∃! μ, IsRectangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      (fun k => range (e k)) φ μ :=
  existsUnique_isRectangleIndex ha hb hc he hab hbc hce hae φ

section TorusIndex

open TriangleModel AngleTorus TorusTriangle

/-- Value. On the torus of two angles every class of rectangles between the four circles, with the
corners of the square, has index zero and no other: the square is rigid. -/
theorem isRectangleIndex_torus_iff (φ : TorusRectangleClass) (μ : ℤ) :
    IsRectangleIndex (fun k => range (level 0 k)) (fun k => range (column 0 k))
      (fun k => range (level π k)) (fun k => range (column π k)) φ μ ↔ μ = 0 := by
  suffices h0 : IsRectangleIndex (fun k => range (level 0 k)) (fun k => range (column 0 k))
      (fun k => range (level π k)) (fun k => range (column π k)) φ 0 from
    ⟨fun h => (existsUnique_index (isCurveFamily_level 0) (isCurveFamily_column 0)
      (isCurveFamily_level π) (isCurveFamily_column π) (crosses_level_column _ _).1
      (crosses_level_column _ _).2 (crosses_level_column _ _).1 (crosses_level_column _ _).1
      φ).unique h h0, fun h => h ▸ h0⟩
  induction φ using Quotient.ind with
  | _ r =>
    obtain ⟨⟨h, U⟩, hU⟩ := r
    refine ⟨⟨(h, U), hU⟩, rfl, ?_⟩
    set W : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus) :=
      (torusSym.symm.toHomeomorph : C(SymmetricProductSpace AngleTorus 1, _)).comp U with hW
    have hUW : (torusSym.toHomeomorph : C(Fin 1 → AngleTorus, _)).comp W = U :=
      ContinuousMap.ext fun z => torusSym.apply_symm_apply (U z)
    have hq : (torusSym : (Fin 1 → AngleTorus) → _) ∘ (fun p : Fin 1 → AngleTorus => p) =
        SymmetricProductSpace.mk := rfl
    have hWm : ∀ {A : Set AngleTorus} (t : ℝ), U (circlePt t) ∈ torus (single A) →
        W (circlePt t) 0 ∈ A := fun t h => by
      rw [← hUW] at h
      exact (mk_mem_torus_single_iff _).1 h
    obtain ⟨-, kA, kD, kC, kB⟩ := arcs_of_isWhitneyRectangle hU
    have e1 : (0 : ℂ) = ⟨0, 0⟩ := rfl
    have e2 : (π * I : ℂ) = ⟨0, π⟩ := by apply Complex.ext <;> simp
    have e3 : (π * (1 + I) : ℂ) = ⟨π, π⟩ := by apply Complex.ext <;> simp
    have e4 : (π : ℂ) = ⟨π, 0⟩ := rfl
    change HasRectangleIndex _ _ _ _ _ h _ _ _ _ U 0
    rw [← hUW, ← hq]
    refine hasRectangleIndex_comp torusSym (u := W) (x := fun _ => proj 0)
      (y := fun _ => proj (π * I)) (v := fun _ => proj (π * (1 + I))) (w := fun _ => proj π) ?_
    rw [e1, e2, e3, e4]
    exact ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), _, _, _, _, π / 2, π / 2, π / 2, π / 2,
      (TorusModel.isTrivialization_iff _ _).2 fun _ _ =>
        ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
      isBoundaryAngle_circles.1 fun t ht => hWm (A := range (level 0 0)) t (kA t ht),
      isBoundaryAngle_circles.2 fun t ht => hWm (A := range (column π 0)) t (kD t ht),
      isBoundaryAngle_circles.1 fun t ht => hWm (A := range (level π 0)) t (kC t ht),
      isBoundaryAngle_circles.2 fun t ht => hWm (A := range (column 0 0)) t (kB t ht),
      isCornerAngle_circles.1, isCornerAngle_circles.2, isCornerAngle_circles.1,
      isCornerAngle_circles.1, by push_cast; ring⟩

end TorusIndex

section SquareIndex

open TriangleSanity TriangleModel

/-- The ascending diagonal lines through the two points of `TriangleSanity.pair`. -/
def rising : Fin 2 → Set ℂ := fun k => {w | w.re - w.im = (pair k).re - (pair k).im}

/-- Each of the two points lies on its ascending line, with tangent vector `1 + i`. -/
theorem mem_rising (k : Fin 2) :
    pair k ∈ rising k ∧ IsTangentVector (rising k) (pair k) (1 + I) := by
  refine ⟨rfl, (isTangentVector_plane_iff (τ := 1 + I)).2
    ⟨fun t => pair k + t * (1 + I), by simp, fun t => ?_, by fun_prop, ?_⟩⟩
  · simp [rising]
  · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (1 + I)).const_add (pair k)

/-- The constant rectangle at the pair, of every height, with the four pairs of lines in the order
of their slopes and in the reversed order. -/
theorem isWhitneyRectangle_pair {h : ℝ} (hh : 0 < h) :
    IsWhitneyRectangle h (torus flat) (torus rising) (torus upright) (torus slanted) pairPt pairPt
        pairPt pairPt (ContinuousMap.const _ pairPt) ∧
      IsWhitneyRectangle h (torus flat) (torus slanted) (torus upright) (torus rising) pairPt pairPt
        pairPt pairPt (ContinuousMap.const _ pairPt) := by
  have h1 : pairPt ∈ torus flat := ⟨pair, fun k => (mem_pair_lines k).1.1, rfl⟩
  have h2 : pairPt ∈ torus upright := ⟨pair, fun k => (mem_pair_lines k).2.1.1, rfl⟩
  have h3 : pairPt ∈ torus slanted := ⟨pair, fun k => (mem_pair_lines k).2.2.1, rfl⟩
  have h4 : pairPt ∈ torus rising := ⟨pair, fun k => (mem_rising k).1, rfl⟩
  exact ⟨(isWhitneyRectangle_const_iff _).2 ⟨hh, ⟨rfl, rfl, rfl, rfl⟩, h1, h4, h2, h3⟩,
    (isWhitneyRectangle_const_iff _).2 ⟨hh, ⟨rfl, rfl, rfl, rfl⟩, h1, h3, h2, h4⟩⟩

/-- Values in dimension two. At a common point of four pairs of lines the constant rectangle has
index one with the lines in the order of their slopes, as the height is free, and index `-3` in the
reversed order. -/
theorem isRectangleIndex_pair :
    IsRectangleIndex flat rising upright slanted (Quotient.mk _
        ⟨(1, _), (isWhitneyRectangle_pair one_pos).1⟩ : RectangleClass (torus flat) (torus rising)
          (torus upright) (torus slanted) pairPt pairPt pairPt pairPt) 1 ∧
      IsRectangleIndex flat slanted upright rising (Quotient.mk _
        ⟨(1, _), (isWhitneyRectangle_pair one_pos).2⟩ : RectangleClass (torus flat) (torus slanted)
          (torus upright) (torus rising) pairPt pairPt pairPt pairPt) (-3) := by
  have hq : (CoefficientDiffeomorph.square 1 : (Fin 2 → ℂ) → _) ∘ VietaModel.vieta =
      SymmetricProductSpace.mk := funext (CoefficientDiffeomorph.square_vieta 1)
  have he : CoefficientDiffeomorph.square 1 (VietaModel.vieta pair) = pairPt :=
    CoefficientDiffeomorph.square_vieta 1 pair
  have hu : ((CoefficientDiffeomorph.square 1).toHomeomorph :
      C(Fin 2 → ℂ, SymmetricProductSpace ℂ 2)).comp
        (ContinuousMap.const (closedBall (0 : ℂ) 1) (VietaModel.vieta pair)) =
      ContinuousMap.const _ pairPt := ContinuousMap.ext fun _ => he
  have hI : I - 1 ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hJ : 1 + I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have l : lineAngle 1 (1 + I) = π / 4 ∧ lineAngle (1 + I) I = π / 4 ∧
      lineAngle I (I - 1) = π / 4 ∧ lineAngle 1 (I - 1) = 3 * π / 4 ∧
      lineAngle (I - 1) I = 3 * π / 4 ∧ lineAngle I (1 + I) = 3 * π / 4 := by
    obtain ⟨-, j1, j2, j3⟩ := lineAngle_lines
    have e : I / (1 + I) = (1 + I) / (2 : ℝ) := by
      rw [div_eq_div_iff hJ (by norm_num)]
      push_cast
      linear_combination (-1 : ℂ) * I_mul_I
    have h2 : lineAngle 1 (1 + I) = π / 4 := by
      rw [← j1, lineAngle, lineAngle, show (1 + I) / 1 = (I - 1) / I by
        rw [div_one, eq_div_iff I_ne_zero]; linear_combination I_mul_I]
    have h1 : lineAngle (1 + I) I = π / 4 := by
      have := lineAngle_real_mul (a := 1) (b := 1 + I) (by simp) two_ne_zero one_ne_zero
      rw [mul_one, ofReal_one, one_mul, h2] at this
      rw [← this, lineAngle, lineAngle, e]
    exact ⟨h2, h1, j1, j2, j3, by
      linarith [lineAngle_add_lineAngle (a := 1 + I) (b := I) (by rw [e]; simp)]⟩
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := l
  have ht : IsTrivialization (ContinuousMap.const (closedBall (0 : ℂ) 1) (VietaModel.vieta pair))
      fun _ => ContinuousLinearMap.id ℂ (Fin 2 → ℂ) := (isTrivialization_iff _ _).2 fun _ _ =>
    ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩
  have hA := fun k => (mem_pair_lines k).1
  have hB := fun k => (mem_pair_lines k).2.1
  have hC := fun k => (mem_pair_lines k).2.2
  have hD := mem_rising
  refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩ <;>
    change HasRectangleIndex _ _ _ _ _ 1 _ _ _ _ (ContinuousMap.const _ pairPt) _ <;>
    rw [← hu, ← hq, ← he] <;> refine hasRectangleIndex_comp (CoefficientDiffeomorph.square 1) ?_
  · exact ⟨_, _, _, _, _, _, _, _, _, ht, isBoundaryAngle_pair one_ne_zero hA _ _,
      isBoundaryAngle_pair hI hC _ _, isBoundaryAngle_pair I_ne_zero hB _ _,
      isBoundaryAngle_pair hJ hD _ _, isCornerAngle_pair one_ne_zero hJ hA hD,
      isCornerAngle_pair hJ I_ne_zero hD hB, isCornerAngle_pair I_ne_zero hI hB hC,
      isCornerAngle_pair one_ne_zero hI hA hC, by rw [l1, l2, l3, l4]; push_cast; ring⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, ht, isBoundaryAngle_pair one_ne_zero hA _ _,
      isBoundaryAngle_pair hJ hD _ _, isBoundaryAngle_pair I_ne_zero hB _ _,
      isBoundaryAngle_pair hI hC _ _, isCornerAngle_pair one_ne_zero hI hA hC,
      isCornerAngle_pair hI I_ne_zero hC hB, isCornerAngle_pair I_ne_zero hJ hB hD,
      isCornerAngle_pair one_ne_zero hJ hA hD, by rw [l1, l4, l5, l6]; push_cast; ring⟩

end SquareIndex

/-! ### Lines through a point: index one and a half-line of rectangles -/

section Lines

open ConcurrentLines

/-- Values. At the common point of four lines in the order of their angles the constant rectangle has
index one, and the holomorphic rectangles in its class are the constant ones of all heights, a space
of dimension one. -/
theorem index_and_moduli_lineClass {θ : Fin 4 → ℝ} (hθ : StrictMono θ) (hπ : θ 3 < θ 0 + π) :
    (∀ μ, IsRectangleIndex (lines θ 0) (lines θ 1) (lines θ 2) (lines θ 3) (lineClass θ) μ ↔
      μ = 1) ∧
      rectangleModuli 𝓘(ℝ, Fin 1 → ℂ) (fun _ _ => complexStructure (SymmetricProductSpace ℂ 1))
        (lineClass θ) = {p | 0 < p.1 ∧ p.2 = ContinuousMap.const _ (TriangleModel.pt 0)} :=
  ⟨fun _ => isRectangleIndex_lineClass.1 hθ hπ, rectangleModuli_lineClass θ⟩

end Lines

/-! ### Moduli -/

section Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {J : ℝ → ℂ → ∀ x : X, TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x} {Tα Tβ Tγ Tδ : Set X}
  {x y v w : X} {h : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}

/-- Link with triangles. When the third and fourth subsets are equal a rectangle of height `h` is
holomorphic exactly when it is a holomorphic triangle for the structures `J h`. -/
theorem mem_rectangleModuli_self_iff (hu : IsWhitneyRectangle h Tα Tβ Tγ Tγ x y v w u) :
    (h, u) ∈ rectangleModuli I₀ J
        (Quotient.mk _ ⟨(h, u), hu⟩ : RectangleClass Tα Tβ Tγ Tγ x y v w) ↔
      u ∈ triangleModuli I₀ (J h)
        (Quot.mk _ ⟨u, ((isWhitneyRectangle_self_iff hu.1).1 hu).1⟩ :
          TriangleClass Tα Tβ Tγ x y w) :=
  ⟨fun h => ⟨_, rfl, h.2.2⟩, fun h => ⟨_, rfl, h.2.2⟩⟩

/-- Property. A holomorphic rectangle lies in the moduli space of its own class only. -/
theorem eq_of_mem_rectangleModuli {p : ℝ × C(closedBall (0 : ℂ) 1, X)}
    {φ ψ : RectangleClass Tα Tβ Tγ Tδ x y v w} (h : p ∈ rectangleModuli I₀ J φ)
    (h' : p ∈ rectangleModuli I₀ J ψ) : φ = ψ :=
  h.choose_spec.1.symm.trans h'.choose_spec.1

end Moduli

/-- The arcs of the unit circle between the vertices of the rectangle of height `h`, in the order of
the edges. -/
def arc (h : ℝ) : Fin 4 → Set ℂ :=
  ![{z | ‖z‖ = 1 ∧ 0 ≤ z.re}, {z | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ z.im ≤ 0},
    {z | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ 0 ≤ z.im ∧ z.im ≤ (fourthVertex h).im},
    {z | ‖z‖ = 1 ∧ z.re ≤ 0 ∧ (fourthVertex h).im ≤ z.im}]

/-- The inclusion of the disk is a rectangle between these arcs exactly for the height `h`. -/
theorem isWhitneyRectangle_incl_iff {h k : ℝ} (hh : 0 < h) :
    IsWhitneyRectangle k (arc h 0) (arc h 1) (arc h 2) (arc h 3) (-I) (-1) (fourthVertex h) I incl ↔
      k = h := by
  constructor
  · intro hu
    obtain ⟨f1, f2, f3⟩ := fourthVertex_mem hu.1
    have h1 := hu.2.1.2.2.1 ⟨fourthVertex k, mem_closedBall_zero_iff.2 f1.le⟩ rfl
    exact (existsUnique_fourthVertex.2 (fourthVertex_mem hh)).unique ⟨hu.1, h1⟩ ⟨hh, rfl⟩
  · rintro rfl
    exact ⟨hh, ⟨fun _ hz => hz, fun _ hz => hz, fun _ hz => hz, fun _ hz => hz⟩,
      fun _ hz hr => ⟨hz, hr⟩, fun _ hz hr => ⟨fun hi => ⟨hz, hr, hi⟩,
        fun hi hj => ⟨hz, hr, hi, hj⟩, fun hj => ⟨hz, hr, hj⟩⟩⟩

/-- Example and non-examples. For the complex structure the inclusion of the disk is a holomorphic
rectangle between four arcs of the circle, of exactly one conformal structure. -/
theorem incl_mem_rectangleModuli_iff {h k : ℝ} (hh : 0 < h) :
    (k, incl) ∈ rectangleModuli 𝓘(ℝ, ℂ) (fun _ => TriangleSanity.mulFamily I)
      (Quotient.mk _ ⟨(h, incl), (isWhitneyRectangle_incl_iff hh).2 rfl⟩ :
        RectangleClass (arc h 0) (arc h 1) (arc h 2) (arc h 3) (-I) (-1) (fourthVertex h) I) ↔
      k = h := by
  constructor
  · rintro ⟨hu, -⟩
    exact (isWhitneyRectangle_incl_iff hh).1 hu
  · rintro rfl
    exact ⟨(isWhitneyRectangle_incl_iff hh).2 rfl, rfl,
      TriangleSanity.incl_mem_triangleModuli.1.choose_spec.2⟩

/-- A triangle is a rectangle of every height, the fourth vertex being its value at that point. -/
theorem isWhitneyRectangle_of_triangle {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X}
    {x y w : X} {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y w u) {h : ℝ}
    (hh : 0 < h) :
    IsWhitneyRectangle h Tα Tβ Tγ Tγ x y (u (circlePt (fourthVertex h).arg)) w u :=
  (isWhitneyRectangle_self_iff hh).2 ⟨hu, rfl⟩

/-- Multiplication by `a` on the tangent spaces of the plane for the rectangles of height one, and
by `b` for all others. -/
def heightFamily (a b : ℂ) :
    ℝ → ℂ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
  fun h _ _ => ((if h = 1 then a else b) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

/-- Value. The structures at the height of the rectangle count: the inclusion of the disk, as a
rectangle of height one, is holomorphic for the structures that are `i` at this height and `-i` at
the others, and not for those that are `-i` at this height and `i` at the others. -/
theorem incl_mem_rectangleModuli_height :
    (1, incl) ∈ rectangleModuli 𝓘(ℝ, ℂ) (heightFamily I (-I))
        (Quotient.mk _ ⟨(1, incl), (isWhitneyRectangle_incl_iff one_pos).2 rfl⟩ :
          RectangleClass (arc 1 0) (arc 1 1) (arc 1 2) (arc 1 3) (-I) (-1) (fourthVertex 1) I) ∧
      (1, incl) ∉ rectangleModuli 𝓘(ℝ, ℂ) (heightFamily (-I) I)
        (Quotient.mk _ ⟨(1, incl), (isWhitneyRectangle_incl_iff one_pos).2 rfl⟩ :
          RectangleClass (arc 1 0) (arc 1 1) (arc 1 2) (arc 1 3) (-I) (-1) (fourthVertex 1) I) := by
  have e : ∀ a b : ℂ, heightFamily a b 1 = TriangleSanity.mulFamily a := fun a b => by
    funext _ _
    simp only [heightFamily, if_true]
    rfl
  refine ⟨⟨(isWhitneyRectangle_incl_iff one_pos).2 rfl, rfl, ?_⟩, fun h => ?_⟩
  · simpa only [e] using TriangleSanity.incl_mem_triangleModuli.1.choose_spec.2
  · refine TriangleSanity.incl_mem_triangleModuli.2.1
      ⟨TriangleSanity.isWhitneyTriangle_incl, rfl, ?_⟩
    simpa only [e] using h.2.2

/-- Value. The structures at the point of the disk count: the map `x + i y ↦ x + i (y + y² / 4)` is
holomorphic for structures that change with this point, and not for those at the conjugate point. -/
theorem stretchDisk_mem_rectangleModuli :
    (1, TriangleSanity.stretchDisk) ∈ rectangleModuli 𝓘(ℝ, ℂ)
        (fun _ => TriangleSanity.stretchFamily)
        (Quotient.mk _ ⟨(1, TriangleSanity.stretchDisk),
          isWhitneyRectangle_of_triangle TriangleSanity.isWhitneyTriangle_stretchDisk one_pos⟩ :
          RectangleClass univ univ univ univ _ _ _ _) ∧
      (1, TriangleSanity.stretchDisk) ∉ rectangleModuli 𝓘(ℝ, ℂ)
        (fun _ z => TriangleSanity.stretchFamily (starRingEnd ℂ z))
        (Quotient.mk _ ⟨(1, TriangleSanity.stretchDisk),
          isWhitneyRectangle_of_triangle TriangleSanity.isWhitneyTriangle_stretchDisk one_pos⟩ :
          RectangleClass univ univ univ univ _ _ _ _) :=
  ⟨(mem_rectangleModuli_self_iff _).2 TriangleSanity.stretchDisk_mem_triangleModuli.1,
    fun h => TriangleSanity.stretchDisk_mem_triangleModuli.2 ((mem_rectangleModuli_self_iff _).1 h)⟩

/-- Non-example. The equation alone is not enough: the map `|Re z|` to the line satisfies it for the
zero family, but it is not smooth inside. -/
theorem abs_re_notMem_rectangleModuli {u : C(closedBall (0 : ℂ) 1, ℝ)}
    (hu : ∀ z, u z = |(z : ℂ).re|) {x y v w : ℝ}
    (h : IsWhitneyRectangle 1 univ univ univ univ x y v w u) :
    (1, u) ∉ rectangleModuli 𝓘(ℝ, ℝ) (fun _ _ _ => 0)
      (Quotient.mk _ ⟨(1, u), h⟩ : RectangleClass univ univ univ univ x y v w) := by
  obtain rfl : u = TriangleSanity.absRe := ContinuousMap.ext hu
  exact fun h => TriangleSanity.absRe_notMem_triangleModuli
    ⟨TriangleSanity.isWhitneyTriangle_absRe, rfl, h.2.2⟩

end RectangleSanity

end Published5

end
