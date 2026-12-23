/-
Tests for Whitney polygons and their homotopy classes.
-/
import Canon.FloerAnalysis.Triangle
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk.Sanity
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Lemmas.Links2.WhitneyPolygon.MoveVertices
import Canon.Lemmas.Links2.WhitneyPolygon.SmallPolygons
import Canon.Published2.WhitneyPolygon.Basic

/-!
# Tests for Whitney polygons

* Vertices: the regular polygon; the vertices are distinct points of the circle, and every point of
  the circle lies on a side; the points `i`, `-1`, `-i`, which follow one another counterclockwise,
  are not the vertices of a triangle in this order.
* Polygons with two sides are the library's Whitney disks, those with three sides its Whitney
  triangles, and the classes agree.
* A square in the plane: the disk folded onto the square is a Whitney polygon for the lines through
  its sides in clockwise order, and not in counterclockwise order.
* Properties: the points that a polygon connects lie in two of the subsets; constant polygons;
  continuous maps; a tuple of polygons in a surface gives one in the symmetric product.
* Classes: they do not depend on the positions of the vertices; there is one class at most for
  convex subsets; the two bigons between the circle and the imaginary axis, with two more vertices
  on the axis, are different classes of polygons with four sides.
-/

namespace Published2.WhitneyPolygonSanity

noncomputable section

open Complex Metric Set

open HeegaardFloer HeegaardFloer.ModelDisk

open WhitneyPolygon (diskVertices triangleVertices isWhitneyPolygon_iff)

open scoped Real

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

section Vertices

/-- Example. The regular polygon with `m + 1` sides, with the vertex of index `0` at `i`. -/
def regular (m : ℕ) : PolygonVertices m where
  angle j := π / 2 - 2 * π * j / (m + 1)
  strictAnti_angle i j h := by
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
    have h2 : (0 : ℝ) < m + 1 := by positivity
    have h3 : 2 * π * (i : ℕ) / (m + 1) < 2 * π * (j : ℕ) / (m + 1) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 Real.two_pi_pos) h2
    change π / 2 - 2 * π * (j : ℕ) / (m + 1) < π / 2 - 2 * π * (i : ℕ) / (m + 1)
    linarith
  angle_last := by
    have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, Fin.val_zero, Nat.cast_zero, mul_zero,
      zero_div, sub_zero]
    rw [mul_div_assoc, div_self h2, mul_one]

/-- The angles of the vertices lie in a half open interval of length `2π`. -/
theorem angle_mem (P : PolygonVertices m) (j : Fin (m + 1)) :
    P.angle j.castSucc ∈ Ioc (P.angle 0 - 2 * π) (P.angle 0) := by
  rw [← P.angle_last]
  exact ⟨P.strictAnti_angle (Fin.castSucc_lt_last j), P.strictAnti_angle.antitone (Fin.zero_le _)⟩

/-- Property. The `m + 1` vertices are distinct points of the circle. -/
theorem injective_vertex (P : PolygonVertices m) :
    Function.Injective fun j : Fin (m + 1) => Circle.exp (P.angle j.castSucc) := fun i j h =>
  Fin.castSucc_injective _ (P.strictAnti_angle.injective
    (Circle.exp_injOn_Ioc (by linarith) (angle_mem P i) (angle_mem P j) h))

/-- Property. Every point of the circle lies on a side. -/
theorem exists_mem_side (P : PolygonVertices m) (z : Circle) :
    ∃ j : Fin (m + 1), ∃ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc), z = Circle.exp t := by
  obtain ⟨t, ht, hz⟩ := WhitneyPolygon.exists_eq_norm_mul_exp (P.angle (Fin.last (m + 1))) (z : ℂ)
  rw [Circle.norm_coe, ofReal_one, one_mul, ← Circle.coe_exp] at hz
  have h0 : t ≤ P.angle 0 := by
    have := ht.2
    rwa [P.angle_last, sub_add_cancel] at this
  by_contra hn
  push Not at hn
  have key : ∀ k : Fin (m + 2), t ≤ P.angle k := by
    intro k
    induction k using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      by_contra h
      exact hn i t ⟨(not_le.1 h).le, ih⟩ (Subtype.ext hz)
  have h1 : t = P.angle (Fin.last (m + 1)) := le_antisymm (key _) ht.1
  exact hn (Fin.last m) t ⟨(by rw [h1]; rfl), key _⟩ (Subtype.ext hz)

/-- Non-example. The points `i`, `-1` and `-i`, which follow one another counterclockwise, are not
the vertices of a triangle in this order: vertices are labelled clockwise. -/
theorem not_counterclockwise (P : PolygonVertices 2)
    (h0 : Circle.exp (P.angle 0) = Circle.exp (π / 2))
    (h1 : Circle.exp (P.angle 1) = Circle.exp π) :
    Circle.exp (P.angle 2) ≠ Circle.exp (3 * π / 2) := by
  intro h2
  have hπ := Real.pi_pos
  have e (s : ℝ) (t : ℝ) (ht : Circle.exp t = Circle.exp (π / 2 + s)) :
      Circle.exp t = Circle.exp (P.angle 0 + (s - 2 * π)) := by
    rw [ht, Circle.exp_add, Circle.exp_add, Circle.exp_sub_two_pi, h0]
  have k1 : P.angle 1 = P.angle 0 + (π / 2 - 2 * π) :=
    Circle.exp_injOn_Ioc (by linarith) (angle_mem P 1) ⟨by linarith, by linarith⟩
      (e (π / 2) _ (h1.trans (by ring_nf)))
  have k2 : P.angle 2 = P.angle 0 + (π - 2 * π) :=
    Circle.exp_injOn_Ioc (by linarith) (angle_mem P 2) ⟨by linarith, by linarith⟩
      (e π _ (h2.trans (by ring_nf)))
  have k3 : P.angle 2 < P.angle 1 := P.strictAnti_angle (by decide)
  linarith

end Vertices

section Polygons

variable {P : PolygonVertices m} {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- Property. The points that a polygon connects lie in the subsets of the two sides that meet
there. -/
theorem mem_inter (h : IsWhitneyPolygon P T x y u) :
    (∀ i : Fin m, x i ∈ T i.castSucc ∩ T i.succ) ∧ y ∈ T (Fin.last m) ∩ T 0 := by
  rw [isWhitneyPolygon_iff] at h
  obtain ⟨hy, hx, hT⟩ := h
  have lt (j : Fin (m + 1)) := (P.strictAnti_angle (Fin.castSucc_lt_succ (i := j))).le
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hx i ▸ hT i.castSucc _ ⟨le_rfl, lt i.castSucc⟩
  · exact hx i ▸ hT i.succ _ ⟨lt i.succ, le_rfl⟩
  · have e : circlePt (P.angle (Fin.last m).succ) = circlePt (P.angle 0) := by
      apply Subtype.ext
      change Complex.exp (P.angle (Fin.last (m + 1)) * I) = Complex.exp (P.angle 0 * I)
      rw [← Circle.coe_exp, ← Circle.coe_exp, P.angle_last, Circle.exp_sub_two_pi]
    exact hy ▸ e ▸ hT (Fin.last m) _ ⟨le_rfl, lt _⟩
  · exact hy ▸ hT 0 _ ⟨lt 0, le_rfl⟩

/-- Example and non-example. A constant map is a polygon exactly when all the points are its value,
which lies in all the subsets. -/
theorem isWhitneyPolygon_const_iff (p : X) :
    IsWhitneyPolygon P T x y (ContinuousMap.const (closedBall (0 : ℂ) 1) p) ↔
      y = p ∧ (∀ i, x i = p) ∧ ∀ j, p ∈ T j := by
  rw [isWhitneyPolygon_iff]
  exact ⟨fun h => ⟨h.1.symm, fun i => (h.2.1 i).symm, fun j =>
      h.2.2 j _ ⟨(P.strictAnti_angle (Fin.castSucc_lt_succ (i := j))).le, le_rfl⟩⟩,
    fun h => ⟨h.1.symm, fun i => (h.2.1 i).symm, fun j _ _ => h.2.2 j⟩⟩

/-- Property. A continuous map carries polygons to polygons. -/
theorem isWhitneyPolygon_comp {Y : Type*} [TopologicalSpace Y] (h : IsWhitneyPolygon P T x y u)
    (f : C(X, Y)) : IsWhitneyPolygon P (fun j => f '' T j) (f ∘ x) (f y) (f.comp u) :=
  ⟨fun z hz => congrArg f (h.1 z hz), fun i z hz => congrArg f (h.2.1 i z hz),
    fun j t ht z hz => mem_image_of_mem f (h.2.2 j t ht z hz)⟩

/-- Example in the source's setting. Polygons `u_1, …, u_d` in a surface, between the curves of the
same index in the families `c_0, …, c_m`, together are a polygon in the symmetric product between
the tori of the families. -/
theorem isWhitneyPolygon_symmetricProduct {S : Type*} [TopologicalSpace S] {d : ℕ}
    {c : Fin (m + 1) → Fin d → Set S} {p : Fin m → Fin d → S} {q : Fin d → S}
    {v : Fin d → C(closedBall (0 : ℂ) 1, S)}
    (h : ∀ k, IsWhitneyPolygon P (fun j => c j k) (fun i => p i k) (q k) (v k)) :
    IsWhitneyPolygon P (fun j => torus (c j)) (fun i => SymmetricProductSpace.mk (p i))
      (SymmetricProductSpace.mk q)
      ⟨fun z => SymmetricProductSpace.mk fun k => v k z,
        SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun k =>
          (v k).continuous)⟩ :=
  ⟨fun z hz => congrArg SymmetricProductSpace.mk (funext fun k => (h k).1 z hz),
    fun i z hz => congrArg SymmetricProductSpace.mk (funext fun k => (h k).2.1 i z hz),
    fun j t ht z hz => ⟨fun k => v k z, fun k => (h k).2.2 j t ht z hz, rfl⟩⟩

end Polygons

section Links

variable {Tα Tβ Tγ : Set X} {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- Link. The polygons with two sides are the Whitney disks of the library: `T_0` carries the right
half of the circle and `T_1` the left half, `x_1` is the image of `-i` and `y` that of `i`. -/
theorem isWhitneyPolygon_disk_iff :
    IsWhitneyPolygon diskVertices ![Tα, Tβ] ![x] y u ↔ IsWhitneyDisk Tα Tβ x y u :=
  WhitneyPolygon.isWhitneyPolygon_disk_iff

/-- Example. The inclusion of the disk in the plane is a polygon with two sides, for the right and
the left half plane, which connects `-i` and `i`. -/
theorem isWhitneyPolygon_incl :
    IsWhitneyPolygon diskVertices ![{w : ℂ | 0 ≤ w.re}, {w | w.re ≤ 0}] ![-I] I incl :=
  isWhitneyPolygon_disk_iff.2 (isWhitneyDisk_incl.mono (fun _ h => h.2) fun _ h => h.2)

/-- Link. The polygons with three sides are the Whitney triangles of the library. -/
theorem isWhitneyPolygon_triangle_iff :
    IsWhitneyPolygon triangleVertices ![Tα, Tβ, Tγ] ![x, y] v u ↔
      FloerAnalysis.IsWhitneyTriangle Tα Tβ Tγ x y v u :=
  WhitneyPolygon.isWhitneyPolygon_triangle_iff

end Links

section Square

/-- The vertices of the square in the unit circle with horizontal and vertical sides; the vertex of
index `0` is the upper right one. -/
def squareVertices : PolygonVertices 3 where
  angle j := π / 4 - π / 2 * j
  strictAnti_angle i j h := by
    have h1 : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
    have h2 : π / 2 * (i : ℕ) < π / 2 * (j : ℕ) := mul_lt_mul_of_pos_left h1 Real.pi_div_two_pos
    change π / 4 - π / 2 * (j : ℕ) < π / 4 - π / 2 * (i : ℕ)
    linarith
  angle_last := by
    simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero]
    norm_num
    ring

/-- Half the side of the square. -/
def half : ℝ := √2 / 2

/-- The nearest point to a real number in the interval between `-√2/2` and `√2/2`. -/
def clip (r : ℝ) : ℝ := max (-half) (min half r)

/-- The disk folded onto the square: every point of the disk goes to the nearest point of the
square. -/
def squareFold : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => clip (z : ℂ).re + clip (z : ℂ).im * I, by
    unfold clip
    fun_prop⟩

theorem half_pos : 0 < half := by
  unfold half
  positivity

theorem clip_of_le {r : ℝ} (h : half ≤ r) : clip r = half := by
  rw [clip, min_eq_left h, max_eq_right (by linarith [half_pos])]

theorem clip_of_ge {r : ℝ} (h : r ≤ -half) : clip r = -half := by
  rw [clip, min_eq_right (by linarith [half_pos]), max_eq_left h]

/-- The four sides of the circle over the sides of the square. -/
theorem clip_sides {t : ℝ} :
    (t ∈ Icc (-(π / 4)) (π / 4) → clip (Real.cos t) = half) ∧
      (t ∈ Icc (-(3 * π / 4)) (-(π / 4)) → clip (Real.sin t) = -half) ∧
      (t ∈ Icc (-(5 * π / 4)) (-(3 * π / 4)) → clip (Real.cos t) = -half) ∧
      (t ∈ Icc (-(7 * π / 4)) (-(5 * π / 4)) → clip (Real.sin t) = half) := by
  have hπ := Real.pi_pos
  have key {s : ℝ} (hs : s ∈ Icc (-(π / 4)) (π / 4)) : half ≤ Real.cos s := by
    rw [half, ← Real.cos_pi_div_four, ← Real.cos_abs s]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg s) (by linarith) (abs_le.2 hs)
  refine ⟨fun h => clip_of_le (key h), fun h => clip_of_ge ?_, fun h => clip_of_ge ?_,
    fun h => clip_of_le ?_⟩
  · have := key (s := t + π / 2) ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Real.cos_add_pi_div_two] at this
    linarith
  · have := key (s := t + π) ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Real.cos_add_pi] at this
    linarith
  · have := key (s := t + 3 * π / 2) ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [show t + 3 * π / 2 = t + π / 2 + π by ring, Real.cos_add_pi, Real.cos_add_pi_div_two,
      neg_neg] at this
    exact this

/-- The lines through the sides of the square in clockwise order, from the right side on. -/
def squareLines : Fin 4 → Set ℂ :=
  ![{w | w.re = half}, {w | w.im = -half}, {w | w.re = -half}, {w | w.im = half}]

/-- The corners of the square in clockwise order, from the lower right one on. -/
def squareCorners : Fin 3 → ℂ :=
  ![half - half * I, -half - half * I, -half + half * I]

/-- Example. The disk folded onto the square is a Whitney polygon with four sides, a rectangle, for
the lines through the sides of the square in clockwise order. -/
theorem isWhitneyPolygon_squareFold :
    IsWhitneyPolygon squareVertices squareLines squareCorners (half + half * I) squareFold := by
  have hπ := Real.pi_pos
  have e (t : ℝ) : squareFold (circlePt t) = clip (Real.cos t) + clip (Real.sin t) * I := by
    change (clip (circlePt t : ℂ).re : ℂ) + clip (circlePt t : ℂ).im * I = _
    rw [re_circlePt, im_circlePt]
  have hs (t : ℝ) (ht : t ∈ Icc (-(7 * π / 4)) (-(5 * π / 4))) :
      clip (Real.sin (t + 2 * π)) = half := by
    rw [Real.sin_add_two_pi]
    exact clip_sides.2.2.2 ht
  rw [isWhitneyPolygon_iff]
  refine ⟨?_, fun i => ?_, fun j t ht => ?_⟩
  · have h0 : squareVertices.angle 0 = π / 4 := by simp [squareVertices]
    rw [h0, e, clip_sides.1 ⟨by linarith, by linarith⟩]
    have := hs (-(7 * π / 4)) ⟨le_rfl, by linarith⟩
    rw [show -(7 * π / 4) + 2 * π = π / 4 by ring] at this
    rw [this]
  · fin_cases i
    · have h0 : squareVertices.angle (Fin.castSucc (Fin.succ (0 : Fin 3))) = -(π / 4) := by
        simp [squareVertices]
        ring
      change squareFold (circlePt (squareVertices.angle (Fin.castSucc (Fin.succ (0 : Fin 3))))) = _
      rw [h0, e, clip_sides.1 ⟨by linarith, by linarith⟩, clip_sides.2.1 ⟨by linarith, by linarith⟩]
      simp [squareCorners, sub_eq_add_neg]
    · have h0 : squareVertices.angle (Fin.castSucc (Fin.succ (1 : Fin 3))) = -(3 * π / 4) := by
        simp [squareVertices]
        ring
      change squareFold (circlePt (squareVertices.angle (Fin.castSucc (Fin.succ (1 : Fin 3))))) = _
      rw [h0, e, clip_sides.2.2.1 ⟨by linarith, by linarith⟩,
        clip_sides.2.1 ⟨by linarith, by linarith⟩]
      simp [squareCorners, sub_eq_add_neg]
    · have h0 : squareVertices.angle (Fin.castSucc (Fin.succ (2 : Fin 3))) = -(5 * π / 4) := by
        simp [squareVertices]
        ring
      change squareFold (circlePt (squareVertices.angle (Fin.castSucc (Fin.succ (2 : Fin 3))))) = _
      rw [h0, e, clip_sides.2.2.1 ⟨by linarith, by linarith⟩,
        clip_sides.2.2.2 ⟨by linarith, by linarith⟩]
      simp [squareCorners]
  · have h1 : π / 4 - π / 2 * ((j : ℕ) + 1) ≤ t := by
      have := ht.1
      simpa [squareVertices] using this
    have h2 : t ≤ π / 4 - π / 2 * (j : ℕ) := ht.2
    rw [e]
    fin_cases j
    · simpa [squareLines] using clip_sides.1 ⟨by norm_num at h1; linarith,
      by norm_num at h2; linarith⟩
    · simpa [squareLines] using
        clip_sides.2.1 ⟨by norm_num at h1; linarith, by norm_num at h2; linarith⟩
    · simpa [squareLines] using
        clip_sides.2.2.1 ⟨by norm_num at h1; linarith, by norm_num at h2; linarith⟩
    · simpa [squareLines] using
        clip_sides.2.2.2 ⟨by norm_num at h1; linarith, by norm_num at h2; linarith⟩

/-- Non-example. The disk folded onto the square is no Whitney polygon for the lines through the
sides in counterclockwise order, whatever points it is to connect. -/
theorem not_isWhitneyPolygon_squareFold (x : Fin 3 → ℂ) (y : ℂ) :
    ¬ IsWhitneyPolygon squareVertices
      ![{w | w.re = half}, {w | w.im = half}, {w | w.re = -half}, {w | w.im = -half}] x y
      squareFold := by
  have hπ := Real.pi_pos
  intro h
  have h1 : (squareFold (circlePt (-(π / 2)))).im = half := by
    refine (isWhitneyPolygon_iff.1 h).2.2 1 (-(π / 2)) ⟨?_, ?_⟩
    · change π / 4 - π / 2 * ((2 : ℕ) : ℝ) ≤ _
      push_cast
      linarith
    · change _ ≤ π / 4 - π / 2 * ((1 : ℕ) : ℝ)
      push_cast
      linarith
  have h2 : (squareFold (circlePt (-(π / 2)))).im = clip (Real.sin (-(π / 2))) := by
    change ((clip (circlePt (-(π / 2)) : ℂ).re : ℂ) +
      clip (circlePt (-(π / 2)) : ℂ).im * I).im = _
    rw [im_circlePt]
    simp
  rw [h2, clip_sides.2.1 ⟨by linarith, by linarith⟩] at h1
  linarith [half_pos]

end Square

section Classes

variable {P : PolygonVertices m} {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X}

/-- Property. Two polygons have one class exactly when they are homotopic through polygons: this
relation is already an equivalence. -/
theorem mk_eq_mk_iff (u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u}) :
    (Quot.mk _ u : PolygonClass P T x y) = Quot.mk _ v ↔
      ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyPolygon P T x y) := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact hab
    | refl a => exact ContinuousMap.HomotopicWith.refl a.1 a.2
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · exact fun h => Quot.sound h

/-- Link. The classes of polygons with two sides are the library's classes of Whitney disks. -/
theorem polygonClass_disk (Tα Tβ : Set X) (x y : X) :
    PolygonClass diskVertices ![Tα, Tβ] ![x] y = WhitneyClass Tα Tβ x y := by
  have h : IsWhitneyPolygon diskVertices ![Tα, Tβ] ![x] y = IsWhitneyDisk Tα Tβ x y :=
    funext fun u => propext isWhitneyPolygon_disk_iff
  unfold PolygonClass WhitneyClass
  rw [h]

/-- Link. The classes of polygons with three sides are the library's classes of Whitney
triangles. -/
theorem polygonClass_triangle (Tα Tβ Tγ : Set X) (x y v : X) :
    PolygonClass triangleVertices ![Tα, Tβ, Tγ] ![x, y] v =
      FloerAnalysis.TriangleClass Tα Tβ Tγ x y v := by
  have h : IsWhitneyPolygon triangleVertices ![Tα, Tβ, Tγ] ![x, y] v =
      FloerAnalysis.IsWhitneyTriangle Tα Tβ Tγ x y v :=
    funext fun u => propext isWhitneyPolygon_triangle_iff
  unfold PolygonClass FloerAnalysis.TriangleClass
  rw [h]

/-- Property. The classes do not depend on the positions of the vertices on the circle. -/
theorem nonempty_equiv (P Q : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X) :
    Nonempty (PolygonClass P T x y ≃ PolygonClass Q T x y) :=
  WhitneyPolygon.nonempty_equiv P Q T x y

/-- Value. Between convex subsets of a vector space there is one class at most. -/
theorem subsingleton_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {T : Fin (m + 1) → Set E}
    (hT : ∀ j, Convex ℝ (T j)) (x : Fin m → E) (y : E) : Subsingleton (PolygonClass P T x y) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨u, rfl⟩ := Quot.exists_rep φ
  obtain ⟨v, rfl⟩ := Quot.exists_rep ψ
  refine Quot.sound ⟨{ toHomotopy := ContinuousMap.Homotopy.affine u.1 v.1, prop' := fun t => ?_ }⟩
  refine ⟨fun z hz => ?_, fun i z hz => ?_, fun j s hs z hz => ?_⟩
  · change AffineMap.lineMap (u.1 z) (v.1 z) (t : ℝ) = y
    rw [u.2.1 z hz, v.2.1 z hz, AffineMap.lineMap_same_apply]
  · change AffineMap.lineMap (u.1 z) (v.1 z) (t : ℝ) = x i
    rw [u.2.2.1 i z hz, v.2.2.1 i z hz, AffineMap.lineMap_same_apply]
  · exact (hT j).lineMap_mem (u.2.2.2 j s hs z hz) (v.2.2.2 j s hs z hz) t.2

/-- The vertices `i` and `-i` with two more vertices on the left half of the circle. -/
def bigonVertices : PolygonVertices 3 where
  angle := ![π / 2, -(π / 2), -(3 * π / 4), -π, -(3 * π / 2)]
  strictAnti_angle := by
    have hπ := Real.pi_pos
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i
    · change -(π / 2) < π / 2
      linarith
    · change -(3 * π / 4) < -(π / 2)
      linarith
    · change -π < -(3 * π / 4)
      linarith
    · change -(3 * π / 2) < -π
      linarith
  angle_last := by
    change -(3 * π / 2) = π / 2 - 2 * π
    ring

/-- The subsets of the bigons: the unit circle, and three times the imaginary axis. -/
def bigonSets : Fin 4 → Set ℂ :=
  ![sphere 0 1, {w | w.re = 0}, {w | w.re = 0}, {w | w.re = 0}]

/-- The points that the bigons connect, besides `i`. -/
def bigonPoints : Fin 3 → ℂ :=
  ![-I, Real.sin (-(3 * π / 4)) * I, Real.sin (-π) * I]

/-- A polygon for these subsets is a Whitney disk between the unit circle and the imaginary axis
that passes through two given points. -/
theorem isWhitneyPolygon_bigon_iff {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    IsWhitneyPolygon bigonVertices bigonSets bigonPoints I u ↔
      IsWhitneyDisk (sphere (0 : ℂ) 1) {w : ℂ | w.re = 0} (-I) I u ∧
        u (circlePt (-(3 * π / 4))) = Real.sin (-(3 * π / 4)) * I ∧
        u (circlePt (-π)) = Real.sin (-π) * I := by
  have hπ := Real.pi_pos
  rw [isWhitneyPolygon_iff, ← isWhitneyPolygon_disk_iff, isWhitneyPolygon_iff]
  constructor
  · rintro ⟨hy, hx, hT⟩
    refine ⟨⟨hy, fun i => ?_, fun j t ht => ?_⟩, hx 1, hx 2⟩
    · fin_cases i
      exact hx 0
    · fin_cases j
      · exact hT 0 t ht
      · have h1 : -(3 * π / 2) ≤ t := ht.1
        have h2 : t ≤ -(π / 2) := ht.2
        rcases le_total (-(3 * π / 4)) t with h | h
        · exact hT 1 t ⟨h, h2⟩
        · rcases le_total (-π) t with h' | h'
          · exact hT 2 t ⟨h', h⟩
          · exact hT 3 t ⟨h1, h'⟩
  · rintro ⟨⟨hy, hx, hT⟩, h1, h2⟩
    refine ⟨hy, fun i => ?_, fun j t ht => ?_⟩
    · fin_cases i
      · exact hx 0
      · exact h1
      · exact h2
    · fin_cases j
      · exact hT 0 t ht
      · have k1 : -(3 * π / 4) ≤ t := ht.1
        have k2 : t ≤ -(π / 2) := ht.2
        exact hT 1 t ⟨show -(3 * π / 2) ≤ t by linarith, k2⟩
      · have k1 : -π ≤ t := ht.1
        have k2 : t ≤ -(3 * π / 4) := ht.2
        exact hT 1 t ⟨show -(3 * π / 2) ≤ t by linarith, show t ≤ -(π / 2) by linarith⟩
      · have k1 : -(3 * π / 2) ≤ t := ht.1
        have k2 : t ≤ -π := ht.2
        exact hT 1 t ⟨k1, show t ≤ -(π / 2) by linarith⟩

/-- The two bigons between the circle and the axis are polygons with four sides. -/
theorem isWhitneyPolygon_bigons :
    IsWhitneyPolygon bigonVertices bigonSets bigonPoints I rightBigon ∧
      IsWhitneyPolygon bigonVertices bigonSets bigonPoints I leftBigon := by
  have hπ := Real.pi_pos
  have h (t : ℝ) (h1 : -(3 * π / 2) ≤ t) (h2 : t ≤ -(π / 2)) :
      rightBigon (circlePt t) = Real.sin t * I := by
    have h3 : (circlePt t : ℂ).re ≤ 0 := by
      rw [re_circlePt, ← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    refine Complex.ext ?_ ?_
    · rw [re_rightBigon_of_re_nonpos h3]
      simp
    · rw [rightBigon_apply, im_circlePt]
      simp
  refine ⟨isWhitneyPolygon_bigon_iff.2 ⟨isWhitneyDisk_rightBigon, h _ (by linarith) (by linarith),
    h _ (by linarith) (by linarith)⟩,
      isWhitneyPolygon_bigon_iff.2 ⟨isWhitneyDisk_leftBigon, ?_, ?_⟩⟩
  · rw [leftBigon_apply, h _ (by linarith) (by linarith), map_mul, conj_ofReal, conj_I, mul_neg,
      neg_neg]
  · rw [leftBigon_apply, h _ (by linarith) (by linarith), map_mul, conj_ofReal, conj_I, mul_neg,
      neg_neg]

/-- Value. The two bigons are different classes of polygons with four sides: the subsets matter in a
homotopy, as any two maps into the plane are homotopic. -/
theorem polygonClass_bigons_ne :
    (Quot.mk _ ⟨rightBigon, isWhitneyPolygon_bigons.1⟩ :
      PolygonClass bigonVertices bigonSets bigonPoints I) ≠
      Quot.mk _ ⟨leftBigon, isWhitneyPolygon_bigons.2⟩ := by
  intro h
  obtain ⟨F⟩ := (mk_eq_mk_iff _ _).1 h
  exact whitneyClass_rightBigon_ne_leftBigon (Quot.sound
    ⟨{ toHomotopy := F.toHomotopy,
       prop' := fun t => (isWhitneyPolygon_bigon_iff.1 (F.prop t)).1 }⟩)

/-- Value. So there is more than one class of polygons with these four sides, although any two maps
of the disk into the plane are homotopic. -/
theorem not_subsingleton_bigons :
    ¬ Subsingleton (PolygonClass bigonVertices bigonSets bigonPoints I) :=
  fun h => polygonClass_bigons_ne (h.elim _ _)

end Classes

end

end Published2.WhitneyPolygonSanity
