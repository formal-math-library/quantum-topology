/-
Tests for innermost returning arcs.
-/
import Canon.Lemmas.Links2.NormalCurve.ConcentricCircles
import Canon.Published2.NormalCurve.Basic
import Canon.Published2.NormalCurve.InnermostReturn

/-!
# Tests for innermost returning arcs

Two concentric circles about a point of the longitude of the once-punctured torus, which is cut into
two triangles.  Each circle has a returning arc in the second triangle.  That of the inner circle is
innermost, that of the outer circle is not.  Nor is it innermost when the inner circle is replaced
by a closed curve inside the half disc that meets no edge.  A curve without turn-backs has no
innermost returning arc.
-/

namespace Published2.NormalCurve.InnermostReturnSanity

open Concentric Set Surface

/-- The right half of each circle is a returning arc. -/
theorem isReturningArc_passage (i : Bool) :
    IsReturningArc IdealTriangulation.puncturedTorus (circles i) 1 2 (-1 / 4) (1 / 4)
      (passage i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := passage_spec i
  refine ⟨by norm_num, h1, h2, h3, ?_, ?_⟩
  · rw [h4]
    rfl
  · rw [h5]
    rfl

/-- The part of the side between the ends of an arc lies in the half disc of the circle. -/
theorem sqDist_lt {i : Bool} {x : idealTriangle} (hx : (x : Fin 3 → ℝ) (2 + 2) = 0)
    (hx' : (x : Fin 3 → ℝ) 2 ∈ uIoo ((passage i (-1 / 4) : Fin 3 → ℝ) 2)
      ((passage i (1 / 4) : Fin 3 → ℝ) 2)) : sqDist x < radius i ^ 2 := by
  obtain ⟨-, -, -, h4, h5⟩ := passage_spec i
  rw [h4, h5] at hx'
  have h7 : (x : Fin 3 → ℝ) 2 ∈ uIoo (1 / 2 - radius i) (1 / 2 + radius i) := hx'
  rw [uIoo_of_le (by linarith [(radius_bounds i).1])] at h7
  have h8 : (x : Fin 3 → ℝ) 1 = 0 := hx
  rw [sqDist, h8, zero_pow two_ne_zero, zero_add, zero_add]
  exact sq_lt_sq' (by linarith [h7.1]) (by linarith [h7.2])

/-- A returning arc of a circle is innermost if no circle of the family is smaller. -/
theorem isInnermostReturn_passage {ι : Type*} {c : ι → Bool} {i : ι}
    (h : ∀ j, radius (c i) ≤ radius (c j)) :
    IsInnermostReturn IdealTriangulation.puncturedTorus (fun j => circles (c j)) i 1 2 (-1 / 4)
      (1 / 4) (passage (c i)) := by
  refine ⟨isReturningArc_passage _, injOn_passage _, fun x hx hx' y hy j t e => ?_⟩
  obtain ⟨r1, r2⟩ := radius_bounds (c i)
  have h1 := (mem_connectedComponentIn_iff (sqDist_lt hx hx')).1 hy
  rw [sqDist_eq_of_circles_eq (h1.trans (by nlinarith)) e] at h1
  exact h1.not_ge (pow_le_pow_left₀ r1.le (h j) 2)

/-- Example. The right half of the inner circle is an innermost returning arc of the two circles. -/
theorem inner_isInnermostReturn :
    IsInnermostReturn IdealTriangulation.puncturedTorus circles false 1 2 (-1 / 4) (1 / 4)
      (passage false) :=
  isInnermostReturn_passage (c := id) fun j => by cases j <;> norm_num [radius]

/-- Non-example. The right half of the outer circle is a returning arc of the same kind, but it is
not innermost: the inner circle passes between its ends. -/
theorem outer_not_isInnermostReturn :
    ¬ IsInnermostReturn IdealTriangulation.puncturedTorus circles true 1 2 (-1 / 4) (1 / 4)
      (passage true) := by
  intro h
  obtain ⟨-, -, -, h4, h5⟩ := passage_spec true
  obtain ⟨-, h2, -, -, h6⟩ := passage_spec false
  have h7 : sqDist (passage false (1 / 4)) < radius true ^ 2 := by
    rw [sqDist_passage]
    norm_num [radius]
  refine h.2.2 (passage false (1 / 4)) ?_ ?_ _ ((mem_connectedComponentIn_iff h7).2 h7) false
    (1 / 4) (h2 _ (by norm_num)).symm
  · rw [h6]
    rfl
  · rw [h4, h5, h6]
    change 1 / 2 + radius false ∈ uIoo (1 / 2 - radius true) (1 / 2 + radius true)
    rw [uIoo_of_le] <;> norm_num [radius]

/-- Example. When the inner circle is left out, the right half of the outer circle is innermost. -/
theorem outer_alone_isInnermostReturn :
    IsInnermostReturn IdealTriangulation.puncturedTorus (fun _ : Unit => circles true) () 1 2
      (-1 / 4) (1 / 4) (passage true) :=
  isInnermostReturn_passage (c := fun _ => true) fun _ => le_rfl

/-- Non-example. The right half of the outer circle is not innermost either when a small circle lies
in the half disc that it cuts off, although this circle does not meet the side. -/
theorem dot_not_isInnermostReturn :
    ¬ IsInnermostReturn IdealTriangulation.puncturedTorus
      (fun j => cond j (circles true) (dots false)) true 1 2 (-1 / 4) (1 / 4) (passage true) := by
  intro h
  obtain ⟨-, -, -, h4, h5⟩ := passage_spec true
  obtain ⟨-, -, -, -, h6⟩ := passage_spec false
  have h7 : sqDist (passage false (1 / 4)) < radius true ^ 2 := by
    rw [sqDist_passage]
    norm_num [radius]
  have h8 : sqDist (dotPassage false 0) < radius true ^ 2 := by
    simp only [sqDist, dotPassage, Matrix.cons_val, mul_zero, Real.sin_zero, Real.cos_zero]
    norm_num [radius, dotRadius]
  refine h.2.2 (passage false (1 / 4)) ?_ ?_ _ ((mem_connectedComponentIn_iff h7).2 h8) false 0
    (faceMap_dotPassage false 0).symm
  · rw [h6]
    rfl
  · rw [h4, h5, h6]
    change 1 / 2 + radius false ∈ uIoo (1 / 2 - radius true) (1 / 2 + radius true)
    rw [uIoo_of_le] <;> norm_num [radius]

/-- Non-example. A circle that touches the side from within the triangle cuts nothing off. -/
theorem touching_not_isInnermostReturn :
    ¬ IsInnermostReturn IdealTriangulation.puncturedTorus (fun _ : Unit => dots true) () 1 2
      (-1 / 2) (1 / 2) (dotPassage true) := by
  intro h
  have h1 := h.2.1 (show (-1 / 2 : ℝ) ∈ Icc (-1 / 2) (1 / 2) by norm_num)
    (show (1 / 2 : ℝ) ∈ Icc (-1 / 2) (1 / 2) by norm_num)
    (Subtype.ext (dotPassage_spec.2.2.1.trans dotPassage_spec.2.2.2.symm))
  norm_num at h1

variable {S : Type*} [TopologicalSpace S] {F E ι : Type*} {T : IdealTriangulation S F E}
  {γ : ι → ℝ → S} {i : ι} {f : F} {k : Fin 3} {a b : ℝ} {η : ℝ → idealTriangle}

/-- Property. A curve without turn-backs has no innermost returning arc. -/
theorem not_isInnermostReturn_of_hasNoReturn (h : HasNoReturn T (γ i)) :
    ¬ IsInnermostReturn T γ i f k a b η :=
  fun h' => h f k a b η h'.1

/-- Property. No curve passes through a point of the side between the two ends of an innermost
returning arc. -/
theorem ne_of_mem_uIoo (h : IsInnermostReturn T γ i f k a b η) {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0)
    (hx' : (x : Fin 3 → ℝ) k ∈ uIoo ((η a : Fin 3 → ℝ) k) ((η b : Fin 3 → ℝ) k)) (j : ι) (t : ℝ) :
    γ j t ≠ T.faceMap f x := by
  refine h.2.2 x hx hx' x (mem_connectedComponentIn ?_) j t
  rintro ⟨s, hs, rfl⟩
  rcases hs.1.eq_or_lt with rfl | h1
  · exact left_notMem_uIoo hx'
  rcases hs.2.eq_or_lt with rfl | h2
  · exact right_notMem_uIoo hx'
  · exact (h.1.2.2.2.1 s ⟨h1, h2⟩ _).ne' hx

/-- Property. Whether a returning arc is innermost does not depend on the direction in which the
curves are run through. -/
theorem isInnermostReturn_reverse (h : IsInnermostReturn T γ i f k a b η) :
    IsInnermostReturn T (fun j t => γ j (-t)) i f k (-b) (-a) fun t => η (-t) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := h
  have hm {t : ℝ} (ht : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have himage : (fun t => η (-t)) '' Icc (-b) (-a) = η '' Icc a b := by
    rw [← image_neg_Icc a b, image_image]
    simp
  refine ⟨⟨neg_lt_neg h1, h2.comp continuousOn_neg fun t ht => hm ht, fun t ht => h3 _ (hm ht),
    fun t ht => h4 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using h6,
    by simpa using h5⟩, fun s hs t ht e => neg_injective (h7 (hm hs) (hm ht) e),
    fun x hx hx' y hy j t => ?_⟩
  rw [himage] at hy
  exact h8 x hx (by simpa [uIoo_comm] using hx') y hy j (-t)

/-- Property. An innermost returning arc stays one when further curves are added exactly if these
avoid the disc that it cuts off. -/
theorem isInnermostReturn_sum_iff {κ : Type*} {δ : κ → ℝ → S}
    (h : IsInnermostReturn T γ i f k a b η) :
    IsInnermostReturn T (Sum.elim γ δ) (.inl i) f k a b η ↔
      ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 →
        (x : Fin 3 → ℝ) k ∈ uIoo ((η a : Fin 3 → ℝ) k) ((η b : Fin 3 → ℝ) k) →
        ∀ y ∈ connectedComponentIn (η '' Icc a b)ᶜ x, ∀ j t, δ j t ≠ T.faceMap f y := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · exact fun h x hx hx' y hy j => h.2.2 x hx hx' y hy (.inr j)
  · refine fun h => ⟨h1, h2, fun x hx hx' y hy j => ?_⟩
    cases j with
    | inl j => exact h3 x hx hx' y hy j
    | inr j => exact h x hx hx' y hy j

end Published2.NormalCurve.InnermostReturnSanity
