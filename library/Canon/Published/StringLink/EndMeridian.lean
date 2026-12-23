/-
Based meridians of a string link at the end points of its strings.
-/
import Canon.Tangle.Longitude
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Meridians at the ends of the strings

The strings of a string link start in the top face of its box and end in the bottom face. Each of
the two faces, punctured at the end points, lies in the complement of the string link. A loop in
the punctured face that runs to a small circle around an end point, once around this circle and
back is a based meridian of the string. The meridians in the top face and those in the bottom face
give the two homomorphisms from the free group on the strings to the group of the string link, whose
comparison is the action of the string link on the quotients of the free group.

## Main definitions

* `Published.StringLink.faceBasePoint`: the midpoint of the front edge of the top or bottom face.
* `Published.StringLink.endMeridian`: the based meridian of a string in the top or bottom face.
-/

open Set unitInterval

noncomputable section

namespace Published.StringLink

open TangleB

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {z : ℝ}

/-- A point of the top or of the bottom face of the box of a string link that is not an end point of
a string lies in the complement. -/
theorem mem_complement_face (hL : L.IsStringLink p) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height))
    (hz : q.2.2 = 0 ∨ q.2.2 = L.height) (hne : q.2.1 ≠ 0 ∨ ∀ l, q.1 ≠ p l) :
    q ∈ L.complement := by
  rcases hne with hne | hne
  · exact L.mem_complement_of_face hq (.inr ⟨hz, hne⟩)
  refine ⟨hq, ?_⟩
  rintro (hm | hm)
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hm
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact hne i (by rw [← h0, (hL.2 i).1])
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact hne i (by rw [h1, (hL.2 i).2])
    · have := (L.arc_mem_openBox i t ⟨h0, h1⟩).2.2.2.2
      exact hz.elim this.1.ne' this.2.ne
  · obtain ⟨j, -⟩ := mem_iUnion.1 hm
    exact j.elim0

/-- The midpoint of the front edge of the face of the box at the height `z`, the top face or the
bottom face, as a point of the complement of the string link. -/
def faceBasePoint (L : TangleB n 0) (hz : z = 0 ∨ z = L.height) : L.complement :=
  ⟨(L.width / 2, -1, z), L.mem_complement_of_face
    ⟨⟨by have := L.width_pos; positivity, by have := L.width_pos; simp; linarith⟩,
      ⟨le_rfl, by norm_num⟩, by have := L.height_pos; rcases hz with rfl | rfl <;> simp [this.le]⟩
    (.inl rfl)⟩

/-- The loop that runs once around the circle with centre `(x, 0, z)` and radius `r` in a horizontal
plane, clockwise seen from above, starting at the point `(x, -r, z)` in front of the centre. -/
def circleLoop {S : Set (ℝ × ℝ × ℝ)} (x r z : ℝ)
    (h : ∀ t : ℝ, (x - r * Real.sin t, -(r * Real.cos t), z) ∈ S) :
    Path (⟨(x, -r, z), by simpa using h 0⟩ : S) ⟨(x, -r, z), by simpa using h 0⟩ where
  toFun t := ⟨(x - r * Real.sin (2 * Real.pi * t), -(r * Real.cos (2 * Real.pi * t)), z), h _⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A segment in a face of the box of a string link that ends on the front side of the end points
lies in the complement. -/
theorem segPoint_mem_complement_face (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height)
    {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ico (-1 : ℝ) 0)
    (hy' : y' ∈ Ico (-1 : ℝ) 0) (t : I) : segPoint (x, y, z) (x', y', z) t ∈ L.complement := by
  have hw : L.width = 1 := hL.1
  have hh := L.height_pos.le
  have hzz : z ∈ Icc (0 : ℝ) L.height := by rcases hz with rfl | rfl <;> simp [hh]
  refine mem_complement_face hL (segPoint_mem_box ⟨by rwa [hw], ⟨hy.1, by linarith [hy.2]⟩, hzz⟩
    ⟨by rwa [hw], ⟨hy'.1, by linarith [hy'.2]⟩, hzz⟩ t.2) ?_ (.inl ?_)
  · simpa [segPoint, ← add_mul] using hz
  · have := t.2.1
    have := t.2.2
    have := hy.2
    have := hy'.2
    refine ne_of_lt ?_
    change (1 - (t : ℝ)) * y + t * y' < 0
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [← h]
      linarith
    · nlinarith

/-- The small circle around an end point of a string in a face lies in the complement. -/
theorem circle_mem_complement_face (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (i : Fin n)
    (t : ℝ) : (p i - gap p i * Real.sin t, -(gap p i * Real.cos t), z) ∈ L.complement := by
  have hg := gap_pos hL.point_injective hL.point_mem i
  have h1 := hL.gap_lt_left i
  have h2 := hL.gap_lt_right i
  have h3 := Real.sin_sq_add_cos_sq t
  have hs := abs_le.1 (Real.abs_sin_le_one t)
  have hc := abs_le.1 (Real.abs_cos_le_one t)
  refine mem_complement_face hL ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ hz ?_
  · change 0 ≤ p i - gap p i * Real.sin t
    nlinarith
  · change p i - gap p i * Real.sin t ≤ L.width
    rw [hL.1]
    nlinarith
  · change -1 ≤ -(gap p i * Real.cos t)
    nlinarith [hL.point_mem i]
  · change -(gap p i * Real.cos t) ≤ 1
    nlinarith [hL.point_mem i]
  · rcases hz with rfl | rfl <;> simp [L.height_pos.le]
  · by_cases h0 : Real.cos t = 0
    · refine .inr fun l => ?_
      rcases mul_self_eq_one_iff.1 (by simpa [h0, sq] using h3) with h | h
      · simpa [h] using hL.sub_gap_ne i l
      · simpa [h] using hL.add_gap_ne i l
    · exact .inl (neg_ne_zero.2 (mul_ne_zero hg.ne' h0))

/-- The front of the small circle around an end point lies in the front half of the box. -/
theorem neg_gap_mem (hL : L.IsStringLink p) (i : Fin n) : -gap p i ∈ Ico (-1 : ℝ) 0 :=
  ⟨by linarith [hL.gap_lt_left i, (hL.point_mem i).2],
    neg_lt_zero.2 (gap_pos hL.point_injective hL.point_mem i)⟩

/-- The *based meridian* of the `i`-th string of a string link at its end point in the face of the
box at the height `z`, the top face or the bottom face: the loop in this face that runs from the
midpoint of the front edge straight to the front of a small circle around the end point, once around
this circle, and straight back. The radius of the circle is half the least distance from the end
point to the other end points and to the two sides of the box.

See more: Habegger–Lin 1990, The classification of links up to link-homotopy, §1
Convention: the loop turns clockwise seen from above, so that it is positively linked with the string, which runs downwards; a smaller circle gives a homotopic loop. -/
def endMeridian (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (i : Fin n) :
    Path (faceBasePoint L hz) (faceBasePoint L hz) :=
  have hb : L.width / 2 ∈ Icc (0 : ℝ) 1 := by rw [hL.1]; norm_num
  have h1 : (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 := by simp
  have hp : p i ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hL.point_mem i)
  have hg := neg_gap_mem hL i
  (segPath (L.width / 2, -1, z) (p i, -gap p i, z)
      (segPoint_mem_complement_face hL hz hb hp h1 hg)).trans <|
    (circleLoop (p i) (gap p i) z (circle_mem_complement_face hL hz i)).trans
      (segPath (p i, -gap p i, z) (L.width / 2, -1, z)
        (segPoint_mem_complement_face hL hz hp hb hg h1))

end Published.StringLink
