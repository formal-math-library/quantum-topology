/-
Tests for the open cells of an ideal triangulation.
-/
import Canon.Lemmas.Links2.IdealTriangulation.Triangle
import Canon.Lemmas.QuantumTeichmuller.TorusPattern
import Canon.Published2.IdealTriangulation.Cells

/-!
# Tests for the open cells of an ideal triangulation

* A triangle with its three corners marked: its open face is its interior, its 1-skeleton is its
  boundary, and the open star of a side is the triangle without the other two sides.
* A triangle with two sides glued to each other: the open star of the fold.
* The torus with one marked point, glued from two triangles: the open star of an edge contains both
  open faces.
* In general: every point lies in exactly one of the open cells; the open faces and the open stars
  are open, the 1-skeleton is closed; the open edges are the edges of the punctured surface.
-/

namespace Published2.IdealTriangulation.Sanity

open Surface Set

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  {T : PuncturedIdealTriangulation S P F E}

/-! ### Which points of the triangles go to a cell -/

/-- A point of the triangle `f` goes to the open face `g` exactly when `f = g` and it is an interior
point. -/
theorem mem_openFace_iff {f g : F} {x : stdSimplex ℝ (Fin 3)} :
    T.faceMap f x ∈ openFace T g ↔ f = g ∧ ∀ i, 0 < x i := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨rfl, rfl⟩ := eq_of_faceMap_eq hy h
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, h⟩
    exact ⟨x, h, rfl⟩

/-- A point of the triangle `f` goes to the open edge `e` exactly when it is an interior point of a
side labelled `e`. -/
theorem mem_openEdge_iff {f : F} {e : E} {x : stdSimplex ℝ (Fin 3)} :
    T.faceMap f x ∈ openEdge T e ↔ ∃ k : Fin 3, T.side f k = e ∧ ∀ i, x i = 0 ↔ i = k + 2 := by
  constructor
  · rintro ⟨g, k, he, y, hy, h⟩
    rcases (faceMap_eq_iff (not_exists_eq_one_of_side hy)).1 h with
      ⟨rfl, rfl⟩ | ⟨l, m, -, hs, hl, hm, h1, h2⟩
    · exact ⟨k, he, hy⟩
    · obtain rfl : l = k := add_right_cancel ((hy _).1 hl)
      refine ⟨m, hs ▸ he, fun i => ⟨fun hi => ?_, fun h => h ▸ hm⟩⟩
      have cases3 : ∀ m i : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
      have ne1 : ∀ m : Fin 3, m + 1 ≠ m + 2 := by decide
      have ne2 : ∀ m : Fin 3, m ≠ m + 2 := by decide
      rcases cases3 m i with rfl | rfl | rfl
      · exact absurd ((hy _).1 (h1.symm.trans hi)) (ne1 l)
      · exact absurd ((hy _).1 (h2.symm.trans hi)) (ne2 l)
      · rfl
  · rintro ⟨k, he, h⟩
    exact ⟨f, k, he, x, h, rfl⟩

/-- A point of the triangle `f` goes to the open star of the edge `e` exactly when `f` has a side
labelled `e` and the point lies on no side with another label and is no corner. -/
theorem mem_edgeStar_iff {f : F} {e : E} {x : stdSimplex ℝ (Fin 3)} :
    T.faceMap f x ∈ edgeStar T e ↔
      (∃ k, T.side f k = e) ∧ (∀ k, T.side f k ≠ e → x (k + 2) ≠ 0) ∧ ¬ ∃ i, x i = 1 := by
  rw [edgeStar, mem_union, mem_openEdge_iff]
  simp only [mem_iUnion, mem_openFace_iff, exists_prop]
  constructor
  · rintro (⟨k, he, h⟩ | ⟨g, hg, rfl, h⟩)
    · exact ⟨⟨k, he⟩, fun l hl h0 => hl (add_right_cancel ((h _).1 h0) ▸ he),
        not_exists_eq_one_of_side h⟩
    · exact ⟨hg, fun k _ => (h _).ne', not_exists_eq_one h⟩
  · rintro ⟨he, h, hc⟩
    rcases trichotomy x with hp | ⟨k, hk⟩ | h1
    · exact Or.inr ⟨f, he, rfl, hp⟩
    · exact Or.inl ⟨k, by_contra fun hne => h k hne ((hk _).2 rfl), hk⟩
    · exact absurd h1 hc

/-! ### The cells divide the surface -/

/-- The complement of the 1-skeleton is the union of the open faces. -/
theorem compl_skeleton (T : PuncturedIdealTriangulation S P F E) :
    (skeleton T)ᶜ = ⋃ f, openFace T f := by
  ext s
  obtain ⟨f, x, rfl⟩ := exists_faceMap_eq T s
  simp only [skeleton, mem_compl_iff, mem_union, mem_iUnion, mem_openFace_iff, mem_openEdge_iff,
    T.faceMap_mem_iff, not_or, not_exists]
  constructor
  · rintro ⟨hc, he⟩
    rcases trichotomy x with hp | ⟨k, hk⟩ | ⟨i, hi⟩
    · exact ⟨f, rfl, hp⟩
    · exact absurd ⟨rfl, hk⟩ (he _ k)
    · exact absurd hi (hc i)
  · rintro ⟨g, rfl, hp⟩
    exact ⟨fun i hi => not_exists_eq_one hp ⟨i, hi⟩, fun e k hk => (hp _).ne' ((hk.2 _).2 rfl)⟩

/-- The open faces are open. -/
theorem isOpen_openFace (T : PuncturedIdealTriangulation S P F E) (f : F) :
    IsOpen (openFace T f) := by
  refine (isOpen_iff T).2 fun g => ?_
  have h : T.faceMap g ⁻¹' openFace T f = {x | g = f} ∩ ⋂ i : Fin 3, {x | 0 < x i} := by
    ext x
    simp [mem_openFace_iff]
  rw [h]
  refine (isOpen_const).inter (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_)
  exact (continuous_apply i).comp continuous_subtype_val

/-- The 1-skeleton is closed. -/
theorem isClosed_skeleton (T : PuncturedIdealTriangulation S P F E) : IsClosed (skeleton T) := by
  rw [← isOpen_compl_iff, compl_skeleton]
  exact isOpen_iUnion (isOpen_openFace T)

/-- The open star of an edge is open. -/
theorem isOpen_edgeStar (T : PuncturedIdealTriangulation S P F E) (e : E) :
    IsOpen (edgeStar T e) := by
  refine (isOpen_iff T).2 fun f => ?_
  have h : T.faceMap f ⁻¹' edgeStar T e = {x | ∃ k, T.side f k = e} ∩
      ((⋂ k : Fin 3, {x | T.side f k ≠ e → x (k + 2) ≠ 0}) ∩ ⋂ i : Fin 3, {x | x i ≠ 1}) := by
    ext x
    simp [mem_edgeStar_iff]
  have hc : ∀ i : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  rw [h]
  refine isOpen_const.inter ((isOpen_iInter_of_finite fun k => ?_).inter
    (isOpen_iInter_of_finite fun i => isOpen_ne_fun (hc i) continuous_const))
  by_cases hk : T.side f k = e
  · simp [hk]
  · simpa [hk] using isOpen_ne_fun (hc (k + 2)) continuous_const

variable (T)

/-- Different open faces are disjoint. -/
theorem disjoint_openFace {f g : F} (h : f ≠ g) : Disjoint (openFace T f) (openFace T g) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hg
  exact h (mem_openFace_iff.1 hg).1

/-- Different open edges are disjoint. -/
theorem disjoint_openEdge {e e' : E} (h : e ≠ e') : Disjoint (openEdge T e) (openEdge T e') := by
  rw [disjoint_left]
  rintro _ ⟨f, k, rfl, x, hx, rfl⟩ he
  obtain ⟨l, rfl, hl⟩ := mem_openEdge_iff.1 he
  exact h (by rw [add_right_cancel ((hx _).1 ((hl _).2 rfl))])

/-- The marked points lie on no open edge. -/
theorem disjoint_marked (e : E) : Disjoint P (openEdge T e) := by
  rw [disjoint_left]
  rintro _ hP ⟨f, k, -, x, hx, rfl⟩
  exact not_exists_eq_one_of_side hx ((T.faceMap_mem_iff f x).1 hP)

/-- The open star of an edge meets the 1-skeleton in the open edge. -/
theorem edgeStar_inter_skeleton (e : E) : edgeStar T e ∩ skeleton T = openEdge T e := by
  have h : ∀ f, Disjoint (openFace T f) (skeleton T) := fun f =>
    disjoint_left.2 fun s hs hk => (compl_skeleton T).ge (mem_iUnion.2 ⟨f, hs⟩) hk
  ext s
  constructor
  · rintro ⟨hs | hs, hk⟩
    · exact hs
    · simp only [mem_iUnion] at hs
      obtain ⟨f, -, hs⟩ := hs
      exact absurd hk (disjoint_left.1 (h f) hs)
  · exact fun hs => ⟨Or.inl hs, Or.inr (mem_iUnion.2 ⟨e, hs⟩)⟩

/-- The open edges are the edges of the ideal triangulation of the surface without its marked
points. -/
theorem openEdge_eq_image (e : E) :
    openEdge T e = Subtype.val '' T.toIdealTriangulation.edgeSet e := by
  ext s
  constructor
  · rintro ⟨f, k, he, x, hx, rfl⟩
    exact ⟨_, ⟨f, k, ofSimplex x (not_exists_eq_one_of_side hx), he, (hx _).2 rfl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨f, k, x, he, hx, rfl⟩, rfl⟩
    refine ⟨f, k, he, toSimplex x, fun i => ⟨fun hi => ?_, fun h => h ▸ hx⟩, rfl⟩
    have h : i + 1 = k := side_unique x.2 (by rwa [show i + 1 + 2 = i by fin_cases i <;> rfl]) hx
    rw [← h]
    fin_cases i <;> rfl

/-! ### A triangle with marked corners -/

/-- The open face of the triangle is its interior. -/
theorem openFace_triangle : openFace triangle () = {x | ∀ i, 0 < x i} :=
  image_id' _

/-- The open side `k` of the triangle runs between the corners `k` and `k + 1`. -/
theorem openEdge_triangle (k : Fin 3) :
    openEdge triangle k = {x | 0 < x k ∧ 0 < x (k + 1) ∧ x (k + 2) = 0} := by
  ext x
  have pos : ∀ (y : stdSimplex ℝ (Fin 3)) i, y i ≠ 0 → 0 < y i := fun y i h =>
    lt_of_le_of_ne (y.2.1 i) h.symm
  have cases3 : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  have ne : ∀ k : Fin 3, k ≠ k + 2 ∧ k + 1 ≠ k + 2 := by decide
  constructor
  · rintro ⟨-, _, rfl, y, h, rfl⟩
    exact ⟨pos y _ fun h0 => (ne _).1 ((h _).1 h0), pos y _ fun h0 => (ne _).2 ((h _).1 h0),
      (h _).2 rfl⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(), k, rfl, x, fun i => ⟨fun hi => ?_, fun hi => hi ▸ h2⟩, rfl⟩
    rcases cases3 k i with rfl | rfl | rfl
    exacts [absurd hi h0.ne', absurd hi h1.ne', rfl]

/-- The 1-skeleton of the triangle is its boundary, the corners included. -/
theorem skeleton_triangle : skeleton triangle = {x | ∃ i, x i = 0} := by
  rw [← compl_inj_iff, compl_skeleton]
  ext x
  simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_exists]
  constructor
  · rintro ⟨-, y, hy, rfl⟩ i
    exact (hy i).ne'
  · exact fun h => ⟨(), x, fun i => lt_of_le_of_ne (x.2.1 i) (Ne.symm (h i)), rfl⟩

/-- The open star of a side of the triangle is the triangle without the two other sides: the
coordinates at the two ends of the side are positive. -/
theorem edgeStar_triangle (k : Fin 3) : edgeStar triangle k = {x | 0 < x k ∧ 0 < x (k + 1)} := by
  ext x
  refine (mem_edgeStar_iff (T := triangle) (f := ()) (x := x)).trans ⟨?_, ?_⟩
  · rintro ⟨-, h, -⟩
    have ne : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 + 2 = k ∧ k + 2 + 2 = k + 1 := by decide
    obtain ⟨h1, h2, h3, h4⟩ := ne k
    exact ⟨lt_of_le_of_ne (x.2.1 _) (h3 ▸ h _ h1).symm, lt_of_le_of_ne (x.2.1 _) (h4 ▸ h _ h2).symm⟩
  · rintro ⟨h0, h1⟩
    refine ⟨⟨k, rfl⟩, fun j hj => ?_, ?_⟩
    · have : ∀ j k : Fin 3, j ≠ k → j + 2 = k ∨ j + 2 = k + 1 := by decide
      rcases this j k hj with h | h <;> rw [h]
      exacts [h0.ne', h1.ne']
    · rintro ⟨i, hi⟩
      rw [eq_triangleCorner hi, triangleCorner_apply] at h0 h1
      have : ∀ i k : Fin 3, k = i → k + 1 ≠ i := by decide
      split_ifs at h0 h1 with h2 h3
      · exact this i k h2 h3
      all_goals linarith

/-! ### Glued triangles -/

/-- The labels of the sides of a triangle with its sides `0` and `1` glued to each other. -/
def foldSide : Unit → Fin 3 → Fin 2 := fun _ => ![0, 0, 1]

/-- A triangle with two sides glued to each other: a disc with one marked point on its boundary and
one in its interior. -/
noncomputable def fold : PuncturedIdealTriangulation (ClosedRealization foldSide)
    (ClosedRealization.vertexSet foldSide) Unit (Fin 2) :=
  .ofSide foldSide (by decide) (by unfold SideLeTwo; decide)

/-- The open star of the fold contains everything but the marked points and the edge on the
boundary of the disc. -/
theorem edgeStar_fold :
    edgeStar fold 0 = (ClosedRealization.vertexSet foldSide ∪ openEdge fold 1)ᶜ := by
  ext s
  obtain ⟨⟨⟩, x, rfl⟩ := exists_faceMap_eq fold s
  rw [mem_edgeStar_iff, mem_compl_iff, mem_union, fold.faceMap_mem_iff, mem_openEdge_iff]
  change (∃ k, foldSide () k = 0) ∧ (∀ k, foldSide () k ≠ 0 → x (k + 2) ≠ 0) ∧ _ ↔
    ¬ (_ ∨ ∃ k, foldSide () k = 1 ∧ _)
  have h2 : ∀ k, foldSide () k = 1 ↔ k = 2 := by decide
  have h0 : ∀ k, foldSide () k ≠ 0 ↔ k = 2 := by decide
  simp only [h2, h0, forall_eq, exists_eq_left, not_or]
  refine ⟨fun ⟨_, h, hc⟩ => ⟨hc, fun h' => h ((h' _).2 rfl)⟩,
    fun ⟨hc, h⟩ => ⟨⟨0, rfl⟩, fun hx => ?_, hc⟩⟩
  rcases trichotomy x with hp | ⟨k, hk⟩ | h1
  · exact (hp _).ne' hx
  · exact h fun i => by rw [hk, ← (hk _).1 hx]
  · exact hc h1

open PuncturedIdealTriangulation.RepresentationSanity (torus torusPattern)

/-- On the torus with one marked point, glued from two triangles, the open star of each of the three
edges consists of the open edge and both open faces. -/
theorem edgeStar_torus (e : Fin 3) :
    edgeStar torus e = openEdge torus e ∪ openFace torus 0 ∪ openFace torus 1 := by
  ext s
  have h : ∀ (f : Fin 2) (e : Fin 3), ∃ k, torus.side f k = e := by
    change ∀ (f : Fin 2) (e : Fin 3), ∃ k, torusPattern f k = e
    decide
  simp [edgeStar, h, or_assoc, Fin.exists_fin_two]

end Published2.IdealTriangulation.Sanity
