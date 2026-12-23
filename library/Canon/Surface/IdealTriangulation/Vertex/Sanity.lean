/-
Tests for the ideal vertices of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.Vertex
import Canon.Lemmas.Surface.IdealVertex
import Canon.Lemmas.Surface.DartPattern.OfSide
import Canon.Surface.IdealTriangulation.Witnesses.Triangle
import Canon.Surface.IdealTriangulation.Witnesses.Square
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Tests for ideal vertices

Values: the ideal triangle (three vertices, all on the boundary), the square cut by a diagonal,
as a subset of the plane and as a glued space (four vertices, all on the boundary), the
once-punctured monogon (one vertex on the boundary and
one puncture in the interior), the once-punctured torus (a single vertex, not on the boundary),
two disjoint triangles (three vertices adjacent to each connected component).  Properties: glued
sides have their ends identified crosswise, every vertex is a corner of a face, the vertices
adjacent to a subset.
-/

namespace Surface

namespace VertexSanity

open IdealTriangulation

/-! ### General properties -/

section

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- Every ideal vertex is a corner of some face. -/
theorem exists_vertex_eq (v : T.Vertex) : ∃ f k, T.vertex f k = v :=
  IdealTriangulation.exists_vertex_eq T v

/-- Two glued sides have opposite directions: the start of each is the end of the other. -/
theorem vertex_eq_of_side_eq {f g : F} {k l : Fin 3} (h : T.side f k = T.side g l)
    (hne : (f, k) ≠ (g, l)) :
    T.vertex f k = T.vertex g (l + 1) ∧ T.vertex f (k + 1) = T.vertex g l :=
  IdealTriangulation.vertex_eq_of_side_eq T h hne

/-- The two ends of a boundary edge are boundary vertices. -/
theorem isBoundaryVertex_of_isBoundaryEdge {f : F} {k : Fin 3}
    (h : T.IsBoundaryEdge (T.side f k)) :
    T.IsBoundaryVertex (T.vertex f k) ∧ T.IsBoundaryVertex (T.vertex f (k + 1)) :=
  ⟨⟨f, k, h, Or.inl rfl⟩, ⟨f, k, h, Or.inr rfl⟩⟩

/-- When no edge is on the boundary, no ideal vertex is on the boundary. -/
theorem not_isBoundaryVertex_of_forall_not_isBoundaryEdge (h : ∀ e, ¬ T.IsBoundaryEdge e)
    (v : T.Vertex) : ¬ T.IsBoundaryVertex v := by
  rintro ⟨f, k, hb, -⟩
  exact h _ hb

/-- No ideal vertex is adjacent to the empty set. -/
theorem vertexSet_empty : T.vertexSet ∅ = ∅ := by
  ext v
  simp [IdealTriangulation.vertexSet]

/-- Every ideal vertex is adjacent to the whole surface. -/
theorem vertexSet_univ : T.vertexSet Set.univ = Set.univ := by
  ext v
  obtain ⟨f, k, rfl⟩ := IdealTriangulation.exists_vertex_eq T v
  simp only [Set.mem_univ, iff_true]
  exact ⟨f, k, by simpa using T.faceSet_nonempty f, rfl⟩

/-- A larger subset has more adjacent vertices. -/
theorem vertexSet_mono {C D : Set S} (h : C ⊆ D) : T.vertexSet C ⊆ T.vertexSet D := by
  rintro v ⟨f, k, ⟨s, hs, hsC⟩, rfl⟩
  exact ⟨f, k, ⟨s, hs, h hsC⟩, rfl⟩

/-- The three vertices of a face are adjacent to every subset that meets the face. -/
theorem vertex_mem_vertexSet {C : Set S} {f : F} (h : (T.faceSet f ∩ C).Nonempty) (k : Fin 3) :
    T.vertex f k ∈ T.vertexSet C :=
  ⟨f, k, h, rfl⟩

/-- The vertices of a face are adjacent to the connected component of each of its points. -/
theorem vertex_mem_vertexSet_connectedComponent {f : F} {s : S} (hs : s ∈ T.faceSet f)
    (k : Fin 3) : T.vertex f k ∈ T.vertexSet (connectedComponent s) :=
  ⟨f, k, ⟨s, hs, mem_connectedComponent⟩, rfl⟩

/-- A vertex adjacent to the connected component of a point of the face `f` is a vertex of a
face joined to `f` by a chain of faces, each having a side with the same label as a side of the
next. -/
theorem exists_chain_of_mem_vertexSet_connectedComponent {f : F} {s : S} (hs : s ∈ T.faceSet f)
    {v : T.Vertex} (hv : v ∈ T.vertexSet (connectedComponent s)) :
    ∃ g k, Relation.ReflTransGen (fun a b => ∃ i j, T.side a i = T.side b j) f g ∧
      T.vertex g k = v := by
  obtain ⟨g, k, hg, rfl⟩ := hv
  exact ⟨g, k, T.reflTransGen_faceLinked_of_inter_connectedComponent hs hg, rfl⟩

/-- The number of ideal vertices, from a labelling of the corners that separates the classes. -/
theorem card_vertex_eq {V : Type*} (lbl : F × Fin 3 → V)
    (h : ∀ p q, CornerGlued T.side p q → lbl p = lbl q) (hsurj : Function.Surjective lbl)
    (hinj : ∀ p q, lbl p = lbl q → T.vertex p.1 p.2 = T.vertex q.1 q.2) :
    Nat.card T.Vertex = Nat.card V := by
  refine Nat.card_congr (Equiv.ofBijective (Vertex.lift T lbl h) ⟨?_, ?_⟩)
  · intro v w hvw
    induction v using Quot.ind with
    | mk p =>
      induction w using Quot.ind with
      | mk q => exact hinj p q hvw
  · intro x
    obtain ⟨p, rfl⟩ := hsurj x
    exact ⟨T.vertex p.1 p.2, rfl⟩

end

/-! ### A boundary vertex lies between two boundary edges -/

section Fans

variable {F E : Type*} (side : F → Fin 3 → E)

/-- When no label is used three times, two corners in one class of glued corners that are both
the start of a side whose label is used once are the same corner: a class of corners is a fan
with at most one first side. -/
theorem eq_of_eqvGen_cornerGlued_of_start
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) {c c' : F × Fin 3}
    (h : Relation.EqvGen (CornerGlued side) c c')
    (hc : ∃! p : F × Fin 3, side p.1 p.2 = side c.1 c.2)
    (hc' : ∃! p : F × Fin 3, side p.1 p.2 = side c'.1 c'.2) : c = c' := by
  have key : ∀ b, (∃ n, (DartPattern.ofSide side h0).Reach n c b) ↔
      ∃ n, (DartPattern.ofSide side h0).Reach n c' b := by
    intro b
    clear hc hc'
    induction h with
    | rel p q hpq =>
      obtain ⟨h1, rfl⟩ := (DartPattern.cornerGlued_iff_rot side h0 p q).mp hpq
      constructor
      · rintro ⟨n, hr⟩
        cases hr with
        | base hb => exact absurd hb h1
        | step _ hr' => exact ⟨_, hr'⟩
      · rintro ⟨n, hr⟩
        exact ⟨n + 1, DartPattern.Reach.step h1 hr⟩
    | refl p => exact Iff.rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
  have h1 : (DartPattern.ofSide side h0).Reach 0 c c :=
    DartPattern.Reach.base ((DartPattern.sideTwin_eq_self_iff side c).mpr hc)
  have h2 : (DartPattern.ofSide side h0).Reach 0 c' c' :=
    DartPattern.Reach.base ((DartPattern.sideTwin_eq_self_iff side c').mpr hc')
  obtain ⟨n, h3⟩ := (key c).mp ⟨0, h1⟩
  exact (h3.unique h2).2

/-- In a finite family of triangles in which no label is used three times, the fan of corners
at the end of a side whose label is used once stops at the start of such a side. -/
theorem exists_start_of_end [Finite F]
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) {b : F × Fin 3}
    (hb : ∃! p : F × Fin 3, side p.1 p.2 = side b.1 b.2) :
    ∃ b' : F × Fin 3, (∃! p : F × Fin 3, side p.1 p.2 = side b'.1 b'.2) ∧
      Relation.EqvGen (CornerGlued side) (b.1, b.2 + 1) b' := by
  obtain ⟨b', n, hr⟩ := DartPattern.exists_reach_nx_of_bdry (DartPattern.ofSide side h0) (b := b)
    ((DartPattern.sideTwin_eq_self_iff side b).mpr hb)
  exact ⟨b', (DartPattern.sideTwin_eq_self_iff side b').mp hr.bdry,
    DartPattern.eqvGen_cornerGlued_of_reach side h0 hr⟩

/-- The labelling of the sides of the mirror images of the triangles: the sides of each triangle
are read in the opposite order. -/
def mirrorSide : F → Fin 3 → E := fun f k => side f (-k)

/-- The mirror image of the mirror image is the labelling itself. -/
theorem mirrorSide_mirrorSide : mirrorSide (mirrorSide side) = side := by
  funext f k
  simp [mirrorSide]

/-- No label of the mirror image is used three times. -/
theorem mirrorSide_le_two
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) (p q r : F × Fin 3)
    (h : mirrorSide side p.1 p.2 = mirrorSide side q.1 q.2)
    (h' : mirrorSide side q.1 q.2 = mirrorSide side r.1 r.2) : p = q ∨ q = r ∨ p = r := by
  have key : ∀ a b : F × Fin 3, ((a.1, -a.2) : F × Fin 3) = (b.1, -b.2) → a = b := by
    intro a b hab
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact Prod.ext h1 (neg_injective h2)
  exact (h0 (p.1, -p.2) (q.1, -q.2) (r.1, -r.2) h h').imp (key p q)
    (Or.imp (key q r) (key p r))

/-- A side has a label used once exactly when its mirror image has. -/
theorem existsUnique_mirrorSide_iff (b : F × Fin 3) :
    (∃! p : F × Fin 3, mirrorSide side p.1 p.2 = mirrorSide side b.1 b.2) ↔
      ∃! p : F × Fin 3, side p.1 p.2 = side b.1 (-b.2) := by
  constructor
  · rintro ⟨p, hp, hu⟩
    refine ⟨(p.1, -p.2), hp, fun q hq => ?_⟩
    have := hu (q.1, -q.2) (by simpa [mirrorSide] using hq)
    rw [← this]
    simp
  · rintro ⟨p, hp, hu⟩
    refine ⟨(p.1, -p.2), by simpa [mirrorSide] using hp, fun q hq => ?_⟩
    have := hu (q.1, -q.2) hq
    rw [← this]
    simp

/-- Passing to the mirror image turns the gluing of corners around: the corner `k` of a
triangle becomes the corner `1 - k` of its mirror image. -/
theorem eqvGen_cornerGlued_mirrorSide {p q : F × Fin 3}
    (h : Relation.EqvGen (CornerGlued (mirrorSide side)) p q) :
    Relation.EqvGen (CornerGlued side) (p.1, 1 - p.2) (q.1, 1 - q.2) := by
  induction h with
  | rel p q hpq =>
    obtain ⟨h1, h2⟩ := hpq
    refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨?_, ?_⟩)
    · intro h3
      refine h1 (Prod.ext (congrArg Prod.fst h3).symm ?_)
      have h4 : 1 - q.2 = 1 - p.2 + 2 := congrArg Prod.snd h3
      have : ∀ a b : Fin 3, 1 - a = 1 - b + 2 → b = a + 2 := by decide
      exact this _ _ h4
    · have e1 : ∀ a : Fin 3, 1 - a + 2 = -a := by decide
      have e2 : ∀ a : Fin 3, 1 - a = -(a + 2) := by decide
      change side q.1 (1 - q.2) = side p.1 (1 - p.2 + 2)
      rw [e1 p.2, e2 q.2]
      exact h2.symm
  | refl p => exact Relation.EqvGen.refl _
  | symm p q _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans p q r _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- In a finite family of triangles in which no label is used three times, the fan of corners
at the start of a side whose label is used once comes from the end of such a side. -/
theorem exists_end_of_start [Finite F]
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) {b : F × Fin 3}
    (hb : ∃! p : F × Fin 3, side p.1 p.2 = side b.1 b.2) :
    ∃ b' : F × Fin 3, (∃! p : F × Fin 3, side p.1 p.2 = side b'.1 b'.2) ∧
      Relation.EqvGen (CornerGlued side) (b'.1, b'.2 + 1) b := by
  have hb0 : ∃! p : F × Fin 3, mirrorSide side p.1 p.2 = mirrorSide side b.1 (-b.2) :=
    (existsUnique_mirrorSide_iff side (b.1, -b.2)).mpr (by simpa using hb)
  obtain ⟨b₁, hb₁, he⟩ := exists_start_of_end (mirrorSide side) (mirrorSide_le_two side h0)
    (b := (b.1, -b.2)) hb0
  have h1 := eqvGen_cornerGlued_mirrorSide side he
  have e1 : ∀ a : Fin 3, 1 - (-a + 1) = a := by decide
  have e2 : ∀ a : Fin 3, 1 - a = -a + 1 := by decide
  simp only [e1] at h1
  rw [e2] at h1
  exact ⟨(b₁.1, -b₁.2), (existsUnique_mirrorSide_iff side b₁).mp hb₁,
    Relation.EqvGen.symm _ _ h1⟩

/-- When no label is used three times, two sides whose labels are used once and whose ends lie
in one class of glued corners are the same side: a fan of corners has at most one last side. -/
theorem eq_of_eqvGen_cornerGlued_of_end
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r) {b b' : F × Fin 3}
    (h : Relation.EqvGen (CornerGlued side) (b.1, b.2 + 1) (b'.1, b'.2 + 1))
    (hb : ∃! p : F × Fin 3, side p.1 p.2 = side b.1 b.2)
    (hb' : ∃! p : F × Fin 3, side p.1 p.2 = side b'.1 b'.2) : b = b' := by
  have h1 : Relation.EqvGen (CornerGlued (mirrorSide (mirrorSide side))) (b.1, b.2 + 1)
      (b'.1, b'.2 + 1) := by
    rw [mirrorSide_mirrorSide]
    exact h
  have h2 := eqvGen_cornerGlued_mirrorSide (mirrorSide side) h1
  have e1 : ∀ a : Fin 3, 1 - (a + 1) = -a := by decide
  simp only [e1] at h2
  have h3 := eq_of_eqvGen_cornerGlued_of_start (mirrorSide side) (mirrorSide_le_two side h0) h2
    ((existsUnique_mirrorSide_iff side (b.1, -b.2)).mpr (by simpa using hb))
    ((existsUnique_mirrorSide_iff side (b'.1, -b'.2)).mpr (by simpa using hb'))
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  exact Prod.ext h4 (neg_injective h5)

end Fans

section Between

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- At most one side on the boundary starts at a given ideal vertex. -/
theorem eq_of_vertex_eq_of_isBoundaryEdge {p q : F × Fin 3}
    (hp : T.IsBoundaryEdge (T.side p.1 p.2)) (hq : T.IsBoundaryEdge (T.side q.1 q.2))
    (h : T.vertex p.1 p.2 = T.vertex q.1 q.2) : p = q :=
  eq_of_eqvGen_cornerGlued_of_start T.side T.side_le_two (Quot.eqvGen_exact h) hp hq

/-- At most one side on the boundary ends at a given ideal vertex. -/
theorem eq_of_vertex_succ_eq_of_isBoundaryEdge {p q : F × Fin 3}
    (hp : T.IsBoundaryEdge (T.side p.1 p.2)) (hq : T.IsBoundaryEdge (T.side q.1 q.2))
    (h : T.vertex p.1 (p.2 + 1) = T.vertex q.1 (q.2 + 1)) : p = q :=
  eq_of_eqvGen_cornerGlued_of_end T.side T.side_le_two (Quot.eqvGen_exact h) hp hq

/-- A boundary vertex lies between two boundary edges: exactly one side on the boundary starts
at it and exactly one side on the boundary ends at it; and a vertex with such a side is a
boundary vertex. -/
theorem isBoundaryVertex_iff_existsUnique (v : T.Vertex) :
    T.IsBoundaryVertex v ↔
      (∃! p : F × Fin 3, T.IsBoundaryEdge (T.side p.1 p.2) ∧ T.vertex p.1 p.2 = v) ∧
        ∃! p : F × Fin 3, T.IsBoundaryEdge (T.side p.1 p.2) ∧ T.vertex p.1 (p.2 + 1) = v := by
  have := T.finite_faces
  constructor
  · rintro ⟨f, k, hb, h | h⟩
    · obtain ⟨b', hb', he⟩ := exists_end_of_start T.side T.side_le_two (b := (f, k)) hb
      have hv : T.vertex b'.1 (b'.2 + 1) = v := (Quot.eqvGen_sound he).trans h
      exact ⟨⟨(f, k), ⟨hb, h⟩, fun q hq =>
          eq_of_vertex_eq_of_isBoundaryEdge T hq.1 hb (hq.2.trans h.symm)⟩,
        ⟨b', ⟨hb', hv⟩, fun q hq =>
          eq_of_vertex_succ_eq_of_isBoundaryEdge T hq.1 hb' (hq.2.trans hv.symm)⟩⟩
    · obtain ⟨b', hb', he⟩ := exists_start_of_end T.side T.side_le_two (b := (f, k)) hb
      have hv : T.vertex b'.1 b'.2 = v := (Quot.eqvGen_sound he).symm.trans h
      exact ⟨⟨b', ⟨hb', hv⟩, fun q hq =>
          eq_of_vertex_eq_of_isBoundaryEdge T hq.1 hb' (hq.2.trans hv.symm)⟩,
        ⟨(f, k), ⟨hb, h⟩, fun q hq =>
          eq_of_vertex_succ_eq_of_isBoundaryEdge T hq.1 hb (hq.2.trans h.symm)⟩⟩
  · rintro ⟨⟨p, ⟨hp, hv⟩, -⟩, -⟩
    exact ⟨p.1, p.2, hp, Or.inl hv⟩

/-- When every ideal vertex lies on the boundary there is no self-folded triangle: the three
sides of a face lie on three different edges. -/
theorem side_injective_of_isBoundaryVertex (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v) (f : F) :
    Function.Injective (T.side f) := by
  have := T.finite_faces
  have hP := DartPattern.noPuncture_ofSide T.side T.side_le_two
    (T.exists_boundary_end_of_isBoundaryVertex hT)
  intro k l hkl
  by_contra hne
  have h1 : DartPattern.sideTwin T.side (f, k) = (f, l) :=
    DartPattern.sideTwin_eq_of T.side T.side_le_two (d := (f, k)) (e := (f, l))
      (fun h => hne (congrArg Prod.snd h).symm) hkl.symm
  have h2 : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 1 + 1 := by decide
  rcases h2 k l hne with rfl | rfl
  · exact hP.tw_ne_nx (f, k) h1
  · exact hP.tw_ne_nx_nx (f, k) h1

end Between

/-! ### The ideal triangle -/

/-- In a single triangle with three distinct edges no two corners are glued. -/
theorem not_cornerGlued_triangle (p q : Unit × Fin 3) : ¬ CornerGlued triangle.side p q := by
  rintro ⟨hne, hs⟩
  exact hne (Prod.ext rfl hs)

/-- The three corners of the ideal triangle are three different ideal vertices. -/
theorem triangle_vertex_injective : Function.Injective (triangle.vertex ()) := by
  intro k l h
  have := congrArg (Vertex.lift triangle (fun p => p.2)
    (fun p q hpq => absurd hpq (not_cornerGlued_triangle p q))) h
  simpa using this

/-- The ideal triangle has three ideal vertices. -/
theorem triangle_card_vertex : Nat.card triangle.Vertex = 3 := by
  rw [card_vertex_eq triangle (fun p => p.2)
    (fun p q hpq => absurd hpq (not_cornerGlued_triangle p q))
    (fun k => ⟨((), k), rfl⟩) (fun p q h => congrArg (fun c => triangle.vertex c.1 c.2)
      (show p = q from Prod.ext rfl h))]
  simp

/-- The three edges of the ideal triangle are boundary edges. -/
theorem triangle_isBoundaryEdge (e : Fin 3) : triangle.IsBoundaryEdge e :=
  ⟨((), e), rfl, fun _ hp => Prod.ext rfl hp⟩

/-- All ideal vertices of the ideal triangle are on the boundary. -/
theorem triangle_isBoundaryVertex (v : triangle.Vertex) : triangle.IsBoundaryVertex v := by
  obtain ⟨f, k, rfl⟩ := IdealTriangulation.exists_vertex_eq triangle v
  exact ⟨f, k, triangle_isBoundaryEdge _, Or.inl rfl⟩

/-- The ideal triangle has at least two ideal vertices adjacent to each connected component. -/
theorem triangle_nontrivial_vertexSet (s : idealTriangle) :
    (triangle.vertexSet (connectedComponent s)).Nontrivial :=
  ⟨triangle.vertex () 0, vertex_mem_vertexSet_connectedComponent triangle ⟨s, rfl⟩ 0,
    triangle.vertex () 1, vertex_mem_vertexSet_connectedComponent triangle ⟨s, rfl⟩ 1,
    fun h => absurd (triangle_vertex_injective h) (by decide)⟩

/-! ### The square cut by a diagonal -/

/-- The corners of the cut square, labelled by the four corners of the square: the diagonal
joins the corners `0` and `2`. -/
def squareLabel : Fin 2 × Fin 3 → Fin 4 :=
  fun p => ![![0, 1, 2], ![0, 2, 3]] p.1 p.2

/-- Glued corners of the cut square have the same label. -/
theorem squareLabel_glued (p q : Fin 2 × Fin 3) (h : CornerGlued square.side p q) :
    squareLabel p = squareLabel q := by
  revert p q
  unfold CornerGlued
  decide

/-- The two ends of the diagonal of the cut square: each is a corner of both triangles. -/
theorem square_vertex_diagonal :
    square.vertex 0 2 = square.vertex 1 1 ∧ square.vertex 1 0 = square.vertex 0 0 :=
  ⟨Quot.sound (by unfold CornerGlued; decide), Quot.sound (by unfold CornerGlued; decide)⟩

/-- The cut square has four ideal vertices. -/
theorem square_card_vertex : Nat.card square.Vertex = 4 := by
  rw [card_vertex_eq square squareLabel squareLabel_glued (by decide)]
  · simp
  · have key : ∀ p q : Fin 2 × Fin 3, squareLabel p = squareLabel q →
        p = q ∨ CornerGlued square.side p q ∨ CornerGlued square.side q p := by
      unfold CornerGlued
      decide
    intro p q h
    rcases key p q h with rfl | h | h
    · rfl
    · exact Quot.sound h
    · exact (Quot.sound h).symm

/-- The two corners of the cut square that are not on the diagonal are different vertices. -/
theorem square_vertex_ne : square.vertex 0 1 ≠ square.vertex 1 2 :=
  vertex_ne_of_label square squareLabel squareLabel_glued (by decide)

/-- The two ends of the diagonal of the cut square are different vertices. -/
theorem square_vertex_diagonal_ne : square.vertex 0 0 ≠ square.vertex 0 2 :=
  vertex_ne_of_label square squareLabel squareLabel_glued (by decide)

/-- The four sides of the square are boundary edges and the diagonal is not. -/
theorem square_isBoundaryEdge_iff (e : Fin 5) : square.IsBoundaryEdge e ↔ e ≠ 0 := by
  have key : ∀ e : Fin 5, (∃! p : Fin 2 × Fin 3, squareSide p.1 p.2 = e) ↔ e ≠ 0 := by
    unfold ExistsUnique
    decide
  exact key e

/-- All ideal vertices of the cut square are on the boundary. -/
theorem square_isBoundaryVertex (v : square.Vertex) : square.IsBoundaryVertex v := by
  obtain ⟨f, k, rfl⟩ := IdealTriangulation.exists_vertex_eq square v
  have key : ∀ (f : Fin 2) (k : Fin 3), squareSide f k ≠ 0 ∨ squareSide f (k + 2) ≠ 0 := by
    decide
  rcases key f k with h | h
  · exact ⟨f, k, (square_isBoundaryEdge_iff _).2 h, Or.inl rfl⟩
  · refine ⟨f, k + 2, (square_isBoundaryEdge_iff _).2 h, Or.inr ?_⟩
    rw [fin_three_add_two_add_one']

/-! ### The glued square -/

/-- The side labelling of a square cut by a diagonal, the edge `0`. -/
def quadSide : Fin 2 → Fin 3 → Fin 5 := ![![1, 2, 0], ![0, 3, 4]]

/-- The square obtained by gluing two ideal triangles along one side of each. -/
def quad : IdealTriangulation (IdealRealization quadSide) (Fin 2) (Fin 5) :=
  ofSide quadSide (by decide) (by unfold SideLeTwo; decide)

/-- In the glued square, the start of the diagonal in one triangle is its end in the other: the
two triangles lie on opposite sides of the diagonal. -/
theorem quad_vertex_diagonal :
    quad.vertex 0 2 = quad.vertex 1 1 ∧ quad.vertex 1 0 = quad.vertex 0 0 :=
  ⟨Quot.sound (by unfold CornerGlued; decide), Quot.sound (by unfold CornerGlued; decide)⟩

/-- In the glued square, the two ends of the diagonal are different vertices, and so are the two
corners off the diagonal. -/
theorem quad_vertex_ne :
    quad.vertex 0 0 ≠ quad.vertex 0 2 ∧ quad.vertex 0 1 ≠ quad.vertex 1 2 := by
  have h : ∀ p q : Fin 2 × Fin 3, CornerGlued quad.side p q → squareLabel p = squareLabel q := by
    unfold CornerGlued
    decide
  exact ⟨vertex_ne_of_label quad squareLabel h (by decide),
    vertex_ne_of_label quad squareLabel h (by decide)⟩

/-! ### The once-punctured monogon -/

/-- The side labelling of the once-punctured monogon: one triangle whose sides `1` and `2` are
glued to each other; the side `0` is the boundary. -/
def monogonSide : Unit → Fin 3 → Fin 2 := fun _ => ![0, 1, 1]

/-- The once-punctured monogon: one triangle with two of its sides glued together. -/
def monogon : IdealTriangulation (IdealRealization monogonSide) Unit (Fin 2) :=
  ofSide monogonSide (by decide) (by unfold SideLeTwo; decide)

/-- The corners of the once-punctured monogon, labelled by the vertex on the boundary (`0`) and
the puncture (`1`). -/
def monogonLabel : Unit × Fin 3 → Fin 2 := fun p => ![0, 0, 1] p.2

/-- Glued corners of the once-punctured monogon have the same label. -/
theorem monogonLabel_glued (p q : Unit × Fin 3) (h : CornerGlued monogon.side p q) :
    monogonLabel p = monogonLabel q := by
  revert p q
  unfold CornerGlued
  decide

/-- The two ends of the boundary edge of the once-punctured monogon are the same vertex. -/
theorem monogon_vertex_eq : monogon.vertex () 1 = monogon.vertex () 0 :=
  Quot.sound (by unfold CornerGlued; decide)

/-- The once-punctured monogon has two ideal vertices. -/
theorem monogon_card_vertex : Nat.card monogon.Vertex = 2 := by
  rw [card_vertex_eq monogon monogonLabel monogonLabel_glued (by decide)]
  · simp
  · have key : ∀ p q : Unit × Fin 3, monogonLabel p = monogonLabel q →
        p = q ∨ CornerGlued monogon.side p q ∨ CornerGlued monogon.side q p := by
      unfold CornerGlued
      decide
    intro p q h
    rcases key p q h with rfl | h | h
    · rfl
    · exact Quot.sound h
    · exact (Quot.sound h).symm

/-- The edge `0` of the once-punctured monogon is its only boundary edge. -/
theorem monogon_isBoundaryEdge_iff (e : Fin 2) : monogon.IsBoundaryEdge e ↔ e = 0 := by
  have key : ∀ e : Fin 2, (∃! p : Unit × Fin 3, monogonSide p.1 p.2 = e) ↔ e = 0 := by
    unfold ExistsUnique
    decide
  exact key e

/-- The vertex of the once-punctured monogon at which the boundary edge starts and ends is on
the boundary. -/
theorem monogon_isBoundaryVertex : monogon.IsBoundaryVertex (monogon.vertex () 0) :=
  ⟨(), 0, (monogon_isBoundaryEdge_iff 0).2 rfl, Or.inl rfl⟩

/-- The puncture of the once-punctured monogon is not on the boundary, although it is the vertex
opposite to the boundary edge. -/
theorem monogon_not_isBoundaryVertex : ¬ monogon.IsBoundaryVertex (monogon.vertex () 2) := by
  rintro ⟨f, k, hb, h⟩
  obtain rfl : k = 0 := by
    have key : ∀ k : Fin 3, monogonSide () k = 0 → k = 0 := by decide
    exact key k ((monogon_isBoundaryEdge_iff _).1 hb)
  have h0 : monogonLabel ((), 0) ≠ monogonLabel ((), 2) := by decide
  have h1 : monogonLabel ((), 1) ≠ monogonLabel ((), 2) := by decide
  rcases h with h | h
  · exact vertex_ne_of_label monogon monogonLabel monogonLabel_glued h0 h
  · exact vertex_ne_of_label monogon monogonLabel monogonLabel_glued h1 h

/-- The once-punctured monogon is a self-folded triangle: two of the sides of its face lie on the
same edge.  This happens only around a puncture in the interior. -/
theorem monogon_side_not_injective : ¬ Function.Injective (monogon.side ()) := by
  intro h
  have h1 : monogon.side () 1 = monogon.side () 2 := rfl
  exact absurd (h h1) (by decide)

/-! ### The once-punctured torus -/

/-- The side labelling of the once-punctured torus: two triangles whose sides lie on the same
three edges in the same cyclic order. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus, glued from two ideal triangles. -/
def torus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) :=
  ofSide torusSide (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)

/-- All six corners of the two triangles of the once-punctured torus are the same ideal
vertex. -/
theorem torus_vertex_eq (f : Fin 2) (k : Fin 3) : torus.vertex f k = torus.vertex 0 0 := by
  have h1 : torus.vertex 0 0 = torus.vertex 1 1 := Quot.sound (by unfold CornerGlued; decide)
  have h2 : torus.vertex 1 1 = torus.vertex 0 2 := Quot.sound (by unfold CornerGlued; decide)
  have h3 : torus.vertex 0 2 = torus.vertex 1 0 := Quot.sound (by unfold CornerGlued; decide)
  have h4 : torus.vertex 1 0 = torus.vertex 0 1 := Quot.sound (by unfold CornerGlued; decide)
  have h5 : torus.vertex 0 1 = torus.vertex 1 2 := Quot.sound (by unfold CornerGlued; decide)
  fin_cases f <;> fin_cases k
  · rfl
  · exact (h1.trans (h2.trans (h3.trans h4))).symm
  · exact (h1.trans h2).symm
  · exact (h1.trans (h2.trans h3)).symm
  · exact h1.symm
  · exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).symm

/-- The once-punctured torus has exactly one ideal vertex. -/
theorem torus_card_vertex : Nat.card torus.Vertex = 1 := by
  rw [card_vertex_eq torus (fun _ => ()) (fun _ _ _ => rfl) (fun _ => ⟨(0, 0), rfl⟩)
    (fun p q _ => (torus_vertex_eq p.1 p.2).trans (torus_vertex_eq q.1 q.2).symm)]
  simp

/-- The once-punctured torus has no boundary edge. -/
theorem torus_not_isBoundaryEdge (e : Fin 3) : ¬ torus.IsBoundaryEdge e := by
  have key : ∀ e : Fin 3, ¬ ∃! p : Fin 2 × Fin 3, torusSide p.1 p.2 = e := by
    unfold ExistsUnique
    decide
  exact key e

/-- The puncture of the once-punctured torus is not on the boundary. -/
theorem torus_not_isBoundaryVertex (v : torus.Vertex) : ¬ torus.IsBoundaryVertex v :=
  not_isBoundaryVertex_of_forall_not_isBoundaryEdge torus torus_not_isBoundaryEdge v

/-- The once-punctured torus does not have two ideal vertices adjacent to a connected
component. -/
theorem torus_not_nontrivial_vertexSet (s : IdealRealization torusSide) :
    ¬ (torus.vertexSet (connectedComponent s)).Nontrivial := by
  rintro ⟨v, -, w, -, hne⟩
  obtain ⟨f, k, rfl⟩ := IdealTriangulation.exists_vertex_eq torus v
  obtain ⟨g, l, rfl⟩ := IdealTriangulation.exists_vertex_eq torus w
  exact hne ((torus_vertex_eq f k).trans (torus_vertex_eq g l).symm)

/-! ### Two disjoint triangles -/

/-- The side labelling of two disjoint triangles with six distinct edges. -/
def pairSide : Fin 2 → Fin 3 → Fin 2 × Fin 3 := fun f k => (f, k)

/-- Two disjoint ideal triangles. -/
def pair : IdealTriangulation (IdealRealization pairSide) (Fin 2) (Fin 2 × Fin 3) :=
  ofSide pairSide (fun e => ⟨e.1, e.2, rfl⟩)
    (fun _ _ _ h _ => Or.inl (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))

/-- No two corners of two disjoint triangles are glued. -/
theorem not_cornerGlued_pair (p q : Fin 2 × Fin 3) : ¬ CornerGlued pair.side p q := by
  rintro ⟨hne, hs⟩
  exact hne hs

/-- The six corners of two disjoint triangles are six different ideal vertices. -/
theorem pair_vertex_injective {f g : Fin 2} {k l : Fin 3} (h : pair.vertex f k = pair.vertex g l) :
    f = g ∧ k = l := by
  have := congrArg (Vertex.lift pair (fun p => p)
    (fun p q hpq => absurd hpq (not_cornerGlued_pair p q))) h
  simpa using this

/-- Two disjoint triangles have six ideal vertices. -/
theorem pair_card_vertex : Nat.card pair.Vertex = 6 := by
  rw [card_vertex_eq pair (fun p => p) (fun p q hpq => absurd hpq (not_cornerGlued_pair p q))
    (fun p => ⟨p, rfl⟩) (fun p q h => congrArg (fun c => pair.vertex c.1 c.2)
      (show p = q from h))]
  simp

/-- In two disjoint triangles, the ideal vertices adjacent to the connected component of a point
of the first triangle are the three vertices of that triangle, not all six vertices. -/
theorem pair_vertexSet_connectedComponent {s : IdealRealization pairSide}
    (hs : s ∈ pair.faceSet 0) :
    pair.vertexSet (connectedComponent s) = Set.range (pair.vertex 0) := by
  ext v
  constructor
  · intro hv
    obtain ⟨g, k, hg, rfl⟩ := exists_chain_of_mem_vertexSet_connectedComponent pair hs hv
    clear hv
    have hg0 : g = 0 := by
      induction hg with
      | refl => rfl
      | tail _ hbc ih =>
        obtain ⟨i, j, hij⟩ := hbc
        rw [← ih]
        exact (congrArg Prod.fst hij).symm
    exact ⟨k, by rw [hg0]⟩
  · rintro ⟨k, rfl⟩
    exact vertex_mem_vertexSet_connectedComponent pair hs k

/-- In two disjoint triangles exactly three ideal vertices are adjacent to the connected
component of a point of the first triangle. -/
theorem pair_ncard_vertexSet_connectedComponent {s : IdealRealization pairSide}
    (hs : s ∈ pair.faceSet 0) : (pair.vertexSet (connectedComponent s)).ncard = 3 := by
  rw [pair_vertexSet_connectedComponent hs, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun k l h => (pair_vertex_injective h).2)]
  simp

end VertexSanity

end Surface
