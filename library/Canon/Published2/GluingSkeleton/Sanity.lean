/-
Tests for the 1-skeleton of a gluing of tetrahedra.
-/
import Canon.Lemmas.Hyperbolic.FigureEightEdgeClasses
import Canon.Lemmas.Links2.GluingFlag.Simplices
import Canon.Models.DoubledTetrahedron
import Canon.Published2.EdgeDegree.Sanity
import Canon.Published2.EmbeddedGraph
import Canon.Published2.GluingSkeleton
import Canon.Topology.ThreeManifold.IdealTriangulation

/-!
# Tests for the 1-skeleton of a gluing of tetrahedra

The edge of a tetrahedron joins the vertices at its two corners, so it is a loop when the gluing
identifies them.  The 1-skeleton of the figure-eight knot complement has one vertex and two loops;
that of two tetrahedra glued along their whole boundaries has no loops.  The edges are those that
colourings of the triangulation colour, and the points on the graph are those of the 1-skeleton of
the ideal triangulation, with the ideal vertices added.
-/

namespace Published2.GluingSkeleton.Sanity

open Canon.Models.DoubledTetrahedron EdgeDegree Graph

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- Property. The ends of an edge of a tetrahedron are the vertices at its two corners. -/
theorem isLink_simplex_iff {t : τ} {a b : Fin 4} (hab : a ≠ b) {x y : g.space} :
    (skeleton g).IsLink (simplex g t {a, b}) x y ↔
      (g.vertex t a = x ∧ g.vertex t b = y) ∨ (g.vertex t a = y ∧ g.vertex t b = x) := by
  have h : (skeleton g).IsLink (simplex g t {a, b}) (g.vertex t a) (g.vertex t b) :=
    ⟨t, a, b, hab, rfl, rfl, rfl⟩
  rw [h.isLink_iff]

/-- Property. An edge of a tetrahedron is a loop exactly when both its corners lie at one vertex. -/
theorem isLoopAt_simplex_iff {t : τ} {a b : Fin 4} (hab : a ≠ b) {v : g.space} :
    (skeleton g).IsLoopAt (simplex g t {a, b}) v ↔ g.vertex t a = v ∧ g.vertex t b = v := by
  rw [← isLink_self_iff, isLink_simplex_iff g hab, or_self]

/-- Property. An edge has more points than its ends, also if it is a loop. -/
theorem singleton_notMem_edgeSet (v : g.space) : {v} ∉ E(skeleton g) := by
  rintro ⟨_, _, t, a, b, hab, h, -, -⟩
  have ha : g.vertex t a ∈ simplex g t {a, b} :=
    ⟨_, fun c hc => Pi.single_eq_of_ne (fun h => hc (by simp [h])) _, rfl⟩
  rw [h, Set.mem_singleton_iff] at ha
  rw [← ha, ← EdgeDegree.Sanity.simplex_singleton] at h
  have h1 := card_eq_of_eqvGen ((EdgeDegree.simplex_eq_simplex_iff (x := (t, {a, b}))
    (y := (t, {a})) (by simp) (by simp)).1 h)
  simp [Finset.card_pair hab] at h1

/-- Link. The vertices of the 1-skeleton are the ideal vertices of the triangulation. -/
theorem vertexSet_eq_idealVertices : V(skeleton g) = g.idealVertices := by
  ext v
  simp [skeleton, TetrahedralGluing.idealVertices]

/-- Link. Edges of the tetrahedra give the same edge of the 1-skeleton exactly when they give the
same edge of the triangulation in the sense of `TetrahedralGluing.Edge`. -/
theorem simplex_eq_simplex_iff {t t' : τ} {a b a' b' : Fin 4} (hab : a ≠ b) (hab' : a' ≠ b') :
    simplex g t {a, b} = simplex g t' {a', b'} ↔ g.edge t a b hab = g.edge t' a' b' hab' := by
  constructor
  · intro h
    let F (x : τ × Finset (Fin 4)) : Set g.Edge :=
      {e | ∃ a b, ∃ h : a ≠ b, x.2 = {a, b} ∧ e = g.edge x.1 a b h}
    have hF {x y : τ × Finset (Fin 4)} (hxy : FaceGlued g x y) : F x ⊆ F y := by
      rintro _ ⟨a, b, hab, hx, rfl⟩
      obtain ⟨c, hc, h1, h2⟩ := hxy
      refine ⟨g.vertexMap (x.1, c) a, g.vertexMap (x.1, c) b, (Equiv.injective _).ne hab, ?_, ?_⟩
      · rw [h2, hx]
        simp
      · refine Quot.sound ⟨c, ?_, h1, ?_⟩
        · simpa [TuraevViro.tetrahedronEdge, hx] using hc
        · simp [TuraevViro.tetrahedronEdge]
    have key {x y : τ × Finset (Fin 4)} (h : Relation.EqvGen (FaceGlued g) x y) : F x = F y := by
      induction h with
      | rel x y h => exact (hF h).antisymm (hF h.symm)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have h1 : g.edge t a b hab ∈ F (t', {a', b'}) := by
      rw [← key ((EdgeDegree.simplex_eq_simplex_iff (x := (t, {a, b})) (y := (t', {a', b'}))
        (by simp) (by simp)).1 h)]
      exact ⟨a, b, hab, rfl, rfl⟩
    obtain ⟨c, d, hcd, h2, h3⟩ := h1
    rw [h3]
    refine congrArg (fun e => Quot.mk g.EdgeGlued (t', e)) (Subtype.ext (Sym2.eq_iff.2 ?_))
    rw [← Set.pair_eq_pair_iff, ← Finset.coe_pair, ← Finset.coe_pair, Finset.coe_inj]
    exact h2.symm
  · intro h
    have key (x y : τ × TuraevViro.TetrahedronEdge) (h : g.EdgeGlued x y) :
        simplex g x.1 x.2.1.toFinset = simplex g y.1 y.2.1.toFinset := by
      obtain ⟨c, hc, h1, h2⟩ := h
      refine simplex_eq_of_eqvGen (x := (x.1, _)) (y := (y.1, _)) (.rel _ _ ⟨c, by simpa, h1, ?_⟩)
      ext d
      simp [h2, ← Equiv.eq_symm_apply]
    have h1 := congrArg (Quot.lift _ key) h
    simpa [TetrahedralGluing.edge, TuraevViro.tetrahedronEdge, Sym2.toFinset_mk_eq] using h1

/-- Link. The points on the graph, apart from its vertices, form the 1-skeleton of an ideal
triangulation. -/
theorem mem_oneSkeleton_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : IdealTetrahedralDecomposition M) (m : M) :
    m ∈ T.oneSkeleton ↔
      (T.homeo.symm m : T.gluing.space) ∈ EmbeddedGraph.carrier (skeleton T.gluing) := by
  constructor
  · rintro ⟨⟨t, x⟩, hx, k, l, h⟩
    obtain ⟨l, hkl, h⟩ : ∃ l, k ≠ l ∧ ∀ i, i ≠ k → i ≠ l → (x : Fin 4 → ℝ) i = 0 := by
      by_cases hkl : k = l
      · subst hkl
        obtain ⟨l, hl⟩ := exists_ne k
        exact ⟨l, hl.symm, fun i hi _ => h i hi hi⟩
      · exact ⟨l, hkl, h⟩
    refine .inr ⟨simplex T.gluing t {k, l}, ⟨_, _, t, k, l, hkl, rfl, rfl, rfl⟩, x, fun i hi => ?_,
      hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact h i hi.1 hi.2
  · rintro (⟨t, a, h⟩ | ⟨_, ⟨_, _, t, a, b, -, rfl, -, -⟩, x, hx, h⟩)
    · exact ⟨_, h, a, a, fun i hi _ => Pi.single_eq_of_ne hi _⟩
    · exact ⟨⟨t, x⟩, h, a, b, fun i hi hi' => hx i (by simp [hi, hi'])⟩

private theorem vertex_figureEight (t : Fin 2) (a : Fin 4) :
    FigureEightKnot.gluing.vertex t a = FigureEightKnot.gluing.vertex 0 0 := by
  have h (a b : Fin 4) (hb : b ≠ a) := GluingFlag.vertex_partner (g := FigureEightKnot.gluing) 0 hb
  have h11 : FigureEightKnot.gluing.vertex 1 1 = _ := h 2 0 (by decide)
  have h12 : FigureEightKnot.gluing.vertex 1 2 = _ := h 1 0 (by decide)
  have h01 : FigureEightKnot.gluing.vertex 0 1 = _ := (h 0 1 (by decide)).symm.trans h12
  have h02 : FigureEightKnot.gluing.vertex 0 2 = _ := (h 0 2 (by decide)).symm.trans h11
  have h13 : FigureEightKnot.gluing.vertex 1 3 = _ := (h 3 1 (by decide)).trans h01
  fin_cases t <;> fin_cases a
  exacts [rfl, h01, h02, (h 0 3 (by decide)).symm.trans h13, (h 1 2 (by decide)).trans h02, h11,
    h12, h13]

/-- Example. The 1-skeleton of the complement of the figure-eight knot has one vertex. -/
theorem ncard_vertexSet_figureEight : V(skeleton FigureEightKnot.gluing).ncard = 1 := by
  refine Set.ncard_eq_one.2 ⟨_, Set.eq_singleton_iff_unique_mem.2 ⟨⟨0, 0, rfl⟩, ?_⟩⟩
  rintro _ ⟨t, a, rfl⟩
  exact vertex_figureEight t a

/-- Example. The 1-skeleton of the complement of the figure-eight knot has two edges. -/
theorem ncard_edgeSet_figureEight : E(skeleton FigureEightKnot.gluing).ncard = 2 := by
  refine Set.ncard_eq_two.2 ⟨simplex _ 0 {0, 1}, simplex _ 0 {0, 2}, fun h => ?_, ?_⟩
  · exact FigureEightKnot.edge_zero_one_ne_edge_zero_two ((simplex_eq_simplex_iff _ _ _).1 h)
  · ext e
    constructor
    · rintro ⟨_, _, t, a, b, hab, rfl, -, -⟩
      exact (FigureEightKnot.edge_eq_or (FigureEightKnot.gluing.edge t a b hab)).imp
        (simplex_eq_simplex_iff _ hab (by decide)).2 (simplex_eq_simplex_iff _ hab (by decide)).2
    · rintro (rfl | rfl)
      exacts [⟨_, _, 0, 0, 1, by decide, rfl, rfl, rfl⟩, ⟨_, _, 0, 0, 2, by decide, rfl, rfl, rfl⟩]

/-- Example. Two tetrahedra glued along their whole boundaries have no loops. -/
theorem not_isLoopAt_double (e v) : ¬(skeleton doubleGluing).IsLoopAt e v := by
  rintro ⟨t, a, b, hab, -, h, h'⟩
  have key (t : Fin 2) (a : Fin 4) : doubleGluing.vertex t a = doubleGluing.vertex 0 a := by
    fin_cases t
    · rfl
    · obtain ⟨b, hb⟩ := exists_ne a
      exact GluingFlag.vertex_partner 0 hb.symm
  exact hab (vertex_zero_injective ((key t a).symm.trans (h.trans (h'.symm.trans (key t b)))))

end Published2.GluingSkeleton.Sanity
