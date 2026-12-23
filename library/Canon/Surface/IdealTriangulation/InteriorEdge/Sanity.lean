/-
Tests for the interior edges of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.InteriorEdge
import Canon.Surface.IdealTriangulation.Sanity
import Canon.Skein.Surface.Triangulation.Ideal

/-!
# Tests for the interior edges and their union

An edge is interior exactly when two different sides of the faces carry it, that is when it is a
side exactly twice; the two sides may belong to one face.  In the surface the interior edges are
the edges that do not meet the boundary, and the boundary edges are the edges contained in it.
The ideal triangle has no interior edge; in the square cut along its diagonal the diagonal is
the only one; in the once-punctured torus all three edges are interior; in the folded triangle
the edge along which the triangle is folded is interior.


The last tests link both notions to their namesakes for a `CombinatorialTriangulation`:
`CombinatorialTriangulation.IsInteriorEdge`, which is stated for a gluing pattern alone by
counting the sides on an edge, and `CombinatorialTriangulation.IdealRealization.interiorEdges`,
the union of the interior edges in a realization of the pattern.  An ideal triangulation with the
pattern `Δ` is a realization of `Δ` with the same face maps, and the two unions then agree.
-/

namespace Surface

namespace IdealTriangulation

namespace InteriorEdgeSanity

open IdealTriangulationSanity

universe u

section General

variable {S : Type u} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- Property. An edge is interior exactly when two different sides of the faces lie on it. -/
theorem isInteriorEdge_iff_exists_ne (e : E) :
    T.IsInteriorEdge e ↔
      ∃ p q : F × Fin 3, p ≠ q ∧ T.side p.1 p.2 = e ∧ T.side q.1 q.2 = e := by
  constructor
  · intro h
    obtain ⟨f, k, hfk⟩ := T.side_surjective e
    by_contra hne
    refine h ⟨(f, k), hfk, fun q hq => ?_⟩
    by_contra hq'
    exact hne ⟨q, (f, k), hq', hq, hfk⟩
  · rintro ⟨p, q, hpq, hp, hq⟩ ⟨r, -, hr⟩
    exact hpq ((hr p hp).trans (hr q hq).symm)

/-- Value. An interior edge is a side exactly twice, counting the three sides of every face. -/
theorem isInteriorEdge_iff_card (e : E) :
    T.IsInteriorEdge e ↔ Nat.card {p : F × Fin 3 // T.side p.1 p.2 = e} = 2 := by
  rw [isInteriorEdge_iff_exists_ne, Nat.card_eq_two_iff]
  constructor
  · rintro ⟨p, q, hpq, hp, hq⟩
    refine ⟨⟨p, hp⟩, ⟨q, hq⟩, fun h => hpq (congrArg Subtype.val h), ?_⟩
    ext ⟨r, hr⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true,
      Subtype.mk.injEq]
    rcases T.side_le_two p q r (hp.trans hq.symm) (hq.trans hr.symm) with h | h | h
    · exact absurd h hpq
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq, -⟩
    exact ⟨p, q, fun h => hpq (Subtype.ext h), hp, hq⟩

/-- Property. In the surface the interior edges are the edges that do not meet the boundary.
The boundary is taken in the topological sense. -/
theorem isInteriorEdge_iff_disjoint_boundary (e : E) :
    T.IsInteriorEdge e ↔ Disjoint (T.edgeSet e) (TopManifold.boundary 2 S) := by
  rw [topBoundary_eq_iUnion_edgeSet T, Set.disjoint_iUnion_right]
  constructor
  · rintro h ⟨e', he'⟩
    exact edgeSet_disjoint T fun hee' => h (hee' ▸ he')
  · intro h he
    exact (edgeSet_nonempty T e).ne_empty (disjoint_self.1 (h ⟨e, he⟩))

/-- Property. The edges that are not interior are the edges contained in the boundary of the
surface. -/
theorem not_isInteriorEdge_iff_subset_boundary (e : E) :
    ¬ T.IsInteriorEdge e ↔ T.edgeSet e ⊆ TopManifold.boundary 2 S := by
  constructor
  · intro h
    rw [topBoundary_eq_iUnion_edgeSet T]
    exact Set.subset_iUnion (fun e : {e : E // T.IsBoundaryEdge e} => T.edgeSet e)
      ⟨e, not_not.1 h⟩
  · intro h hint
    obtain ⟨s, hs⟩ := edgeSet_nonempty T e
    exact Set.disjoint_left.1 ((isInteriorEdge_iff_disjoint_boundary T e).1 hint) hs (h hs)

/-- Value. Counting the sides of the faces: three times the number of faces is twice the number
of interior edges plus the number of boundary edges. -/
theorem three_mul_card_faces_eq :
    3 * Nat.card F =
      2 * Nat.card {e : E // T.IsInteriorEdge e} + Nat.card {e : E // T.IsBoundaryEdge e} :=
  three_mul_card_faces T

/-- Property. The union of the interior edges consists of the points of edges off the boundary
of the surface. -/
theorem interiorEdgeSet_eq_diff_boundary :
    T.interiorEdgeSet = (⋃ e, T.edgeSet e) \ TopManifold.boundary 2 S := by
  ext s
  constructor
  · intro hs
    obtain ⟨⟨e, he⟩, hse⟩ := Set.mem_iUnion.1 hs
    exact ⟨Set.mem_iUnion.2 ⟨e, hse⟩,
      Set.disjoint_left.1 ((isInteriorEdge_iff_disjoint_boundary T e).1 he) hse⟩
  · rintro ⟨hs, hb⟩
    obtain ⟨e, hse⟩ := Set.mem_iUnion.1 hs
    exact Set.mem_iUnion.2
      ⟨⟨e, fun he => hb ((not_isInteriorEdge_iff_subset_boundary T e).1 (fun h => h he) hse)⟩, hse⟩

/-- Property. A boundary edge does not meet the union of the interior edges. -/
theorem disjoint_interiorEdgeSet_edgeSet {e : E} (he : T.IsBoundaryEdge e) :
    Disjoint T.interiorEdgeSet (T.edgeSet e) :=
  Set.disjoint_iUnion_left.2 fun e' => edgeSet_disjoint T fun h => e'.2 (h ▸ he)

end General

/-! ### Examples -/

/-- Value. The union of the interior edges of the ideal triangle is empty. -/
theorem interiorEdgeSet_triangle : triangle.interiorEdgeSet = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun s hs => ?_
  obtain ⟨⟨e, he⟩, -⟩ := Set.mem_iUnion.1 hs
  exact he (triangle_isBoundaryEdge e)

/-- Value. In the square it is the diagonal, which is not empty. -/
theorem interiorEdgeSet_square :
    square.interiorEdgeSet = square.edgeSet 0 ∧ square.interiorEdgeSet.Nonempty := by
  have hint : square.IsInteriorEdge 0 := fun h => (square_isBoundaryEdge 0).1 h rfl
  have h : square.interiorEdgeSet = square.edgeSet 0 := by
    ext s
    refine ⟨fun hs => ?_, fun hs => Set.mem_iUnion.2 ⟨⟨0, hint⟩, hs⟩⟩
    obtain ⟨⟨e, he⟩, hse⟩ := Set.mem_iUnion.1 hs
    obtain rfl : e = 0 := by
      by_contra hne
      exact he ((square_isBoundaryEdge e).2 hne)
    exact hse
  exact ⟨h, h ▸ edgeSet_nonempty square 0⟩


/-- Non-example. The three edges of the ideal triangle are not interior edges. -/
theorem not_isInteriorEdge_triangle (e : Fin 3) : ¬ triangle.IsInteriorEdge e :=
  fun h => h (triangle_isBoundaryEdge e)

/-- Example. In the square cut along its diagonal the diagonal is the only interior edge. -/
theorem isInteriorEdge_square (e : Fin 5) : square.IsInteriorEdge e ↔ e = 0 :=
  (square_isBoundaryEdge e).not.trans not_not

/-- Example. In the gluing pattern of the once-punctured torus, two triangles with the sides
`0, 1, 2` each glued in pairs, all three edges are interior edges. -/
theorem exists_torusPattern_isInteriorEdge :
    ∃ T : IdealTriangulation (IdealRealization (![![0, 1, 2], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3))
        (Fin 2) (Fin 3),
      T.side = ![![0, 1, 2], ![0, 1, 2]] ∧ ∀ e, T.IsInteriorEdge e := by
  obtain ⟨-, T, hside, hb, -⟩ := torusPattern_boundary_eq_empty
  exact ⟨T, hside, hb⟩

/-- Example. The two sides of an interior edge may belong to the same face: in the triangle
folded along its sides `1` and `2` the edge of these sides is interior, and the remaining edge
is not. -/
theorem exists_folded_isInteriorEdge :
    ∃ T : IdealTriangulation ↥({y : Manifold.ClosedBall 2 |
        (y.val 0 = 0 ∧ y.val 1 = 0) ∨ (y.val 0 = -1 ∧ y.val 1 = 0)}ᶜ) Unit (Fin 2),
      T.side () = ![0, 1, 1] ∧ T.IsInteriorEdge 1 ∧ ¬ T.IsInteriorEdge 0 := by
  obtain ⟨T, hside, -, -, hb⟩ := exists_folded_triangle
  exact ⟨T, hside, fun h => absurd ((hb 1).1 h) (by decide), fun h => h ((hb 0).2 rfl)⟩

/-! ### The link with `CombinatorialTriangulation.IsInteriorEdge` -/

/-- Link. For an ideal triangulation whose gluing pattern is a given
`CombinatorialTriangulation`, the interior edges are the edges that
`CombinatorialTriangulation.IsInteriorEdge` singles out in the pattern. -/
theorem isInteriorEdge_iff_combinatorial (Δ : CombinatorialTriangulation) {S : Type u}
    [TopologicalSpace S] (T : IdealTriangulation S Δ.Face Δ.Edge) (hT : T.side = Δ.side)
    (e : Δ.Edge) : T.IsInteriorEdge e ↔ Δ.IsInteriorEdge e := by
  rw [isInteriorEdge_iff_card, hT]
  rfl

/-! ### The link with `CombinatorialTriangulation.IdealRealization.interiorEdges` -/

open CombinatorialTriangulation (triangleEdge)

/-- The three barycentric coordinates, taken from any vertex on, have sum `1`. -/
theorem coord_sum (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    x.1 k + x.1 (k + 1) + x.1 (k + 2) = 1 := by
  have h : x.1 0 + x.1 1 + x.1 2 = 1 := by
    have h := x.2.2
    rwa [Fin.sum_univ_three] at h
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  · exact h
  · show x.1 1 + x.1 2 + x.1 0 = 1
    linarith
  · show x.1 2 + x.1 0 + x.1 1 = 1
    linarith

/-- A point lies at parameter `t` of the side `k` exactly when its barycentric coordinate at
`k + 2` is zero and that at `k + 1` is `t`. -/
theorem eq_triangleEdge_iff (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) (t : unitInterval) :
    x = triangleEdge k t ↔ x.1 (k + 2) = 0 ∧ x.1 (k + 1) = t := by
  have hsum := coord_sum x k
  constructor
  · rintro rfl
    constructor <;> fin_cases k <;> simp [triangleEdge]
  · rintro ⟨h2, h1⟩
    refine Subtype.ext (funext fun j => ?_)
    have h0 : x.1 k = 1 - (t : ℝ) := by linarith
    have hj : j = k ∨ j = k + 1 ∨ j = k + 2 := by
      clear hsum h0 h1 h2
      revert j k
      decide
    rcases hj with rfl | rfl | rfl
    · rw [h0]; fin_cases j <;> simp [triangleEdge]
    · rw [h1]; fin_cases k <;> simp [triangleEdge]
    · rw [h2]; fin_cases k <;> simp [triangleEdge]

/-- Link. An ideal triangulation with the gluing pattern of a `CombinatorialTriangulation` is a
realization of that pattern with the same face maps. -/
theorem exists_idealRealization (Δ : CombinatorialTriangulation) {S : Type u}
    [TopologicalSpace S] (T : IdealTriangulation S Δ.Face Δ.Edge) (hT : T.side = Δ.side) :
    ∃ R : Δ.IdealRealization S, ∀ (f : Δ.Face) (x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}),
      R.toFun ⟨f, x⟩ = T.faceMap f ⟨x.1.1, x.1.2, x.2⟩ := by
  let e : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} ≃ₜ idealTriangle :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let E : (Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) ≃ₜ
      ((_ : Δ.Face) × idealTriangle) :=
    { toEquiv := Equiv.sigmaCongrRight fun _ => e.toEquiv
      continuous_toFun := continuous_sigma fun _ => continuous_sigmaMk.comp e.continuous
      continuous_invFun := continuous_sigma fun _ => continuous_sigmaMk.comp e.symm.continuous }
  have hq : Topology.IsQuotientMap (T.toHomeomorph ∘ Quot.mk (SideGlued T.side) ∘ E) :=
    T.toHomeomorph.isQuotientMap.comp (isQuotientMap_quot_mk.comp E.isQuotientMap)
  have key : ∀ a b : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1},
      SideGlued T.side (E a) (E b) ↔ ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧
        a.1 = f ∧ a.2.1 = triangleEdge i t ∧ b.1 = g ∧
          b.2.1 = triangleEdge j (unitInterval.symm t) := by
    intro a b
    constructor
    · rintro ⟨k, l, hne, hs, ha, hb, h0, h1⟩
      let t : unitInterval := ⟨a.2.1.1 (k + 1), a.2.1.2.1 _, stdSimplex.le_one a.2.1 _⟩
      refine ⟨a.1, b.1, k, l, t, hne, hT ▸ hs, rfl, (eq_triangleEdge_iff _ _ _).2 ⟨ha, rfl⟩, rfl,
        (eq_triangleEdge_iff _ _ _).2 ⟨hb, ?_⟩⟩
      have hsum := coord_sum a.2.1 k
      change b.2.1.1 (l + 1) = 1 - a.2.1.1 (k + 1)
      change b.2.1.1 (l + 1) = a.2.1.1 k at h1
      change a.2.1.1 (k + 2) = 0 at ha
      linarith
    · rintro ⟨f, g, i, j, t, hne, hs, rfl, ha, rfl, hb⟩
      obtain ⟨ha2, ha1⟩ := (eq_triangleEdge_iff _ _ _).1 ha
      obtain ⟨hb2, hb1⟩ := (eq_triangleEdge_iff _ _ _).1 hb
      have hsa := coord_sum a.2.1 i
      have hsb := coord_sum b.2.1 j
      simp only [unitInterval.coe_symm_eq] at hb1
      refine ⟨i, j, hne, hT ▸ hs, ha2, hb2, ?_, ?_⟩
      · change b.2.1.1 j = a.2.1.1 (i + 1)
        linarith
      · change b.2.1.1 (j + 1) = a.2.1.1 i
        linarith
  refine ⟨⟨⟨_, hq.continuous⟩, hq, fun a b => ?_⟩, fun _ _ => rfl⟩
  change T.toHomeomorph (Quot.mk _ (E a)) = T.toHomeomorph (Quot.mk _ (E b)) ↔ _
  refine T.toHomeomorph.injective.eq_iff.trans ((Quot.eq (r := SideGlued T.side)).trans ?_)
  constructor
  · intro h
    have : ∀ p q, Relation.EqvGen (SideGlued T.side) p q →
        Relation.EqvGen (fun a b => SideGlued T.side (E a) (E b)) (E.symm p) (E.symm q) := by
      intro p q h
      induction h with
      | rel p q h => exact .rel _ _ (by simpa using h)
      | refl p => exact .refl _
      | symm p q _ ih => exact .symm _ _ ih
      | trans p q r _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa using (this _ _ h).mono fun p q => (key p q).1
  · intro h
    induction h with
    | rel p q h => exact .rel _ _ ((key p q).2 h)
    | refl p => exact .refl _
    | symm p q _ ih => exact .symm _ _ ih
    | trans p q r _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Link. The union of the interior edges is
`CombinatorialTriangulation.IdealRealization.interiorEdges` of a realization of the same pattern
with the same face maps. -/
theorem interiorEdgeSet_eq_interiorEdges (Δ : CombinatorialTriangulation) {S : Type u}
    [TopologicalSpace S] (T : IdealTriangulation S Δ.Face Δ.Edge) (hT : T.side = Δ.side)
    (R : Δ.IdealRealization S)
    (hR : ∀ (f : Δ.Face) (x : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}),
      R.toFun ⟨f, x⟩ = T.faceMap f ⟨x.1.1, x.1.2, x.2⟩) :
    T.interiorEdgeSet = R.interiorEdges := by
  have hedge : ∀ e, T.edgeSet e = R.edge e := by
    intro e
    ext s
    constructor
    · rintro ⟨f, k, x, hk, hx, rfl⟩
      let p : stdSimplex ℝ (Fin 3) := ⟨x.1, x.2.1⟩
      exact ⟨⟨f, p, x.2.2⟩, hR f _, k, ⟨x.1 (k + 1), x.2.1.1 _, stdSimplex.le_one p _⟩,
        hT ▸ hk, (eq_triangleEdge_iff _ _ _).2 ⟨hx, rfl⟩⟩
    · rintro ⟨⟨f, x⟩, rfl, k, t, hk, hx⟩
      exact ⟨f, k, ⟨x.1.1, x.1.2, x.2⟩, hT ▸ hk, ((eq_triangleEdge_iff _ _ _).1 hx).1,
        (hR f x).symm⟩
  ext s
  simp only [interiorEdgeSet, CombinatorialTriangulation.IdealRealization.interiorEdges,
    Set.mem_iUnion, hedge, Subtype.exists, exists_prop, isInteriorEdge_iff_combinatorial Δ T hT]

end InteriorEdgeSanity

end IdealTriangulation

end Surface
