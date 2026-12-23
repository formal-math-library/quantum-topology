/-
Tests for the star subdivision of an ideal triangulation.
-/
import Canon.Published.IdealTriangulation.StarSubdivision
import Canon.Lemmas.Surface.IdealRealization.EulerCharacteristic
import Canon.Lemmas.Surface.IdealVertex

/-!
# Tests for the star subdivision

* The old edges remain, as subsets of the surface, and so do the old faces other than the subdivided
  one; each new edge is the open segment from the new vertex to a corner.
* There are two more faces, three more edges and one more vertex; the boundary edges are the old
  ones.
* The triangle subdivided at a point; the surface itself is not triangulated by as many faces.
-/

namespace Published.IdealTriangulation

namespace StarSubdivisionSanity

open Surface

variable {S F E : Type*} [TopologicalSpace S]

/-- Property. The characteristic maps of the star subdivision. -/
theorem faceMap_starSubdivision (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (g : {g // g ≠ f} ⊕ Fin 3) (y : idealTriangle) :
    ((starSubdivision T f x).faceMap g y : S) = starFaceMap T f x g y :=
  rfl

/-- Property. A face other than the subdivided one remains, as a subset of the surface. -/
theorem image_faceSet_inl (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (g : {g // g ≠ f}) :
    Subtype.val '' (starSubdivision T f x).faceSet (.inl g) = T.faceSet g := by
  ext s
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, rfl⟩

/-- The points of an old side, seen in the subdivided triangulation. -/
theorem isSidePoint_oldSide_iff (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (m : F × Fin 3) (t : ℝ) (s : {s // s ≠ T.faceMap f x.1}) :
    (starSubdivision T f x).IsSidePoint (oldSide f m).1 (oldSide f m).2 t s ↔
      T.IsSidePoint m.1 m.2 t s := by
  obtain ⟨g, k⟩ := m
  by_cases hg : g = f
  · subst hg
    have e : oldSide g (g, k) = (.inr k, 0) := by simp [oldSide]
    rw [e]
    constructor
    · rintro ⟨y, h0, h1, hs⟩
      have h0 : y.1 2 = 0 := h0
      refine ⟨coneMap x k y, ?_, ?_, congrArg Subtype.val hs⟩
      · rw [coneMap_apply_add_two, h0, zero_mul]
      · rw [coneMap_apply_add_one, h0, zero_mul, add_zero]
        exact h1
    · rintro h
      obtain ⟨t0, t1⟩ := h.pos_lt_one
      obtain ⟨y, h0, h1, hs⟩ := h
      refine ⟨⟨sideAt 0 t, sideAt_mem 0 t0 t1⟩, sideAt_add_two 0 t, sideAt_add_one 0 t,
        Subtype.ext (Eq.trans ?_ hs)⟩
      refine congrArg (T.faceMap g) (idealTriangle_ext_cyclic k ?_ ?_ ?_)
      · rw [coneMap_apply_self]
        have := idealTriangle_sum y.2 k
        simp [sideAt]
        linarith
      · rw [coneMap_apply_add_one, h1]
        simp [sideAt]
      · rw [coneMap_apply_add_two, h0]
        simp [sideAt]
  · have e : oldSide f (g, k) = (.inl ⟨g, hg⟩, k) := by simp [oldSide, hg]
    rw [e]
    exact exists_congr fun y => and_congr_right' (and_congr_right' Subtype.ext_iff)

/-- Property. The old edges remain, as subsets of the surface. -/
theorem image_edgeSet_inl (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (e : E) : Subtype.val '' (starSubdivision T f x).edgeSet (.inl e) = T.edgeSet e := by
  ext s
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨g, i, t, he, h⟩ := IdealTriangulation.mem_edgeSet_iff_isSidePoint.1 hs
    obtain ⟨m, hm, hp⟩ := exists_oldSide_eq (p := (g, i)) he
    have hg : (oldSide f m).1 = g := congrArg Prod.fst hp
    have hi : (oldSide f m).2 = i := congrArg Prod.snd hp
    subst hg hi
    exact IdealTriangulation.mem_edgeSet_iff_isSidePoint.2
      ⟨m.1, m.2, t, hm, (isSidePoint_oldSide_iff T f x m t s).1 h⟩
  · intro hs
    obtain ⟨g, i, t, he, h⟩ := IdealTriangulation.mem_edgeSet_iff_isSidePoint.1 hs
    have hne : s ≠ T.faceMap f x.1 := by
      rintro rfl
      exact T.faceMap_notMem_edgeSet_of_pos x.2 e hs
    refine ⟨⟨s, hne⟩, IdealTriangulation.mem_edgeSet_iff_isSidePoint.2 ⟨_, _, t, ?_,
      (isSidePoint_oldSide_iff T f x (g, i) t ⟨s, hne⟩).2 h⟩, rfl⟩
    rw [← he]
    exact starSide_oldSide T.side f (g, i)

/-- Property. The new edge `j` is the open segment from the new vertex to the corner opposite to the
side `j` of the subdivided face. -/
theorem image_edgeSet_inr (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (j : Fin 3) : Subtype.val '' (starSubdivision T f x).edgeSet (.inr j) =
      T.faceMap f '' {y | ∃ t ∈ Set.Ioo (0 : ℝ) 1,
        y.1 = (1 - t) • x.1.1 + t • Pi.single (j + 2) 1} := by
  have hj : j + 1 + 1 = j + 2 := by revert j; decide
  ext s
  constructor
  · rintro ⟨_, ⟨g, i, y, he, hy, rfl⟩, rfl⟩
    obtain ⟨h0, h1, h2, hs, l0, l1, l2⟩ := idealTriangle_facts y
    rcases starSide_eq_inr (p := (g, i)) he with h | h
    · obtain ⟨rfl, rfl⟩ : g = .inr (j + 1) ∧ i = 1 := Prod.mk.injEq .. ▸ h
      have hy : y.1 0 = 0 := hy
      refine ⟨coneMap x (j + 1) y, ⟨y.1 1, ⟨by linarith, l1⟩, ?_⟩, rfl⟩
      have e : 1 - y.1 1 = y.1 2 := by linarith
      simp only [coneMap, hy, hj, zero_smul, zero_add, e]
      exact add_comm _ _
    · obtain ⟨rfl, rfl⟩ : g = .inr (j + 2) ∧ i = 2 := Prod.mk.injEq .. ▸ h
      have hy : y.1 1 = 0 := hy
      refine ⟨coneMap x (j + 2) y, ⟨y.1 0, ⟨by linarith, l0⟩, ?_⟩, rfl⟩
      have e : 1 - y.1 0 = y.1 2 := by linarith
      simp only [coneMap, hy, zero_smul, add_zero, e]
      exact add_comm _ _
  · rintro ⟨y, ⟨t, ⟨t0, t1⟩, hy⟩, rfl⟩
    have hz : ![0, t, 1 - t] ∈ idealTriangle := by
      rw [mem_idealTriangle_iff]
      refine ⟨fun i => ?_, by simp, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
    refine ⟨_, ⟨.inr (j + 1), 1, ⟨_, hz⟩, congrArg Sum.inr (add_sub_cancel_right j 1), rfl, rfl⟩,
      congrArg (T.faceMap f) (Subtype.ext ?_)⟩
    rw [hy]
    simp only [coneMap, hj]
    simp [add_comm]

/-- Property. There are two more faces and three more edges. -/
theorem card_starSubdivision (T : Surface.IdealTriangulation S F E) (f : F) :
    Nat.card ({g // g ≠ f} ⊕ Fin 3) = Nat.card F + 2 ∧ Nat.card (E ⊕ Fin 3) = Nat.card E + 3 := by
  have := T.finite_faces
  have := T.finite_edges
  have h : Nat.card {g // g ≠ f} + 1 = Nat.card F := by
    classical
    rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe f)]
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin]
  omega

/-- Non-example. The surface itself is not triangulated by as many faces, even with other gluings:
the new vertex has to be taken away. -/
theorem isEmpty_idealTriangulation (T : Surface.IdealTriangulation S F E) (f : F) {E' : Type*} :
    IsEmpty (Surface.IdealTriangulation S ({g // g ≠ f} ⊕ Fin 3) E') := by
  refine ⟨fun T' => ?_⟩
  have := T.card_faces_eq_card_faces T'
  have := (card_starSubdivision T f).1
  omega

/-- Different sides of old faces are different sides after the subdivision. -/
theorem oldSide_injective (f : F) : Function.Injective (oldSide f) := by
  rintro ⟨g, i⟩ ⟨h, k⟩ e
  by_cases hg : g = f <;> by_cases hh : h = f <;> simp_all [oldSide]

/-- Property. The boundary edges are the old boundary edges. -/
theorem isBoundaryEdge_inl_iff (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (e : E) : (starSubdivision T f x).IsBoundaryEdge (.inl e) ↔ T.IsBoundaryEdge e := by
  constructor
  · rintro ⟨p, hp, hu⟩
    obtain ⟨m, hm, -⟩ := exists_oldSide_eq hp
    refine ⟨m, hm, fun n hn => oldSide_injective f ?_⟩
    have h k (hk : T.side k.1 k.2 = e) : oldSide f k = p :=
      hu _ ((starSide_oldSide T.side f k).trans (congrArg _ hk))
    rw [h n hn, h m hm]
  · rintro ⟨m, hm, hu⟩
    refine ⟨oldSide f m, (starSide_oldSide T.side f m).trans (congrArg _ hm), fun p hp => ?_⟩
    obtain ⟨n, hn, rfl⟩ := exists_oldSide_eq hp
    rw [hu n hn]

/-- Property. The new edges are interior edges. -/
theorem not_isBoundaryEdge_inr (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (j : Fin 3) : ¬ (starSubdivision T f x).IsBoundaryEdge (.inr j) := by
  intro h
  have h1 := h.unique (y₁ := (.inr (j + 1), 1)) (y₂ := (.inr (j + 2), 2))
    (congrArg Sum.inr (add_sub_cancel_right j 1)) (congrArg Sum.inr (add_sub_cancel_right j 2))
  have h2 : (1 : Fin 3) = 2 := congrArg Prod.snd h1
  exact absurd h2 (by decide)

/-- The end of the side `1` of the new face `k` is the start of the outer side of the next one. -/
theorem vertex_inr_one (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (k : Fin 3) : (starSubdivision T f x).vertex (.inr k) 1 =
      (starSubdivision T f x).vertex (.inr (k + 1)) 0 := by
  have h : ∀ k : Fin 3, k - 1 = k + 1 - 2 := by decide
  exact ((starSubdivision T f x).vertex_eq_of_side_eq (f := .inr k) (g := .inr (k + 1)) (k := 1)
    (l := 2) (congrArg Sum.inr (h k)) (by simp)).1

/-- The new faces have the same vertex `2`. -/
theorem vertex_inr_two (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint)
    (k : Fin 3) : (starSubdivision T f x).vertex (.inr k) 2 =
      (starSubdivision T f x).vertex (.inr 0) 2 := by
  have h : ∀ k : Fin 3, k - 1 = k + 1 - 2 := by decide
  have key (k : Fin 3) : (starSubdivision T f x).vertex (.inr k) 2 =
      (starSubdivision T f x).vertex (.inr (k + 1)) 2 :=
    ((starSubdivision T f x).vertex_eq_of_side_eq (f := .inr k) (g := .inr (k + 1)) (k := 1)
      (l := 2) (congrArg Sum.inr (h k)) (by simp)).2
  fin_cases k
  · rfl
  · exact (key 0).symm
  · exact key 2

/-- The old vertices and the new vertex at the corners of the faces of the star subdivision. -/
def vertexLabel (T : Surface.IdealTriangulation S F E) (f : F) :
    ({g // g ≠ f} ⊕ Fin 3) × Fin 3 → Option T.Vertex
  | (.inl g, i) => some (T.vertex g i)
  | (.inr k, i) => if i = 2 then none else some (T.vertex f (k + i))

/-- The label of the start of an old side. -/
theorem vertexLabel_oldSide (T : Surface.IdealTriangulation S F E) (f : F) (m : F × Fin 3) :
    vertexLabel T f (oldSide f m) = some (T.vertex m.1 m.2) := by
  obtain ⟨g, i⟩ := m
  by_cases h : g = f
  · subst h
    simp [vertexLabel, oldSide]
  · simp [vertexLabel, oldSide, h]

/-- The label of the end of an old side. -/
theorem vertexLabel_oldSide_add_one (T : Surface.IdealTriangulation S F E) (f : F)
    (m : F × Fin 3) :
    vertexLabel T f ((oldSide f m).1, (oldSide f m).2 + 1) = some (T.vertex m.1 (m.2 + 1)) := by
  obtain ⟨g, i⟩ := m
  by_cases h : g = f
  · subst h
    simp [vertexLabel, oldSide]
  · simp [vertexLabel, oldSide, h]

/-- Glued corners have the same label. -/
theorem vertexLabel_eq_of_cornerGlued (T : Surface.IdealTriangulation S F E) (f : F)
    (p q : ({g // g ≠ f} ⊕ Fin 3) × Fin 3) (h : CornerGlued (starSide T.side f) p q) :
    vertexLabel T f p = vertexLabel T f q := by
  obtain ⟨l, hl, hne, hs⟩ := (cornerGlued_iff _ p q).1 h
  obtain ⟨b, i⟩ := q
  obtain rfl : i = l + 1 := hl
  rcases hb : starSide T.side f b l with e | j
  · obtain ⟨m, hm, rfl⟩ := exists_oldSide_eq (hs.trans hb)
    obtain ⟨n, hn, e⟩ := exists_oldSide_eq (p := (b, l)) hb
    obtain ⟨rfl, rfl⟩ : (oldSide f n).1 = b ∧ (oldSide f n).2 = l :=
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    rw [vertexLabel_oldSide, vertexLabel_oldSide_add_one,
      (T.vertex_eq_of_side_eq (hm.trans hn.symm) ?_).1]
    rintro e
    exact hne (congrArg (oldSide f) e)
  · have h1 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
    rcases starSide_eq_inr (hs.trans hb) with rfl | rfl <;>
      rcases starSide_eq_inr (p := (b, l)) hb with hq | hq <;>
      obtain ⟨rfl, rfl⟩ : b = _ ∧ l = _ := ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩
    · exact absurd rfl hne
    · simp [vertexLabel, h1]
    · simp [vertexLabel]
    · exact absurd rfl hne

/-- Property. The ideal vertices are the old ones and the new vertex, at which the three new faces
have their vertex `2`. -/
theorem exists_vertex_equiv (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint) :
    ∃ e : (starSubdivision T f x).Vertex ≃ Option T.Vertex,
      (∀ g i, e ((starSubdivision T f x).vertex (.inl g) i) = some (T.vertex g i)) ∧
      (∀ k, e ((starSubdivision T f x).vertex (.inr k) 0) = some (T.vertex f k)) ∧
      ∀ k, e ((starSubdivision T f x).vertex (.inr k) 2) = none := by
  let φ : (starSubdivision T f x).Vertex → Option T.Vertex :=
    IdealTriangulation.Vertex.lift _ (vertexLabel T f) (vertexLabel_eq_of_cornerGlued T f)
  let ψ : T.Vertex → (starSubdivision T f x).Vertex := IdealTriangulation.Vertex.lift T
    (fun m => (starSubdivision T f x).vertex (oldSide f m).1 (oldSide f m).2) fun m n h => by
      obtain ⟨l, hl, hne, hs⟩ := (cornerGlued_iff _ m n).1 h
      obtain ⟨b, i⟩ := n
      obtain rfl : i = l + 1 := hl
      refine ((starSubdivision T f x).vertex_eq_of_side_eq ((starSide_oldSide T.side f m).trans
        ((congrArg _ hs).trans (starSide_oldSide T.side f (b, l)).symm)) fun e =>
          hne (oldSide_injective f e)).1.trans ?_
      by_cases hb : b = f
      · subst hb
        simpa [oldSide] using vertex_inr_one T b x l
      · simp [oldSide, hb]
  have hψφ v : (φ v).elim ((starSubdivision T f x).vertex (.inr 0) 2) ψ = v := by
    obtain ⟨g | k, i, rfl⟩ := (starSubdivision T f x).exists_vertex_eq v
    · show (starSubdivision T f x).vertex (oldSide f (g.1, i)).1 (oldSide f (g.1, i)).2 = _
      simp [oldSide, g.2]
    · fin_cases i
      · show (starSubdivision T f x).vertex (oldSide f (f, k + 0)).1 (oldSide f (f, k + 0)).2 = _
        simp [oldSide]
      · show (starSubdivision T f x).vertex (oldSide f (f, k + 1)).1 (oldSide f (f, k + 1)).2 = _
        simpa [oldSide] using (vertex_inr_one T f x k).symm
      · exact (vertex_inr_two T f x k).symm
  have hφψ (v : Option T.Vertex) :
      φ (v.elim ((starSubdivision T f x).vertex (.inr 0) 2) ψ) = v := by
    rcases v with _ | v
    · rfl
    · obtain ⟨g, i, rfl⟩ := T.exists_vertex_eq v
      exact vertexLabel_oldSide T f (g, i)
  exact ⟨⟨φ, fun v => v.elim ((starSubdivision T f x).vertex (.inr 0) 2) ψ, hψφ, hφψ⟩, fun _ _ => rfl,
    fun k => congrArg (fun i => some (T.vertex f i)) (add_zero k), fun _ => rfl⟩

/-- Example. The triangle subdivided at an interior point: the sides of the three faces. -/
theorem side_triangle (h : ∀ e, ∃ f k, IdealTriangulation.triangleSide f k = e)
    (h' : SideLeTwo IdealTriangulation.triangleSide) (x : InteriorPoint) (k : Fin 3) :
    (starSubdivision (.ofSide IdealTriangulation.triangleSide h h') () x).side (.inr k) =
      ![.inl k, .inr (k + 2), .inr (k + 1)] := by
  funext i
  have h1 : ∀ k : Fin 3, k - 1 = k + 2 := by decide
  have h2 : ∀ k : Fin 3, k - 2 = k + 1 := by decide
  fin_cases i
  · rfl
  · exact congrArg Sum.inr (h1 k)
  · exact congrArg Sum.inr (h2 k)

end StarSubdivisionSanity

end Published.IdealTriangulation
