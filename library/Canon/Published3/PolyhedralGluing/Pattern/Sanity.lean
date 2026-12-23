import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Lemmas.Links3.PolyhedralGluing.SimplePattern

/-!
# Tests for boundary patterns on gluings of polyhedra

* Two balls with a common disc in their surfaces: all edges lie in the boundary, also as sides of
  glued faces.  The circle between the two other discs has one vertex, and the boundary patterns are
  the circle, its vertex and the empty pattern.
* A gluing of all faces has no edge in the boundary, and so it has only the empty boundary pattern.
* At every edge of a boundary pattern there is a face in the boundary, and an edge has its ends in
  the pattern.
-/

namespace Published3.PatternedGluing.Sanity

open PolyhedralGluing

/-- Example. The loop where the two balls meet lies in the boundary, also as a side of the glued
faces. -/
theorem isBoundaryEdge_twoBalls (d : Bool × Bool) : twoBalls.IsBoundaryEdge d := by
  obtain ⟨_ | _, b⟩ := d
  · exact ⟨1, one_mem _, by revert b; decide⟩
  · exact ⟨twoBalls.flip, Subgroup.subset_closure (Or.inl rfl), by revert b; decide⟩

/-- Example. The loop where the two balls meet as a boundary pattern. -/
def circle : PatternedGluing (Bool × Bool) :=
  ofEdges twoBalls Set.univ (fun _ _ => trivial) (fun _ _ => trivial) fun _ _ =>
    isBoundaryEdge_twoBalls _

/-- The two balls have one vertex. -/
theorem vertexOf_twoBalls (d : Bool × Bool) :
    twoBalls.vertexOf d = twoBalls.vertexOf (false, false) := by
  have h1 (b : Bool) : twoBalls.vertexOf (false, b) = twoBalls.vertexOf (true, b) :=
    twoBalls.vertexOf_next_flip (true, b)
  have h2 : twoBalls.vertexOf (true, true) = twoBalls.vertexOf (true, false) :=
    twoBalls.vertexOf_next_glue (d := (true, false)) (by decide)
  obtain ⟨_ | _, _ | _⟩ := d
  · rfl
  · rw [h1, h2, h1]
  · rw [h1]
  · rw [h2, h1]

/-- Example. The vertex where the two balls meet as a boundary pattern without edges. -/
def point : PatternedGluing (Bool × Bool) :=
  ofVertices twoBalls {twoBalls.vertexOf (false, false)} fun _ h => ⟨(false, false), rfl, h.symm⟩

variable {D : Type*} [Finite D]

/-- Property. Whether an edge lies in the boundary can be seen from any of its darts. -/
theorem isBoundaryEdge_iff (G : PolyhedralGluing D) (d : D) :
    (G.IsBoundaryEdge (G.flip d) ↔ G.IsBoundaryEdge d) ∧
      (G.IsBoundaryEdge (G.glue d) ↔ G.IsBoundaryEdge d) := by
  have h : ∀ s ∈ Subgroup.closure {G.flip, G.glue},
      G.IsBoundaryEdge (s d) ↔ G.IsBoundaryEdge d := by
    refine fun s hs => ⟨fun ⟨t, ht, h⟩ => ⟨t * s, mul_mem ht hs, h⟩, fun ⟨t, ht, h⟩ =>
      ⟨t * s⁻¹, mul_mem ht (inv_mem hs), ?_⟩⟩
    simpa using h
  exact ⟨h _ (Subgroup.subset_closure (Or.inl rfl)), h _ (Subgroup.subset_closure (Or.inr rfl))⟩

/-- Property. When all faces are glued the boundary is empty, and so is every boundary pattern. -/
theorem patternVertices_eq_empty (P : PatternedGluing D) (h : ∀ d, P.glue d ≠ d) :
    P.patternVertices = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hv => (P.exists_glue_eq hv).elim fun _ hd => h _ hd.1

/-- Property. A boundary pattern with an edge has a vertex. -/
theorem pattern_eq_empty (P : PatternedGluing D) (h : P.patternVertices = ∅) : P.pattern = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hd => (h ▸ P.vertexOf_mem hd : _ ∈ (∅ : Set _))

/-- Property. Every edge of the boundary pattern is a side of a face in the boundary. -/
theorem exists_of_mem_pattern (P : PatternedGluing D) {d : D} (hd : d ∈ P.pattern) :
    ∃ e ∈ P.pattern, P.glue e = e := by
  obtain ⟨s, hs, h⟩ := P.isBoundaryEdge hd
  have h1 : ∀ e, s e ∈ P.pattern ↔ e ∈ P.pattern := by
    clear h
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain rfl | rfl := hs
      · exact fun e => ⟨fun h => P.flip_flip e ▸ P.flip_mem_pattern h, P.flip_mem_pattern⟩
      · exact fun e => ⟨fun h => P.glue_glue e ▸ P.glue_mem_pattern h, P.glue_mem_pattern⟩
    | one => exact fun _ => Iff.rfl
    | mul s t _ _ hs ht => exact fun e => (hs _).trans (ht e)
    | inv s _ hs => exact fun e => (hs _).symm.trans (by simp)
  exact ⟨s d, (h1 d).2 hd, h⟩

/-- Example. The boundary patterns on the two balls are the circle, its vertex and the empty one. -/
theorem eq_of_toPolyhedralGluing_eq (P : PatternedGluing (Bool × Bool))
    (h : P.toPolyhedralGluing = twoBalls) : P = circle ∨ P = point ∨ P = ofGluing twoBalls := by
  obtain ⟨G, A, V, h1, h2, h3, h4, h5⟩ := P
  obtain rfl : G = twoBalls := h
  have hV : V = ∅ ∨ V = {twoBalls.vertexOf (false, false)} :=
    Set.subset_singleton_iff_eq.1 fun v _ => by
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective v
      exact vertexOf_twoBalls d
  have hA : A = ∅ ∨ A = Set.univ := by
    have hf : ∀ c b, (c, b) ∈ A → (!c, b) ∈ A := fun c b h => h1 h
    have hg : ∀ b, (true, b) ∈ A → (true, !b) ∈ A := fun b h => by simpa [twoBalls] using h2 h
    refine (Set.eq_empty_or_nonempty A).imp_right fun ⟨d, hd⟩ => Set.eq_univ_of_forall fun e => ?_
    have h0 : (true, true) ∈ A := by
      obtain ⟨_ | _, _ | _⟩ := d
      exacts [hg _ (hf _ _ hd), hf _ _ hd, hg _ hd, hd]
    obtain ⟨_ | _, _ | _⟩ := e
    exacts [hf _ _ (hg _ h0), hf _ _ h0, hg _ h0, h0]
  obtain rfl | rfl := hV
  · obtain rfl | rfl := hA
    · exact Or.inr (Or.inr rfl)
    · exact (h4 (Set.mem_univ (true, true))).elim
  · obtain rfl | rfl := hA
    · exact Or.inr (Or.inl rfl)
    · have h : twoBalls.vertexOf '' Set.univ = {twoBalls.vertexOf (false, false)} :=
        Set.eq_singleton_iff_nonempty_unique_mem.2
          ⟨⟨_, (false, false), trivial, rfl⟩, fun _ ⟨d, _, hd⟩ => hd ▸ vertexOf_twoBalls d⟩
      simp [circle, ofEdges, h]

end Published3.PatternedGluing.Sanity
