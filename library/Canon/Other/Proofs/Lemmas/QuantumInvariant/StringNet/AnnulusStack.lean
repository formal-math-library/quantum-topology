import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.RadialMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Shear

/-!
# Stacked annulus graphs

The parts of two stacked annulus graphs lie in different rings: the pushed graph within `3/2` of
the origin, its straight pieces up to the junctions at `13/8`, those of the other up to `7/4` and
the squeezed graph beyond. So the stack is again a coloured graph.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Annulus

variable {V W : BoundaryValue Circle C}
  (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))

/-- The boundary points of the annulus have norm `1` or `2`. -/
theorem norm_annulusValue_point (b : Fin (annulusValue V W).size) :
    ‖(annulusValue V W).point b‖ = 1 ∧ (∃ x, b = (annulusEnd V W).symm (.inl x)) ∨
      ‖(annulusValue V W).point b‖ = 2 ∧ ∃ x, b = (annulusEnd V W).symm (.inr x) := by
  obtain ⟨y, rfl⟩ := (annulusEnd V W).symm.surjective b
  rcases y with x | x
  · exact .inl ⟨by norm_num [norm_annulusPoint], x, rfl⟩
  · exact .inr ⟨by norm_num [norm_annulusPoint], x, rfl⟩

/-- The vertices lie in the open annulus. -/
theorem ColouredGraph.vertex_mem_annulus (v : Fin G.numVertices) : G.vertex v ∈ annulus := by
  obtain ⟨h, hh, ⟨z, hz, hze⟩, -⟩ := G.star v
  exact hze ▸ (hh.mapsTo hz).1

/-- The edges lie in the closed annulus. -/
theorem ColouredGraph.edge_mem_closedAnnulus (e : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : G.edge e t ∈ closedAnnulus := by
  have hsub : annulus ⊆ closedAnnulus := fun z hz => ⟨hz.1.le, hz.2.le⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, G.edge_zero]
    exact hsub (G.vertex_mem_annulus _)
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · rw [h1, G.edge_one]
    rcases G.target e with v | b
    · exact hsub (G.vertex_mem_annulus v)
    · show 1 ≤ ‖(annulusValue V W).point b‖ ∧ ‖(annulusValue V W).point b‖ ≤ 2
      rcases norm_annulusValue_point b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  · exact hsub (G.edge_mem e t ⟨h0, h1⟩).1.1

/-- An edge inside stays in the open annulus; at its end it does so unless it is a leg. -/
theorem ColouredGraph.edge_mem_annulus (e : Fin G.numEdges) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    G.edge e t ∈ annulus := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, G.edge_zero]
    exact G.vertex_mem_annulus _
  · exact (G.edge_mem e t ⟨h0, ht.2⟩).1.1

/-- Two points of edges short of their ends, away from the starts, coincide only if they are the
same; so do the ends of legs. -/
theorem ColouredGraph.edge_inj {e e' : Fin G.numEdges} {s s' : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hs' : s' ∈ Ioc (0 : ℝ) 1) (hl : s = 1 → ∃ b, G.target e = .inr b)
    (hl' : s' = 1 → ∃ b, G.target e' = .inr b) (h : G.edge e s = G.edge e' s') :
    e = e' ∧ s = s' := by
  have hin : ∀ {e : Fin G.numEdges} {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → ∀ b,
      G.edge e r ≠ (annulusValue V W).point b :=
    fun hr b hb => (G.edge_mem _ _ hr).2 (Or.inr ⟨b, hb.symm⟩)
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · obtain ⟨b, hb⟩ := hl h1
    rw [h1, G.edge_one, hb] at h
    rcases eq_or_lt_of_le hs'.2 with h1' | h1'
    · obtain ⟨b', hb'⟩ := hl' h1'
      rw [h1', G.edge_one, hb'] at h
      obtain rfl : b = b' := (annulusValue V W).point_injective h
      exact ⟨(G.existsUnique_leg b).unique hb hb', h1.trans h1'.symm⟩
    · exact absurd h.symm (hin ⟨hs'.1, h1'⟩ b)
  rcases eq_or_lt_of_le hs'.2 with h1' | h1'
  · obtain ⟨b', hb'⟩ := hl' h1'
    rw [h1', G.edge_one, hb'] at h
    exact absurd h (hin ⟨hs.1, h1⟩ b')
  by_cases hee : e = e'
  · subst hee
    exact ⟨rfl, G.edge_injOn e ⟨hs.1, h1⟩ ⟨hs'.1, h1'⟩ h⟩
  · exact absurd h (G.edge_disjoint e e' hee s ⟨hs.1, h1⟩ s' ⟨hs'.1, h1'⟩)

end Annulus

/-- Inner radii: `(1, 2)` goes into `(1, 3/2)` and `2` to `3/2`. -/
theorem innerRadius_mem {r : ℝ} :
    (r ∈ Icc (1 : ℝ) 2 → innerRadius r ∈ Icc (1 : ℝ) (3 / 2)) ∧
      (r ∈ Ioo (1 : ℝ) 2 → innerRadius r ∈ Ioo (1 : ℝ) (3 / 2)) ∧
      innerRadius 1 = 1 ∧ innerRadius 2 = 3 / 2 := by
  have m := isRadiusChange_innerRadius.strictMono
  have h1 : innerRadius 1 = 1 := by norm_num [innerRadius]
  have h2 : innerRadius 2 = 3 / 2 := by norm_num [innerRadius]
  exact ⟨fun h => ⟨h1 ▸ m.monotone h.1, h2 ▸ m.monotone h.2⟩,
    fun h => ⟨h1 ▸ m h.1, h2 ▸ m h.2⟩, h1, h2⟩

/-- Outer radii: `(1, 2)` goes into `(7/4, 2)`, `1` to `7/4` and `2` to `2`. -/
theorem outerRadius_mem {r : ℝ} :
    (r ∈ Icc (1 : ℝ) 2 → outerRadius r ∈ Icc (7 / 4 : ℝ) 2) ∧
      (r ∈ Ioo (1 : ℝ) 2 → outerRadius r ∈ Ioo (7 / 4 : ℝ) 2) ∧
      outerRadius 1 = 7 / 4 ∧ outerRadius 2 = 2 := by
  have m := isRadiusChange_outerRadius.strictMono
  have h1 : outerRadius 1 = 7 / 4 := by norm_num [outerRadius]
  have h2 : outerRadius 2 = 2 := by norm_num [outerRadius]
  exact ⟨fun h => ⟨h1 ▸ m.monotone h.1, h2 ▸ m.monotone h.2⟩,
    fun h => ⟨h1 ▸ m h.1, h2 ▸ m h.2⟩, h1, h2⟩

variable [PivotalCategory C] {V W X : BoundaryValue Circle C}
  (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))
  (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X))

namespace Stack

/-- The vertices of a stack. -/
abbrev Place : Type :=
  (Fin G.numVertices ⊕ Σ _ : Unit, Fin F.numVertices) ⊕ Σ _ : Unit, Fin W.size

/-- The edges of a stack. -/
abbrev Arc : Type := Fin G.numEdges ⊕ Σ _ : Unit, Fin F.numEdges

/-- The number of a vertex of the stack. -/
def place : Place G F ≃ Fin (stackData G F).numVertices :=
  Fintype.equivFin ((Fin G.numVertices ⊕ Σ _ : Unit, Fin F.numVertices) ⊕ Σ _ : Unit, Fin W.size)

/-- The number of an edge of the stack. -/
def arc : Arc G F ≃ Fin (stackData G F).numEdges :=
  Fintype.equivFin (Fin G.numEdges ⊕ Σ _ : Unit, Fin F.numEdges)

/-- The vertex from the inner graph. -/
abbrev innerVertex (p : Fin G.numVertices) : Fin (stackData G F).numVertices :=
  place G F (.inl (.inl p))

/-- The vertex from the outer graph. -/
abbrev outerVertex (p : Fin F.numVertices) : Fin (stackData G F).numVertices :=
  place G F (.inl (.inr ⟨(), p⟩))

/-- A junction. -/
abbrev junction (x : Fin W.size) : Fin (stackData G F).numVertices := place G F (.inr ⟨(), x⟩)

/-- The edge from the inner graph. -/
abbrev innerEdge (e : Fin G.numEdges) : Fin (stackData G F).numEdges := arc G F (.inl e)

/-- The edge from the outer graph. -/
abbrev outerEdge (e : Fin F.numEdges) : Fin (stackData G F).numEdges := arc G F (.inr ⟨(), e⟩)

/-- The leg of the inner graph to a junction. -/
def innerLeg (x : Fin W.size) : Fin G.numEdges := G.leg ((annulusEnd V W).symm (.inr x))

/-- The leg of the outer graph to a junction. -/
def outerLeg (x : Fin W.size) : Fin F.numEdges := F.leg ((annulusEnd W X).symm (.inl x))

theorem exists_place (v : Fin (stackData G F).numVertices) :
    (∃ p, v = innerVertex G F p) ∨ (∃ p, v = outerVertex G F p) ∨ ∃ x, v = junction G F x := by
  obtain ⟨(p | ⟨⟨⟩, p⟩) | ⟨⟨⟩, x⟩, rfl⟩ := (place G F).surjective v
  exacts [.inl ⟨p, rfl⟩, .inr (.inl ⟨p, rfl⟩), .inr (.inr ⟨x, rfl⟩)]

theorem exists_arc (e : Fin (stackData G F).numEdges) :
    (∃ f, e = innerEdge G F f) ∨ ∃ f, e = outerEdge G F f := by
  obtain ⟨f | ⟨⟨⟩, f⟩, rfl⟩ := (arc G F).surjective e
  exacts [.inl ⟨f, rfl⟩, .inr ⟨f, rfl⟩]

theorem vertex_inner (p : Fin G.numVertices) :
    (stackData G F).vertex (innerVertex G F p) = radialMap innerRadius (G.vertex p) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype, innerVertex, place]
  erw [Equiv.symm_apply_apply]
  exact collarShrink_id (G.vertex_mem_annulus p).2.le

theorem vertex_outer (p : Fin F.numVertices) :
    (stackData G F).vertex (outerVertex G F p) = radialMap outerRadius (F.vertex p) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  rfl

theorem vertex_junction (x : Fin W.size) :
    (stackData G F).vertex (junction G F x) = annulusPoint (W.point x) (3 / 8) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  rfl

theorem colour_inner (e : Fin G.numEdges) :
    (stackData G F).colour (innerEdge G F e) = G.colour e := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  rfl

theorem colour_outer (e : Fin F.numEdges) :
    (stackData G F).colour (outerEdge G F e) = F.colour e := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  rfl

theorem source_inner (e : Fin G.numEdges) :
    (stackData G F).source (innerEdge G F e) = innerVertex G F (G.source e) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  rfl

theorem source_outer (e : Fin F.numEdges) :
    (stackData G F).source (outerEdge G F e) = outerVertex G F (F.source e) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  rfl

theorem halfEdges_inner (p : Fin G.numVertices) :
    (stackData G F).halfEdges (innerVertex G F p) =
      (G.halfEdges p).map fun a => (innerEdge G F a.1, a.2) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  exact List.map_map

theorem halfEdges_outer (p : Fin F.numVertices) :
    (stackData G F).halfEdges (outerVertex G F p) =
      (F.halfEdges p).map fun a => (outerEdge G F a.1, a.2) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  exact List.map_map

theorem halfEdges_junction (x : Fin W.size) :
    (stackData G F).halfEdges (junction G F x) =
      [(innerEdge G F (innerLeg G x), false), (outerEdge G F (outerLeg F x), false)] := by
  simp only [stackData, collarInsertion, GraphData.ofFintype]
  erw [Equiv.symm_apply_apply]
  simp [stackEnds, innerLeg, outerLeg]
  exact ⟨rfl, rfl⟩

theorem target_inner (e : Fin G.numEdges) :
    (stackData G F).target (innerEdge G F e) =
      (((G.target e).elim (fun p => .inl (.inl (.inl p))) fun b =>
        (stackEnds V W b).elim (fun x => .inr ((stackEnds V X).symm (.inl x)))
          fun x => .inl (.inr x)) :
        Place G F ⊕ Fin (annulusValue V X).size).map (place G F) id := by
  simp only [stackData, collarInsertion, GraphData.ofFintype, innerEdge, arc, place]
  erw [Equiv.symm_apply_apply]
  rfl

theorem target_outer (e : Fin F.numEdges) :
    (stackData G F).target (outerEdge G F e) =
      (((F.target e).elim (fun p => .inl (.inl (.inr ⟨(), p⟩))) fun b =>
        (annulusEnd W X b).elim (fun x => .inl (.inr ⟨(), x⟩))
          fun x => .inr ((stackEnds V X).symm (.inr ⟨(), x⟩))) :
        Place G F ⊕ Fin (annulusValue V X).size).map (place G F) id := by
  simp only [stackData, collarInsertion, GraphData.ofFintype, outerEdge, arc, place]
  erw [Equiv.symm_apply_apply]
  rfl

theorem edge_inner (e : Fin G.numEdges) :
    (stackData G F).edge (innerEdge G F e) =
      ((G.target e).elim (fun _ => none)
          (fun b => (stackEnds V W b).elim (fun _ => none) some)).elim
        (fun t => collarShrink (fun _ : Unit => (id : ℂ → ℂ)) (G.edge e t))
        fun x => joinPaths (fun t => collarShrink (fun _ : Unit => (id : ℂ → ℂ)) (G.edge e t))
          fun t => annulusPoint (W.point x.2) (1 / 2 - t / 8) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype, innerEdge, arc]
  erw [Equiv.symm_apply_apply]
  simp only [Sum.elim_inl]
  split <;> simp_all

theorem edge_outer (e : Fin F.numEdges) :
    (stackData G F).edge (outerEdge G F e) =
      ((F.target e).elim (fun _ => none)
          (fun b => (annulusEnd W X b).elim some fun _ => none)).elim
        (fun t => radialMap outerRadius (F.edge e t))
        fun x => joinPaths (fun t => radialMap outerRadius (F.edge e t))
          fun t => annulusPoint (W.point x) (1 / 4 + t / 8) := by
  simp only [stackData, collarInsertion, GraphData.ofFintype, outerEdge, arc]
  erw [Equiv.symm_apply_apply]
  simp only [Sum.elim_inr]
  split <;> simp_all

/-- An edge of the inner graph is the leg to a junction, or it leads to a vertex or to the inner
circle. -/
theorem inner_cases (e : Fin G.numEdges) :
    (∃ x, e = innerLeg G x ∧ G.target e = .inr ((annulusEnd V W).symm (.inr x)) ∧
      (stackData G F).target (innerEdge G F e) = .inl (junction G F x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData G F).edge (innerEdge G F e) t =
        if t ≤ 1 / 2 then radialMap innerRadius (G.edge e (2 * t))
        else annulusPoint (W.point x) (5 / 8 - t / 4)) ∨
    ((∀ x, e ≠ innerLeg G x) ∧
      ((∃ v, G.target e = .inl v ∧
          (stackData G F).target (innerEdge G F e) = .inl (innerVertex G F v)) ∨
        ∃ x, G.target e = .inr ((annulusEnd V W).symm (.inl x)) ∧
          (stackData G F).target (innerEdge G F e) = .inr ((annulusEnd V X).symm (.inl x))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData G F).edge (innerEdge G F e) t =
        radialMap innerRadius (G.edge e t)) := by
  have hR : ∀ t ∈ Icc (0 : ℝ) 1, collarShrink (fun _ : Unit => (id : ℂ → ℂ)) (G.edge e t) =
      radialMap innerRadius (G.edge e t) :=
    fun t ht => collarShrink_id (G.edge_mem_closedAnnulus e ht).2
  rcases htgt : G.target e with v | b
  · refine .inr ⟨fun x hx => ?_, .inl ⟨v, rfl, ?_⟩, fun t ht => ?_⟩
    · rw [hx, innerLeg, G.target_leg] at htgt
      exact Sum.inr_ne_inl htgt
    · simp [target_inner, htgt]
    · simpa [edge_inner, htgt] using hR t ht
  obtain ⟨x | x, rfl⟩ := (annulusEnd V W).symm.surjective b
  · refine .inr ⟨fun y hy => ?_, .inr ⟨x, rfl, ?_⟩, fun t ht => ?_⟩
    · rw [hy, innerLeg, G.target_leg] at htgt
      simpa using (annulusEnd V W).symm.injective (Sum.inr_injective htgt)
    · simp [target_inner, stackEnds, htgt]
    · simpa [edge_inner, stackEnds, htgt] using hR t ht
  · refine .inl ⟨x, (G.existsUnique_leg _).unique htgt (G.target_leg _), rfl, ?_, fun t ht => ?_⟩
    · simp [target_inner, stackEnds, htgt]
    · simp only [edge_inner, htgt, Sum.elim_inr, stackEnds, Equiv.trans_apply,
        Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.uniqueSigma_symm_apply,
        Option.elim_some, joinPaths]
      split_ifs with h
      · exact hR _ ⟨by linarith [ht.1], by linarith⟩
      · congr 1
        ring

/-- An edge of the outer graph is the leg to a junction, or it leads to a vertex or to the outer
circle. -/
theorem outer_cases (e : Fin F.numEdges) :
    (∃ x, e = outerLeg F x ∧ F.target e = .inr ((annulusEnd W X).symm (.inl x)) ∧
      (stackData G F).target (outerEdge G F e) = .inl (junction G F x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData G F).edge (outerEdge G F e) t =
        if t ≤ 1 / 2 then radialMap outerRadius (F.edge e (2 * t))
        else annulusPoint (W.point x) (1 / 8 + t / 4)) ∨
    ((∀ x, e ≠ outerLeg F x) ∧
      ((∃ v, F.target e = .inl v ∧
          (stackData G F).target (outerEdge G F e) = .inl (outerVertex G F v)) ∨
        ∃ x, F.target e = .inr ((annulusEnd W X).symm (.inr x)) ∧
          (stackData G F).target (outerEdge G F e) = .inr ((annulusEnd V X).symm (.inr x))) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (stackData G F).edge (outerEdge G F e) t =
        radialMap outerRadius (F.edge e t)) := by
  rcases htgt : F.target e with v | b
  · refine .inr ⟨fun x hx => ?_, .inl ⟨v, rfl, ?_⟩, fun t ht => ?_⟩
    · rw [hx, outerLeg, F.target_leg] at htgt
      exact Sum.inr_ne_inl htgt
    · simp [target_outer, htgt]
    · simp [edge_outer, htgt]
  obtain ⟨x | x, rfl⟩ := (annulusEnd W X).symm.surjective b
  · refine .inl ⟨x, (F.existsUnique_leg _).unique htgt (F.target_leg _), rfl, ?_, fun t ht => ?_⟩
    · simp [target_outer, htgt]
    · simp only [edge_outer, htgt, Sum.elim_inr, Equiv.apply_symm_apply, Sum.elim_inl,
        Option.elim_some, joinPaths]
      split_ifs with h
      · rfl
      · congr 1
        ring
  · refine .inr ⟨fun y hy => ?_, .inr ⟨x, rfl, ?_⟩, fun t ht => ?_⟩
    · rw [hy, outerLeg, F.target_leg] at htgt
      simpa using (annulusEnd W X).symm.injective (Sum.inr_injective htgt)
    · simp [target_outer, stackEnds, htgt]; rfl
    · simp [edge_outer, htgt]

open Classical in
/-- The part of its edge in the stack that an edge of the inner graph fills. -/
def innerScale (e : Fin G.numEdges) : ℝ := if ∃ x, e = innerLeg G x then 1 / 2 else 1

open Classical in
/-- The part of its edge in the stack that an edge of the outer graph fills. -/
def outerScale (e : Fin F.numEdges) : ℝ := if ∃ x, e = outerLeg F x then 1 / 2 else 1

theorem norm_vertex_inner (p : Fin G.numVertices) :
    ‖(stackData G F).vertex (innerVertex G F p)‖ ∈ Ioo (1 : ℝ) (3 / 2) := by
  rw [vertex_inner, norm_radialMap isRadiusChange_innerRadius]
  exact innerRadius_mem.2.1 (G.vertex_mem_annulus p)

theorem norm_vertex_outer (p : Fin F.numVertices) :
    ‖(stackData G F).vertex (outerVertex G F p)‖ ∈ Ioo (7 / 4 : ℝ) 2 := by
  rw [vertex_outer, norm_radialMap isRadiusChange_outerRadius]
  exact outerRadius_mem.2.1 (F.vertex_mem_annulus p)

theorem norm_vertex_junction (x : Fin W.size) :
    ‖(stackData G F).vertex (junction G F x)‖ = 13 / 8 := by
  rw [vertex_junction, norm_annulusPoint _ (by norm_num)]
  norm_num

/-- A point inside an edge of the inner graph in the stack: in the pushed graph within `3/2`,
exactly there only at the end of a leg to a junction, or on the straight piece up to `13/8`. -/
theorem inner_point (e : Fin G.numEdges) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∃ s ∈ Ioc (0 : ℝ) 1, t = innerScale G e * s ∧ (s = 1 → ∃ b, G.target e = .inr b) ∧
      (stackData G F).edge (innerEdge G F e) t = radialMap innerRadius (G.edge e s) ∧
      1 < innerRadius ‖G.edge e s‖ ∧ innerRadius ‖G.edge e s‖ ≤ 3 / 2 ∧
      (s < 1 → innerRadius ‖G.edge e s‖ < 3 / 2) ∧
      (s = 1 → innerRadius ‖G.edge e s‖ = 3 / 2)) ∨
    ∃ x, e = innerLeg G x ∧ 1 / 2 < t ∧
      (stackData G F).edge (innerEdge G F e) t = annulusPoint (W.point x) (5 / 8 - t / 4) ∧
      ‖(stackData G F).edge (innerEdge G F e) t‖ = 11 / 8 + t / 4 := by
  have hlt : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → innerRadius ‖G.edge e s‖ ∈ Ioo (1 : ℝ) (3 / 2) :=
    fun hs => innerRadius_mem.2.1 (G.edge_mem_annulus e hs)
  rcases inner_cases G F e with ⟨x, he, htgt, -, hedge⟩ | ⟨hne, -, hedge⟩
  · have hscale : innerScale G e = 1 / 2 := if_pos ⟨x, he⟩
    rcases le_or_gt t (1 / 2) with h | h
    · refine .inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by rw [hscale]; ring,
        fun _ => ⟨_, htgt⟩, by rw [hedge t (Ioo_subset_Icc_self ht), if_pos h], ?_⟩
      rcases eq_or_lt_of_le (show 2 * t ≤ 1 by linarith) with h1 | h1
      · have h2 : innerRadius ‖G.edge e (2 * t)‖ = 3 / 2 := by
          rw [h1, G.edge_one, htgt, Sum.elim_inr, annulusValue_point, Sum.elim_inr,
            norm_annulusPoint _ (by norm_num), sub_zero]
          exact (innerRadius_mem (r := 2)).2.2.2
        exact ⟨by rw [h2]; norm_num, h2.le, fun h' => absurd h1 h'.ne, fun _ => h2⟩
      · have h2 := hlt ⟨by linarith [ht.1], h1⟩
        exact ⟨h2.1, h2.2.le, fun _ => h2.2, fun h' => absurd h' h1.ne⟩
    · refine .inr ⟨x, he, h, by rw [hedge t (Ioo_subset_Icc_self ht), if_neg h.not_ge], ?_⟩
      rw [hedge t (Ioo_subset_Icc_self ht), if_neg h.not_ge,
        norm_annulusPoint _ (by linarith [ht.1])]
      ring
  · have hscale : innerScale G e = 1 := if_neg fun ⟨x, hx⟩ => hne x hx
    have h2 := hlt ⟨ht.1.le, ht.2⟩
    exact .inl ⟨t, ⟨ht.1, ht.2.le⟩, by rw [hscale, one_mul], fun h' => absurd h' ht.2.ne,
      hedge t (Ioo_subset_Icc_self ht), h2.1, h2.2.le, fun _ => h2.2,
      fun h' => absurd h' ht.2.ne⟩

/-- A point inside an edge of the outer graph in the stack: in the squeezed graph beyond `7/4`,
exactly there only at the end of a leg to a junction, or on the straight piece down to `13/8`. -/
theorem outer_point (e : Fin F.numEdges) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∃ s ∈ Ioc (0 : ℝ) 1, t = outerScale F e * s ∧ (s = 1 → ∃ b, F.target e = .inr b) ∧
      (stackData G F).edge (outerEdge G F e) t = radialMap outerRadius (F.edge e s) ∧
      outerRadius ‖F.edge e s‖ < 2 ∧ 7 / 4 ≤ outerRadius ‖F.edge e s‖ ∧
      (s < 1 → 7 / 4 < outerRadius ‖F.edge e s‖) ∧
      (s = 1 → outerRadius ‖F.edge e s‖ = 7 / 4)) ∨
    ∃ x, e = outerLeg F x ∧ 1 / 2 < t ∧
      (stackData G F).edge (outerEdge G F e) t = annulusPoint (W.point x) (1 / 8 + t / 4) ∧
      ‖(stackData G F).edge (outerEdge G F e) t‖ = 15 / 8 - t / 4 := by
  have hlt : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → outerRadius ‖F.edge e s‖ ∈ Ioo (7 / 4 : ℝ) 2 :=
    fun hs => outerRadius_mem.2.1 (F.edge_mem_annulus e hs)
  rcases outer_cases G F e with ⟨x, he, htgt, -, hedge⟩ | ⟨hne, -, hedge⟩
  · have hscale : outerScale F e = 1 / 2 := if_pos ⟨x, he⟩
    rcases le_or_gt t (1 / 2) with h | h
    · refine .inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by rw [hscale]; ring,
        fun _ => ⟨_, htgt⟩, by rw [hedge t (Ioo_subset_Icc_self ht), if_pos h], ?_⟩
      rcases eq_or_lt_of_le (show 2 * t ≤ 1 by linarith) with h1 | h1
      · have h2 : outerRadius ‖F.edge e (2 * t)‖ = 7 / 4 := by
          rw [h1, F.edge_one, htgt, Sum.elim_inr, annulusValue_point, Sum.elim_inl,
            norm_annulusPoint _ (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num]
          exact (outerRadius_mem (r := 1)).2.2.1
        exact ⟨by rw [h2]; norm_num, h2.ge, fun h' => absurd h1 h'.ne, fun _ => h2⟩
      · have h2 := hlt ⟨by linarith [ht.1], h1⟩
        exact ⟨h2.2, h2.1.le, fun _ => h2.1, fun h' => absurd h' h1.ne⟩
    · refine .inr ⟨x, he, h, by rw [hedge t (Ioo_subset_Icc_self ht), if_neg h.not_ge], ?_⟩
      rw [hedge t (Ioo_subset_Icc_self ht), if_neg h.not_ge,
        norm_annulusPoint _ (by linarith [ht.2])]
      ring
  · have hscale : outerScale F e = 1 := if_neg fun ⟨x, hx⟩ => hne x hx
    have h2 := hlt ⟨ht.1.le, ht.2⟩
    exact .inl ⟨t, ⟨ht.1, ht.2.le⟩, by rw [hscale, one_mul], fun h' => absurd h' ht.2.ne,
      hedge t (Ioo_subset_Icc_self ht), h2.2, h2.1.le, fun _ => h2.1,
      fun h' => absurd h' ht.2.ne⟩

/-- The norm of a point inside an edge of the inner graph in the stack. -/
theorem norm_inner_point (e : Fin G.numEdges) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(stackData G F).edge (innerEdge G F e) t‖ ∈ Ioo (1 : ℝ) (13 / 8) := by
  rcases inner_point G F e ht with ⟨s, -, -, -, h, h1, h2, -, -⟩ | ⟨x, -, h1, -, h⟩
  · rw [h, norm_radialMap isRadiusChange_innerRadius]
    exact ⟨h1, h2.trans_lt (by norm_num)⟩
  · rw [h]
    exact ⟨by linarith, by linarith [ht.2]⟩

/-- The norm of a point inside an edge of the outer graph in the stack. -/
theorem norm_outer_point (e : Fin F.numEdges) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(stackData G F).edge (outerEdge G F e) t‖ ∈ Ioo (13 / 8 : ℝ) 2 := by
  rcases outer_point G F e ht with ⟨s, -, -, -, h, h1, h2, -, -⟩ | ⟨x, -, h1, -, h⟩
  · rw [h, norm_radialMap isRadiusChange_outerRadius]
    exact ⟨lt_of_lt_of_le (by norm_num) h2, h1⟩
  · rw [h]
    exact ⟨by linarith [ht.2], by linarith⟩

/-- Points inside edges of a stack coincide only if they are the same. -/
theorem edge_inj {e e' : Fin (stackData G F).numEdges} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : (stackData G F).edge e t = (stackData G F).edge e' t') : e = e' ∧ t = t' := by
  have hn := congrArg norm h
  rcases exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩ <;>
    rcases exists_arc G F e' with ⟨f', rfl⟩ | ⟨f', rfl⟩
  · rcases inner_point G F f ht with ⟨s, hs, hts, hl, hp, -, h2, h3, h4⟩ | ⟨x, hx, h1, hp, hp'⟩ <;>
      rcases inner_point G F f' ht' with
        ⟨s', hs', hts', hl', hq, -, h2', h3', h4'⟩ | ⟨x', hx', h1', hq, hq'⟩
    · rw [hp, hq] at h
      obtain ⟨rfl, rfl⟩ := G.edge_inj hs hs' hl hl'
        (radialMap_injective isRadiusChange_innerRadius h)
      exact ⟨rfl, hts.trans hts'.symm⟩
    · rw [hp, norm_radialMap isRadiusChange_innerRadius, hq'] at hn
      linarith
    · rw [hp', hq, norm_radialMap isRadiusChange_innerRadius] at hn
      linarith
    · rw [hp', hq'] at hn
      obtain rfl : t = t' := by linarith
      rw [hp, hq] at h
      obtain rfl : x = x' := W.point_injective (annulusPoint_injective (by linarith [ht.1]) h)
      exact ⟨by rw [hx, hx'], rfl⟩
  · exact absurd hn (by linarith [(norm_inner_point G F f ht).2, (norm_outer_point G F f' ht').1])
  · exact absurd hn (by linarith [(norm_inner_point G F f' ht').2, (norm_outer_point G F f ht).1])
  · rcases outer_point G F f ht with ⟨s, hs, hts, hl, hp, -, h2, h3, h4⟩ | ⟨x, hx, h1, hp, hp'⟩ <;>
      rcases outer_point G F f' ht' with
        ⟨s', hs', hts', hl', hq, -, h2', h3', h4'⟩ | ⟨x', hx', h1', hq, hq'⟩
    · rw [hp, hq] at h
      obtain ⟨rfl, rfl⟩ := F.edge_inj hs hs' hl hl'
        (radialMap_injective isRadiusChange_outerRadius h)
      exact ⟨rfl, hts.trans hts'.symm⟩
    · rw [hp, norm_radialMap isRadiusChange_outerRadius, hq'] at hn
      linarith
    · rw [hp', hq, norm_radialMap isRadiusChange_outerRadius] at hn
      linarith
    · rw [hp', hq'] at hn
      obtain rfl : t = t' := by linarith
      rw [hp, hq] at h
      obtain rfl : x = x' := W.point_injective (annulusPoint_injective (by linarith [ht.2]) h)
      exact ⟨by rw [hx, hx'], rfl⟩

/-- A vertex is not inside an edge of a stack. -/
theorem edge_ne_vertex (e : Fin (stackData G F).numEdges) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (v : Fin (stackData G F).numVertices) :
    (stackData G F).edge e t ≠ (stackData G F).vertex v := by
  intro h
  have hn := congrArg norm h
  rcases exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
  · have hf := norm_inner_point G F f ht
    rcases exists_place G F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · rcases inner_point G F f ht with ⟨s, hs, -, -, hp, -, -, -, h4⟩ | ⟨x, -, h1, -, hp'⟩
      · rcases eq_or_lt_of_le hs.2 with h1 | h1
        · rw [hp, norm_radialMap isRadiusChange_innerRadius, h4 h1] at hn
          linarith [(norm_vertex_inner G F p).2]
        · rw [hp, vertex_inner] at h
          exact (G.edge_mem f s ⟨hs.1, h1⟩).2
            (Or.inl ⟨p, (radialMap_injective isRadiusChange_innerRadius h).symm⟩)
      · rw [hp'] at hn
        linarith [(norm_vertex_inner G F p).2]
    · linarith [(norm_vertex_outer G F p).1, hf.2]
    · rw [norm_vertex_junction] at hn
      linarith [hf.2]
  · have hf := norm_outer_point G F f ht
    rcases exists_place G F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · linarith [(norm_vertex_inner G F p).2, hf.1]
    · rcases outer_point G F f ht with ⟨s, hs, -, -, hp, -, -, -, h4⟩ | ⟨x, -, h1, -, hp'⟩
      · rcases eq_or_lt_of_le hs.2 with h1 | h1
        · rw [hp, norm_radialMap isRadiusChange_outerRadius, h4 h1] at hn
          linarith [(norm_vertex_outer G F p).1]
        · rw [hp, vertex_outer] at h
          exact (F.edge_mem f s ⟨hs.1, h1⟩).2
            (Or.inl ⟨p, (radialMap_injective isRadiusChange_outerRadius h).symm⟩)
      · rw [hp'] at hn
        linarith [(norm_vertex_outer G F p).1]
    · rw [norm_vertex_junction] at hn
      linarith [hf.1]

/-- The vertices of a stack are distinct. -/
theorem vertex_injective : Injective (stackData G F).vertex := by
  intro a b h
  have hn := congrArg norm h
  rcases exists_place G F a with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases exists_place G F b with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨y, rfl⟩
  all_goals first
    | linarith [(norm_vertex_inner G F p).2, (norm_vertex_outer G F q).1]
    | linarith [(norm_vertex_inner G F q).2, (norm_vertex_outer G F p).1]
    | linarith [(norm_vertex_inner G F p).2, norm_vertex_junction G F y]
    | linarith [(norm_vertex_inner G F q).2, norm_vertex_junction G F x]
    | linarith [(norm_vertex_outer G F p).1, norm_vertex_junction G F y]
    | linarith [(norm_vertex_outer G F q).1, norm_vertex_junction G F x]
    | (rw [vertex_inner, vertex_inner] at h
       rw [G.vertex_injective (radialMap_injective isRadiusChange_innerRadius h)])
    | (rw [vertex_outer, vertex_outer] at h
       rw [F.vertex_injective (radialMap_injective isRadiusChange_outerRadius h)])
    | (rw [vertex_junction, vertex_junction] at h
       rw [W.point_injective (annulusPoint_injective (by norm_num) h)])

/-- The edge of the stack of an inner leg to a junction. -/
theorem edge_innerLeg (x : Fin W.size) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stackData G F).edge (innerEdge G F (innerLeg G x)) t =
      if t ≤ 1 / 2 then radialMap innerRadius (G.edge (innerLeg G x) (2 * t))
      else annulusPoint (W.point x) (5 / 8 - t / 4) := by
  rcases inner_cases G F (innerLeg G x) with ⟨y, -, hy, -, h⟩ | ⟨hne, -, -⟩
  · obtain rfl : x = y := by
      simpa using (annulusEnd V W).symm.injective
        (Sum.inr_injective ((G.target_leg _).symm.trans hy))
    exact h t ht
  · exact absurd rfl (hne x)

/-- The edge of the stack of an inner edge that is no leg to a junction. -/
theorem edge_inner_of_ne {e : Fin G.numEdges} (he : ∀ x, e ≠ innerLeg G x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (stackData G F).edge (innerEdge G F e) t = radialMap innerRadius (G.edge e t) := by
  rcases inner_cases G F e with ⟨y, hy, -⟩ | ⟨-, -, h⟩
  · exact absurd hy (he y)
  · exact h t ht

/-- The edge of the stack of an outer leg to a junction. -/
theorem edge_outerLeg (x : Fin W.size) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (stackData G F).edge (outerEdge G F (outerLeg F x)) t =
      if t ≤ 1 / 2 then radialMap outerRadius (F.edge (outerLeg F x) (2 * t))
      else annulusPoint (W.point x) (1 / 8 + t / 4) := by
  rcases outer_cases G F (outerLeg F x) with ⟨y, -, hy, -, h⟩ | ⟨hne, -, -⟩
  · obtain rfl : x = y := by
      simpa using (annulusEnd W X).symm.injective
        (Sum.inr_injective ((F.target_leg _).symm.trans hy))
    exact h t ht
  · exact absurd rfl (hne x)

/-- The edge of the stack of an outer edge that is no leg to a junction. -/
theorem edge_outer_of_ne {e : Fin F.numEdges} (he : ∀ x, e ≠ outerLeg F x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (stackData G F).edge (outerEdge G F e) t = radialMap outerRadius (F.edge e t) := by
  rcases outer_cases G F e with ⟨y, hy, -⟩ | ⟨-, -, h⟩
  · exact absurd hy (he y)
  · exact h t ht

end Stack

end Canon.StringNet
