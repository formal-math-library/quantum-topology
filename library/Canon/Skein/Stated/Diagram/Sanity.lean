import Canon.Skein.Stated.Diagram
import Canon.Lemmas.ComplementaryLemmas.TorusCurl
import Canon.Lemmas.Skein.Stated.AnnulusPunctures
import Canon.Lemmas.Skein.Stated.EdgeChartDirection
import Canon.Lemmas.Skein.Stated.OneStrand
import Canon.Lemmas.Skein.Stated.SquareEdgeChart
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section

open Set unitInterval ArcMarkedSurface Kauffman
open scoped Manifold

namespace StatedDiagramSanity

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓝' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']
  {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
  [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
  {o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
  {R : Type*} [CommRing R] {ω : Rˣ}

/-- The empty stated tangle. -/
def emptyStated (S : ArcMarkedSurface 𝓝 F) : S.StatedTangle where
  link := FramedLink.empty _
  κ := Empty
  arc := Empty.elim
  injective p _ _ := p.1.elim
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem a := a.elim
  end_mem a := a.elim
  end_vertical a := a.elim
  end_up a := a.elim
  heights_ne a := a.elim
  state a := a.elim

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- A puncture lies in `∂Σ` and meets no boundary edge.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem puncture_subset {P : Set F} (hP : P ∈ S.punctures) :
    P ⊆ 𝓝.boundary F ∧ ∀ a, Disjoint P (range (S.edge a)) := by
  obtain ⟨x, -, rfl⟩ := hP
  have hs := connectedComponentIn_subset (𝓝.boundary F \ ⋃ a, range (S.edge a)) x
  refine ⟨fun y hy => (hs hy).1, fun a => Set.disjoint_left.2 fun y hy hy' => ?_⟩
  exact (hs hy).2 (mem_iUnion.2 ⟨a, hy'⟩)

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- An inner puncture is compact (a circle), unlike a boundary puncture.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem innerPuncture_isCompact {P : Set F} (hP : P ∈ S.innerPunctures) : IsCompact P := by
  obtain ⟨-, ⟨e⟩⟩ := hP
  exact isCompact_iff_compactSpace.mpr e.symm.compactSpace

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- No puncture is both inner and boundary.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem innerPuncture_not_mem_boundaryPunctures {P : Set F} (hP : P ∈ S.innerPunctures) :
    P ∉ S.boundaryPunctures := by
  rintro ⟨-, ⟨e'⟩⟩
  obtain ⟨-, ⟨e⟩⟩ := hP
  have hc : IsCompact (Ioo (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mpr (e.symm.trans e').compactSpace
  have h := hc.isClosed.closure_eq
  rw [closure_Ioo (by norm_num)] at h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [h] at h0
  exact lt_irrefl _ h0.1

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- The boundary component through a point of an edge is in `Γ^∂`.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem connectedComponentIn_edge_mem (a : S.Edge) (t : I) :
    connectedComponentIn (𝓝.boundary F) (S.edge a t) ∈ S.markedBoundaryComponents :=
  ⟨S.edge a t, S.edge_mem a t, rfl, a, t, mem_connectedComponentIn (S.edge_mem a t)⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- A surface without manifold boundary (closed `Σ`) has no puncture.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem punctures_eq_empty_of_boundary_eq_empty (h : 𝓝.boundary F = ∅) : S.punctures = ∅ := by
  refine eq_empty_of_forall_notMem fun P hP => ?_
  obtain ⟨x, hx, -⟩ := hP
  have hb : x ∈ 𝓝.boundary F := hx.1
  rw [h] at hb
  exact hb

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- Inner punctures and boundary punctures are punctures.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem innerPunctures_union_boundaryPunctures_subset :
    S.innerPunctures ∪ S.boundaryPunctures ⊆ S.punctures := by
  rintro P (hP | hP)
  · exact hP.1
  · exact hP.1

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- A boundary component outside `Γ^∂`, that is, one containing no point of a boundary edge, is a
puncture: the punctures on unmarked boundary components are whole components.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem connectedComponentIn_mem_punctures {x : F} (hx : x ∈ 𝓝.boundary F)
    (h : connectedComponentIn (𝓝.boundary F) x ∉ S.markedBoundaryComponents) :
    connectedComponentIn (𝓝.boundary F) x ∈ S.punctures := by
  have hd : ∀ y ∈ connectedComponentIn (𝓝.boundary F) x, y ∉ ⋃ a, range (S.edge a) := by
    rintro y hy hA
    obtain ⟨a, t, rfl⟩ := mem_iUnion.1 hA
    exact h ⟨x, hx, rfl, a, t, hy⟩
  have hxC := mem_connectedComponentIn hx
  refine ⟨x, ⟨hx, hd x hxC⟩, Subset.antisymm ?_ (connectedComponentIn_mono x sdiff_subset)⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC
    fun y hy => ⟨connectedComponentIn_subset _ _ hy, hd y hy⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- The second description of the inner punctures: a boundary component that is a circle and
contains no point of a boundary edge is an inner puncture.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem connectedComponentIn_mem_innerPunctures {x : F} (hx : x ∈ 𝓝.boundary F)
    (h : connectedComponentIn (𝓝.boundary F) x ∉ S.markedBoundaryComponents)
    (e : connectedComponentIn (𝓝.boundary F) x ≃ₜ Circle) :
    connectedComponentIn (𝓝.boundary F) x ∈ S.innerPunctures :=
  ⟨connectedComponentIn_mem_punctures hx h, ⟨e⟩⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- A boundary component in `Γ^∂` is not a puncture: it contains a point of an edge.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem not_mem_punctures_of_mem_markedBoundaryComponents {C : Set F}
    (hC : C ∈ S.markedBoundaryComponents) : C ∉ S.punctures := by
  obtain ⟨x, -, rfl, a, t, hat⟩ := hC
  exact fun hP => Set.disjoint_left.1 ((puncture_subset hP).2 a) hat (mem_range_self t)

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- A marked surface without boundary edges has `Γ^∂ = ∅`.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem markedBoundaryComponents_eq_empty [IsEmpty S.Edge] : S.markedBoundaryComponents = ∅ := by
  refine eq_empty_of_forall_notMem fun C hC => ?_
  obtain ⟨-, -, -, a, -⟩ := hC
  exact isEmptyElim a

section Annulus

open AnnulusPunctures

/-- On the annulus `S¹ × [0,1]`, let the boundary edges cover the points `(z, 1)` of the outer
circle with `|Re z| ≤ 3/5`, which form two arcs.  The punctures are then the inner circle and the
two open arcs of the outer circle left by the edges.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem punctures_annulus (A : ArcMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (hA : ⋃ a, range (A.edge a) = {p | p.2 = 1 ∧ |(p.1 : ℂ).re| ≤ 3 / 5}) :
    A.punctures = {{p | p.2 = 0}, {p | p.2 = 1 ∧ 3 / 5 < (p.1 : ℂ).re},
      {p | p.2 = 1 ∧ (p.1 : ℂ).re < -(3 / 5)}} := by
  rw [← arc_true, ← arc_false, ArcMarkedSurface.punctures, hA]
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_offEdges_iff x).1 hx with h | h | h
    · exact Or.inl (connectedComponentIn_offEdges_of_mem_innerCircle h)
    · exact Or.inr (Or.inl (connectedComponentIn_offEdges_of_mem_arc h))
    · exact Or.inr (Or.inr (connectedComponentIn_offEdges_of_mem_arc h))
  · rintro (rfl | rfl | rfl)
    · exact ⟨innerBase, innerCircle_subset rfl,
        (connectedComponentIn_offEdges_of_mem_innerCircle rfl).symm⟩
    · exact ⟨arcBase true, arc_subset true (arcBase_mem true),
        (connectedComponentIn_arcBase true).symm⟩
    · exact ⟨arcBase false, arc_subset false (arcBase_mem false),
        (connectedComponentIn_arcBase false).symm⟩

/-- On the annulus `S¹ × [0,1]` with boundary edges covering the points `(z, 1)`, `|Re z| ≤ 3/5`,
of the outer circle, the only inner puncture is the inner circle `S¹ × {0}`: the two open arcs
left on the outer circle are punctures, but not circles.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem innerPunctures_annulus
    (A : ArcMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (hA : ⋃ a, range (A.edge a) = {p | p.2 = 1 ∧ |(p.1 : ℂ).re| ≤ 3 / 5}) :
    A.innerPunctures = {{p | p.2 = 0}} := by
  ext P
  simp only [ArcMarkedSurface.innerPunctures, mem_ofPred_eq, punctures_annulus A hA,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, ⟨e⟩⟩
    · rfl
    · rw [← arc_true] at e
      exact (not_compactSpace_arc true e.symm.compactSpace).elim
    · rw [← arc_false] at e
      exact (not_compactSpace_arc false e.symm.compactSpace).elim
  · rintro rfl
    exact ⟨Or.inl rfl, ⟨levelHomeo 0⟩⟩

/-- On the annulus `S¹ × [0,1]` with boundary edges covering the points `(z, 1)`, `|Re z| ≤ 3/5`,
of the outer circle, the boundary punctures are the two open arcs `Re z > 3/5` and `Re z < -3/5`
of the outer circle; the inner circle is a puncture, but not an interval.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem boundaryPunctures_annulus
    (A : ArcMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (hA : ⋃ a, range (A.edge a) = {p | p.2 = 1 ∧ |(p.1 : ℂ).re| ≤ 3 / 5}) :
    A.boundaryPunctures =
      {{p | p.2 = 1 ∧ 3 / 5 < (p.1 : ℂ).re}, {p | p.2 = 1 ∧ (p.1 : ℂ).re < -(3 / 5)}} := by
  ext P
  simp only [ArcMarkedSurface.boundaryPunctures, mem_ofPred_eq, punctures_annulus A hA,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, he⟩
    · have : CompactSpace {p : Ann | p.2 = 0} := (levelHomeo 0).symm.compactSpace
      exact (not_nonempty_homeomorph_Ioo he).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), ⟨(Homeomorph.setCongr arc_true.symm).trans (arcHomeo true)⟩⟩
    · exact ⟨Or.inr (Or.inr rfl), ⟨(Homeomorph.setCongr arc_false.symm).trans (arcHomeo false)⟩⟩

/-- On the annulus `S¹ × [0,1]` with boundary edges covering the points `(z, 1)`, `|Re z| ≤ 3/5`,
of the outer circle, `Γ^∂` consists of the outer circle `S¹ × {1}` alone.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem markedBoundaryComponents_annulus
    (A : ArcMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (hA : ⋃ a, range (A.edge a) = {p | p.2 = 1 ∧ |(p.1 : ℂ).re| ≤ 3 / 5}) :
    A.markedBoundaryComponents = {{p | p.2 = 1}} := by
  ext C
  simp only [ArcMarkedSurface.markedBoundaryComponents, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl, a, t, h⟩
    rw [connectedComponentIn_boundary hx] at h ⊢
    have hmem : A.edge a t ∈ ⋃ a, range (A.edge a) := mem_iUnion.2 ⟨a, t, rfl⟩
    rw [hA] at hmem
    have hx2 : x.2 = 1 := (show (A.edge a t).2 = x.2 from h).symm.trans hmem.1
    rw [hx2]
  · rintro rfl
    have hb : outerBase ∈ annModel.boundary Ann := (mem_boundary_iff _).2 (Or.inr rfl)
    have he : edgeMap true 0 ∈ ⋃ a, range (A.edge a) := by
      rw [hA]
      exact (mem_edges_iff _).1 (mem_iUnion.2 ⟨true, 0, rfl⟩)
    obtain ⟨a, t, hat⟩ := mem_iUnion.1 he
    exact ⟨outerBase, hb, (connectedComponentIn_boundary hb).symm, a, t, by rw [hat]; rfl⟩

/-- On the annulus `S¹ × [0,1]` with boundary edges covering the points `(z, 1)`, `|Re z| ≤ 3/5`,
of the outer circle, the inner circle is a boundary component which is not in `Γ^∂`: it contains
no point of an edge.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem innerCircle_notMem_markedBoundaryComponents
    (A : ArcMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (hA : ⋃ a, range (A.edge a) = {p | p.2 = 1 ∧ |(p.1 : ℂ).re| ≤ 3 / 5}) :
    connectedComponentIn (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1)) (1, 0) =
        {p | p.2 = 0} ∧
      {p | p.2 = 0} ∉ A.markedBoundaryComponents := by
  refine ⟨connectedComponentIn_boundary ((mem_boundary_iff _).2 (Or.inl rfl)), ?_⟩
  rw [markedBoundaryComponents_annulus A hA]
  exact innerCircle_ne_outerCircle

/-- On the annulus `S¹ × [0,1]` with boundary edges covering the points `(z, 1)`, `|Re z| ≤ 3/5`,
of the outer circle, every boundary puncture lies on a boundary component of `Γ^∂`, and no inner
puncture does.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem puncture_subset_marked_annulus
    (A : ArcMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1))
    (hA : ⋃ a, range (A.edge a) = {p | p.2 = 1 ∧ |(p.1 : ℂ).re| ≤ 3 / 5}) :
    (∀ P ∈ A.boundaryPunctures, ∃ C ∈ A.markedBoundaryComponents, P ⊆ C) ∧
      ∀ P ∈ A.innerPunctures, ∀ C ∈ A.markedBoundaryComponents, ¬P ⊆ C := by
  rw [boundaryPunctures_annulus A hA, innerPunctures_annulus A hA,
    markedBoundaryComponents_annulus A hA]
  refine ⟨?_, ?_⟩
  · rintro P (rfl | rfl)
    · exact ⟨_, rfl, fun p hp => hp.1⟩
    · exact ⟨_, rfl, fun p hp => hp.1⟩
  · rintro P rfl C rfl h
    exact innerBase_notMem_outerCircle (h (rfl : innerBase.2 = 0))

/-- There is a marked surface on the annulus `S¹ × [0,1]` whose boundary edges cover exactly the
points `(z, 1)`, `|Re z| ≤ 3/5`, of the outer circle; it has one inner puncture, two boundary
punctures and one boundary component in `Γ^∂`.
Catalogue: qt-def-puncture-and-inner-puncture-of-a-marked-surface. -/
theorem exists_annulus_ncard :
    ∃ A : ArcMarkedSurface ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1),
      ⋃ a, range (A.edge a) = {p | p.2 = 1 ∧ |(p.1 : ℂ).re| ≤ 3 / 5} ∧
        A.innerPunctures.ncard = 1 ∧ A.boundaryPunctures.ncard = 2 ∧
          A.markedBoundaryComponents.ncard = 1 := by
  refine ⟨annulus, iUnion_range_edge_annulus, ?_, ?_, ?_⟩
  · rw [innerPunctures_annulus annulus iUnion_range_edge_annulus, ncard_singleton]
  · rw [boundaryPunctures_annulus annulus iUnion_range_edge_annulus, ← arc_true, ← arc_false,
      ncard_pair arc_true_ne_arc_false]
  · rw [markedBoundaryComponents_annulus annulus iUnion_range_edge_annulus, ncard_singleton]

end Annulus

section Gluing

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] {S₂ : ArcMarkedSurface 𝓝 G}
  {a₁ : S.Edge} {a₂ : S₂.Edge} {S' : ArcMarkedSurface 𝓝' F'}
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) G] [SecondCountableTopology G]
  [FiniteDimensional ℝ E'] [IsManifold 𝓝' ((⊤ : ℕ∞) : WithTop ℕ∞) F']
  [SecondCountableTopology F'] [Fact (Module.finrank ℝ E' = 2)]
  {o₁ : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
  {o₂ : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1)}
  {o' : ManifoldOrientation (𝓝'.prod (𝓡∂ 1)) (F' × Icc (-1 : ℝ) 1)} {π : C(F ⊕ G, F')}

/-- The gluing identifies `ϕ_{a₁}(1 - t)` with `ϕ_{a₂}(t)`.
Catalogue: qt-con-gluing-of-surfaces-along-boundary-arcs. -/
theorem isEdgeGluing_identify (h : S.IsSumEdgeGluing S₂ a₁ a₂ S' o₁ o₂ o' π) (t : I) :
    π (.inl (S.edge a₁ (σ t))) = π (.inr (S₂.edge a₂ t)) := by
  refine (h.2.2.1 _ _).2 (Relation.EqvGen.rel _ _ ⟨(), σ t, rfl, ?_⟩)
  show Sum.inr (S₂.edge a₂ t) = Sum.inr (S₂.edge a₂ (σ (σ t)))
  rw [symm_symm]

/-- Off the two glued edges the gluing map is injective.
Catalogue: qt-con-gluing-of-surfaces-along-boundary-arcs. -/
theorem isEdgeGluing_eq_of_not_mem (h : S.IsSumEdgeGluing S₂ a₁ a₂ S' o₁ o₂ o' π) {x y : F ⊕ G}
    (hx : ∀ s, x ≠ .inl (S.edge a₁ s) ∧ x ≠ .inr (S₂.edge a₂ s)) (hxy : π x = π y) : x = y := by
  let Eg : Set (F ⊕ G) := {z | ∃ s, z = .inl (S.edge a₁ s) ∨ z = .inr (S₂.edge a₂ s)}
  have key : ∀ x y, Relation.EqvGen (fun x y => ∃ (_ : Unit) (t : I),
      x = (S.sum S₂).edge (Sum.inl a₁) t ∧ y = (S.sum S₂).edge (Sum.inr a₂) (σ t)) x y →
      x = y ∨ (x ∈ Eg ∧ y ∈ Eg) := by
    intro x y hr
    induction hr with
    | rel x y hr =>
      obtain ⟨-, s, rfl, rfl⟩ := hr
      exact Or.inr ⟨⟨s, Or.inl rfl⟩, ⟨σ s, Or.inr rfl⟩⟩
    | refl => exact Or.inl rfl
    | symm x y _ ih => rcases ih with rfl | ⟨h1, h2⟩
                       · exact Or.inl rfl
                       · exact Or.inr ⟨h2, h1⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨h1, h2⟩ <;> rcases ih2 with rfl | ⟨h3, h4⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h3, h4⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h4⟩
  rcases key x y ((h.2.2.1 x y).1 hxy) with e | ⟨⟨s, hs | hs⟩, -⟩
  · exact e
  · exact ((hx s).1 hs).elim
  · exact ((hx s).2 hs).elim

end Gluing

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- `D₁` is connected: `D(1)` is the square annulus `1/8 ≤ ‖p‖ ≤ 1` (sup norm), the image of the
connected `[1/8, 1] × {‖u‖ = 1}` under `(r, u) ↦ r • u`.
Catalogue: qt-con-punctured-bigon-marked-surface. -/
theorem isPuncturedBigon_connectedSpace (h : S.IsPuncturedBigon) : ConnectedSpace F := by
  obtain ⟨-, φ, -⟩ := h
  have hD : diskWithHoles 1 = (fun x : ℝ × (ℝ × ℝ) => x.1 • x.2) ''
      (Icc (1 / 8 : ℝ) 1 ×ˢ Metric.sphere (0 : ℝ × ℝ) 1) := by
    ext p
    have hc : ∀ k : Fin 1, p ∈ Metric.ball ((((k : ℕ) : ℝ) + 1) / ((1 : ℕ) + 1) - 1 / 2, (0 : ℝ))
        (1 / (4 * ((1 : ℕ) + 1))) ↔ ‖p‖ < 1 / 8 := by
      intro k
      rw [Fin.fin_one_eq_zero k, Metric.mem_ball, dist_eq_norm]
      have h0 : (((((0 : Fin 1) : ℕ) : ℝ) + 1) / ((1 : ℕ) + 1) - 1 / 2, (0 : ℝ)) = 0 := by
        ext <;> norm_num
      rw [h0, sub_zero]
      norm_num
    simp only [diskWithHoles, mem_sdiff, Metric.mem_closedBall, dist_zero_right, mem_iUnion,
      hc, exists_const, not_lt, mem_image, mem_prod, mem_Icc, Metric.mem_sphere]
    constructor
    · rintro ⟨h1, h2⟩
      have hp : ‖p‖ ≠ 0 := by positivity
      refine ⟨(‖p‖, ‖p‖⁻¹ • p), ⟨⟨h2, h1⟩, ?_⟩, ?_⟩
      · show ‖‖p‖⁻¹ • p‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp]
      · show ‖p‖ • ‖p‖⁻¹ • p = p
        rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
    · rintro ⟨⟨r, u⟩, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
      change ‖u‖ = 1 at hu
      have hn : ‖r • u‖ = r := by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact ⟨by rw [hn]; exact hr2, by rw [hn]; exact hr1⟩
  have hconn : IsConnected (diskWithHoles 1) := by
    rw [hD]
    refine (isConnected_Icc (by norm_num)).prod (isConnected_sphere ?_ 0 zero_le_one) |>.image _
      (by fun_prop)
    rw [rank_prod', Module.rank_self]
    norm_num
  have : ConnectedSpace (diskWithHoles 1) := isConnected_iff_connectedSpace.1 hconn
  exact φ.symm.surjective.connectedSpace φ.symm.continuous

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- `D₁` is an annulus: it embeds in `ℝ² \ {0}` with image containing the unit circle (sup norm),
around the puncture `0`, its edges on that circle. A disc has no such embedding.
Catalogue: qt-con-punctured-bigon-marked-surface. -/
theorem isPuncturedBigon_annulus (h : S.IsPuncturedBigon) :
    ∃ e : C(F, ℝ × ℝ), Function.Injective e ∧ (0 : ℝ × ℝ) ∉ range e ∧
      Metric.sphere (0 : ℝ × ℝ) 1 ⊆ range e ∧ ∀ a t, e (S.edge a t) ∈ Metric.sphere 0 1 := by
  obtain ⟨-, φ, hφ⟩ := h
  have centre : ∀ k : Fin 1, ((((k : ℕ) : ℝ) + 1) / ((1 : ℕ) + 1) - 1 / 2, (0 : ℝ)) = 0 := by
    intro k
    rw [Fin.fin_one_eq_zero k]
    ext <;> norm_num
  refine ⟨⟨fun x => (φ x : ℝ × ℝ), continuous_subtype_val.comp φ.continuous⟩,
    Subtype.val_injective.comp φ.injective, ?_, ?_, fun a t => ?_⟩
  · rintro ⟨x, hx⟩
    have hm := (φ x).2
    simp only [ContinuousMap.coe_mk] at hx
    rw [hx] at hm
    refine hm.2 (mem_iUnion.2 ⟨0, ?_⟩)
    rw [centre 0]
    exact Metric.mem_ball_self (by norm_num)
  · intro p hp
    have hp' : p ∈ diskWithHoles 1 := by
      refine ⟨Metric.sphere_subset_closedBall hp, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro k hk
      rw [centre k, Metric.mem_ball] at hk
      rw [Metric.mem_sphere] at hp
      rw [hp] at hk
      norm_num at hk
    exact ⟨φ.symm ⟨p, hp'⟩, by simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]⟩
  · exact mem_sphere_zero_iff_norm.2 (hφ a t)

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- The empty diagram is neither an arc nor a loop.
Catalogue: qt-def-arc-and-loop-diagram-components. -/
theorem empty_not_isArcDiagram_not_isLoopDiagram :
    ¬(emptyStated S).toTangle.IsArcDiagram ∧ ¬(emptyStated S).toTangle.IsLoopDiagram := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2.2.1
    simp only [emptyStated, Nat.card_eq_fintype_card, Fintype.card_eq_zero, zero_ne_one] at this
  · have := h.2.2.1
    simp only [emptyStated, FramedLink.empty, Nat.card_eq_fintype_card, Fintype.card_eq_zero,
      zero_ne_one] at this

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- An arc is not a loop.
Catalogue: qt-def-arc-and-loop-diagram-components. -/
theorem isArcDiagram_not_isLoopDiagram {L : S.Tangle} (h : L.IsArcDiagram) : ¬L.IsLoopDiagram :=
  fun h' => absurd ((@Nat.card_of_isEmpty _ h'.2.1).symm.trans h.2.2.1) zero_ne_one

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- The two ends of an arc project to distinct points of `Σ`.
Catalogue: qt-def-arc-and-loop-diagram-components. -/
theorem IsArcDiagram.ends_ne {L : S.Tangle} (h : L.IsArcDiagram) (k : L.κ) :
    (L.arc k (½, 0, ½)).1 ≠ (L.arc k (½, 1, ½)).1 := by
  intro he
  have h3 : L.arc k (½, 0, ½) = L.arc k (½, 1, ½) :=
    h.2.2.2 (mem_range_self (f := L.core) (Sum.inl (k, 0)))
      (mem_range_self (f := L.core) (Sum.inl (k, 1)))
      (show (L.core (Sum.inl (k, 0))).1 = (L.core (Sum.inl (k, 1))).1 from he)
  have h4 := congrArg (fun p : L.κ × (I × I × I) => ((p.2.2.1 : I) : ℝ))
    (L.injective (a₁ := (k, (½, 0, ½))) (a₂ := (k, (½, 1, ½))) h3)
  norm_num at h4

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- The projection of a loop is an embedded circle.
Catalogue: qt-def-arc-and-loop-diagram-components. -/
theorem IsLoopDiagram.diagram_injective {L : S.Tangle} (h : L.IsLoopDiagram) (k : L.link.ι) :
    Function.Injective (L.link.coreProjection k) := by
  intro θ θ' he
  have h3 : L.link.toFun k (θ, ½, ½) = L.link.toFun k (θ', ½, ½) :=
    h.2.2.2 (mem_range_self (f := L.core) (Sum.inr (k, θ)))
      (mem_range_self (f := L.core) (Sum.inr (k, θ')))
      (show (L.core (Sum.inr (k, θ))).1 = (L.core (Sum.inr (k, θ'))).1 from he)
  exact congrArg (fun p : L.link.ι × (Circle × I × I) => p.2.1)
    (L.link.injective (a₁ := (k, (θ, ½, ½))) (a₂ := (k, (θ', ½, ½))) h3)

/-- The order is `o`'s: when `ϕ_b` runs along the bottom line of an edge chart `T` of `o` at `b`
(`ϕ_b` positive for `o` on `b`), `ϕ_b(s) <_{o₊} ϕ_b(t)` for `s < t`.
Catalogue: qt-def-o-increasing-state. -/
theorem edgeLT_of_isEdgeChart {b : S.Edge} {T : C(SkeinCube, F × Icc (-1 : ℝ) 1)}
    (hT : S.IsEdgeChart o b T) (hb : ∀ t, (T (SkeinCube.bottomEdge t)).1 = S.edge b t)
    {s t : I} (hst : s < t) : S.EdgeLT o b (S.edge b s) (S.edge b t) := by
  refine ⟨T, hT, SkeinCube.bottomEdge s, SkeinCube.bottomEdge t, rfl, rfl, ?_, (hb s).symm,
    (hb t).symm⟩
  show 2 * (s : ℝ) - 1 < 2 * (t : ℝ) - 1
  have : (s : ℝ) < t := hst
  linarith

/-- On an edge running along an edge chart of `o`, `ϕ_b(0) <_{o₊} ϕ_b(1)`.
Catalogue: qt-def-o-increasing-state. -/
theorem edgeLT_zero_one {b : S.Edge} {T : C(SkeinCube, F × Icc (-1 : ℝ) 1)}
    (hT : S.IsEdgeChart o b T) (hb : ∀ t, (T (SkeinCube.bottomEdge t)).1 = S.edge b t) :
    S.EdgeLT o b (S.edge b 0) (S.edge b 1) :=
  edgeLT_of_isEdgeChart hT hb zero_lt_one

/-- `<_{o₊}` is irreflexive: an edge chart is injective on the line `y = -1, z = 0`.
Catalogue: qt-def-o-increasing-state. -/
theorem not_edgeLT_self (b : S.Edge) (x : F) : ¬S.EdgeLT o b x x := by
  rintro ⟨T, hT, p, q, hp, hq, hpq, hx, hx'⟩
  let p' : SkeinCube := ⟨(p.1.1, -1, 0), ⟨p.2.1.1, by norm_num, by norm_num⟩,
    ⟨p.2.2.1, by norm_num, by norm_num⟩⟩
  let q' : SkeinCube := ⟨(q.1.1, -1, 0), ⟨q.2.1.1, by norm_num, by norm_num⟩,
    ⟨q.2.2.1, by norm_num, by norm_num⟩⟩
  have h1 : (T p').1 = (T q').1 := by
    rw [(hT.2.2 p' p).2.1 rfl hp.symm, (hT.2.2 q' q).2.1 rfl hq.symm, ← hx, ← hx']
  have h2 : ((T p').2 : ℝ) = (T q').2 := by
    rw [(hT.2.2 p' p).1, (hT.2.2 q' q).1]
  have h3 : p' = q' := hT.1.injective (Prod.ext h1 (Subtype.ext h2))
  have h4 : p.1.1 = q.1.1 := by
    change p'.1.1 = q'.1.1
    exact congrArg (fun r : SkeinCube => r.1.1) h3
  exact hpq.ne h4

/-- `<_{o₊}` is asymmetric: no two points of an edge are ordered both ways, since all edge charts
at `b` induce one direction of the edge.
Catalogue: qt-def-o-increasing-state. -/
theorem edgeLT_asymm (b : S.Edge) {x y : F} (h : S.EdgeLT o b x y) : ¬S.EdgeLT o b y x :=
  fun h' => SkeinFrame.not_edgeLT_and_edgeLT o S b x y ⟨h, h'⟩

/-- `<_{o₊}` at `b` compares points of the edge by their parameters in one direction, the same
for every pair: the increasing or the decreasing one.
Catalogue: qt-def-o-increasing-state. -/
theorem edgeLT_direction (b : S.Edge) : ∃ ε : Bool, ∀ x y, S.EdgeLT o b x y →
    ∃ u v : I, x = S.edge b u ∧ y = S.edge b v ∧ cond ε (u < v) (v < u) :=
  SkeinFrame.edgeLT_parameters o S b

/-- On an edge running along an edge chart `<_{o₊}` is a strict total order, the one of the
parameters.
Catalogue: qt-def-o-increasing-state. -/
theorem edgeLT_iff_lt {b : S.Edge} {T : C(SkeinCube, F × Icc (-1 : ℝ) 1)}
    (hT : S.IsEdgeChart o b T) (hb : ∀ t, (T (SkeinCube.bottomEdge t)).1 = S.edge b t) (s t : I) :
    S.EdgeLT o b (S.edge b s) (S.edge b t) ↔ s < t :=
  SkeinFrame.edgeLT_iff_lt o S b hT hb s t

section SquareEdge

open ThickenedOrientation

attribute [local instance] SquareEdgeChart.fact_finrank

/-- On the square `[-1,1]²`, oriented counter-clockwise, with the middle half of the bottom side
as edge, `ϕ(s) <_{o₊} ϕ(t)` exactly when `s < t`: along the bottom the boundary orientation of
the square runs from left to right.
Catalogue: qt-def-o-increasing-state. -/
theorem edgeLT_square_iff (s t : I) :
    SquareEdgeChart.surface.EdgeLT squareOrientation () (SquareEdgeChart.surface.edge () s)
      (SquareEdgeChart.surface.edge () t) ↔ s < t := by
  refine ⟨?_, edgeLT_of_isEdgeChart SquareEdgeChart.isEdgeChart SquareEdgeChart.chart_bottomEdge⟩
  rintro ⟨T, hT, p, q, hp, hq, hpq, hx, hy⟩
  exact SquareEdgeChart.lt_of_isEdgeChart hT hp hq hpq hx hy

/-- The order of the bottom edge of the square is trichotomous, as a total order is.
Catalogue: qt-def-o-increasing-state. -/
theorem edgeLT_square_trichotomy (s t : I) :
    SquareEdgeChart.surface.EdgeLT squareOrientation () (SquareEdgeChart.surface.edge () s)
        (SquareEdgeChart.surface.edge () t) ∨ s = t ∨
      SquareEdgeChart.surface.EdgeLT squareOrientation () (SquareEdgeChart.surface.edge () t)
        (SquareEdgeChart.surface.edge () s) := by
  rcases lt_trichotomy s t with h | h | h
  · exact Or.inl ((edgeLT_square_iff s t).2 h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((edgeLT_square_iff t s).2 h))

end SquareEdge

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in

omit [FiniteDimensional ℝ E] [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
    [Fact (Module.finrank ℝ E = 2)] in
/-- Agreement with the source: on a compact Hausdorff surface (model of dimension 2),
a finite family `ϕ_a : [0,1] → Σ` is the edge family of an `ArcMarkedSurface` exactly when the
`ϕ_a` are embeddings of `[0,1]` into `∂Σ` with pairwise disjoint images, i.e. `A` indexes a
finite family of pairwise disjoint embedded arcs in `∂Σ`, each with its parametrisation. The
orientation-preserving clause is `ArcMarkedSurface.IsPositive`, stated separately.
Catalogue: qt-def-marked-surface-2. -/
theorem arcMarkedSurface_agreement [CompactSpace F] [T2Space F]
    (hE : Module.finrank ℝ E = 2) {A : Type} [Fintype A] (ϕ : A → C(I, F)) :
    (∃ (S : ArcMarkedSurface 𝓝 F) (e : A ≃ S.Edge), ∀ a, S.edge (e a) = ϕ a) ↔
      (∀ a, Topology.IsEmbedding (ϕ a) ∧ range (ϕ a) ⊆ 𝓝.boundary F) ∧
        Pairwise fun a b => Disjoint (range (ϕ a)) (range (ϕ b)) := by
  constructor
  · rintro ⟨S, e, he⟩
    have hinj : ∀ a, Function.Injective (ϕ a) := fun a t u h => by
      simp only [← he] at h
      exact congrArg Prod.snd (S.injective (a₁ := (e a, t)) (a₂ := (e a, u)) h)
    refine ⟨fun a => ⟨((ϕ a).continuous.isClosedEmbedding (hinj a)).isEmbedding, ?_⟩, ?_⟩
    · rintro _ ⟨t, rfl⟩
      rw [← he]
      exact S.edge_mem _ t
    · intro a b hab
      rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨u, hu⟩
      simp only [← he] at hu
      exact hab (e.injective
        (congrArg Prod.fst (S.injective (a₁ := (e b, u)) (a₂ := (e a, t)) hu))).symm
  · rintro ⟨hemb, hdisj⟩
    have hinj : Function.Injective fun p : A × I => ϕ p.1 p.2 := by
      rintro ⟨a, t⟩ ⟨b, u⟩ h
      dsimp only at h
      by_cases hab : a = b
      · subst hab
        exact Prod.ext rfl ((hemb a).1.injective h)
      · exact (Set.disjoint_left.mp (hdisj hab) ⟨t, rfl⟩ ⟨u, h.symm⟩).elim
    let S : ArcMarkedSurface 𝓝 F :=
      { Edge := A
        fintype := inferInstance
        edge := ϕ
        injective := hinj
        edge_mem := fun a t => (hemb a).2 ⟨t, rfl⟩
        finrank_eq := hE
        compactSpace := inferInstance
        t2Space := inferInstance }
    exact ⟨S, Equiv.refl A, fun _ => rfl⟩

end StatedDiagramSanity

namespace ComplementaryLemmas

open Set unitInterval
open scoped Manifold

section Torus

open TorusCurves

variable {n : ℕ} (c : Fin n → Fin 3)

/-- The tangent lines of the diagram of a tangle on the torus are those of its curves. -/
theorem diagramTangent_torus (up : Bool)
    (x : (tangle c up).κ × I ⊕ (tangle c up).link.ι × Circle) :
    diagramTangent (tangle c up) x = (velocity (c (index c up x))).range := by
  obtain x | x := x
  · exact x.1.elim
  · exact congrArg (fun L => L.range) (mfderiv_coreProjection c up x.1 x.2)

/-- At most two of the curves on the torus, one above the other, are in standard position when they
are different: two of them have one transversal crossing. -/
theorem isStandard_torus (hc : Function.Injective c) (hn : n < 3) : (tangle c true).IsStandard := by
  refine ⟨fun k θ => ⟨fun s => rfl, fun s t h => strictMono_height k (strictMono_band h)⟩,
    fun k => k.elim, fun k => ?_, fun k => k.elim, fun x => ?_, fun x y hne h => ?_⟩
  · exact (coreProjection_tangle c true k).symm ▸ contMDiff_curve _
  · rw [diagramTangent_torus]
    exact range_velocity_ne_bot _
  · have hi : index c true x ≠ index c true y := fun hi => hne (eq_of_index_eq h hi)
    refine ⟨BoundarylessManifold.isInteriorPoint, ?_, fun z hz => ?_⟩
    · rw [diagramTangent_torus, diagramTangent_torus]
      exact disjoint_range_velocity (hc.ne hi)
    · obtain hz' | hz' : index c true z = index c true x ∨ index c true z = index c true y := by
        omega
      · exact Or.inl (eq_of_index_eq hz hz')
      · exact Or.inr (eq_of_index_eq (hz.trans h) hz')

/-- The meridian of the torus is a loop. -/
theorem isLoopDiagram_meridian : (tangle ![0] true).IsLoopDiagram := by
  refine ⟨isStandard_torus _ (Function.injective_of_subsingleton _) (by norm_num),
    inferInstanceAs (IsEmpty Empty), ?_, ?_⟩
  · exact Nat.card_eq_fintype_card.trans (Fintype.card_fin 1)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [eq_of_index_eq h (Subsingleton.elim _ _)]

/-- All these curves pass through the point `(1, 1)`. -/
theorem fst_core_one (up : Bool) (k : Fin n) : ((tangle c up).core (Sum.inr (k, 1))).1 = 1 := by
  refine (congrFun (coreProjection_tangle c up k) 1).trans ?_
  generalize c k = j
  fin_cases j <;> rfl

/-- Two strands that lie on top of one another along a whole curve are not in standard position. -/
theorem not_isStandard_overlap (j : Fin 3) : ¬(tangle ![j, j] true).IsStandard := by
  intro h
  have h1 := (h.2.2.2.2.2 (Sum.inr ((0 : Fin 2), 1)) (Sum.inr ((1 : Fin 2), 1))
    (fun h => zero_ne_one (α := Fin 2) (congrArg (index _ true) h))
    ((fst_core_one _ _ _).trans (fst_core_one _ _ _).symm)).2.1
  rw [diagramTangent_torus, diagramTangent_torus] at h1
  exact range_velocity_ne_bot j (disjoint_self.1 h1)

/-- Three curves through one point are not in standard position, though any two of them cross
transversally. -/
theorem not_isStandard_triple : ¬(tangle ![0, 1, 2] true).IsStandard := by
  intro h
  have h1 := (h.2.2.2.2.2 (Sum.inr ((0 : Fin 3), 1)) (Sum.inr ((1 : Fin 3), 1))
    (fun h => zero_ne_one (α := Fin 3) (congrArg (index _ true) h))
    ((fst_core_one _ _ _).trans (fst_core_one _ _ _).symm)).2.2
    (Sum.inr ((2 : Fin 3), 1)) ((fst_core_one _ _ _).trans (fst_core_one _ _ _).symm)
  have h2 : (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1 :=
    h1.imp (congrArg (index _ true)) (congrArg (index _ true))
  exact absurd h2 (by decide)

/-- A vertical framing that points downwards is not the one of a diagram. -/
theorem not_isStandard_downwards : ¬(tangle ![0] false).IsStandard := by
  intro h
  have h1 : height (0 : Fin 1) (σ (FramedLink.band 0)) < height (0 : Fin 1)
      (σ (FramedLink.band 1)) := (h.1 (0 : Fin 1) 1).2 zero_lt_one
  exact h1.not_gt (strictMono_height (0 : Fin 1) (symm_lt_symm.2 (strictMono_band zero_lt_one)))

end Torus

section Square

open SquareFan ArcMarkedSurface.TwoStrands

variable {n : ℕ} (c : Fin n → Bool) (m : ℕ)

/-- The tangent line of the diagram of a fan of arcs in the square. -/
theorem diagramTangent_fan (k : Fin n) (t : I) :
    diagramTangent (SquareFan.tangle c m) (Sum.inl (k, t)) =
      Submodule.span ℝ {((cond (c k) (1 / 2) 0 : ℝ) • unit (arc c m k (mid, t, mid)).1.1,
        (2 * (2 * m + 1) * (2 * t - 1) ^ (2 * m) : ℝ) • unit (arc c m k (mid, t, mid)).1.2)} :=
  range_arc c m k t

/-- A vertical or slanted segment from the bottom to the top of the square is an arc. -/
theorem isArcDiagram_segment (b : Bool) : (SquareFan.tangle ![b] 0).IsArcDiagram := by
  have hi : ∀ x y, ((SquareFan.tangle ![b] 0).core x).1 = ((SquareFan.tangle ![b] 0).core y).1 →
      x = y := by
    rintro (⟨k, t⟩ | x) (⟨k', t'⟩ | y) h
    · obtain rfl : k = k' := Subsingleton.elim (α := Fin 1) _ _
      rw [show t = t' from Subtype.ext ((strictMono_rise 0).injective
        (congrArg (fun p : Sq => (p.2 : ℝ)) h))]
    · exact y.1.elim
    · exact x.1.elim
    · exact x.1.elim
  refine ⟨⟨fun k => k.elim, fun k t => ⟨fun s => rfl, fun s t h =>
    TorusCurves.strictMono_height k (TorusCurves.strictMono_band h)⟩, fun k => k.elim,
    contMDiff_arc _ 0, ?_, fun x y hne h => (hne (hi x y h)).elim⟩,
    inferInstanceAs (IsEmpty Empty), ?_, ?_⟩
  · rintro (x | x) h
    · have h1 := Submodule.span_singleton_eq_bot.1
        ((diagramTangent_fan ![b] 0 x.1 x.2).symm.trans h)
      exact (smul_ne_zero (by norm_num) (unit_ne_zero _)) (congrArg Prod.snd h1)
    · exact x.1.elim
  · exact Nat.card_eq_fintype_card.trans (Fintype.card_fin 1)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [hi x y h]

/-- Two arcs that start at one point of the boundary, at different heights, are not in standard
position, though they meet transversally there. -/
theorem not_isStandard_fork : ¬(SquareFan.tangle ![false, true] 0).IsStandard := by
  intro h
  have h1 := (h.2.2.2.2.2 (Sum.inl ((0 : Fin 2), 0)) (Sum.inl ((1 : Fin 2), 0))
    (fun h => zero_ne_one (α := Fin 2) (congrArg Prod.fst (Sum.inl.inj h))) ?_).1
  · rw [ModelWithCorners.interior_prod] at h1
    exact ((mem_interior_Icc_iff _).1 h1.2).1.ne' (rise_zero 0)
  · refine Prod.ext (Subtype.ext ((arc_core _ 0 0 0).1.trans (Eq.trans ?_
      (arc_core _ 0 1 0).1.symm))) rfl
    norm_num [slant]

/-- An arc that is run through so that it stands still at one point is not in standard position. -/
theorem not_isStandard_halt : ¬(SquareFan.tangle ![false] 1).IsStandard := by
  intro h
  refine h.2.2.2.2.1 (Sum.inl ((0 : Fin 1), mid)) ((diagramTangent_fan ![false] 1 0 mid).trans ?_)
  rw [Submodule.span_singleton_eq_bot]
  simp [mid]

/-- An arc whose framing is not vertical is not in standard position. -/
theorem not_isStandard_twist (tilt : Bool) : ¬(oneStrand tilt true).IsStandard := by
  intro h
  have h1 := congrArg (fun p : Sq => (p.1 : ℝ)) ((h.2.1 () mid).1 0)
  have h2 := (oneStrand_band_fst tilt true (FramedLink.band 0) mid).symm.trans
    (h1.trans (oneStrand_band_fst tilt true mid mid))
  norm_num [mid, FramedLink.band] at h2

end Square

section Curl

/-- An arc in the annulus that crosses itself once is in standard position. -/
theorem isStandard_curl : AnnulusCurl.tangle.IsStandard := by
  have hd : ⇑(AnnulusCurl.tangle.arcDiagram ()) = AnnulusCurl.shadow :=
    funext fun t => AnnulusCurl.fst_arc _ t
  refine ⟨fun k => k.elim, fun k t => ⟨fun s => rfl, fun s s' h => ?_⟩, fun k => k.elim,
    fun k => hd ▸ AnnulusCurl.contMDiff_shadow, ?_, ?_⟩
  · have h := TorusCurves.strictMono_band h
    have h : ((FramedLink.band s : I) : ℝ) < FramedLink.band s' := h
    change (t : ℝ) - 1 / 2 + (FramedLink.band s - 1 / 2) / 4 <
      t - 1 / 2 + (FramedLink.band s' - 1 / 2) / 4
    linarith
  · rintro (⟨k, t⟩ | x) h
    · have h1 : (mfderiv (𝓡∂ 1) AnnulusPunctures.annModel AnnulusCurl.shadow t).range = ⊥ := hd ▸ h
      have h2 := Submodule.span_singleton_eq_bot.1
        ((AnnulusCurl.range_mfderiv_shadow t).symm.trans h1)
      exact smul_ne_zero (by positivity) (AnnulusCurl.spin_ne_zero _) (congrArg Prod.fst h2)
    · exact x.1.elim
  · rintro (⟨k, t⟩ | x) (⟨k', t'⟩ | y) hne h
    · have h : AnnulusCurl.shadow t = AnnulusCurl.shadow t' :=
        (AnnulusCurl.fst_arc _ t).symm.trans (h.trans (AnnulusCurl.fst_arc _ t'))
      have hi : ∀ (j : AnnulusCurl.tangle.κ) (s : I) (j' : AnnulusCurl.tangle.κ) (s' : I), s = s' →
          (Sum.inl (j, s) : AnnulusCurl.tangle.κ × I ⊕ AnnulusCurl.tangle.link.ι × Circle) =
            Sum.inl (j', s') := fun j s j' s' h => by
        rw [h, Subsingleton.elim (α := Unit) j j']
      have ht : t ≠ t' := fun h => hne (hi _ _ _ _ h)
      obtain ⟨h1, h2⟩ := AnnulusCurl.crossing ht h
      refine ⟨(AnnulusCurl.fst_arc _ t).symm ▸ h1, ?_, ?_⟩
      · change Disjoint (mfderiv _ _ (AnnulusCurl.tangle.arcDiagram ()) t).range
          (mfderiv _ _ (AnnulusCurl.tangle.arcDiagram ()) t').range
        rwa [hd]
      rintro (⟨j, s⟩ | z) hz
      · have hz : AnnulusCurl.shadow s = AnnulusCurl.shadow t :=
          (AnnulusCurl.fst_arc _ s).symm.trans (hz.trans (AnnulusCurl.fst_arc _ t))
        have h3 := (AnnulusCurl.eq_or_of_shadow_eq h).resolve_left ht
        rcases AnnulusCurl.eq_or_of_shadow_eq hz with h4 | h4
        · exact Or.inl (hi _ _ _ _ h4)
        · refine Or.inr (hi _ _ _ _ (Subtype.ext ?_))
          rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> linarith [h3.1, h3.2, h4.1, h4.2]
      · exact z.1.elim
    · exact y.1.elim
    · exact x.1.elim
    · exact x.1.elim

/-- An arc in the annulus that crosses itself is no arc in the sense of diagrams. -/
theorem not_isArcDiagram_curl : ¬AnnulusCurl.tangle.IsArcDiagram := fun h => by
  have h1 := h.2.2.2
    (mem_range_self (f := AnnulusCurl.tangle.core)
      (Sum.inl ((), ⟨1 / 6, by norm_num, by norm_num⟩)))
    (mem_range_self (f := AnnulusCurl.tangle.core)
      (Sum.inl ((), ⟨5 / 6, by norm_num, by norm_num⟩)))
    ((AnnulusCurl.fst_arc _ _).trans (AnnulusCurl.shadow_eq.trans (AnnulusCurl.fst_arc _ _).symm))
  have h2 := congrArg (fun x : I × I × I => (x.2.1 : ℝ)) (AnnulusCurl.arc_injective h1)
  norm_num at h2

/-- A closed curve on the torus that crosses itself once is in standard position. -/
theorem isStandard_torusCurl : TorusCurl.tangle.IsStandard := by
  have hd : ⇑(TorusCurl.tangle.link.coreProjection ()) = TorusCurl.shadow :=
    TorusCurl.coreProjection_tangle
  refine ⟨fun k θ => ⟨fun s => rfl, fun s s' h => ?_⟩, fun k => k.elim,
    fun k => hd ▸ TorusCurl.contMDiff_shadow, fun k => k.elim, ?_, ?_⟩
  · have h := TorusCurves.strictMono_band h
    have h : ((FramedLink.band s : I) : ℝ) < FramedLink.band s' := h
    change (θ : ℂ).re / 2 + (FramedLink.band s - 1 / 2) / 4 <
      (θ : ℂ).re / 2 + (FramedLink.band s' - 1 / 2) / 4
    linarith
  · rintro (x | ⟨k, θ⟩) h
    · exact x.1.elim
    · obtain ⟨x, rfl⟩ := Circle.exp_surjective θ
      have h1 : (mfderiv (𝓡 1) TorusCurves.torusModel TorusCurl.shadow (Circle.exp x)).range = ⊥ :=
        hd ▸ h
      have h2 := Submodule.span_singleton_eq_bot.1
        ((TorusCurl.range_mfderiv_shadow x).symm.trans h1)
      exact smul_ne_zero two_ne_zero (AnnulusCurl.spin_ne_zero _) (congrArg Prod.fst h2)
  · rintro (x | ⟨k, θ⟩) (y | ⟨k', θ'⟩) hne h
    · exact x.1.elim
    · exact x.1.elim
    · exact y.1.elim
    have h : TorusCurl.shadow θ = TorusCurl.shadow θ' := hd ▸ h
    have hθ : θ ≠ θ' := fun h => hne (by rw [h, Subsingleton.elim (α := Unit) k k'])
    refine ⟨BoundarylessManifold.isInteriorPoint, ?_, ?_⟩
    · change Disjoint (mfderiv _ _ (TorusCurl.tangle.link.coreProjection ()) θ).range
          (mfderiv _ _ (TorusCurl.tangle.link.coreProjection ()) θ').range
      rw [hd]
      exact TorusCurl.crossing hθ h
    · rintro (z | ⟨j, φ⟩) hz
      · exact z.1.elim
      have hz : TorusCurl.shadow φ = TorusCurl.shadow θ := hd ▸ hz
      have hj : ∀ i i' : TorusCurl.tangle.link.ι, i = i' := Subsingleton.elim (α := Unit)
      exact (TorusCurl.eq_or_eq hθ h hz).imp (fun h => by rw [h, hj j k])
        fun h => by rw [h, hj j k']

/-- A closed curve that crosses itself is no loop in the sense of diagrams. -/
theorem not_isLoopDiagram_torusCurl : ¬TorusCurl.tangle.IsLoopDiagram := fun h => by
  have hd : ⇑(TorusCurl.tangle.link.coreProjection ()) = TorusCurl.shadow :=
    TorusCurl.coreProjection_tangle
  have h1 := h.2.2.2
    (mem_range_self (f := TorusCurl.tangle.core) (Sum.inr ((), Circle.exp 0)))
    (mem_range_self (f := TorusCurl.tangle.core) (Sum.inr ((), Circle.exp Real.pi)))
    ((congrFun hd _).trans (TorusCurl.shadow_exp_pi.trans (congrFun hd _).symm))
  have h2 := congrArg (fun x : Circle × I × I => (x.1 : ℂ).re) (TorusCurl.tube_injective h1)
  norm_num at h2

end Curl

end ComplementaryLemmas
