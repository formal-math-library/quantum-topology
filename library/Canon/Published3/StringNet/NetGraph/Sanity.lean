/-
Tests for coloured graphs with a boundary value.
-/
import Canon.Lemmas.Links3.StringNet.DotGraph
import Canon.Lemmas.Links3.StringNet.OfPL
import Canon.Lemmas.Links3.StringNet.Recolour
import Canon.Lemmas.Topology.PlanarSign
import Canon.Published3.StringNet.NetGraph
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.PathConnected

/-!
# Tests for coloured graphs with a boundary value

* On a surface without boundary the orientations are the oriented atlases of the library.
* The image of the square under a similarity of the plane is a disc, its mirror image is not.
* A vertex with `n` straight legs to the rim of the square, of any colours, is a coloured graph.
* A piecewise-linear disc is a disc, and a piecewise-linear coloured graph is a coloured graph with
  the trivial boundary value.
* A coloured graph is a compact part of the surface, apart from the points of its boundary value,
  which it determines.  It has as many legs as there are such points; the half-edges at its vertices
  are counted.  Off the vertices each of its points is on one edge, once.
* Isotopy is symmetric and does not depend on the numbering of the vertices.  It moves an isolated
  vertex in a convex part of the plane to any other point, but never to another component of the
  surface.
-/

namespace Published3.NetGraphSanity

open CategoryTheory MonoidalCategory Set BordismPresentation.StringNet
open scoped ComplexConjugate Manifold

/-- **Comparison.**  On a surface without boundary the orientations are its oriented atlases. -/
theorem orientedAtlas_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {o : Set (OpenPartialHomeomorph S ℂ)} :
    (∃ a : OrientedAtlas S, a.1 = o) ↔ FurtherTheory.IsOrientedAtlas o := by
  refine ⟨?_, fun h => ⟨⟨o, PlaneAtlas.of_isOrientedAtlas h⟩, rfl⟩⟩
  rintro ⟨a, rfl⟩
  exact ⟨fun x => by simpa using a.2.1 (chartAt ℂ x) (mem_chart_source ℂ x), a.2.2⟩

/-- **Example.**  Every similarity of the plane is a disc. -/
theorem isNetDisc_similarity {c : ℂ} (hc : c ≠ 0) (d : ℂ) :
    IsNetDisc Spider.planeAtlas univ fun z => c * z + d :=
  Spider.isNetDisc_affine hc d (mapsTo_univ _ _)

/-- **No example.**  The mirror image of the square is not a disc. -/
theorem not_isNetDisc_conj (U : Set ℂ) :
    ¬ IsNetDisc (⟨_, PlaneAtlas.isOriented⟩ : OrientedAtlas ℂ) U conj := fun h => by
  obtain ⟨e, rfl, -, he⟩ := h.positive (1 / 2 + Complex.I / 2) ⟨by norm_num, by norm_num⟩
  exact Complex.not_isOrientationPreservingAt_conj (isOrientationPreservingAt_id _) he

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Example.**  The vertex with straight legs of the colours `X i` to points of the bottom side
of the square and any morphism `c` is a coloured graph in the open square, with the colours `X i` at
these points. -/
theorem exists_vertex {n : ℕ} (X : Fin n → C)
    (c : 𝟙_ C ⟶ lineObj ((Spider.halfEdges n).map fun a => (X a.1, a.2))) :
    ∃ (V : BoundaryValue ℂ C)
      (G : NetGraph (⟨_, PlaneAtlas.isOriented⟩ : OrientedAtlas ℂ) openUnitSquare V),
      G.toGraphData = Spider.data X c ∧ V.points.card = n ∧
        ∀ (i : Fin n) (b : V.points), (b : ℂ) = ⟨(i + 1) / (n + 1), 0⟩ → V.colour b = X i :=
  ⟨_, Spider.graph X c, rfl, by simp [Spider.value],
    fun i ⟨_, hb⟩ h => by subst h; exact Spider.colour_value X i hb⟩

section Surface

variable {S : Type*} [TopologicalSpace S]

/-- **Comparison.**  Piecewise-linear discs are discs. -/
theorem isNetDisc_of_isEmbeddedDisc [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
    {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S} (hd : IsEmbeddedDisc σ U h) :
    IsNetDisc (OfPL.atlas σ) U h :=
  OfPL.isNetDisc hd

/-- **Example.**  Piecewise-linear coloured graphs are coloured graphs, with the trivial boundary
value. -/
theorem exists_of_colouredGraph [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
    {σ : SurfaceOrientation S} {U : Set S} (G : ColouredGraph C σ U) (V : BoundaryValue S C)
    (hV : V.points = ∅) : ∃ G' : NetGraph (OfPL.atlas σ) U V, G'.toGraphData = G.toGraphData :=
  ⟨OfPL.graph hV G, rfl⟩

variable {o : OrientedAtlas S} {U : Set S} {V W : BoundaryValue S C}

/-- The vertices lie inside the surface. -/
theorem vertex_mem (G : NetGraph o U V) (v : Fin G.numVertices) :
    G.vertex v ∈ (U ∩ o.interior) \ V.points := by
  obtain ⟨h, hd, hm, -, -, hv, -⟩ := G.star v
  have h1 := hd.mapsTo (interior_subset hm)
  rw [BordismPresentation.StringNets.interior_unitSquare] at hm
  obtain ⟨e, he, h2, -⟩ := hd.positive _ hm
  exact hv ▸ ⟨⟨h1.1, mem_iUnion₂.2 ⟨e, he, h2⟩⟩, h1.2⟩

/-- The end of an edge at a vertex is not a point of the boundary value. -/
theorem edge_one_mem_iff (G : NetGraph o U V) (e : Fin G.numEdges) :
    G.edge e 1 ∈ V.points ↔ ∀ v, G.edge e 1 ≠ G.vertex v :=
  ⟨fun h v hv => (vertex_mem G v).2 (hv ▸ h), fun h =>
    ((G.edge_one e).resolve_left (h _)).1⟩

/-- **Property.**  Apart from the points of the boundary value a coloured graph lies in the given
part and inside the surface. -/
theorem support_subset (G : NetGraph o U V) : G.support ⊆ U ∩ o.interior ∪ V.points := by
  have hv := fun v => Or.inl (b := G.vertex v ∈ (V.points : Set S)) (vertex_mem G v).1
  rintro _ (⟨v, rfl⟩ | hx)
  · exact hv v
  obtain ⟨e, t, ⟨h0, h1⟩, rfl⟩ := mem_iUnion.1 hx
  rcases h0.eq_or_lt with rfl | h0
  · exact G.edge_zero e ▸ hv _
  rcases h1.eq_or_lt with rfl | h1
  · exact (G.edge_one e).elim (fun h => h ▸ hv _) fun h => Or.inr h.1
  · exact Or.inl (G.edge_mem e t ⟨h0, h1⟩).1

/-- **Property.**  A coloured graph determines its boundary value. -/
theorem boundaryValue_eq (G : NetGraph o U V) (G' : NetGraph o U W)
    (h : G.toGraphData = G'.toGraphData) : V = W := by
  have key : ∀ (D : GraphData C S) (G : NetGraph o U V) (G' : NetGraph o U W),
      G.toGraphData = D → G'.toGraphData = D → V.points = W.points ∧
        ∀ b (hb : b ∈ V.points) (hb' : b ∈ W.points), V.colour ⟨b, hb⟩ = W.colour ⟨b, hb'⟩ := by
    rintro D G G' rfl h'
    have h1 : ∀ e : Fin G.numEdges, G.edge e 1 ∈ W.points ↔ ∀ v, G.edge e 1 ≠ G.vertex v :=
      h' ▸ edge_one_mem_iff G'
    have h2 : ∀ b ∈ W.points, ∃! e : Fin G.numEdges, G.edge e 1 = b := h' ▸ G'.existsUnique_leg
    have h3 : ∀ (e : Fin G.numEdges) (b : W.points), G.edge e 1 = b → G.colour e = W.colour b :=
      h' ▸ G'.colour_leg
    refine ⟨Finset.ext fun b => ⟨fun hb => ?_, fun hb => ?_⟩, fun b hb hb' => ?_⟩
    · obtain ⟨e, rfl, -⟩ := G.existsUnique_leg b hb
      exact (h1 e).2 ((edge_one_mem_iff G e).1 hb)
    · obtain ⟨e, rfl, -⟩ := h2 b hb
      exact (edge_one_mem_iff G e).2 ((h1 e).1 hb)
    · obtain ⟨e, he, -⟩ := G.existsUnique_leg b hb
      exact (G.colour_leg e ⟨b, hb⟩ he).symm.trans (h3 e ⟨b, hb'⟩ he)
  obtain ⟨B, X⟩ := V
  obtain ⟨B', X'⟩ := W
  obtain ⟨rfl, hX⟩ : B = B' ∧ _ := key _ G G' rfl h.symm
  rw [BoundaryValue.mk.injEq]
  exact ⟨rfl, heq_of_eq (funext fun b => hX b b.2 b.2)⟩

/-- **Value.**  A coloured graph has as many legs as its boundary value has points. -/
theorem card_legs (G : NetGraph o U V) :
    Nat.card {e // G.edge e 1 ∈ V.points} = V.points.card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun e => (⟨G.edge e.1 1, e.2⟩ : V.points)) ⟨?_, ?_⟩
  · exact fun e e' h =>
      Subtype.ext ((G.existsUnique_leg _ e'.2).unique (congrArg Subtype.val h) rfl)
  · rintro ⟨b, hb⟩
    obtain ⟨e, rfl, -⟩ := G.existsUnique_leg b hb
    exact ⟨⟨e, hb⟩, rfl⟩

/-- **Value.**  The half-edges at the vertices and the legs together are two for every edge. -/
theorem sum_length_halfEdges (G : NetGraph o U V) :
    ∑ v, (G.halfEdges v).length + V.points.card = 2 * G.numEdges := by
  classical
  choose l hl using fun b : V.points => (G.existsUnique_leg b b.2).exists
  let f : (Σ v, {a // a ∈ G.halfEdges v}) ⊕ V.points → Fin G.numEdges × Bool :=
    Sum.elim (fun a => a.2) fun b => (l b, false)
  have hf : Function.Bijective f := by
    refine ⟨Function.Injective.sumElim ?_ ?_ ?_, ?_⟩
    · rintro ⟨v, a, ha⟩ ⟨w, _, hw⟩ rfl
      obtain rfl : v = w := by
        rw [G.mem_halfEdges] at ha hw
        obtain ⟨e, _ | _⟩ := a
        · exact G.vertex_injective (ha.symm.trans hw)
        · exact ha.symm.trans hw
      rfl
    · exact fun b b' h => Subtype.ext ((hl b).symm.trans <|
        (congrArg (G.edge · 1) (congrArg Prod.fst h)).trans (hl b'))
    · rintro ⟨v, a, ha⟩ b rfl
      exact (vertex_mem G v).2 (((hl b).symm.trans ((G.mem_halfEdges v _).1 ha)) ▸ b.2)
    · rintro ⟨e, _ | _⟩
      · rcases G.edge_one e with h | ⟨h, -⟩
        · exact ⟨.inl ⟨_, _, (G.mem_halfEdges _ (e, false)).2 h⟩, rfl⟩
        · exact ⟨.inr ⟨_, h⟩, congrArg (·, false) ((G.existsUnique_leg _ h).unique (hl ⟨_, h⟩) rfl)⟩
      · exact ⟨.inl ⟨_, _, (G.mem_halfEdges _ (e, true)).2 rfl⟩, rfl⟩
  have := Fintype.card_of_bijective hf
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm] at this
  rw [← this]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.card_of_subtype (G.halfEdges v).toFinset fun a => List.mem_toFinset,
    List.toFinset_card_of_nodup (G.nodup_halfEdges v)]

/-- **Property.**  Off the vertices each point of a coloured graph is on one edge, once. -/
theorem existsUnique_edge (G : NetGraph o U V) {x : S} (hx : x ∈ G.support)
    (hx' : x ∉ range G.vertex) : ∃! a : Fin G.numEdges × Icc (0 : ℝ) 1, G.edge a.1 a.2 = x := by
  obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 (hx.resolve_left hx')
  refine ⟨(e, ⟨t, ht⟩), rfl, ?_⟩
  rintro ⟨e', s, hs⟩ (h : G.edge e' s = G.edge e t)
  have h0 : ∀ (d : Fin G.numEdges) {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → G.edge d r = G.edge e t →
      0 < r := fun d r hr hd => hr.1.lt_of_ne fun h => by
    subst h
    exact hx' ⟨_, (G.edge_zero d).symm.trans hd⟩
  have h1 : ∀ (d d' : Fin G.numEdges) {r r' : ℝ}, r ∈ Ioc (0 : ℝ) 1 → r' = 1 →
      G.edge d r = G.edge d' r' → G.edge d r = G.edge e t → r = 1 := by
    intro d d' r r' hr hr' hd he
    by_contra hne
    refine (G.edge_mem d r ⟨hr.1, hr.2.lt_of_ne hne⟩).2 (Or.inr ?_)
    subst hr'
    exact hd ▸ ((G.edge_one d').resolve_left fun hv => hx' ⟨_, hv.symm.trans (hd.symm.trans he)⟩).1
  have ht0 := h0 e ht rfl
  have hs0 := h0 e' hs h
  rcases ht.2.eq_or_lt with rfl | ht1
  · obtain rfl := h1 e' e ⟨hs0, hs.2⟩ rfl h h
    have hb := ((G.edge_one e).resolve_left fun hv => hx' ⟨_, hv.symm⟩).1
    obtain rfl := (G.existsUnique_leg _ hb).unique h rfl
    rfl
  have hs1 : s < 1 := hs.2.lt_of_ne fun hs1 => ht1.ne (h1 e e' ⟨ht0, ht.2⟩ hs1 h.symm rfl)
  obtain rfl : e' = e := by
    by_contra hne
    exact G.edge_disjoint e' e hne s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩ h
  obtain rfl := G.edge_injOn e' ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ h
  rfl

/-- **Property.**  A coloured graph is compact. -/
theorem isCompact_support (G : NetGraph o U V) : IsCompact G.support :=
  (finite_range _).isCompact.union
    (isCompact_iUnion fun e => isCompact_Icc.image_of_continuousOn (G.continuousOn_edge e))

/-- **Property.**  Coloured graphs that coincide, up to the numbering and the parametrisations, are
isotopic. -/
theorem isIsotopic_of_agreeOutside {G G' : NetGraph o U V} (h : G.AgreeOutside G'.toGraphData ∅) :
    G.IsIsotopic G' :=
  ⟨G.toGraphData, fun _ => G.vertex, fun _ => G.edge, fun _ => G, fun _ => continuousOn_const,
    fun e => (G.continuousOn_edge e).comp continuousOn_snd fun _ hx => hx.2,
    fun _ _ => rfl, NetRecolour.agreeOutside_self _ _, h⟩

/-- **Property.**  Every coloured graph is isotopic to itself. -/
theorem isIsotopic_refl (G : NetGraph o U V) : G.IsIsotopic G :=
  isIsotopic_of_agreeOutside (NetRecolour.agreeOutside_self _ _)

/-- **Property.**  Isotopy is symmetric. -/
theorem isIsotopic_symm {G G' : NetGraph o U V} (h : G.IsIsotopic G') : G'.IsIsotopic G := by
  obtain ⟨D, p, γ, H, hp, hγ, hH, h0, h1⟩ := h
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t h =>
    ⟨sub_nonneg.2 h.2, sub_le_self 1 h.1⟩
  exact ⟨D, fun t => p (1 - t), fun t => γ (1 - t), fun t => H (1 - t),
    fun v => (hp v).comp (by fun_prop) ht,
    fun e => (hγ e).comp (f := fun x : ℝ × ℝ => (1 - x.1, x.2)) (by fun_prop)
      fun x hx => ⟨ht _ hx.1, hx.2⟩,
    fun t h => hH _ (ht t h), by simpa using h1, by simpa using h0⟩

/-- **Property.**  A coloured graph with its vertices numbered in another way is isotopic to it. -/
theorem exists_isIsotopic_renumber (G : NetGraph o U V) (σ : Equiv.Perm (Fin G.numVertices)) :
    ∃ G' : NetGraph o U V, G.IsIsotopic G' ∧ G'.toGraphData = { G.toGraphData with
      vertex := G.vertex ∘ σ
      source := σ.symm ∘ G.source
      target := σ.symm ∘ G.target
      halfEdges := G.halfEdges ∘ σ
      vertexColour := fun v => G.vertexColour (σ v) } := by
  refine ⟨{ G with
      vertex := G.vertex ∘ σ
      source := σ.symm ∘ G.source
      target := σ.symm ∘ G.target
      halfEdges := G.halfEdges ∘ σ
      vertexColour := fun v => G.vertexColour (σ v)
      vertex_injective := G.vertex_injective.comp σ.injective
      edge_zero := fun e => by simp [G.edge_zero]
      edge_one := fun e => by simpa using G.edge_one e
      edge_mem := by simpa using G.edge_mem
      nodup_halfEdges := fun v => G.nodup_halfEdges (σ v)
      mem_halfEdges := fun v a => (G.mem_halfEdges (σ v) a).trans (by
        simp [Equiv.symm_apply_eq])
      star := fun v => ?_ }, isIsotopic_of_agreeOutside ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
  · obtain ⟨h, hh, h1, h2, h3, h4, h5, h6, h7⟩ := G.star (σ v)
    exact ⟨h, hh, h1, h2, h3, h4, h5, fun w hw => σ.injective (h6 _ hw), h7⟩
  · exact (NetRecolour.agreeOutside_self G.toGraphData ∅).1.1
  · intro v hv
    obtain ⟨v, rfl⟩ := σ.surjective v
    exact ⟨v, rfl, rfl, Category.comp_id _, fun _ x hx => ⟨x, hx, 1, ⟨one_pos, le_rfl⟩, id, rfl,
      strictMono_id.strictMonoOn _, continuousOn_id, mapsTo_id _, fun _ _ => rfl⟩⟩
  · exact (NetRecolour.agreeOutside_self G.toGraphData ∅).1.1
  · exact fun v hv => ⟨σ v, rfl, rfl, Category.comp_id _, fun _ x hx => ⟨x, hx, 1,
      ⟨one_pos, le_rfl⟩, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id, mapsTo_id _,
      fun _ _ => rfl⟩⟩

/-- **Property.**  An isotopy joins every vertex of a graph to one of the other graph by a path in
the surface. -/
theorem exists_joinedIn {G G' : NetGraph o U V} (h : G.IsIsotopic G') (v : Fin G.numVertices) :
    ∃ v', JoinedIn U (G.vertex v) (G'.vertex v') := by
  obtain ⟨D, p, γ, H, hp, -, hH, h0, h1⟩ := h
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ∃ w', (H t).vertex w' = p t w := fun t ht w => by
    rw [hH t ht]
    exact ⟨w, rfl⟩
  have key' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ∃ w', p t w' = (H t).vertex w := fun t ht => by
    rw [hH t ht]
    exact fun w => ⟨w, rfl⟩
  obtain ⟨v₀, hv₀, -⟩ := h0.2.2 v (notMem_empty _)
  obtain ⟨w, hw⟩ := key' 0 (left_mem_Icc.2 zero_le_one) v₀
  obtain ⟨v₁, hv₁⟩ := key 1 (right_mem_Icc.2 zero_le_one) w
  obtain ⟨v', hv', -⟩ := h1.1.2 v₁ (notMem_empty _)
  refine ⟨v', ⟨⟨fun t => p t w, ?_⟩, hw.trans hv₀, (hv'.trans hv₁).symm⟩, fun t => ?_⟩
  · exact (hp w).comp_continuous continuous_subtype_val fun t => t.2
  · obtain ⟨w', hw'⟩ := key t t.2 w
    exact (congrArg (· ∈ U) hw').mp (vertex_mem (H t) w').1.1

end Surface

/-- **Example.**  In a convex open part of the plane an isotopy moves an isolated vertex from any
point to any other one. -/
theorem isIsotopic_dot {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U) {V : BoundaryValue ℂ C}
    (hV : V.points = ∅) (c : 𝟙_ C ⟶ 𝟙_ C) {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ G G' : NetGraph Spider.planeAtlas U V, G.toGraphData = Dot.data p c ∧
      G'.toGraphData = Dot.data q c ∧ G.IsIsotopic G' := by
  have h : ∀ t : ℝ, ∃ G : NetGraph Spider.planeAtlas U V, t ∈ Icc (0 : ℝ) 1 →
      G.toGraphData = Dot.data (p + t * (q - p)) c := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨G, hG⟩ := Dot.exists_graph hU hV c (hc.add_smul_sub_mem hp hq ht)
      exact ⟨G, fun _ => by simpa using hG⟩
    · obtain ⟨G, -⟩ := Dot.exists_graph hU hV c hp
      exact ⟨G, fun h => absurd h ht⟩
  choose H hH using h
  have h0 := hH 0 (left_mem_Icc.2 zero_le_one)
  have he : ∀ e : Fin (H 0).numEdges, False := by
    rw [h0]
    exact fun e => e.elim0
  refine ⟨H 0, H 1, by simpa using h0, by simpa using hH 1 (right_mem_Icc.2 zero_le_one),
    (H 0).toGraphData, fun t _ => p + t * (q - p), fun _ => (H 0).edge, H, fun _ => by fun_prop,
    fun e => (he e).elim, fun t ht => ?_, NetRecolour.agreeOutside_self _ _,
    NetRecolour.agreeOutside_self _ _⟩
  rw [hH t ht, h0]
  rfl

/-- **No example.**  In the plane without the imaginary axis no isotopy moves an isolated vertex
from one side to the other. -/
theorem not_isIsotopic_dot {V : BoundaryValue ℂ C} {c : 𝟙_ C ⟶ 𝟙_ C}
    {G G' : NetGraph Spider.planeAtlas {z | z.re ≠ 0} V} (hG : G.toGraphData = Dot.data (-1) c)
    (hG' : G'.toGraphData = Dot.data 1 c) : ¬ G.IsIsotopic G' := fun h => by
  have key : ∀ v : Fin G.numVertices, G.vertex v = -1 := by
    rw [hG]
    exact fun _ => rfl
  have key' : ∀ v : Fin G'.numVertices, G'.vertex v = 1 := by
    rw [hG']
    exact fun _ => rfl
  obtain ⟨v', γ, hγ⟩ := exists_joinedIn h
    ((congrArg (fun D => Fin D.numVertices) hG).mpr (0 : Fin 1))
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
    (Complex.continuous_re.comp γ.continuous) (c := 0)
    ⟨0, (congrArg Complex.re (γ.source.trans (key _))).trans_le (by norm_num)⟩
    ⟨1, (by norm_num : (0 : ℝ) ≤ (1 : ℂ).re).trans_eq
      (congrArg Complex.re (γ.target.trans (key' _))).symm⟩
  exact hγ t ht

end Published3.NetGraphSanity
