import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SideOrbits
import Canon.Other.Proofs.TQFT.BHMV.ConformalBlocks

/-!
# The vertices of a spine and the pieces of the surface

A trivalent graph dual to flat planes, whose lifts to the universal covering are connected, has
the same stars as the lifted pieces of the surface cut along the boundaries of the planes: in both
cubic trees the same intersections of two sides are finite. So vertices and pieces correspond
with their three edges, also when the planes meet one another.

## Main results

* `Canon.RegionLifts.SpineData.exists_vertex_of_region`
* `Canon.RegionLifts.SpineData.exists_region_of_vertex`
-/

noncomputable section

open Set Filter Topology Relation
open scoped unitInterval

namespace Canon.RegionLifts

variable {F X E : Type*} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace E] {n : ℕ}

/-- A graph without circles dual to the planes of a cut level, with connected lifts. -/
structure SpineData (D : LevelPieces F X n) (p : E → X) where
  /-- The graph. -/
  graph : EmbeddedTrivalentGraph X
  /-- The edge dual to each plane. -/
  dual : Fin n ≃ Fin graph.numEdges
  ends_ne_none : ∀ e, graph.ends e ≠ none
  nonempty_vertex : Nonempty (Fin graph.numVertices)
  meets : ∀ i, ∃! x, x ∈ range (graph.edge (dual i)) ∩ range (D.disc i)
  misses : ∀ i j, i ≠ j → Disjoint (range (graph.edge (dual i))) (range (D.disc j))
  connected : ∀ u v : {z : E // p z ∈ range graph.vertex}, ReflTransGen (fun a b =>
    ∃ (i : Fin graph.numEdges) (L : C(I, E)), p ∘ L = graph.edge i ∧
      ((L 0 = a.1 ∧ L 1 = b.1) ∨ (L 0 = b.1 ∧ L 1 = a.1))) u v

namespace SpineData

variable {D : LevelPieces F X n} {p : E → X} (S : SpineData D p) (hp : IsCoveringMap p)

/-- The vertices do not lie on the planes. -/
lemma vertex_notMem (v : Fin S.graph.numVertices) (i : Fin n) :
    S.graph.vertex v ∉ range (D.disc i) := by
  intro hv
  have hall : ∀ h, S.graph.endVertex h = some v → h.1 = S.dual i := by
    intro h hh
    obtain ⟨j, hj⟩ := S.dual.surjective h.1
    rcases eq_or_ne j i with rfl | hne
    · exact hj.symm
    refine absurd hv fun hv => disjoint_left.1 (S.misses j i hne) ?_ hv
    rcases he : S.graph.ends h.1 with _ | ⟨a, b⟩
    · exact absurd he (S.ends_ne_none _)
    simp only [EmbeddedTrivalentGraph.endVertex, he, Option.map_some, Option.some.injEq] at hh
    obtain ⟨h0, h1⟩ := S.graph.edge_ends _ _ _ he
    rw [hj]
    subst hh
    cases h.2
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  have h3 : Nat.card {h // S.graph.endVertex h = some v} = 3 := S.graph.trivalent v
  have := Nat.card_le_card_of_injective
    (fun h : {h // S.graph.endVertex h = some v} => h.1.2) fun a b hab =>
      Subtype.ext (Prod.ext ((hall _ a.2).trans (hall _ b.2).symm) hab)
  simp only [Nat.card_eq_fintype_card] at h3 this
  simp at this
  omega

/-- The ends of the edges are vertices. -/
lemma edge_end_mem (i : Fin S.graph.numEdges) (b : Bool) :
    S.graph.edge i (bif b then 1 else 0) ∈ range S.graph.vertex := by
  rcases he : S.graph.ends i with _ | ⟨u, v⟩
  · exact absurd he (S.ends_ne_none i)
  · obtain ⟨h0, h1⟩ := S.graph.edge_ends _ _ _ he
    cases b
    · exact ⟨u, h0.symm⟩
    · exact ⟨v, h1.symm⟩

lemma exists_crossing_time (i : Fin n) :
    ∃! t, S.graph.edge (S.dual i) t ∈ range (D.disc i) := by
  obtain ⟨x, ⟨⟨t, ht⟩, hx⟩, huniq⟩ := S.meets i
  refine ⟨t, show S.graph.edge (S.dual i) t ∈ range (D.disc i) by rw [ht]; exact hx,
    fun t' ht' => ?_⟩
  have hint : ∀ s, S.graph.edge (S.dual i) s ∈ range (D.disc i) → s ≠ 0 ∧ s ≠ 1 := by
    intro s hs
    constructor <;> rintro rfl
    · obtain ⟨v, hv⟩ := S.edge_end_mem (S.dual i) false
      exact S.vertex_notMem v i (hv ▸ hs)
    · obtain ⟨v, hv⟩ := S.edge_end_mem (S.dual i) true
      exact S.vertex_notMem v i (hv ▸ hs)
  obtain ⟨h0, h1⟩ := hint t (ht ▸ hx)
  obtain ⟨h0', h1'⟩ := hint t' ht'
  exact (S.graph.injective _ _ _ _ h1' (fun h => absurd h h0') h1 (fun h => absurd h h0)
    ((huniq _ ⟨mem_range_self t', ht'⟩).trans ht.symm)).2

/-- The parameter at which an edge meets its plane. -/
def time (i : Fin n) : I := (S.exists_crossing_time i).choose

lemma time_spec (i : Fin n) : S.graph.edge (S.dual i) (S.time i) ∈ range (D.disc i) :=
  (S.exists_crossing_time i).choose_spec.1

/-- The parameter of the plane at the crossing with its edge. -/
def crossing (i : Fin n) : Plane := (S.time_spec i).choose

lemma disc_crossing (i : Fin n) :
    D.disc i (S.crossing i) = S.graph.edge (S.dual i) (S.time i) := (S.time_spec i).choose_spec

/-- The unit interval is simply connected and locally connected by paths. -/
lemma interval_instances : SimplyConnectedSpace I ∧ LocallyPathConnectedSpace I :=
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  ⟨inferInstance, (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace⟩

lemma exists_edgeLift (e : D.Edge p) : ∃! L : C(I, E),
    L (S.time e.1) = D.discLift hp e (S.crossing e.1) ∧ p ∘ L = S.graph.edge (S.dual e.1) :=
  have := interval_instances.1
  have := interval_instances.2
  hp.existsUnique_continuousMap_lifts _ _ _ (by
    rw [← S.disc_crossing, ← congrFun (D.comp_discLift hp e)]; rfl)

/-- The lift of the dual edge through a lifted plane. -/
def edgeLift (e : D.Edge p) : C(I, E) := (S.exists_edgeLift hp e).choose

lemma edgeLift_time (e : D.Edge p) :
    S.edgeLift hp e (S.time e.1) = D.discLift hp e (S.crossing e.1) :=
  (S.exists_edgeLift hp e).choose_spec.1.1

lemma p_edgeLift (e : D.Edge p) (t : I) :
    p (S.edgeLift hp e t) = S.graph.edge (S.dual e.1) t :=
  congrFun (S.exists_edgeLift hp e).choose_spec.1.2 t

/-- Every lift of an edge is the one through some lifted plane. -/
lemma exists_edgeLift_eq (i : Fin n) {L : C(I, E)} (hL : p ∘ L = S.graph.edge (S.dual i)) :
    ∃ e : D.Edge p, e.1 = i ∧ S.edgeLift hp e = L := by
  obtain ⟨g, ⟨hg, hgp⟩, -⟩ := PlaneLifts.exists_lift hp (D.disc i) (w := S.crossing i)
    (e := L (S.time i)) ((congrFun hL _).trans (S.disc_crossing i).symm)
  obtain ⟨w, hw⟩ := D.exists_base i
  refine ⟨⟨i, g w, (congrFun hgp w).trans hw⟩, rfl, ?_⟩
  set e : D.Edge p := ⟨i, g w, (congrFun hgp w).trans hw⟩
  obtain ⟨u, hu⟩ := D.name_mem_discLift hp e
  have hge : D.discLift hp e = g :=
    PlaneLifts.lift_eq_of_apply_eq hp (D.isClosedEmbedding_disc i).injective
      (D.comp_discLift hp e) hgp hu
  exact ((S.exists_edgeLift hp e).unique (S.exists_edgeLift hp e).choose_spec.1
    ⟨by rw [hge]; exact hg.symm, hL⟩)

/-- A lifted edge meets only its own lifted plane, once. -/
lemma eq_of_edgeLift_mem {h e : D.Edge p} {t : I}
    (ht : S.edgeLift hp h t ∈ range (D.discLift hp e)) : h = e ∧ t = S.time h.1 := by
  obtain ⟨u, hu⟩ := ht
  have hX : S.graph.edge (S.dual h.1) t ∈ range (D.disc e.1) :=
    ⟨u, by rw [← congrFun (D.comp_discLift hp e) u, Function.comp_apply, hu, S.p_edgeLift hp]⟩
  have hi : h.1 = e.1 := by
    by_contra hne
    exact disjoint_left.1 (S.misses _ _ hne) (mem_range_self t) hX
  have htime : t = S.time h.1 := (S.exists_crossing_time h.1).unique (hi ▸ hX) (S.time_spec h.1)
  refine ⟨D.eq_of_mem_discLift hp hi ⟨S.crossing h.1, ?_⟩ ⟨u, hu⟩, htime⟩
  rw [htime, S.edgeLift_time]

/-- The vertices of the lifted graph. -/
abbrev Vertex : Type _ := {z : E // p z ∈ range S.graph.vertex}

/-- The two ends of a lifted edge. -/
def endPoint (e : D.Edge p) (b : Bool) : S.Vertex :=
  ⟨S.edgeLift hp e (bif b then 1 else 0), by rw [S.p_edgeLift]; exact S.edge_end_mem _ b⟩

/-- Along a lifted edge other than the one of `e` the side of `e` does not change. -/
lemma sideAt_endPoint {h e : D.Edge p} (hne : h ≠ e) (b b' : Bool) :
    D.sideAt hp e (S.endPoint hp h b).1 = D.sideAt hp e (S.endPoint hp h b').1 := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩)
  refine D.sideAt_eq_of_joinedIn hp e ⟨(PathConnectedSpace.somePath (bif b then (1 : I) else 0)
    (bif b' then 1 else 0)).map (S.edgeLift hp h).continuous, fun t ht => ?_⟩
  exact hne (S.eq_of_edgeLift_mem hp ht).1

/-- The lifted edge at a half edge of a lifted vertex. -/
lemma exists_edge_at (z : S.Vertex) {v : Fin S.graph.numVertices} (hv : S.graph.vertex v = p z.1)
    (h : {h // S.graph.endVertex h = some v}) :
    ∃ e : D.Edge p, S.dual e.1 = h.1.1 ∧ S.endPoint hp e h.1.2 = z := by
  have := interval_instances.1
  have := interval_instances.2
  obtain ⟨⟨i, b⟩, hh⟩ := h
  obtain ⟨j, rfl⟩ := S.dual.surjective i
  have hend : S.graph.edge (S.dual j) (bif b then 1 else 0) = p z.1 := by
    rcases he : S.graph.ends (S.dual j) with _ | ⟨u, w⟩
    · exact absurd he (S.ends_ne_none _)
    simp only [EmbeddedTrivalentGraph.endVertex, he, Option.map_some, Option.some.injEq] at hh
    obtain ⟨h0, h1⟩ := S.graph.edge_ends _ _ _ he
    subst hh
    cases b
    · exact h0.trans hv
    · exact h1.trans hv
  obtain ⟨L, ⟨hLz, hL⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (S.graph.edge (S.dual j)) _ z.1 hend.symm
  obtain ⟨e, he, heL⟩ := S.exists_edgeLift_eq hp j hL
  refine ⟨e, by rw [he], Subtype.ext ?_⟩
  show S.edgeLift hp e _ = z.1
  rw [heL]
  exact hLz

/-- The vertex below a lifted vertex. -/
def base (z : S.Vertex) : Fin S.graph.numVertices := z.2.choose

lemma vertex_base (z : S.Vertex) : S.graph.vertex (S.base z) = p z.1 := z.2.choose_spec

/-- The lifted edge at a half edge. -/
def edgeAt (z : S.Vertex) (h : {h // S.graph.endVertex h = some (S.base z)}) : D.Edge p :=
  (S.exists_edge_at hp z (S.vertex_base z) h).choose

lemma edgeAt_spec (z : S.Vertex) (h : {h // S.graph.endVertex h = some (S.base z)}) :
    S.dual (S.edgeAt hp z h).1 = h.1.1 ∧ S.endPoint hp (S.edgeAt hp z h) h.1.2 = z :=
  (S.exists_edge_at hp z (S.vertex_base z) h).choose_spec

/-- The edges at a lifted vertex. -/
def star (z : S.Vertex) : Finset (D.Edge p) := by
  classical
  exact Finset.univ.image (S.edgeAt hp z)

theorem mem_star_iff (z : S.Vertex) (e : D.Edge p) :
    e ∈ S.star hp z ↔ ∃ b, S.endPoint hp e b = z := by
  classical
  simp only [star, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨h, he⟩ => ⟨h.1.2, he ▸ (S.edgeAt_spec hp z h).2⟩, fun ⟨b, hb⟩ => ?_⟩
  have hh : S.graph.endVertex (S.dual e.1, b) = some (S.base z) := by
    rcases he : S.graph.ends (S.dual e.1) with _ | ⟨u, w⟩
    · exact absurd he (S.ends_ne_none _)
    obtain ⟨h0, h1⟩ := S.graph.edge_ends _ _ _ he
    have hval := congrArg (fun y : S.Vertex => p y.1) hb
    simp only [endPoint, S.p_edgeLift hp, ← S.vertex_base z] at hval
    simp only [EmbeddedTrivalentGraph.endVertex, he, Option.map_some, Option.some.injEq]
    cases b
    · exact S.graph.vertex_injective (h0.symm.trans hval)
    · exact S.graph.vertex_injective (h1.symm.trans hval)
  refine ⟨⟨_, hh⟩, ?_⟩
  obtain ⟨h1, h2⟩ := S.edgeAt_spec hp z ⟨(S.dual e.1, b), hh⟩
  have hi := S.dual.injective h1
  set e' := S.edgeAt hp z ⟨(S.dual e.1, b), hh⟩
  have := interval_instances.2
  have hconn : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.1 (convex_Icc (0 : ℝ) 1).isPreconnected
  have hL : S.edgeLift hp e' = S.edgeLift hp e := ContinuousMap.ext (congrFun
    (hp.eq_of_comp_eq (S.edgeLift hp e').continuous (S.edgeLift hp e).continuous
      (funext fun t => by
        rw [Function.comp_apply, Function.comp_apply, S.p_edgeLift hp, S.p_edgeLift hp, hi])
      _ (congrArg Subtype.val (h2.trans hb.symm))))
  refine (S.eq_of_edgeLift_mem hp (h := e') (e := e) (t := S.time e.1) ?_).1
  rw [hL, S.edgeLift_time]
  exact mem_range_self _

variable [LocallyPathConnectedSpace F] [T2Space X] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E]
  (hsurj : Function.Surjective p)

include hsurj in
/-- Whether an intersection of sides holds infinitely many vertices of the lifted graph is told
by the lifted pieces. -/
theorem finite_quadrant_iff (e f : D.Edge p) (a b : Bool) :
    {z : S.Vertex | D.sideAt hp e z.1 = a ∧ D.sideAt hp f z.1 = b}.Finite ↔
      ((D.sideSystem hp).quadrant e a f b).Finite := by
  have := S.nonempty_vertex
  choose z hz using fun v : Fin S.graph.numVertices => hsurj (S.graph.vertex v)
  choose c hc using fun r => hsurj (D.lvl (D.centre r))
  have := D.fintypeRegion
  have : Nonempty D.Region := by
    obtain ⟨v⟩ := S.nonempty_vertex
    have hpos : 0 < Nat.card {h // S.graph.endVertex h = some v} := by
      rw [show Nat.card {h // S.graph.endVertex h = some v} = 3 from S.graph.trivalent v]; simp
    obtain ⟨⟨⟨i, -⟩, -⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    exact ⟨D.sideRegion (S.dual.symm i, true)⟩
  obtain ⟨r₀⟩ := (inferInstance : Nonempty D.Region)
  rw [D.finite_iff_of_orbits hp (fun w : S.Vertex => w.1) Subtype.val_injective z
    (fun w => by obtain ⟨v, hv⟩ := w.2; exact ⟨v, hv.symm.trans (hz v).symm⟩)
    (fun v g => ⟨⟨g • z v, v, ((g.2 _).trans (hz v)).symm⟩, rfl⟩) (c r₀)]
  refine (D.finite_iff_of_orbits hp (fun w : D.Vertex p => w.2.1) (fun u w huw => ?_) c
    (fun w => ⟨w.1, w.2.2.trans (hc w.1).symm⟩)
    (fun r g => ⟨⟨r, g • c r, (g.2 _).trans (hc r)⟩, rfl⟩) (c r₀)).symm
  obtain ⟨r, a⟩ := u
  obtain ⟨r', a'⟩ := w
  have huw : a.1 = a'.1 := huw
  have hlvl : D.lvl (D.centre r) = D.lvl (D.centre r') := by rw [← a.2, ← a'.2, huw]
  obtain rfl : r = r' :=
    D.eq_of_mem_region (D.centre_mem r) (D.lvl_injective hlvl ▸ D.centre_mem r')
  rw [Subtype.ext huw]

include hsurj in
/-- The two ends of a lifted edge lie on the two sides of its plane. -/
theorem sideAt_endPoint_ne (e : D.Edge p) :
    D.sideAt hp e (S.endPoint hp e false).1 ≠ D.sideAt hp e (S.endPoint hp e true).1 := by
  intro heq
  have hconst : ∀ u v : S.Vertex, D.sideAt hp e u.1 = D.sideAt hp e v.1 := by
    intro u v
    induction S.connected u v with
    | refl => rfl
    | tail _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨i, L, hL, hends⟩ := hbc
      obtain ⟨j, rfl⟩ := S.dual.surjective i
      obtain ⟨e', -, rfl⟩ := S.exists_edgeLift_eq hp j hL
      have hb : ∀ b b', D.sideAt hp e (S.endPoint hp e' b).1 =
          D.sideAt hp e (S.endPoint hp e' b').1 := by
        rcases eq_or_ne e' e with rfl | hne
        · intro b b'
          cases b <;> cases b' <;> first | rfl | exact heq | exact heq.symm
        · exact S.sideAt_endPoint hp hne
      rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [← h0, ← h1]; exact hb false true
      · rw [← h0, ← h1]; exact hb true false
  classical
  obtain ⟨f, -, hfe⟩ := Finset.exists_mem_ne
    (s := D.star hp (D.edgeEnd hp e true)) (by rw [D.card_star]; omega) e
  have hsome : ∀ a : Bool, ∃ z : S.Vertex, D.sideAt hp e z.1 = a := by
    intro a
    by_contra hno
    simp only [not_exists] at hno
    have hfin : ∀ b, ((D.sideSystem hp).quadrant e a f b).Finite := fun b =>
      (S.finite_quadrant_iff hp hsurj e f a b).1
        ((Set.finite_empty).subset fun z hz => absurd hz.1 (hno z))
    exact (D.sideSystem hp).infinite_side e a
        (((hfin true).union (hfin false)).subset fun w hw => by
      change (D.sideSystem hp).side e w = a at hw
      cases hb : (D.sideSystem hp).side f w
      · exact .inr ⟨hw, hb⟩
      · exact .inl ⟨hw, hb⟩)
  obtain ⟨u, hu⟩ := hsome true
  obtain ⟨v, hv⟩ := hsome false
  exact absurd ((hu.symm.trans (hconst u v)).trans hv) (by simp)

include hsurj in
lemma edgeAt_injective (z : S.Vertex) : Function.Injective (S.edgeAt hp z) := by
  rintro ⟨⟨i, b⟩, hh⟩ ⟨⟨j, b'⟩, hh'⟩ he
  obtain ⟨h1, h2⟩ := S.edgeAt_spec hp z ⟨⟨i, b⟩, hh⟩
  obtain ⟨h1', h2'⟩ := S.edgeAt_spec hp z ⟨⟨j, b'⟩, hh'⟩
  rw [← he] at h1' h2'
  obtain rfl : i = j := h1.symm.trans h1'
  have hb : b = b' := by
    by_contra hne
    refine S.sideAt_endPoint_ne hp hsurj (S.edgeAt hp z ⟨(i, b), hh⟩) ?_
    cases b <;> cases b'
    · exact absurd rfl hne
    · rw [h2, h2']
    · rw [h2, h2']
    · exact absurd rfl hne
  subst hb
  rfl

/-- The cubic tree of the lifted graph. -/
def sideSystem : SideSystem S.Vertex (D.Edge p) where
  star := S.star hp
  side e z := D.sideAt hp e z.1
  card_star z := by
    classical
    rw [star, Finset.card_image_of_injective _ (S.edgeAt_injective hp hsurj z), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    exact S.graph.trivalent _
  exists_mem e := ⟨_, (S.mem_star_iff hp _ e).2 ⟨true, rfl⟩⟩
  exists_other {z e} he := by
    obtain ⟨b, rfl⟩ := (S.mem_star_iff hp z e).1 he
    refine ⟨S.endPoint hp e (!b), fun h => S.sideAt_endPoint_ne hp hsurj e ?_,
      (S.mem_star_iff hp _ e).2 ⟨!b, rfl⟩⟩
    cases b
    · rw [← h]; rfl
    · rw [← h]; rfl
  eq_of_mem {u v x e} hu hv hx huv := by
    obtain ⟨a, rfl⟩ := (S.mem_star_iff hp _ e).1 hu
    obtain ⟨b, rfl⟩ := (S.mem_star_iff hp _ e).1 hv
    obtain ⟨d, rfl⟩ := (S.mem_star_iff hp _ e).1 hx
    cases a <;> cases b <;> cases d <;> first | exact .inl rfl | exact .inr rfl |
      exact absurd rfl huv
  side_ne {u v e} hu hv huv := by
    obtain ⟨a, rfl⟩ := (S.mem_star_iff hp _ e).1 hu
    obtain ⟨b, rfl⟩ := (S.mem_star_iff hp _ e).1 hv
    have h := S.sideAt_endPoint_ne hp hsurj e
    cases a <;> cases b <;> first | exact absurd rfl huv | exact h | exact h.symm
  side_eq {u v e h} hu hv hne := by
    obtain ⟨a, rfl⟩ := (S.mem_star_iff hp _ h).1 hu
    obtain ⟨b, rfl⟩ := (S.mem_star_iff hp _ h).1 hv
    exact S.sideAt_endPoint hp hne a b
  connected u v := by
    refine ReflTransGen.mono (fun a b ⟨i, L, hL, hends⟩ => ?_) _ _ (S.connected u v)
    obtain ⟨j, rfl⟩ := S.dual.surjective i
    obtain ⟨e, -, rfl⟩ := S.exists_edgeLift_eq hp j hL
    refine ⟨e, ?_⟩
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨(S.mem_star_iff hp a e).2 ⟨false, Subtype.ext h0⟩,
        (S.mem_star_iff hp b e).2 ⟨true, Subtype.ext h1⟩⟩
    · exact ⟨(S.mem_star_iff hp a e).2 ⟨true, Subtype.ext h1⟩,
        (S.mem_star_iff hp b e).2 ⟨false, Subtype.ext h0⟩⟩

omit [LocallyPathConnectedSpace E] in
include hp in
/-- A piece and a vertex with one star have their sides and half edges matched. -/
theorem exists_equiv_of_star_eq {w : D.Vertex p} {z : S.Vertex}
    (h : S.star hp z = D.star hp w) :
    ∃ β : {q // D.sideRegion q = w.1} ≃ {k // S.graph.endVertex k = some (S.base z)},
      ∀ q, (β q).1.1 = S.dual q.1.1 := by
  classical
  have hex : ∀ q : {q // D.sideRegion q = w.1}, ∃ k, S.edgeAt hp z k = D.edgeAt hp w q.1.1
      q.1.2 q.2 := by
    intro q
    have hq : D.edgeAt hp w q.1.1 q.1.2 q.2 ∈ S.star hp z :=
      h ▸ (D.mem_star_iff hp w _).2 ⟨q.1.2, (D.edgeEnd_edgeAt hp w _ _ q.2).2⟩
    simpa [star] using hq
  choose β hβ using hex
  have hinj : Function.Injective β := by
    intro q q' hqq
    have he := (hβ q).symm.trans ((congrArg (S.edgeAt hp z) hqq).trans (hβ q'))
    obtain ⟨hi, hb⟩ := D.edgeEnd_edgeAt hp w q.1.1 q.1.2 q.2
    obtain ⟨hi', hb'⟩ := D.edgeEnd_edgeAt hp w q'.1.1 q'.1.2 q'.2
    rw [← he] at hi' hb'
    refine Subtype.ext (Prod.ext (hi.symm.trans hi') ?_)
    exact (D.sideAt_edgeEnd hp (D.edgeAt hp w q.1.1 q.1.2 q.2) q.1.2).symm.trans
      ((congrArg (fun x : D.Vertex p => D.sideAt hp (D.edgeAt hp w q.1.1 q.1.2 q.2) x.2.1)
        (hb.trans hb'.symm)).trans (D.sideAt_edgeEnd hp _ q'.1.2))
  have hcard : Fintype.card {q // D.sideRegion q = w.1} =
      Fintype.card {k // S.graph.endVertex k = some (S.base z)} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, D.card_sides]
    exact (S.graph.trivalent _).symm
  refine ⟨Equiv.ofBijective β ((Fintype.bijective_iff_injective_and_card β).2 ⟨hinj, hcard⟩),
    fun q => ?_⟩
  show (β q).1.1 = S.dual q.1.1
  rw [← (S.edgeAt_spec hp z (β q)).1, hβ q, (D.edgeEnd_edgeAt hp w _ _ q.2).1]

include hp hsurj in
/-- Every piece matches a vertex with the same three edges. -/
theorem exists_vertex_of_region (r : D.Region) :
    ∃ (v : Fin S.graph.numVertices)
      (β : {q // D.sideRegion q = r} ≃ {k // S.graph.endVertex k = some v}),
      ∀ q, (β q).1.1 = S.dual q.1.1 := by
  obtain ⟨a, ha⟩ := hsurj (D.lvl (D.centre r))
  obtain ⟨z, hz, -⟩ := (D.sideSystem hp).existsUnique_star_eq (S.sideSystem hp hsurj)
    (fun e f a b _ => (S.finite_quadrant_iff hp hsurj e f a b).symm) ⟨r, a, ha⟩
  exact ⟨_, S.exists_equiv_of_star_eq hp (w := ⟨r, a, ha⟩) hz⟩

include hp hsurj in
/-- Every vertex matches a piece with the same three edges. -/
theorem exists_region_of_vertex (v : Fin S.graph.numVertices) :
    ∃ (r : D.Region) (β : {q // D.sideRegion q = r} ≃ {k // S.graph.endVertex k = some v}),
      ∀ q, (β q).1.1 = S.dual q.1.1 := by
  obtain ⟨a, ha⟩ := hsurj (S.graph.vertex v)
  let z : S.Vertex := ⟨a, v, ha.symm⟩
  obtain ⟨w, hw, -⟩ := (S.sideSystem hp hsurj).existsUnique_star_eq (D.sideSystem hp)
    (fun e f a b _ => S.finite_quadrant_iff hp hsurj e f a b) z
  have hb : S.base z = v := S.graph.vertex_injective ((S.vertex_base z).trans ha)
  refine ⟨w.1, ?_⟩
  rw [← hb]
  exact S.exists_equiv_of_star_eq hp hw.symm

end SpineData

end Canon.RegionLifts
