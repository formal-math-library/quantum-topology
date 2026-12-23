import Canon.Other.Proofs.Lemmas.Combinatorics.TreeSides
import Canon.Other.Proofs.Lemmas.Topology.PlaneLifts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The lifted pieces of a surface cut along the boundaries of flat discs

A surface is mapped to a space as a level and is cut along curves, each in the boundary of a flat
plane, into pieces with three sides and without essential loops. In a simply connected covering
the lifted pieces and the lifts of the planes form a cubic tree: each lift of a plane has two
sides and separates the pieces next to it.

## Main results

* `Canon.RegionLifts.LevelPieces.sideSystem`: the cubic tree of lifted pieces.
-/

noncomputable section

open Set Filter Topology Relation
open scoped unitInterval

namespace Canon.RegionLifts

/-- The plane of parameters. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {F X E : Type*} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace E] {n : ℕ}

/-- A level `lvl` of a surface `F` in a space, strips `χ i` along curves met by planes `f i`, and
pieces between the curves, each with three sides and with loops trivial in the space. -/
structure LevelPieces (F X : Type*) [TopologicalSpace F] [TopologicalSpace X] (n : ℕ) where
  /-- The level. -/
  lvl : C(F, X)
  /-- The planes. -/
  disc : Fin n → C(Plane, X)
  /-- The strips along the curves. -/
  strip : Fin n → C(ℝ × ℝ, F)
  /-- The indices of the pieces. -/
  Region : Type
  fintypeRegion : Fintype Region
  /-- The pieces. -/
  region : Region → Set F
  /-- A point of each piece. -/
  centre : Region → F
  /-- The piece beside each side of each curve. -/
  sideRegion : Fin n × Bool → Region
  lvl_injective : Function.Injective lvl
  isClosedEmbedding_disc : ∀ i, IsClosedEmbedding (disc i)
  isFlat_disc : ∀ i, PlaneLifts.IsFlat (disc i)
  strip_periodic : ∀ i s t, strip i (s + 1, t) = strip i (s, t)
  isLocalHomeomorph_strip : ∀ i, IsLocalHomeomorph (strip i)
  eq_of_strip_eq : ∀ i j s s', strip i (s, 0) = strip j (s', 0) → i = j
  strip_notMem : ∀ i j s s' t, t ≠ 0 → strip i (s, t) ≠ strip j (s', 0)
  mem_disc_iff : ∀ i x, lvl x ∈ range (disc i) ↔ ∃ s, strip i (s, 0) = x
  exists_crossing : ∀ i, ∃ (ψ : C(Plane × ℝ, X)) (z₀ : Plane), IsOpenEmbedding ψ ∧
    (∀ q, ψ q ∈ range (disc i) ↔ q.2 = 0) ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, ψ (z₀, t) = lvl (strip i (0, t))
  isOpen_region : ∀ r, IsOpen (region r)
  isPathConnected_region : ∀ r, IsPathConnected (region r)
  centre_mem : ∀ r, centre r ∈ region r
  eq_of_mem_region : ∀ {r r' x}, x ∈ region r → x ∈ region r' → r = r'
  mem_region_iff : ∀ x, (∃ r, x ∈ region r) ↔ ∀ i s, strip i (s, 0) ≠ x
  side_mem : ∀ i (b : Bool), strip i (0, bif b then 1 else -1) ∈ region (sideRegion (i, b))
  card_sides : ∀ r, Nat.card {p : Fin n × Bool // sideRegion p = r} = 3
  loops_trivial : ∀ r (x : region r) (ℓ : Path x x),
    (ℓ.map (lvl.continuous.comp continuous_subtype_val)).Homotopic (Path.refl _)
  level_paths : ∀ x y (α : Path (lvl x) (lvl y)), ∃ β : Path x y,
    α.Homotopic (β.map lvl.continuous)

namespace LevelPieces

variable (D : LevelPieces F X n) {p : E → X} (hp : IsCoveringMap p)

/-- The base point of a plane: its value at the middle of the crossing. -/
lemma exists_base (i : Fin n) : ∃ w, D.disc i w = D.lvl (D.strip i (0, 0)) :=
  (D.mem_disc_iff i _).2 ⟨0, rfl⟩

/-- The edges of the tree: the lifts of the planes, each named by its point over the crossing. -/
abbrev Edge (p : E → X) : Type _ := Σ i, {e : E // p e = D.lvl (D.strip i (0, 0))}

/-- The vertices of the tree: the lifts of the pieces, each named by its point over the centre. -/
abbrev Vertex (p : E → X) : Type _ := Σ r, {e : E // p e = D.lvl (D.centre r)}

/-- The lift of a strip through the name of an edge. -/
def stripLift (e : D.Edge p) : C(ℝ × ℝ, E) :=
  (hp.existsUnique_continuousMap_lifts (D.lvl.comp (D.strip e.1)) (0, 0) e.2.1 e.2.2).choose

lemma stripLift_zero (e : D.Edge p) : D.stripLift hp e (0, 0) = e.2.1 :=
  (hp.existsUnique_continuousMap_lifts (D.lvl.comp (D.strip e.1)) (0, 0) e.2.1
    e.2.2).choose_spec.1.1

lemma p_stripLift (e : D.Edge p) (q : ℝ × ℝ) :
    p (D.stripLift hp e q) = D.lvl (D.strip e.1 q) :=
  congrFun (hp.existsUnique_continuousMap_lifts (D.lvl.comp (D.strip e.1)) (0, 0) e.2.1
    e.2.2).choose_spec.1.2 q

/-- The lift of a plane named by an edge. -/
def discLift (e : D.Edge p) : C(Plane, E) :=
  (hp.existsUnique_continuousMap_lifts (D.disc e.1) (D.exists_base e.1).choose e.2.1
    (e.2.2.trans (D.exists_base e.1).choose_spec.symm)).choose

lemma comp_discLift (e : D.Edge p) : p ∘ D.discLift hp e = D.disc e.1 :=
  (hp.existsUnique_continuousMap_lifts (D.disc e.1) (D.exists_base e.1).choose e.2.1
    (e.2.2.trans (D.exists_base e.1).choose_spec.symm)).choose_spec.1.2

lemma name_mem_discLift (e : D.Edge p) : e.2.1 ∈ range (D.discLift hp e) :=
  ⟨_, (hp.existsUnique_continuousMap_lifts (D.disc e.1) (D.exists_base e.1).choose e.2.1
    (e.2.2.trans (D.exists_base e.1).choose_spec.symm)).choose_spec.1.1⟩

/-- The middle line of a lifted strip lies in its lifted plane. -/
lemma stripLift_mem_discLift (e : D.Edge p) (s : ℝ) :
    D.stripLift hp e (s, 0) ∈ range (D.discLift hp e) := by
  choose w hw using fun s : ℝ => (D.mem_disc_iff e.1 _).2 ⟨s, rfl⟩
  have hwc : Continuous w := (D.isClosedEmbedding_disc e.1).isEmbedding.continuous_iff.2 (by
    simp only [Function.comp_def, hw]
    fun_prop)
  obtain ⟨w₀, hw₀⟩ := D.name_mem_discLift hp e
  refine ⟨w s, congrFun (hp.eq_of_comp_eq (g₁ := fun s => D.discLift hp e (w s))
    (g₂ := fun s => D.stripLift hp e (s, 0)) (by fun_prop) (by fun_prop) (funext fun s => ?_) 0 ?_)
    s⟩
  · exact (congrFun (D.comp_discLift hp e) (w s)).trans ((hw s).trans (D.p_stripLift hp e _).symm)
  · have h : w₀ = w 0 := (D.isClosedEmbedding_disc e.1).injective (by
      rw [hw, ← congrFun (D.comp_discLift hp e) w₀, Function.comp_apply, hw₀, e.2.2])
    show D.discLift hp e (w 0) = D.stripLift hp e (0, 0)
    rw [← h, hw₀, D.stripLift_zero]

/-- Edges whose lifted planes meet are equal. -/
lemma eq_of_mem_discLift {e e' : D.Edge p} (h : e.1 = e'.1) {x : E}
    (hx : x ∈ range (D.discLift hp e)) (hx' : x ∈ range (D.discLift hp e')) : e = e' := by
  obtain ⟨i, a⟩ := e
  obtain ⟨j, b⟩ := e'
  obtain rfl : i = j := h
  obtain ⟨w, hw⟩ := hx
  obtain ⟨w', hw'⟩ := hx'
  have hg := PlaneLifts.lift_eq_of_apply_eq hp (D.isClosedEmbedding_disc i).injective
    (D.comp_discLift hp ⟨i, a⟩) (D.comp_discLift hp ⟨i, b⟩) (hw.trans hw'.symm)
  obtain ⟨u, hu⟩ := D.name_mem_discLift hp ⟨i, a⟩
  obtain ⟨v, hv⟩ := D.name_mem_discLift hp ⟨i, b⟩
  have huv : u = v := (D.isClosedEmbedding_disc i).injective (by
    rw [← congrFun (D.comp_discLift hp ⟨i, a⟩) u, ← congrFun (D.comp_discLift hp ⟨i, b⟩) v,
      Function.comp_apply, Function.comp_apply, hu, hv]
    exact a.2.trans b.2.symm)
  refine congrArg _ (Subtype.ext ?_)
  show a.1 = b.1
  rw [← hu, ← hv, hg, huv]

/-- Two strips lifted through points of one lifted plane have one name. -/
lemma edge_eq_of_stripLift_eq {e e' : D.Edge p} {s s' : ℝ}
    (h : D.stripLift hp e (s, 0) = D.stripLift hp e' (s', 0)) : e = e' := by
  have hi : e.1 = e'.1 := by
    obtain ⟨s'', hs⟩ := (D.mem_disc_iff e.1 (D.strip e.1 (s, 0))).1
      ((D.mem_disc_iff e.1 _).2 ⟨s, rfl⟩)
    have h1 := D.p_stripLift hp e (s, 0)
    rw [h, D.p_stripLift hp e' (s', 0)] at h1
    obtain ⟨s₁, hs₁⟩ := (D.mem_disc_iff e.1 _).1
      (h1 ▸ (D.mem_disc_iff e.1 (D.strip e.1 (s, 0))).2 ⟨s, rfl⟩)
    exact D.eq_of_strip_eq _ _ _ _ hs₁
  exact D.eq_of_mem_discLift hp hi (D.stripLift_mem_discLift hp e s)
    (h ▸ D.stripLift_mem_discLift hp e' s')

/-- Every point over a strip lies on a lifted strip. -/
lemma exists_stripLift_eq (i : Fin n) {q : ℝ × ℝ} {z : E} (hz : p z = D.lvl (D.strip i q)) :
    ∃ e : D.Edge p, e.1 = i ∧ D.stripLift hp e q = z := by
  obtain ⟨L, ⟨hLq, hL⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (D.lvl.comp (D.strip i)) q z hz
  refine ⟨⟨i, L (0, 0), congrFun hL (0, 0)⟩, rfl, ?_⟩
  rw [← hLq]
  exact congrFun (hp.eq_of_comp_eq (D.stripLift hp _).continuous L.continuous
    (funext fun u => (D.p_stripLift hp ⟨i, L (0, 0), congrFun hL (0, 0)⟩ u).trans
      (congrFun hL u).symm) (0, 0) (D.stripLift_zero hp _)) q

/-- The piece of a point of `F` off the curves. -/
lemma mem_region_of_off {i : Fin n} {s t : ℝ} (ht : t ≠ 0) :
    ∃ r, D.strip i (s, t) ∈ D.region r :=
  (D.mem_region_iff _).2 fun j s' h => D.strip_notMem i j s s' t ht h.symm

/-- A half strip lies in one piece. -/
lemma strip_mem_sideRegion (i : Fin n) {b : Bool} {s t : ℝ}
    (ht : if b then 0 < t else t < 0) : D.strip i (s, t) ∈ D.region (D.sideRegion (i, b)) := by
  set S : Set (ℝ × ℝ) := {q | if b then 0 < q.2 else q.2 < 0}
  have hS : IsPreconnected S := by
    cases b
    · exact (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected
    · exact (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected
  have h0 : ((0 : ℝ), bif b then (1 : ℝ) else -1) ∈ S := by cases b <;> simp [S]
  have hsub : (D.strip i) '' S ⊆ ⋃ r, D.region r := by
    rintro _ ⟨⟨s', t'⟩, hq, rfl⟩
    refine mem_iUnion.2 (D.mem_region_of_off fun h => ?_)
    cases b <;> simp [S, h] at hq
  have hpre := hS.image _ (D.strip i).continuous.continuousOn
  obtain ⟨u, hu, rfl⟩ : ∃ u, u ∈ D.strip i '' S ∧ u = D.strip i (s, t) :=
    ⟨_, ⟨(s, t), ht, rfl⟩, rfl⟩
  by_contra hnot
  obtain ⟨r, hr⟩ := mem_iUnion.1 (hsub hu)
  have hne : r ≠ D.sideRegion (i, b) := fun h => hnot (h ▸ hr)
  obtain ⟨y, hy, hy1, hy2⟩ := hpre (D.region (D.sideRegion (i, b)))
    (⋃ r' ∈ {r' | r' ≠ D.sideRegion (i, b)}, D.region r') (D.isOpen_region _)
    (isOpen_biUnion fun r' _ => D.isOpen_region r') (fun y hy => by
      obtain ⟨r', hr'⟩ := mem_iUnion.1 (hsub hy)
      by_cases h : r' = D.sideRegion (i, b)
      · exact .inl (h ▸ hr')
      · exact .inr (mem_biUnion h hr'))
    ⟨_, ⟨_, h0, rfl⟩, D.side_mem i b⟩ ⟨_, hu, mem_biUnion hne hr⟩
  obtain ⟨r', hr', hy'⟩ := mem_iUnion₂.1 hy2
  exact hr' (D.eq_of_mem_region hy' hy1)

variable [LocallyPathConnectedSpace F]

/-- Through every point over a piece passes a lift of the piece. -/
lemma exists_regionLift (hp : IsCoveringMap p) {r : D.Region} {x : F} (hx : x ∈ D.region r) {z : E}
    (hz : p z = D.lvl x) :
    ∃! M : C(D.region r, E), M ⟨x, hx⟩ = z ∧
      p ∘ M = D.lvl ∘ (Subtype.val : D.region r → F) := by
  have := isPathConnected_iff_pathConnectedSpace.1 (D.isPathConnected_region r)
  have : LocallyPathConnectedSpace (D.region r) := (D.isOpen_region r).locallyPathConnectedSpace
  refine hp.existsUnique_continuousMap_lifts_of_range_le
    (f := D.lvl.comp ⟨Subtype.val, continuous_subtype_val⟩) (a₀ := ⟨x, hx⟩) hz ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ)
  refine ⟨1, ?_⟩
  rw [map_one, ← map_one (FundamentalGroup.map (D.lvl.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (⟨x, hx⟩ : D.region r))]
  have h1 := Path.Homotopic.Quotient.eq.2 (D.loops_trivial r ⟨x, hx⟩ ℓ)
  change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.refl _) _ =
    Path.Homotopic.Quotient.map γ _
  rw [show γ = Path.Homotopic.Quotient.mk ℓ from hℓ.symm, ← Path.Homotopic.Quotient.mk_refl,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
  exact h1.symm

/-- The lift of a piece named by a vertex. -/
def regionLift (w : D.Vertex p) : C(D.region w.1, E) :=
  (D.exists_regionLift hp (D.centre_mem w.1) w.2.2).choose

lemma regionLift_centre (w : D.Vertex p) :
    D.regionLift hp w ⟨_, D.centre_mem w.1⟩ = w.2.1 :=
  (D.exists_regionLift hp (D.centre_mem w.1) w.2.2).choose_spec.1.1

lemma p_regionLift (w : D.Vertex p) (x : D.region w.1) :
    p (D.regionLift hp w x) = D.lvl x :=
  congrFun (D.exists_regionLift hp (D.centre_mem w.1) w.2.2).choose_spec.1.2 x

/-- The vertex of a point over a piece. -/
def vertexAt {r : D.Region} {x : F} (hx : x ∈ D.region r) {z : E} (hz : p z = D.lvl x) :
    D.Vertex p :=
  ⟨r, (D.exists_regionLift hp hx hz).choose ⟨_, D.centre_mem r⟩,
    congrFun (D.exists_regionLift hp hx hz).choose_spec.1.2 _⟩

/-- A lifted piece is found from any of its points. -/
lemma vertexAt_regionLift (w : D.Vertex p) {x : F} (hx : x ∈ D.region w.1) {z : E}
    (hz : p z = D.lvl x) (hzw : D.regionLift hp w ⟨x, hx⟩ = z) : D.vertexAt hp hx hz = w := by
  have h := (D.exists_regionLift hp hx hz).unique (D.exists_regionLift hp hx hz).choose_spec.1
    ⟨hzw, funext (D.p_regionLift hp w)⟩
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  show (D.exists_regionLift hp hx hz).choose ⟨_, D.centre_mem w.1⟩ = w.2.1
  rw [h, D.regionLift_centre]

lemma regionLift_vertexAt {r : D.Region} {x : F} (hx : x ∈ D.region r) {z : E}
    (hz : p z = D.lvl x) : D.regionLift hp (D.vertexAt hp hx hz) ⟨x, hx⟩ = z := by
  have h := (D.exists_regionLift hp (D.centre_mem r) (D.vertexAt hp hx hz).2.2).unique
    (D.exists_regionLift hp (D.centre_mem r) (D.vertexAt hp hx hz).2.2).choose_spec.1
    (y₂ := (D.exists_regionLift hp hx hz).choose)
    ⟨rfl, (D.exists_regionLift hp hx hz).choose_spec.1.2⟩
  rw [show D.regionLift hp (D.vertexAt hp hx hz) = (D.exists_regionLift hp hx hz).choose from h]
  exact (D.exists_regionLift hp hx hz).choose_spec.1.1

/-- The end of an edge on one side. -/
def edgeEnd (e : D.Edge p) (b : Bool) : D.Vertex p :=
  D.vertexAt hp (D.side_mem e.1 b) (D.p_stripLift hp e (0, bif b then 1 else -1))

/-- A half of a lifted strip lies in the lifted piece at that end. -/
lemma regionLift_edgeEnd (e : D.Edge p) {b : Bool} {s t : ℝ} (ht : if b then 0 < t else t < 0) :
    D.regionLift hp (D.edgeEnd hp e b) ⟨D.strip e.1 (s, t), D.strip_mem_sideRegion e.1 ht⟩ =
      D.stripLift hp e (s, t) := by
  set S : Set (ℝ × ℝ) := {q | if b then 0 < q.2 else q.2 < 0}
  have hS : IsPreconnected S := by
    cases b
    · exact (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected
    · exact (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected
  have h0 : ((0 : ℝ), bif b then (1 : ℝ) else -1) ∈ S := by cases b <;> simp [S]
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have h := hp.eq_of_comp_eq
    (g₁ := fun q : S => D.regionLift hp (D.edgeEnd hp e b)
      ⟨D.strip e.1 q.1, D.strip_mem_sideRegion e.1 q.2⟩)
    (g₂ := fun q : S => D.stripLift hp e q.1)
    ((D.regionLift hp _).continuous.comp (by fun_prop)) (by fun_prop)
    (funext fun q => (D.p_regionLift hp _ _).trans (D.p_stripLift hp e q.1).symm)
    ⟨_, h0⟩ (D.regionLift_vertexAt hp (D.side_mem e.1 b) (D.p_stripLift hp e _))
  exact congrFun h ⟨(s, t), ht⟩

/-- The lifted pieces avoid the lifted planes. -/
lemma regionLift_notMem_discLift (w : D.Vertex p) (x : D.region w.1) (e : D.Edge p) :
    D.regionLift hp w x ∉ range (D.discLift hp e) := by
  rintro ⟨u, hu⟩
  have h : D.lvl x ∈ range (D.disc e.1) :=
    ⟨u, by rw [← congrFun (D.comp_discLift hp e) u, Function.comp_apply, hu, D.p_regionLift hp]⟩
  obtain ⟨s, hs⟩ := (D.mem_disc_iff e.1 _).1 h
  exact (D.mem_region_iff x.1).1 ⟨w.1, x.2⟩ e.1 s hs

/-- Two points of one lifted piece are joined missing every lifted plane. -/
lemma joinedIn_regionLift (w : D.Vertex p) (x y : D.region w.1) (e : D.Edge p) :
    JoinedIn (range (D.discLift hp e))ᶜ (D.regionLift hp w x) (D.regionLift hp w y) := by
  have := isPathConnected_iff_pathConnectedSpace.1 (D.isPathConnected_region w.1)
  exact ⟨(PathConnectedSpace.somePath x y).map (D.regionLift hp w).continuous,
    fun t => D.regionLift_notMem_discLift hp w _ e⟩

/-- An end is joined to the point of its crossing missing every lifted plane. -/
lemma joinedIn_edgeEnd (h e : D.Edge p) (b : Bool) :
    JoinedIn (range (D.discLift hp e))ᶜ (D.edgeEnd hp h b).2.1
      (D.stripLift hp h (0, bif b then 1 else -1)) := by
  have hb : if b then 0 < (bif b then (1 : ℝ) else -1) else (bif b then (1 : ℝ) else -1) < 0 := by
    cases b <;> simp
  rw [← D.regionLift_edgeEnd hp h (b := b) hb, ← D.regionLift_centre hp (D.edgeEnd hp h b)]
  exact D.joinedIn_regionLift hp _ _ _ e

/-- The side of a point with respect to an edge. -/
def sideAt (e : D.Edge p) (z : E) : Bool :=
  open scoped Classical in
  decide (JoinedIn (range (D.discLift hp e))ᶜ (D.stripLift hp e (0, 1)) z)

omit [LocallyPathConnectedSpace F] in
lemma sideAt_eq_of_joinedIn (e : D.Edge p) {y z : E}
    (h : JoinedIn (range (D.discLift hp e))ᶜ y z) : D.sideAt hp e y = D.sideAt hp e z := by
  classical
  simp only [sideAt]
  exact decide_eq_decide.2 ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

variable [T2Space X] [SimplyConnectedSpace E]

/-- The ends of an edge lie on its two sides. -/
theorem sideAt_edgeEnd (e : D.Edge p) (b : Bool) : D.sideAt hp e (D.edgeEnd hp e b).2.1 = b := by
  classical
  rw [D.sideAt_eq_of_joinedIn hp e (D.joinedIn_edgeEnd hp e e b)]
  have hmem : D.stripLift hp e (0, 1) ∈ (range (D.discLift hp e))ᶜ := by
    intro h
    obtain ⟨u, hu⟩ := h
    obtain ⟨s, hs⟩ := (D.mem_disc_iff e.1 (D.strip e.1 (0, 1))).1
      ⟨u, by rw [← congrFun (D.comp_discLift hp e) u, Function.comp_apply, hu, D.p_stripLift hp]⟩
    exact D.strip_notMem e.1 e.1 0 s 1 one_ne_zero hs.symm
  cases b
  · refine decide_eq_false fun h => ?_
    obtain ⟨ψ, z₀, hψ, hψd, hψl⟩ := D.exists_crossing e.1
    obtain ⟨ψ', ⟨hψ'0, hψ'p⟩, -⟩ := hp.existsUnique_continuousMap_lifts ψ (z₀, (0 : ℝ)) e.2.1
      (by rw [hψl 0 (by norm_num)]; exact e.2.2)
    have hI : IsPreconnected (Icc (-1 : ℝ) 1) := isPreconnected_Icc
    have := isPreconnected_iff_preconnectedSpace.1 hI
    have hψ't := hp.eq_of_comp_eq (g₁ := fun t : Icc (-1 : ℝ) 1 => ψ' (z₀, t))
      (g₂ := fun t : Icc (-1 : ℝ) 1 => D.stripLift hp e (0, t)) (by fun_prop) (by fun_prop)
      (funext fun t => (congrFun hψ'p _).trans ((hψl t t.2).trans (D.p_stripLift hp e _).symm))
      ⟨0, by norm_num⟩ (hψ'0.trans (D.stripLift_zero hp e).symm)
    have hinj : Function.Injective ψ' := Function.Injective.of_comp (f := p) (hψ'p ▸ hψ.injective)
    refine PlaneLifts.not_joinedIn_compl_lift hp (D.isClosedEmbedding_disc e.1).isEmbedding
      (D.isFlat_disc e.1) (D.comp_discLift hp e)
      (IsOpenEmbedding.of_continuous_injective_isOpenMap ψ'.continuous hinj
        (IsLocalHomeomorph.of_comp
          (show IsLocalHomeomorph (p ∘ ψ') by rw [hψ'p]; exact hψ.isLocalHomeomorph)
          hp.isLocalHomeomorph ψ'.continuous).isOpenMap)
      (fun q => by rw [show p (ψ' q) = ψ q from congrFun hψ'p q]; exact hψd q)
      (z₀ := z₀) (hψ'0 ▸ D.name_mem_discLift hp e) one_pos ?_
    rw [show ψ' (z₀, (1 : ℝ)) = _ from congrFun hψ't ⟨1, by norm_num⟩,
      show ψ' (z₀, (-1 : ℝ)) = _ from congrFun hψ't ⟨-1, by norm_num⟩]
    exact h
  · exact decide_eq_true (JoinedIn.refl hmem)

omit [T2Space X] [SimplyConnectedSpace E] in
/-- Along an edge other than `e` the side with respect to `e` does not change. -/
theorem sideAt_eq_of_ne {h e : D.Edge p} (hne : h ≠ e) (b b' : Bool) :
    D.sideAt hp e (D.edgeEnd hp h b).2.1 = D.sideAt hp e (D.edgeEnd hp h b').2.1 := by
  have hseg : JoinedIn (range (D.discLift hp e))ᶜ (D.stripLift hp h (0, -1))
      (D.stripLift hp h (0, 1)) := by
    refine ⟨{ toFun := fun u => D.stripLift hp h (0, 2 * (u : ℝ) - 1)
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by norm_num }, fun u ⟨v, hv⟩ => ?_⟩
    change D.discLift hp e v = D.stripLift hp h (0, 2 * (u : ℝ) - 1) at hv
    obtain ⟨s, hs⟩ := (D.mem_disc_iff e.1 (D.strip h.1 (0, 2 * (u : ℝ) - 1))).1
      ⟨v, by rw [← congrFun (D.comp_discLift hp e) v, Function.comp_apply, hv, D.p_stripLift hp]⟩
    rcases eq_or_ne (2 * (u : ℝ) - 1) 0 with h0 | h0
    · rw [h0] at hs hv
      exact hne (D.eq_of_mem_discLift hp (D.eq_of_strip_eq _ _ _ _ hs).symm
        (D.stripLift_mem_discLift hp h 0) ⟨v, hv⟩)
    · exact D.strip_notMem _ _ _ s _ h0 hs.symm
  have key : ∀ b, D.sideAt hp e (D.edgeEnd hp h b).2.1 =
      D.sideAt hp e (D.stripLift hp h (0, 1)) := fun b => by
    rw [D.sideAt_eq_of_joinedIn hp e (D.joinedIn_edgeEnd hp h e b)]
    cases b
    · exact D.sideAt_eq_of_joinedIn hp e hseg
    · rfl
  rw [key, key]

/-- The edge at a side of a lifted piece. -/
def edgeAt (w : D.Vertex p) (i : Fin n) (b : Bool) (h : D.sideRegion (i, b) = w.1) : D.Edge p :=
  ⟨(D.exists_stripLift_eq hp i (q := (0, bif b then 1 else -1))
    (D.p_regionLift hp w ⟨_, h ▸ D.side_mem i b⟩)).choose.1,
    (D.exists_stripLift_eq hp i (q := (0, bif b then 1 else -1))
      (D.p_regionLift hp w ⟨_, h ▸ D.side_mem i b⟩)).choose.2⟩

omit [T2Space X] [SimplyConnectedSpace E] in
/-- The edge at a side has the piece as its end there. -/
lemma edgeEnd_edgeAt (w : D.Vertex p) (i : Fin n) (b : Bool) (h : D.sideRegion (i, b) = w.1) :
    (D.edgeAt hp w i b h).1 = i ∧ D.edgeEnd hp (D.edgeAt hp w i b h) b = w := by
  have hz := D.p_regionLift hp w ⟨D.strip i (0, bif b then 1 else -1), h ▸ D.side_mem i b⟩
  obtain ⟨hi, hL⟩ :=
    (D.exists_stripLift_eq hp i (q := (0, bif b then 1 else -1)) hz).choose_spec
  refine ⟨hi, ?_⟩
  change D.edgeEnd hp (D.exists_stripLift_eq hp i hz).choose b = w
  set e := (D.exists_stripLift_eq hp i (q := (0, bif b then 1 else -1)) hz).choose
  obtain ⟨j, a⟩ := e
  obtain rfl : j = i := hi
  obtain ⟨r, c⟩ := w
  obtain rfl : D.sideRegion (j, b) = r := h
  exact D.vertexAt_regionLift hp ⟨_, c⟩ (D.side_mem j b) _ hL.symm

omit [T2Space X] [SimplyConnectedSpace E] in
/-- The edge at a side of an end is the edge. -/
lemma edgeAt_edgeEnd (e : D.Edge p) (b : Bool) :
    D.edgeAt hp (D.edgeEnd hp e b) e.1 b rfl = e := by
  have hz := D.p_regionLift hp (D.edgeEnd hp e b)
    ⟨D.strip e.1 (0, bif b then 1 else -1), D.side_mem e.1 b⟩
  obtain ⟨hi, hL⟩ :=
    (D.exists_stripLift_eq hp e.1 (q := (0, bif b then 1 else -1)) hz).choose_spec
  show (D.exists_stripLift_eq hp e.1 hz).choose = e
  set e' := (D.exists_stripLift_eq hp e.1 (q := (0, bif b then 1 else -1)) hz).choose
  have hb : if b then 0 < (bif b then (1 : ℝ) else -1) else (bif b then (1 : ℝ) else -1) < 0 := by
    cases b <;> simp
  rw [D.regionLift_edgeEnd hp e hb] at hL
  obtain ⟨j, a⟩ := e'
  obtain rfl : j = e.1 := hi
  obtain ⟨i, c⟩ := e
  refine congrArg _ (Subtype.ext ?_)
  show a.1 = c.1
  rw [← D.stripLift_zero hp ⟨i, a⟩, ← D.stripLift_zero hp ⟨i, c⟩]
  exact congrFun (hp.eq_of_comp_eq (D.stripLift hp ⟨i, a⟩).continuous
    (D.stripLift hp ⟨i, c⟩).continuous (funext fun u =>
      (D.p_stripLift hp ⟨i, a⟩ u).trans (D.p_stripLift hp ⟨i, c⟩ u).symm) _ hL) (0, 0)

/-- The three edges at a lifted piece. -/
def star (w : D.Vertex p) : Finset (D.Edge p) := by
  classical
  exact Finset.univ.image fun s : {s : Fin n × Bool // D.sideRegion s = w.1} =>
    D.edgeAt hp w s.1.1 s.1.2 s.2

omit [T2Space X] [SimplyConnectedSpace E] in
/-- An edge is at a piece exactly when the piece is one of its ends. -/
theorem mem_star_iff (w : D.Vertex p) (e : D.Edge p) :
    e ∈ D.star hp w ↔ ∃ b, D.edgeEnd hp e b = w := by
  classical
  simp only [star, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨i, b⟩, h, rfl⟩
    exact ⟨b, (D.edgeEnd_edgeAt hp w i b h).2⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(e.1, b), rfl, D.edgeAt_edgeEnd hp e b⟩

/-- There are three edges at a piece. -/
theorem card_star (w : D.Vertex p) : (D.star hp w).card = 3 := by
  classical
  rw [star, Finset.card_image_of_injective, Finset.card_univ, ← D.card_sides w.1,
    Nat.card_eq_fintype_card]
  rintro ⟨⟨i, b⟩, hs⟩ ⟨⟨j, b'⟩, hs'⟩ he
  simp only at he
  obtain ⟨hi, hb⟩ := D.edgeEnd_edgeAt hp w i b hs
  obtain ⟨hj, hb'⟩ := D.edgeEnd_edgeAt hp w j b' hs'
  rw [← he] at hj hb'
  obtain rfl : i = j := hi.symm.trans hj
  obtain rfl : b = b' :=
    (D.sideAt_edgeEnd hp (D.edgeAt hp w i b hs) b).symm.trans
      ((congrArg (fun x : D.Vertex p => D.sideAt hp (D.edgeAt hp w i b hs) x.2.1)
        (hb.trans hb'.symm)).trans (D.sideAt_edgeEnd hp _ b'))
  rfl

/-- The relation of being ends of one edge. -/
def Linked (u v : D.Vertex p) : Prop := ∃ e, e ∈ D.star hp u ∧ e ∈ D.star hp v

omit [T2Space X] [SimplyConnectedSpace E] in
lemma linked_edgeEnd (e : D.Edge p) (b b' : Bool) :
    D.Linked hp (D.edgeEnd hp e b) (D.edgeEnd hp e b') :=
  ⟨e, (D.mem_star_iff hp _ e).2 ⟨b, rfl⟩, (D.mem_star_iff hp _ e).2 ⟨b', rfl⟩⟩

/-- The pieces touching a lifted point of the level. -/
def Touches (x : F) (z : E) (w : D.Vertex p) : Prop :=
  (∃ hx : x ∈ D.region w.1, D.regionLift hp w ⟨x, hx⟩ = z) ∨
    ∃ e s b, D.strip e.1 (s, 0) = x ∧ D.stripLift hp e (s, 0) = z ∧ D.edgeEnd hp e b = w

omit [T2Space X] [SimplyConnectedSpace E] in
/-- Along a lifted path of the level the touching pieces stay in one class. -/
theorem connected [PathConnectedSpace E] (u v : D.Vertex p) :
    ReflTransGen (D.Linked hp) u v := by
  classical
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hsymm : ∀ {a b}, ReflTransGen (D.Linked hp) a b → ReflTransGen (D.Linked hp) b a :=
    fun {a b} h => by
      induction h with
      | refl => exact .refl
      | tail _ h' ih => exact .head (by obtain ⟨e, h1, h2⟩ := h'; exact ⟨e, h2, h1⟩) ih
  set α := PathConnectedSpace.somePath u.2.1 v.2.1
  obtain ⟨β, hβ⟩ := D.level_paths (D.centre u.1) (D.centre v.1)
    ((α.map hp.continuous).cast u.2.2.symm v.2.2.symm)
  obtain ⟨γ, hγ, hγ0⟩ := hp.exists_path_lifts (D.lvl.comp β.toContinuousMap) u.2.1 (by
    simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, Path.source]
    exact u.2.2.symm)
  have hγp : ∀ t, p (γ t) = D.lvl (β t) := congrFun hγ
  have hγ1 : γ 1 = v.2.1 := by
    have h1 := hp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := ((α.map hp.continuous).cast u.2.2.symm v.2.2.symm).toContinuousMap)
      (γ₁ := (β.map D.lvl.continuous).toContinuousMap) hβ u.2.1
      (by simpa using u.2.2.symm)
      (by simp only [Path.coe_toContinuousMap, Path.source]; exact u.2.2.symm)
    rw [← (hp.eq_liftPath_iff' (γ := ((α.map hp.continuous).cast u.2.2.symm
        v.2.2.symm).toContinuousMap) (Γ := α.toContinuousMap) (by simpa using u.2.2.symm)).2
            ⟨rfl, α.source⟩,
      ← (hp.eq_liftPath_iff' (γ := (β.map D.lvl.continuous).toContinuousMap) (Γ := γ)
        (by simp only [Path.coe_toContinuousMap, Path.source]; exact u.2.2.symm)).2 ⟨hγ, hγ0⟩] at h1
    exact h1.symm.trans α.target
  -- something touches every point
  have hex : ∀ t, ∃ w, D.Touches hp (β t) (γ t) w := fun t => by
    by_cases h : ∃ r, β t ∈ D.region r
    · obtain ⟨r, hr⟩ := h
      exact ⟨D.vertexAt hp hr (hγp t), .inl ⟨hr, D.regionLift_vertexAt hp hr _⟩⟩
    · obtain ⟨i, s, hs⟩ : ∃ i s, D.strip i (s, 0) = β t := by
        by_contra hno
        exact h ((D.mem_region_iff _).2 fun i s h' => hno ⟨i, s, h'⟩)
      obtain ⟨e, he, hL⟩ := D.exists_stripLift_eq hp i (q := (s, 0))
        (z := γ t) (by rw [hγp, hs])
      exact ⟨_, .inr ⟨e, s, true, by rw [he, hs], hL, rfl⟩⟩
  -- pieces touching near points are linked
  have hloc : ∀ t, ∀ w, D.Touches hp (β t) (γ t) w →
      ∀ᶠ t' in 𝓝 t, ∀ w', D.Touches hp (β t') (γ t') w' → ReflTransGen (D.Linked hp) w w' := by
    intro t w hw
    rcases hw with ⟨hx, hwt⟩ | ⟨e, s, b, hs, hL, rfl⟩
    · obtain ⟨J, hJ, hJo, htJ⟩ := mem_nhds_iff.1
        (((D.isOpen_region w.1).preimage β.continuous).mem_nhds hx)
      obtain ⟨C, ⟨hC, htC, hCc⟩, hCJ⟩ :=
        (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.1 inferInstance t).mem_iff.1
          (hJo.mem_nhds htJ)
      have := isPreconnected_iff_preconnectedSpace.1 hCc.isPreconnected
      have heq := hp.eq_of_comp_eq
        (g₁ := fun t' : C => D.regionLift hp w ⟨β t', hJ (hCJ t'.2)⟩)
        (g₂ := fun t' : C => γ t') ((D.regionLift hp w).continuous.comp (by fun_prop))
        (by fun_prop) (funext fun t' => (D.p_regionLift hp w _).trans (hγp _).symm) ⟨t, htC⟩ hwt
      filter_upwards [hC.mem_nhds htC] with t' ht' w' hw'
      rcases hw' with ⟨hx', hw'⟩ | ⟨e', s', b', hs', -, -⟩
      · have h1 : D.regionLift hp w ⟨β t', hJ (hCJ ht')⟩ = γ t' := congrFun heq ⟨t', ht'⟩
        obtain ⟨r', c'⟩ := w'
        obtain rfl : r' = w.1 := D.eq_of_mem_region hx' (hJ (hCJ ht'))
        rw [← D.vertexAt_regionLift hp ⟨w.1, c'⟩ hx' (hγp t') hw',
          D.vertexAt_regionLift hp w hx' (hγp t') h1]
      · exact absurd hs' ((D.mem_region_iff _).1 ⟨_, hJ (hCJ ht')⟩ _ _)
    · obtain ⟨χ, hsχ, hχ⟩ := D.isLocalHomeomorph_strip e.1 (s, 0)
      have hmem : β t ∈ χ.target := by
        rw [← hs, hχ]
        exact χ.map_source hsχ
      obtain ⟨J, hJ, hJo, htJ⟩ := mem_nhds_iff.1
        ((χ.open_target.preimage β.continuous).mem_nhds hmem)
      obtain ⟨C, ⟨hC, htC, hCc⟩, hCJ⟩ :=
        (locallyConnectedSpace_iff_hasBasis_isOpen_isConnected.1 inferInstance t).mem_iff.1
          (hJo.mem_nhds htJ)
      have := isPreconnected_iff_preconnectedSpace.1 hCc.isPreconnected
      have hq : ∀ t' : C, D.strip e.1 (χ.symm (β t')) = β t' := fun t' => by
        rw [hχ, χ.right_inv (hJ (hCJ t'.2))]
      have heq := hp.eq_of_comp_eq
        (g₁ := fun t' : C => D.stripLift hp e (χ.symm (β t')))
        (g₂ := fun t' : C => γ t')
        ((D.stripLift hp e).continuous.comp (χ.continuousOn_symm.comp_continuous (by fun_prop)
          fun t' => hJ (hCJ t'.2)))
        (by fun_prop) (funext fun t' => by
          rw [Function.comp_apply, Function.comp_apply, D.p_stripLift hp, hq, hγp]) ⟨t, htC⟩ (by
          show D.stripLift hp e (χ.symm (β t)) = γ t
          rw [← hs, hχ, χ.left_inv hsχ, hL])
      filter_upwards [hC.mem_nhds htC] with t' ht' w' hw'
      have h1 : D.stripLift hp e (χ.symm (β t')) = γ t' := congrFun heq ⟨t', ht'⟩
      have h2 := hq ⟨t', ht'⟩
      generalize χ.symm (β t') = q at h1 h2
      obtain ⟨s₁, t₁⟩ := q
      rcases hw' with ⟨hx', hw'⟩ | ⟨e', s', b', hs', hL', rfl⟩
      · have ht₁ : t₁ ≠ 0 := fun h => (D.mem_region_iff _).1 ⟨_, hx'⟩ e.1 s₁ (h ▸ h2)
        obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Bool, if b₁ then 0 < t₁ else t₁ < 0 := by
          rcases lt_or_gt_of_ne ht₁ with h | h
          · exact ⟨false, by simpa using h⟩
          · exact ⟨true, by simpa using h⟩
        have hreg := D.strip_mem_sideRegion e.1 (s := s₁) hb₁
        obtain ⟨r', c'⟩ := w'
        obtain rfl : r' = D.sideRegion (e.1, b₁) := D.eq_of_mem_region hx' (h2 ▸ hreg)
        have h3 : D.edgeEnd hp e b₁ = ⟨_, c'⟩ := by
          rw [← D.vertexAt_regionLift hp (D.edgeEnd hp e b₁) hreg (D.p_stripLift hp e _)
              (D.regionLift_edgeEnd hp e hb₁)]
          refine D.vertexAt_regionLift hp ⟨_, c'⟩ hreg _ ?_
          rw [h1, ← hw']
          congr 1
          exact Subtype.ext h2
        exact h3 ▸ .single (D.linked_edgeEnd hp e b b₁)
      · have ht₁ : t₁ = 0 := by
          by_contra h
          exact D.strip_notMem e.1 e'.1 s₁ s' t₁ h (h2.trans hs'.symm)
        subst ht₁
        obtain rfl := D.edge_eq_of_stripLift_eq hp (h1.trans hL'.symm)
        exact .single (D.linked_edgeEnd hp e b b')
  -- so everything along the path is linked
  set G : Set I := {t | ∀ w, D.Touches hp (β t) (γ t) w → ReflTransGen (D.Linked hp) u w}
  have hu : D.Touches hp (β 0) (γ 0) u := .inl ⟨β.source.symm ▸ D.centre_mem u.1, by
    rw [hγ0]
    exact (congrArg _ (Subtype.ext β.source)).trans (D.regionLift_centre hp u)⟩
  have hG : IsClopen G := by
    have key : ∀ t, (∀ᶠ t' in 𝓝 t, (t' ∈ G ↔ t ∈ G)) := fun t => by
      obtain ⟨w, hw⟩ := hex t
      filter_upwards [hloc t w hw, (hloc t w hw).self_of_nhds |> fun h => Eventually.of_forall
        fun _ => h] with t' h1 h2
      obtain ⟨w', hw'⟩ := hex t'
      constructor
      · intro hG' w'' hw''
        exact ((hG' w' hw').trans (hsymm (h1 w' hw'))).trans (h2 w'' hw'')
      · intro hG' w'' hw''
        exact (hG' w hw).trans (h1 w'' hw'')
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_),
      isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    · filter_upwards [key t] with t' h' h
      exact ht (h'.1 h)
    · filter_upwards [key t] with t' h'
      exact h'.2 ht
  have h0 : (0 : I) ∈ G := fun w hw => (hloc 0 u hu).self_of_nhds w hw
  have h1 := hG.eq_univ ⟨0, h0⟩ ▸ mem_univ (1 : I)
  refine h1 v (.inl ⟨β.target.symm ▸ D.centre_mem v.1, ?_⟩)
  rw [hγ1]
  exact (congrArg _ (Subtype.ext β.target)).trans (D.regionLift_centre hp v)

/-- The cubic tree of lifted pieces. -/
def sideSystem [PathConnectedSpace E] : SideSystem (D.Vertex p) (D.Edge p) where
  star := D.star hp
  side e w := D.sideAt hp e w.2.1
  card_star := D.card_star hp
  exists_mem e := ⟨_, (D.mem_star_iff hp _ e).2 ⟨true, rfl⟩⟩
  exists_other {w e} he := by
    obtain ⟨b, rfl⟩ := (D.mem_star_iff hp w e).1 he
    refine ⟨D.edgeEnd hp e (!b), fun h => ?_, (D.mem_star_iff hp _ e).2 ⟨!b, rfl⟩⟩
    have := D.sideAt_edgeEnd hp e (!b)
    rw [h, D.sideAt_edgeEnd hp e b] at this
    cases b <;> simp at this
  eq_of_mem {u v x e} hu hv hx huv := by
    obtain ⟨a, rfl⟩ := (D.mem_star_iff hp _ e).1 hu
    obtain ⟨b, rfl⟩ := (D.mem_star_iff hp _ e).1 hv
    obtain ⟨d, rfl⟩ := (D.mem_star_iff hp _ e).1 hx
    cases a <;> cases b <;> cases d <;> first | exact .inl rfl | exact .inr rfl |
      exact absurd rfl huv
  side_ne {u v e} hu hv huv := by
    obtain ⟨a, rfl⟩ := (D.mem_star_iff hp _ e).1 hu
    obtain ⟨b, rfl⟩ := (D.mem_star_iff hp _ e).1 hv
    rw [D.sideAt_edgeEnd, D.sideAt_edgeEnd]
    exact fun h => huv (h ▸ rfl)
  side_eq {u v e h} hu hv hne := by
    obtain ⟨a, rfl⟩ := (D.mem_star_iff hp _ h).1 hu
    obtain ⟨b, rfl⟩ := (D.mem_star_iff hp _ h).1 hv
    exact D.sideAt_eq_of_ne hp hne a b
  connected := D.connected hp

end LevelPieces

end Canon.RegionLifts
