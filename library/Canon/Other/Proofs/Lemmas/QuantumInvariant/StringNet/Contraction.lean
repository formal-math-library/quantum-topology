import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.PartMap
import Canon.Other.Proofs.QuantumInvariant.StringNet.CollarInsertion

/-!
# Contracting chains of two-valent vertices

In a graph on a surface with disjoint chains, each of two vertices on the way to a boundary point,
any set of chains may be replaced by single edges, and the results agree away from the chains in
which they differ.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {o : SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}

/-- Disjoint chains in a graph: the first edge ends at the near vertex, the middle edge runs back
to it from the far vertex and the last edge runs from there to a boundary point. -/
structure Chains (G : ColouredGraph o U B) (ι : Type) where
  /-- The first edge. -/
  first : ι → Fin G.numEdges
  /-- The middle edge. -/
  mid : ι → Fin G.numEdges
  /-- The last edge. -/
  last : ι → Fin G.numEdges
  /-- The near vertex. -/
  near : ι → Fin G.numVertices
  /-- The far vertex. -/
  far : ι → Fin G.numVertices
  /-- The boundary point. -/
  bd : ι → Fin B.size
  /-- The first edge ends at the near vertex. -/
  target_first : ∀ x, G.target (first x) = .inl (near x)
  /-- The middle edge ends there. -/
  target_mid : ∀ x, G.target (mid x) = .inl (near x)
  /-- The middle edge starts at the far vertex. -/
  source_mid : ∀ x, G.source (mid x) = far x
  /-- So does the last one. -/
  source_last : ∀ x, G.source (last x) = far x
  /-- The last edge ends at the boundary point. -/
  target_last : ∀ x, G.target (last x) = .inr (bd x)
  /-- The first and the last edge have one colour. -/
  colour_eq : ∀ x, G.colour (first x) = G.colour (last x)
  /-- Nothing else is at the near vertex. -/
  mem_near : ∀ x a, a ∈ G.halfEdges (near x) → a = (first x, false) ∨ a = (mid x, false)
  /-- Nothing else is at the far vertex. -/
  mem_far : ∀ x a, a ∈ G.halfEdges (far x) → a = (mid x, true) ∨ a = (last x, true)
  /-- The edges at a near vertex are two. -/
  first_ne_mid : ∀ x, first x ≠ mid x
  /-- The near vertices are distinct. -/
  near_injective : Injective near
  /-- The far vertices are distinct. -/
  far_injective : Injective far

/-- The path along three edges of which the middle one runs back. -/
def chainPath {T : Type*} (γ₁ γ₂ γ₃ : ℝ → T) : ℝ → T :=
  joinPaths γ₁ (joinPaths (fun t => γ₂ (1 - t)) γ₃)

theorem continuousOn_joinPaths {T : Type*} [TopologicalSpace T] {γ γ' : ℝ → T}
    (h : ContinuousOn γ (Icc 0 1)) (h' : ContinuousOn γ' (Icc 0 1)) (he : γ 1 = γ' 0) :
    ContinuousOn (joinPaths γ γ') (Icc 0 1) := by
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact (h.comp (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
      fun t ht => if_pos ht.2
  · refine (h'.comp (f := fun t : ℝ => 2 * t - 1) (by fun_prop) fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [joinPaths, he]
    · exact if_neg (not_le.2 hlt)

theorem chainPath_of_le {T : Type*} (γ₁ γ₂ γ₃ : ℝ → T) {t : ℝ} (h : t ≤ 1 / 2) :
    chainPath γ₁ γ₂ γ₃ t = γ₁ (2 * t) := if_pos h

theorem chainPath_mid {T : Type*} (γ₁ γ₂ γ₃ : ℝ → T) {t : ℝ} (h : 1 / 2 < t) (h' : t ≤ 3 / 4) :
    chainPath γ₁ γ₂ γ₃ t = γ₂ (3 - 4 * t) := by
  simp only [chainPath, joinPaths, if_neg (not_le.2 h), if_pos (show 2 * t - 1 ≤ 1 / 2 by linarith)]
  congr 1
  ring

theorem chainPath_of_gt {T : Type*} (γ₁ γ₂ γ₃ : ℝ → T) {t : ℝ} (h : 3 / 4 < t) :
    chainPath γ₁ γ₂ γ₃ t = γ₃ (4 * t - 3) := by
  simp only [chainPath, joinPaths, if_neg (show ¬t ≤ 1 / 2 by linarith),
    if_neg (show ¬2 * t - 1 ≤ 1 / 2 by linarith)]
  congr 1
  ring

variable {G : ColouredGraph o U B} {ι : Type} (D : Chains G ι)

namespace Chains

theorem near_ne_far (x y : ι) : D.near x ≠ D.far y := fun h => by
  have := (G.mem_halfEdges (D.near x) (D.mid y, true)).2 ((D.source_mid y).trans h.symm)
  rcases D.mem_near x _ this with e | e <;> simp at e

theorem first_injective : Injective D.first := fun x y h =>
  D.near_injective (Sum.inl_injective
    ((D.target_first x).symm.trans ((congrArg G.target h).trans (D.target_first y))))

theorem first_ne_mid' (x y : ι) : D.first x ≠ D.mid y := fun h => by
  obtain rfl := D.near_injective (Sum.inl_injective
    ((D.target_first x).symm.trans ((congrArg G.target h).trans (D.target_mid y))))
  exact D.first_ne_mid x h

theorem first_ne_last (x y : ι) : D.first x ≠ D.last y := fun h => by
  simpa [D.target_first, D.target_last] using congrArg G.target h

theorem mid_ne_last (x y : ι) : D.mid x ≠ D.last y := fun h => by
  simpa [D.target_mid, D.target_last] using congrArg G.target h

theorem mid_injective : Injective D.mid := fun x y h =>
  D.far_injective ((D.source_mid x).symm.trans ((congrArg G.source h).trans (D.source_mid y)))

theorem last_injective : Injective D.last := fun x y h =>
  D.far_injective ((D.source_last x).symm.trans ((congrArg G.source h).trans (D.source_last y)))

variable (T : Finset ι)

/-- The vertices kept when the chains in `T` are contracted. -/
abbrev Kept : Type := {v : Fin G.numVertices // ∀ x ∈ T, v ≠ D.near x ∧ v ≠ D.far x}

/-- The edges kept: of a contracted chain the first one, which becomes the whole. -/
abbrev KeptEdge : Type := {e : Fin G.numEdges // ∀ x ∈ T, e ≠ D.mid x ∧ e ≠ D.last x}

theorem source_mem (e : D.KeptEdge T) :
    ∀ x ∈ T, G.source e.1 ≠ D.near x ∧ G.source e.1 ≠ D.far x := by
  intro x hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (G.mem_halfEdges (D.near x) (e.1, true)).2 h
    rcases D.mem_near x _ this with h' | h' <;> simp at h'
  · have := (G.mem_halfEdges (D.far x) (e.1, true)).2 h
    rcases D.mem_far x _ this with h' | h' <;> simp only [Prod.mk.injEq, and_true] at h'
    · exact (e.2 x hx).1 h'
    · exact (e.2 x hx).2 h'

theorem halfEdge_mem {v : D.Kept T} {a : TangleEnd (Fin G.numEdges)} (ha : a ∈ G.halfEdges v.1) :
    ∀ x ∈ T, a.1 ≠ D.mid x ∧ a.1 ≠ D.last x := by
  intro x hx
  obtain ⟨e, _ | _⟩ := a <;> have h := (G.mem_halfEdges v.1 _).1 ha <;>
    refine ⟨fun he => ?_, fun he => ?_⟩ <;> subst he <;> simp at h
  · rw [D.target_mid] at h
    exact (v.2 x hx).1 (Sum.inl_injective h).symm
  · simp [D.target_last] at h
  · exact (v.2 x hx).2 (h.symm.trans (D.source_mid x))
  · exact (v.2 x hx).2 (h.symm.trans (D.source_last x))

open Classical in
/-- The path of a kept edge. -/
def path (e : Fin G.numEdges) : ℝ → S :=
  if h : ∃ x ∈ T, e = D.first x then
    chainPath (G.edge e) (G.edge (D.mid h.choose)) (G.edge (D.last h.choose))
  else G.edge e

theorem path_first {x : ι} (hx : x ∈ T) : D.path T (D.first x) =
    chainPath (G.edge (D.first x)) (G.edge (D.mid x)) (G.edge (D.last x)) := by
  have h : ∃ y ∈ T, D.first x = D.first y := ⟨x, hx, rfl⟩
  have : h.choose = x := (D.first_injective h.choose_spec.2).symm
  rw [path, dif_pos h, this]

theorem path_of_ne {e : Fin G.numEdges} (h : ∀ x ∈ T, e ≠ D.first x) : D.path T e = G.edge e :=
  dif_neg fun ⟨x, hx, he⟩ => h x hx he

theorem path_cases (e : Fin G.numEdges) :
    (∃ x ∈ T, e = D.first x) ∨ ∀ x ∈ T, e ≠ D.first x := by
  by_cases h : ∃ x ∈ T, e = D.first x
  · exact .inl h
  · exact .inr fun x hx he => h ⟨x, hx, he⟩

open Classical in
/-- The end of a kept edge. -/
def endPoint (e : D.KeptEdge T) : D.Kept T ⊕ Fin B.size :=
  if h : ∃ x ∈ T, e.1 = D.first x then .inr (D.bd h.choose)
  else match ht : G.target e.1 with
    | .inl v => .inl ⟨v, fun x hx => by
        refine ⟨fun hv => ?_, fun hv => ?_⟩
        · have := (G.mem_halfEdges v (e.1, false)).2 ht
          rw [hv] at this
          rcases D.mem_near x _ this with h' | h' <;> simp only [Prod.mk.injEq, and_true] at h'
          · exact h ⟨x, hx, h'⟩
          · exact (e.2 x hx).1 h'
        · have := (G.mem_halfEdges v (e.1, false)).2 ht
          rw [hv] at this
          rcases D.mem_far x _ this with h' | h' <;> simp at h'⟩
    | .inr b => .inr b

theorem endPoint_first {x : ι} (hx : x ∈ T) {e : D.KeptEdge T} (he : e.1 = D.first x) :
    D.endPoint T e = .inr (D.bd x) := by
  have h : ∃ y ∈ T, e.1 = D.first y := ⟨x, hx, he⟩
  have : h.choose = x := (D.first_injective (he.symm.trans h.choose_spec.2)).symm
  rw [endPoint, dif_pos h, this]

theorem endPoint_of_ne {e : D.KeptEdge T} (h : ∀ x ∈ T, e.1 ≠ D.first x) :
    (D.endPoint T e).map Subtype.val id = G.target e.1 := by
  rw [endPoint, dif_neg fun ⟨x, hx, he⟩ => h x hx he]
  split <;> simp_all

/-- The data of the graph with the chains in `T` contracted. -/
def contractData : GraphData B :=
  GraphData.ofFintype (P := D.Kept T) (E := D.KeptEdge T) (fun v => G.vertex v.1)
    (fun e => D.path T e.1) (fun e => ⟨G.source e.1, D.source_mem T e⟩) (D.endPoint T)
    (fun e => G.colour e.1)
    (fun v => (G.halfEdges v.1).pmap (fun a h => ((⟨a.1, h⟩ : D.KeptEdge T), a.2))
      fun _ ha => D.halfEdge_mem T ha)
    fun v => G.vertexColour v.1 ≫
      eqToHom (congrArg (endsObject id) (by simp [List.map_pmap, List.pmap_eq_map]))

/-- The number of a kept vertex. -/
def vtx : D.Kept T ≃ Fin (D.contractData T).numVertices := Fintype.equivFin _

/-- The number of a kept edge. -/
def arc : D.KeptEdge T ≃ Fin (D.contractData T).numEdges := Fintype.equivFin _

@[simp]
theorem vertex_vtx (v : D.Kept T) : (D.contractData T).vertex (D.vtx T v) = G.vertex v.1 := by
  simp only [contractData, GraphData.ofFintype, vtx]
  erw [Equiv.symm_apply_apply]

@[simp]
theorem edge_arc (e : D.KeptEdge T) : (D.contractData T).edge (D.arc T e) = D.path T e.1 := by
  simp only [contractData, GraphData.ofFintype, arc]
  erw [Equiv.symm_apply_apply]

@[simp]
theorem colour_arc (e : D.KeptEdge T) : (D.contractData T).colour (D.arc T e) = G.colour e.1 := by
  simp only [contractData, GraphData.ofFintype, arc]
  erw [Equiv.symm_apply_apply]

theorem source_arc (e : D.KeptEdge T) :
    (D.contractData T).source (D.arc T e) = D.vtx T ⟨G.source e.1, D.source_mem T e⟩ := by
  simp only [contractData, GraphData.ofFintype, arc, vtx]
  erw [Equiv.symm_apply_apply]
  rfl

theorem target_arc (e : D.KeptEdge T) :
    (D.contractData T).target (D.arc T e) = (D.endPoint T e).map (D.vtx T) id := by
  simp only [contractData, GraphData.ofFintype, arc, vtx]
  erw [Equiv.symm_apply_apply]
  rfl

theorem halfEdges_vtx (v : D.Kept T) : (D.contractData T).halfEdges (D.vtx T v) =
    (G.halfEdges v.1).pmap (fun a h => (D.arc T ⟨a.1, h⟩, a.2))
      (fun _ ha => D.halfEdge_mem T ha) := by
  simp only [contractData, GraphData.ofFintype, vtx, arc]
  erw [Equiv.symm_apply_apply]
  rw [List.map_pmap]
  rfl

theorem vertexColour_vtx (v : D.Kept T) :
    ∃ he : G.ends v.1 = (D.contractData T).ends (D.vtx T v),
      G.vertexColour v.1 ≫ eqToHom (congrArg (endsObject id) he) =
        (D.contractData T).vertexColour (D.vtx T v) := by
  obtain ⟨w, hw⟩ : ∃ w, w = (Fintype.equivFin (D.Kept T)).symm (D.vtx T v) := ⟨_, rfl⟩
  have hv : w = v := hw.trans (Equiv.symm_apply_apply _ v)
  have he : G.ends v.1 = (D.contractData T).ends (D.vtx T v) := by
    rw [GraphData.ends, GraphData.ends, halfEdges_vtx, List.map_pmap]
    simp [List.pmap_eq_map]
  refine ⟨he, ?_⟩
  have : (D.contractData T).vertexColour (D.vtx T v) = G.vertexColour w.1 ≫
      eqToHom (congrArg (endsObject id) (by rw [hv]; exact he)) := by
    subst hw
    simp only [contractData, GraphData.ofFintype, Category.assoc, eqToHom_trans]
  rw [this]
  subst hv
  rfl

theorem path_mem (e : D.KeptEdge T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ e' : Fin G.numEdges, ∃ s ∈ Icc (0 : ℝ) 1, D.path T e.1 t = G.edge e' s := by
  rcases D.path_cases T e.1 with ⟨x, hx, he⟩ | h
  · rw [he, D.path_first T hx]
    rcases le_or_gt t (1 / 2) with h1 | h1
    · exact ⟨_, 2 * t, ⟨by linarith [ht.1], by linarith⟩, chainPath_of_le _ _ _ h1⟩
    rcases le_or_gt t (3 / 4) with h2 | h2
    · exact ⟨_, 3 - 4 * t, ⟨by linarith, by linarith⟩, chainPath_mid _ _ _ h1 h2⟩
    · exact ⟨_, 4 * t - 3, ⟨by linarith, by linarith [ht.2]⟩, chainPath_of_gt _ _ _ h2⟩
  · exact ⟨_, t, ht, by rw [D.path_of_ne T h]⟩

open Classical in
/-- Where in the old graph a point inside a kept edge comes from. -/
def origin (e : Fin G.numEdges) (t : ℝ) : Fin G.numEdges × ℝ ⊕ Fin G.numVertices :=
  if h : ∃ x ∈ T, e = D.first x then
    if t < 1 / 2 then .inl (e, 2 * t)
    else if t = 1 / 2 then .inr (D.near h.choose)
    else if t < 3 / 4 then .inl (D.mid h.choose, 3 - 4 * t)
    else if t = 3 / 4 then .inr (D.far h.choose)
    else .inl (D.last h.choose, 4 * t - 3)
  else .inl (e, t)

theorem origin_first {x : ι} (hx : x ∈ T) (t : ℝ) : D.origin T (D.first x) t =
    if t < 1 / 2 then .inl (D.first x, 2 * t)
    else if t = 1 / 2 then .inr (D.near x)
    else if t < 3 / 4 then .inl (D.mid x, 3 - 4 * t)
    else if t = 3 / 4 then .inr (D.far x)
    else .inl (D.last x, 4 * t - 3) := by
  have h : ∃ y ∈ T, D.first x = D.first y := ⟨x, hx, rfl⟩
  have : h.choose = x := (D.first_injective h.choose_spec.2).symm
  rw [origin, dif_pos h, this]

theorem origin_of_ne {e : Fin G.numEdges} (h : ∀ x ∈ T, e ≠ D.first x) (t : ℝ) :
    D.origin T e t = .inl (e, t) :=
  dif_neg fun ⟨x, hx, he⟩ => h x hx he

theorem path_eq_origin (e : D.KeptEdge T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    D.path T e.1 t = (D.origin T e.1 t).elim (fun p => G.edge p.1 p.2) G.vertex ∧
      ∀ p, D.origin T e.1 t = .inl p → p.2 ∈ Ioo (0 : ℝ) 1 := by
  unfold origin path
  split_ifs with h h1 h2 h3 h4
  · exact ⟨chainPath_of_le _ _ _ h1.le, fun p hp => by
      cases hp; exact ⟨show 0 < 2 * t by linarith [ht.1], show 2 * t < 1 by linarith⟩⟩
  · refine ⟨?_, fun p hp => by simp at hp⟩
    rw [chainPath_of_le _ _ _ h2.le, h2, show (2 : ℝ) * (1 / 2) = 1 by norm_num, G.edge_one]
    have he := h.choose_spec.2
    rw [show G.target e.1 = .inl (D.near h.choose) by
      rw [← D.target_first h.choose, ← he]]
    rfl
  · exact ⟨chainPath_mid _ _ _ (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)) h3.le, fun p hp => by
      cases hp
      exact ⟨show 0 < 3 - 4 * t by linarith, show 3 - 4 * t < 1 by
        linarith [lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)]⟩⟩
  · refine ⟨?_, fun p hp => by simp at hp⟩
    rw [chainPath_mid _ _ _ (by linarith) h4.le, h4, show (3 : ℝ) - 4 * (3 / 4) = 0 by norm_num,
      G.edge_zero, D.source_mid]
    rfl
  · have : 3 / 4 < t := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm h4)
    exact ⟨chainPath_of_gt _ _ _ this, fun p hp => by
      cases hp; exact ⟨show 0 < 4 * t - 3 by linarith, show 4 * t - 3 < 1 by linarith [ht.2]⟩⟩
  · exact ⟨rfl, fun p hp => by cases hp; exact ht⟩

theorem origin_injective {e e' : D.KeptEdge T} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : D.path T e.1 t = D.path T e'.1 t') : e = e' ∧ t = t' := by
  obtain ⟨h₁, hm⟩ := D.path_eq_origin T e ht
  obtain ⟨h₂, hm'⟩ := D.path_eq_origin T e' ht'
  rw [h₁, h₂] at h
  have hor : D.origin T e.1 t = D.origin T e'.1 t' := by
    rcases ho : D.origin T e.1 t with p | v <;> rcases ho' : D.origin T e'.1 t' with p' | v' <;>
      rw [ho, ho'] at h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · obtain ⟨a, s⟩ := p
      obtain ⟨a', s'⟩ := p'
      have h0 := hm _ ho
      have h0' := hm' _ ho'
      by_cases haa : a = a'
      · subst haa
        have : s = s' := G.edge_injOn a h0 h0' h
        rw [this]
      · exact absurd h (G.edge_disjoint a a' haa s h0 s' h0')
    · exact absurd (Or.inl ⟨v', h.symm⟩) (G.edge_mem _ _ (hm _ ho)).2
    · exact absurd (Or.inl ⟨v, h⟩) (G.edge_mem _ _ (hm' _ ho')).2
    · rw [G.vertex_injective h]
  suffices e.1 = e'.1 ∧ t = t' from ⟨Subtype.ext this.1, this.2⟩
  rcases D.path_cases T e.1 with ⟨x, hx, he⟩ | hne <;>
    rcases D.path_cases T e'.1 with ⟨y, hy, he'⟩ | hne'
  · rw [he, he', D.origin_first T hx, D.origin_first T hy] at hor
    suffices x = y ∧ t = t' from ⟨by rw [he, he', this.1], this.2⟩
    split_ifs at hor <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hor
    all_goals first
      | exact ⟨D.first_injective hor.1, by linarith [hor.2]⟩
      | exact ⟨D.near_injective hor, by linarith⟩
      | exact ⟨D.far_injective hor, by linarith⟩
      | exact ⟨D.mid_injective hor.1, by linarith [hor.2]⟩
      | exact ⟨D.last_injective hor.1, by linarith [hor.2]⟩
      | exact absurd hor (D.near_ne_far _ _)
      | exact absurd hor.symm (D.near_ne_far _ _)
      | exact absurd hor.1 (D.first_ne_mid' _ _)
      | exact absurd hor.1 (D.first_ne_last _ _)
      | exact absurd hor.1 (D.mid_ne_last _ _)
      | exact absurd hor.1.symm (D.first_ne_mid' _ _)
      | exact absurd hor.1.symm (D.first_ne_last _ _)
      | exact absurd hor.1.symm (D.mid_ne_last _ _)
  · rw [he, D.origin_first T hx, D.origin_of_ne T hne'] at hor
    split_ifs at hor <;> simp only [Sum.inl.injEq, Prod.mk.injEq] at hor
    all_goals first
      | exact absurd hor.1.symm (hne' x hx)
      | exact absurd hor.1.symm (e'.2 x hx).1
      | exact absurd hor.1.symm (e'.2 x hx).2
  · rw [he', D.origin_of_ne T hne, D.origin_first T hy] at hor
    split_ifs at hor <;> simp only [Sum.inl.injEq, Prod.mk.injEq] at hor
    all_goals first
      | exact absurd hor.1 (hne y hy)
      | exact absurd hor.1 (e.2 y hy).1
      | exact absurd hor.1 (e.2 y hy).2
  · rw [D.origin_of_ne T hne, D.origin_of_ne T hne'] at hor
    simpa using hor

variable (hU : ∀ x, G.vertex (D.near x) ∈ (U ∩ manifoldInterior 2 S) \ range B.point ∧
  G.vertex (D.far x) ∈ (U ∩ manifoldInterior 2 S) \ range B.point)

include hU in
theorem path_interior (e : D.KeptEdge T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    D.path T e.1 t ∈ (U ∩ manifoldInterior 2 S) \
      (range (fun v : D.Kept T => G.vertex v.1) ∪ range B.point) := by
  obtain ⟨h, hm⟩ := D.path_eq_origin T e ht
  rw [h]
  rcases ho : D.origin T e.1 t with p | v
  · obtain ⟨h1, h2⟩ := G.edge_mem p.1 p.2 (hm p ho)
    refine ⟨h1, ?_⟩
    rintro (⟨v, hv⟩ | hb)
    · exact h2 (.inl ⟨v.1, hv⟩)
    · exact h2 (.inr hb)
  · obtain ⟨x, hx, hv⟩ : ∃ x ∈ T, v = D.near x ∨ v = D.far x := by
      unfold origin at ho
      split_ifs at ho with a <;> simp only [Sum.inr.injEq] at ho
      · exact ⟨_, a.choose_spec.1, .inl ho.symm⟩
      · exact ⟨_, a.choose_spec.1, .inr ho.symm⟩
    refine ⟨?_, ?_⟩
    · rcases hv with rfl | rfl
      exacts [(hU x).1.1, (hU x).2.1]
    rintro (⟨w, hw⟩ | hb)
    · have := G.vertex_injective hw
      rcases hv with rfl | rfl
      exacts [(w.2 x hx).1 this, (w.2 x hx).2 this]
    · rcases hv with rfl | rfl
      exacts [(hU x).1.2 hb, (hU x).2.2 hb]

theorem continuousOn_path (e : D.KeptEdge T) : ContinuousOn (D.path T e.1) (Icc 0 1) := by
  rcases D.path_cases T e.1 with ⟨x, hx, he⟩ | h
  · rw [he, D.path_first T hx]
    refine continuousOn_joinPaths (G.continuousOn_edge _)
      (continuousOn_joinPaths ((G.continuousOn_edge _).comp (by fun_prop) fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩) (G.continuousOn_edge _) ?_) ?_
    · rw [sub_self, G.edge_zero, G.edge_zero, D.source_mid, D.source_last]
    · simp only [joinPaths, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
      rw [show (1 : ℝ) - 2 * 0 = 1 by norm_num, G.edge_one, G.edge_one, D.target_first,
        D.target_mid]
  · rw [D.path_of_ne T h]
    exact G.continuousOn_edge _

theorem path_zero (e : D.KeptEdge T) : D.path T e.1 0 = G.vertex (G.source e.1) := by
  rcases D.path_cases T e.1 with ⟨x, hx, he⟩ | h
  · rw [he, D.path_first T hx, chainPath_of_le _ _ _ (by norm_num), mul_zero, G.edge_zero]
  · rw [D.path_of_ne T h, G.edge_zero]

theorem path_one (e : D.KeptEdge T) :
    D.path T e.1 1 = (D.endPoint T e).elim (fun v => G.vertex v.1) B.point := by
  rcases D.path_cases T e.1 with ⟨x, hx, he⟩ | h
  · rw [D.endPoint_first T hx he, he, D.path_first T hx, chainPath_of_gt _ _ _ (by norm_num),
      show (4 : ℝ) * 1 - 3 = 1 by norm_num, G.edge_one, D.target_last]
    rfl
  · rw [D.path_of_ne T h, G.edge_one, ← D.endPoint_of_ne T h]
    cases D.endPoint T e <;> rfl

theorem endPoint_inr {b : Fin B.size} {e : D.KeptEdge T} :
    D.endPoint T e = .inr b ↔ (∃ x ∈ T, e.1 = D.first x ∧ D.bd x = b) ∨
      (∀ x ∈ T, e.1 ≠ D.first x) ∧ G.target e.1 = .inr b := by
  rcases D.path_cases T e.1 with ⟨x, hx, he⟩ | h
  · rw [D.endPoint_first T hx he]
    refine ⟨fun h => .inl ⟨x, hx, he, Sum.inr_injective h⟩, ?_⟩
    rintro (⟨y, -, hy, rfl⟩ | ⟨h, -⟩)
    · rw [D.first_injective (he.symm.trans hy)]
    · exact absurd he (h x hx)
  · refine ⟨fun hb => .inr ⟨h, by rw [← D.endPoint_of_ne T h, hb]; rfl⟩, ?_⟩
    rintro (⟨y, hy, hy', -⟩ | ⟨-, ht⟩)
    · exact absurd hy' (h y hy)
    · rw [← D.endPoint_of_ne T h] at ht
      cases he : D.endPoint T e <;> rw [he] at ht <;> simp at ht
      rw [ht]

theorem existsUnique_endPoint (b : Fin B.size) : ∃! e : D.KeptEdge T, D.endPoint T e = .inr b := by
  obtain ⟨l, hl, hu⟩ := G.existsUnique_leg b
  by_cases h : ∃ x ∈ T, l = D.last x
  · obtain ⟨x, hx, rfl⟩ := h
    have hb : D.bd x = b := Sum.inr_injective ((D.target_last x).symm.trans hl)
    refine ⟨⟨D.first x, fun y _ => ⟨D.first_ne_mid' x y, D.first_ne_last x y⟩⟩,
      (D.endPoint_inr T).2 (.inl ⟨x, hx, rfl, hb⟩), fun e he => ?_⟩
    rcases (D.endPoint_inr T).1 he with ⟨y, -, hy, hy'⟩ | ⟨-, ht⟩
    · refine Subtype.ext (hy.trans (congrArg D.first (D.last_injective ?_)))
      exact hu _ ((D.target_last y).trans (congrArg Sum.inr hy'))
    · exact absurd (hu _ ht) (e.2 x hx).2
  · have hk : ∀ x ∈ T, l ≠ D.mid x ∧ l ≠ D.last x := fun x hx =>
      ⟨fun he => (Sum.inl_ne_inr ((D.target_mid x).symm.trans (he ▸ hl))),
        fun he => h ⟨x, hx, he⟩⟩
    refine ⟨⟨l, hk⟩, (D.endPoint_inr T).2 (.inr ⟨fun x _ (he : l = D.first x) =>
      Sum.inl_ne_inr ((D.target_first x).symm.trans ((congrArg G.target he).symm.trans hl)),
      hl⟩), fun e he => ?_⟩
    rcases (D.endPoint_inr T).1 he with ⟨y, hy, -, hy'⟩ | ⟨-, ht⟩
    · exact absurd ⟨y, hy, (hu _ ((D.target_last y).trans (congrArg Sum.inr hy'))).symm⟩ h
    · exact Subtype.ext (hu _ ht)

theorem mem_halfEdges_iff (v : D.Kept T) (e : D.KeptEdge T) (d : Bool) :
    (e.1, d) ∈ G.halfEdges v.1 ↔
      cond d (G.source e.1 = v.1) (D.endPoint T e = .inl v) := by
  cases d
  · refine (G.mem_halfEdges v.1 (e.1, false)).trans ?_
    rcases D.path_cases T e.1 with ⟨x, hx, he⟩ | h
    · simp only [cond_false, D.endPoint_first T hx he, he, D.target_first, Sum.inl.injEq,
        reduceCtorEq, iff_false]
      exact fun hv => (v.2 x hx).1 hv.symm
    · simp only [cond_false, ← D.endPoint_of_ne T h]
      cases D.endPoint T e <;> simp [Subtype.val_inj]
  · exact G.mem_halfEdges v.1 (e.1, true)

theorem presents_star (v : D.Kept T) {h : ℂ → S}
    (hp : G.Presents h (.vertex [] [] .empty (G.ends v.1) (G.vertexColour v.1)))
    (hv : G.vertex v.1 ∈ h '' unitSquare) :
    (D.contractData T).Presents h (.vertex [] [] .empty
      ((D.contractData T).ends (D.vtx T v)) ((D.contractData T).vertexColour (D.vtx T v))) := by
  obtain ⟨he, hc⟩ := D.vertexColour_vtx T v
  refine GraphData.presents_vertex_congr he hc ?_
  obtain ⟨w₀, hw₀, hw₀p⟩ := hp.vertex_mem v.1 hv
  simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw₀
  have hone : ∀ v', G.vertex v' ∈ h '' unitSquare → v' = v.1 := fun v' h' => by
    obtain ⟨w', hw', hp'⟩ := hp.vertex_mem v' h'
    simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw'
    subst hw' hw₀
    exact G.vertex_injective (hp'.trans hw₀p.symm)
  obtain ⟨v', hv', he', hc', hseg⟩ := hp.vertex w₀ (by
    simp [SlicedNet.vertices, hw₀])
  obtain rfl : v' = v.1 := G.vertex_injective (hv'.trans hw₀p.symm)
  subst hw₀
  have hrun : ∀ i : Fin (G.ends v.1).length, ∃ (a : TangleEnd (Fin G.numEdges)) (ha : a ∈
      G.halfEdges v.1) (φ : ℝ → ℝ), (G.halfEdges v.1)[i.1]? = some a ∧
        (D.contractData T).RunsAlong h (SlicedNet.outgoing [] [] (G.ends v.1) i)
          (D.arc T ⟨a.1, D.halfEdge_mem T ha⟩) φ ∧ cond a.2 (φ 0 = 0) (φ 1 = 1) := by
    intro i
    obtain ⟨⟨e, d⟩, φ, ha, ⟨hcol, h1, h2, h3, h4⟩, hend⟩ := hseg i
    have hm := List.mem_of_getElem? ha
    rcases D.path_cases T e with ⟨x, hx, rfl⟩ | hne
    · obtain rfl : d = true := by
        by_contra hd
        simp only [Bool.not_eq_true] at hd
        subst hd
        exact (v.2 x hx).1 (Sum.inl_injective ((D.target_first x).symm.trans
          ((G.mem_halfEdges v.1 _).1 hm))).symm
      refine ⟨_, hm, fun t => φ t / 2, ha, ⟨?_, fun a ha b hb hab =>
        div_lt_div_of_pos_right (h1 ha hb hab) two_pos, h2.div_const 2, fun t ht => ?_,
        fun t ht => ?_⟩, ?_⟩
      · rw [colour_arc]; exact hcol
      · obtain ⟨l, r⟩ := h3 ht
        exact ⟨by linarith, by linarith⟩
      · rw [edge_arc, D.path_first T hx, chainPath_of_le _ _ _ (by linarith [(h3 ht).2])]
        simpa [mul_div_cancel₀] using h4 t ht
      · simp only [cond_true] at hend ⊢
        simp [hend]
    · refine ⟨_, hm, φ, ha, ⟨?_, h1, h2, h3, fun t ht => ?_⟩, hend⟩
      · rw [colour_arc]; exact hcol
      · rw [edge_arc, D.path_of_ne T hne]; exact h4 t ht
  refine ⟨fun s hs => ?_, fun e t ht hm => ?_, fun w hw => ?_, fun v' hv'' => ?_⟩
  · simp only [SlicedNet.segments, SlicedNet.passing, List.map_nil, List.mapIdx_nil,
      List.nil_append, List.mem_ofFn] at hs
    obtain ⟨i, rfl⟩ := hs
    obtain ⟨a, ha, φ, -, hr, -⟩ := hrun i
    exact ⟨_, φ, hr⟩
  · obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    rw [edge_arc] at hm ⊢
    obtain ⟨e', s, hs, he''⟩ := D.path_mem T e ht
    rw [he''] at hm ⊢
    exact hp.edge_mem e' s hs hm
  · simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hw
    subst hw
    refine ⟨D.vtx T v, by rw [vertex_vtx]; exact hv', he.symm, ?_, fun i => ?_⟩
    · rw [← hc]; simp
    · obtain ⟨a, ha, φ, hai, hr, hend⟩ := hrun i
      refine ⟨(D.arc T ⟨a.1, D.halfEdge_mem T ha⟩, a.2), φ, ?_, hr, hend⟩
      rw [halfEdges_vtx, List.getElem?_pmap, Option.pmap_eq_some_iff]
      exact ⟨a, D.halfEdge_mem T ha, hai, rfl⟩
  · obtain ⟨v', rfl⟩ := (D.vtx T).surjective v'
    rw [vertex_vtx] at hv'' ⊢
    exact hp.vertex_mem v'.1 hv''

/-- The graph with the chains in `T` contracted. -/
def contract : ColouredGraph o U B where
  toGraphData := D.contractData T
  vertex_injective := by
    intro a b h
    obtain ⟨a, rfl⟩ := (D.vtx T).surjective a
    obtain ⟨b, rfl⟩ := (D.vtx T).surjective b
    rw [vertex_vtx, vertex_vtx] at h
    rw [Subtype.ext (G.vertex_injective h)]
  continuousOn_edge e := by
    obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    rw [edge_arc]; exact D.continuousOn_path T e
  edge_zero e := by
    obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    rw [edge_arc, D.path_zero, source_arc, vertex_vtx]
  edge_one e := by
    obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    rw [edge_arc, D.path_one, target_arc]
    cases D.endPoint T e <;> simp
  edge_injOn e := by
    obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    rw [edge_arc]; exact fun a ha b hb h => (D.origin_injective T ha hb h).2
  edge_mem e t ht := by
    obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    obtain ⟨h1, h2⟩ := D.path_interior T hU e ht
    rw [edge_arc]
    refine ⟨h1, ?_⟩
    rintro (⟨v, hv⟩ | hb)
    · obtain ⟨v, rfl⟩ := (D.vtx T).surjective v
      rw [vertex_vtx] at hv
      exact h2 (.inl ⟨v, hv⟩)
    · exact h2 (.inr hb)
  edge_disjoint e e' hne t ht t' ht' h := by
    obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    obtain ⟨e', rfl⟩ := (D.arc T).surjective e'
    rw [edge_arc, edge_arc] at h
    exact hne (congrArg _ (D.origin_injective T ht ht' h).1)
  existsUnique_leg b := by
    obtain ⟨e, he, hu⟩ := D.existsUnique_endPoint T b
    refine ⟨D.arc T e, by simp [target_arc, he], fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ := (D.arc T).surjective f
    rw [target_arc] at hf
    refine congrArg _ (hu f ?_)
    cases h : D.endPoint T f <;> simp_all
  leg_colour e b h := by
    obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    rw [colour_arc]
    rw [target_arc] at h
    obtain he : D.endPoint T e = .inr b := by cases h' : D.endPoint T e <;> simp_all
    rcases (D.endPoint_inr T).1 he with ⟨x, -, hx, rfl⟩ | ⟨-, ht⟩
    · rw [hx, D.colour_eq, G.leg_colour _ _ (D.target_last x)]
    · exact G.leg_colour _ _ ht
  nodup_halfEdges v := by
    obtain ⟨v, rfl⟩ := (D.vtx T).surjective v
    rw [halfEdges_vtx]
    exact (G.nodup_halfEdges v.1).pmap fun a ha b hb h => by
      simpa [Prod.ext_iff, Subtype.ext_iff] using h
  mem_halfEdges v a := by
    obtain ⟨e, d⟩ := a
    obtain ⟨v, rfl⟩ := (D.vtx T).surjective v
    obtain ⟨e, rfl⟩ := (D.arc T).surjective e
    rw [halfEdges_vtx, List.mem_pmap]
    refine ⟨fun ⟨a, ha, h⟩ => ?_, fun h => ?_⟩
    · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := (D.mem_halfEdges_iff T v ⟨a.1, D.halfEdge_mem T ha⟩ a.2).1 ha
      rcases a with ⟨a, _ | _⟩ <;>
        simp [target_arc, source_arc, Subtype.ext_iff] at this ⊢ <;> simp [this]
    · refine ⟨(e.1, d), (D.mem_halfEdges_iff T v e d).2 ?_, rfl⟩
      cases d <;> simp [target_arc, source_arc, Subtype.ext_iff] at h ⊢
      · cases h' : D.endPoint T e <;> simp_all
      · exact h
  star v := by
    obtain ⟨v, rfl⟩ := (D.vtx T).surjective v
    obtain ⟨h, hh, hv, hp⟩ := G.star v.1
    exact ⟨h, hh, by rwa [vertex_vtx], D.presents_star T v hp hv⟩

end Chains

end Canon.StringNet
