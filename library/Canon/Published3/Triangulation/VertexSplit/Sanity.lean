import Canon.Lemmas.Links3.Triangulation.SimplexBoundary
import Canon.Published3.Triangulation.VertexSplit

/-!
# Tests of the contraction of an edge
-/

namespace Published3

open Canon.Models Equiv TruncatedDouble TuraevViro

universe u v

variable {τ : Type u} {σ : Type v}

namespace IsEdgeContraction

variable {L : TetrahedralGluing (τ ⊕ σ)} {K K' : TetrahedralGluing τ}

/-- The contraction of an edge has one result. -/
theorem unique (h : IsEdgeContraction L K) (h' : IsEdgeContraction L K') : K = K' := by
  have key : ∀ f, K.partner f = K'.partner f ∧ K.vertexMap f = K'.vertexMap f := by
    intro f
    have hinl : ∀ {a b : τ × Fin 4}, ((.inl a.1, a.2) : (τ ⊕ σ) × Fin 4) = (.inl b.1, b.2) →
        a = b := fun e => Prod.ext (Sum.inl_injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
    rcases h.glue_old f with ⟨h1, h2⟩ | ⟨s, a, -, h1, h2, h3⟩ <;>
      rcases h'.glue_old f with ⟨h1', h2'⟩ | ⟨s', a', -, h1', h2', h3'⟩
    · exact ⟨hinl (h1.symm.trans h1'), h2.symm.trans h2'⟩
    · simp [h1] at h1'
    · simp [h1] at h1'
    · obtain ⟨rfl, rfl⟩ : s = s' ∧ a = a' := by simpa using h1.symm.trans h1'
      exact ⟨hinl (h2.symm.trans h2'), h3.symm.trans h3'⟩
  have hp : K.partner = K'.partner := funext fun f => (key f).1
  have hv : K.vertexMap = K'.vertexMap := funext fun f => (key f).2
  cases K
  cases K'
  cases hp
  cases hv
  rfl

/-- The tetrahedra around the edge are next to some of those that stay. -/
theorem exists_isRight (h : IsEdgeContraction L K) :
    ∃ f : τ × Fin 4, (L.partner (.inl f.1, f.2)).1.isRight := by
  obtain ⟨s⟩ := h.nonempty
  obtain ⟨t, ht⟩ := Sum.isLeft_iff.1 (h.glue_outer s 0 (.inl rfl))
  refine ⟨(t, (L.partner (.inr s, 0)).2), ?_⟩
  rw [show ((.inl t, (L.partner (.inr s, 0)).2) : (τ ⊕ σ) × Fin 4) = L.partner (.inr s, 0) from
    Prod.ext ht.symm rfl, L.partner_partner]
  rfl

open Classical in
/-- The tetrahedra around the edge have one vertex `0`. -/
theorem vertex_zero_eq (h : IsEdgeContraction L K) (s s' : σ) :
    L.vertex (.inr s) 0 = L.vertex (.inr s') 0 := by
  let P : (τ ⊕ σ) × TetrahedronEdge → Prop := fun x =>
    x.1.isRight ∧ (x.2 : Sym2 (Fin 4)) = s(0, 1)
  have hsymm : ∀ x y, L.EdgeGlued x y → L.EdgeGlued y x := by
    rintro ⟨t, e⟩ ⟨_, e'⟩ ⟨a, ha, rfl, he⟩
    change (e' : Sym2 (Fin 4)) = (e : Sym2 (Fin 4)).map (L.vertexMap (t, a)) at he
    refine ⟨(L.partner (t, a)).2, ?_, ?_, ?_⟩
    · change _ ∉ (e' : Sym2 (Fin 4))
      rw [he, ← L.vertexMap_self, Sym2.mem_map]
      rintro ⟨c, hc, hca⟩
      obtain rfl : c = a := (L.vertexMap (t, a)).injective hca
      exact ha hc
    · change (L.partner (L.partner (t, a))).1 = t
      rw [L.partner_partner]
    · change (e : Sym2 (Fin 4)) = (e' : Sym2 (Fin 4)).map (L.vertexMap (L.partner (t, a)))
      rw [he, L.vertexMap_partner, Sym2.map_map]
      simp
  have hstep : ∀ x y, L.EdgeGlued x y → P x → P y ∧ L.vertex x.1 0 = L.vertex y.1 0 := by
    rintro ⟨t | s, e⟩ ⟨_, e'⟩ ⟨a, ha, rfl, he⟩ ⟨hr, h01⟩
    · cases hr
    change (e' : Sym2 (Fin 4)) = (e : Sym2 (Fin 4)).map (L.vertexMap (.inr s, a)) at he
    change (e : Sym2 (Fin 4)) = s(0, 1) at h01
    change a ∉ (e : Sym2 (Fin 4)) at ha
    rw [h01, Sym2.mem_iff, not_or] at ha
    obtain ⟨h1, h2, h3⟩ := h.glue_around s a ha.1 ha.2
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · change (e' : Sym2 (Fin 4)) = s(0, 1)
      rw [he, h01, Sym2.map_mk, h2, h3]
    · have := L.vertex_vertexMap (.inr s, a) (c := 0) (Ne.symm ha.1)
      rw [h2] at this
      exact this.symm
  have key := congrArg (Quot.lift (fun x => if P x then some (L.vertex x.1 0) else none) (by
    intro x y hxy
    by_cases hx : P x
    · obtain ⟨hy, hv⟩ := hstep x y hxy hx
      rw [if_pos hx, if_pos hy, hv]
    · rw [if_neg hx, if_neg fun hy => hx (hstep y x (hsymm x y hxy) hy).1])) (h.edge_eq s s')
  change (if P (.inr s, tetrahedronEdge 0 1) then some (L.vertex (.inr s) 0) else none) =
    (if P (.inr s', tetrahedronEdge 0 1) then some (L.vertex (.inr s') 0) else none) at key
  rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩] at key
  exact Option.some_injective _ key

/-- A set of tetrahedra that has all neighbours of its members has, with one tetrahedron at a
vertex, all of them. -/
theorem mem_of_vertex_eq {S : Set τ} (hS : ∀ f, f.1 ∈ S → (K.partner f).1 ∈ S) {t t' : τ}
    {a a' : Fin 4} (h : K.vertex t a = K.vertex t' a') (ht : t ∈ S) : t' ∈ S :=
  (congrArg (Quot.lift (fun x : Σ _ : τ, stdSimplex ℝ (Fin 4) => x.1 ∈ S) (by
    rintro ⟨s, x⟩ ⟨_, y⟩ ⟨b, -, rfl, -⟩
    refine propext ⟨hS (s, b), fun hb => ?_⟩
    have := hS _ hb
    rwa [K.partner_partner] at this)) h).mp ht

/-- The contraction of an edge keeps a connected triangulation connected. -/
theorem eq_empty_or_univ (h : IsEdgeContraction L K)
    (hL : ∀ S : Set (τ ⊕ σ), (∀ f, f.1 ∈ S → (L.partner f).1 ∈ S) → S = ∅ ∨ S = Set.univ)
    (S : Set τ) (hS : ∀ f, f.1 ∈ S → (K.partner f).1 ∈ S) : S = ∅ ∨ S = Set.univ := by
  obtain ⟨v, hv⟩ := h.vertex_eq
  have hcorner : ∀ s a t b, a = 0 ∨ a = 1 → L.partner (.inr s, a) = (.inl t, b) →
      ∃ k, K.vertex t k = v := by
    intro s a t b ha hp
    have hne : swap 0 1 a ≠ a ∧ (swap 0 1 a = 0 ∨ swap 0 1 a = 1) := by
      rcases ha with rfl | rfl <;> decide
    have := L.vertex_vertexMap (.inr s, a) hne.1
    rw [hp] at this
    exact ⟨_, hv t _ s _ hne.2 this⟩
  have key := hL {x | Sum.elim (· ∈ S) (fun _ => ∃ t k, K.vertex t k = v ∧ t ∈ S) x} (by
    rintro ⟨t | s, a⟩ ht
    · rcases h.glue_old (t, a) with ⟨h1, -⟩ | ⟨s, b, hb, h1, -, -⟩
      · rw [h1]
        exact hS (t, a) ht
      · have h2 := L.partner_partner (.inl t, a)
        rw [h1] at h2 ⊢
        obtain ⟨k, hk⟩ := hcorner s b t a hb h2
        exact ⟨t, k, hk, ht⟩
    · by_cases ha : a = 0 ∨ a = 1
      · rcases hp : L.partner (.inr s, a) with ⟨t | s', b⟩
        · obtain ⟨k, hk⟩ := hcorner s a t b ha hp
          obtain ⟨t', k', hk', ht'⟩ := ht
          exact mem_of_vertex_eq hS (hk'.trans hk.symm) ht'
        · exact ht
      · rw [not_or] at ha
        obtain ⟨s', hs'⟩ := Sum.isRight_iff.1 (h.glue_around s a ha.1 ha.2).1
        rw [hs']
        exact ht)
  exact key.imp
    (fun h1 => Set.eq_empty_iff_forall_notMem.2 fun t =>
      Set.eq_empty_iff_forall_notMem.1 h1 (.inl t))
    (fun h1 => Set.eq_univ_iff_forall.2 fun t => Set.eq_univ_iff_forall.1 h1 (.inl t))

/-- The boundary of the 4-simplex becomes the doubled tetrahedron when an edge is contracted. -/
theorem isEdgeContraction_simplexBoundary : IsEdgeContraction simplexBoundary faceSwap where
  nonempty := ⟨0⟩
  glue_around := by decide
  edge_eq s s' := (edge_simplexBoundary_eq_iff _ _ _ _ _ _ _ _).2 (by revert s s'; decide)
  vertex_ne s := by
    rw [Ne, vertex_simplexBoundary_eq_iff]
    revert s
    decide
  glue_outer := by decide
  glue_old := by decide
  vertex_eq := exists_vertex_faceSwap_eq

end IsEdgeContraction

end Published3
