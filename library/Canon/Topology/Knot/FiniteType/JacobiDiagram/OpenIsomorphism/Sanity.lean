import Canon.Topology.Knot.FiniteType.JacobiDiagram.OpenIsomorphism
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open

/-!
# Tests for the isomorphisms of open Jacobi diagrams
-/

namespace JacobiDiagram.OpenIsomorphismSanity

open JacobiDiagram (HalfEdge)

section General

variable {Y : Type*} {D D' D'' : JacobiDiagram (.twist 0) Y}

/-- The other half of the edge of a half-edge of `D` is a half-edge of `D`. -/
theorem pair_mem (D : JacobiDiagram (.twist 0) Y) {e : HalfEdge (.twist 0) Y} (he : e ∈ D.ends) :
    D.pair e ∈ D.ends := by
  by_contra h
  have h1 := (D.pair_eq_self (D.pair e)).2 h
  rw [D.pair_pair] at h1
  exact (D.pair_eq_self e).1 h1.symm he

/-- An open diagram has no half-edge on a skeleton. -/
theorem not_foot (j : Fin (TangleSkeleton.twist 0).circles ⊕ Fin (TangleSkeleton.twist 0).arcs) :
    False :=
  j.elim Fin.elim0 Fin.elim0

/-- The identity is an isomorphism from a diagram to itself. -/
def refl (D : JacobiDiagram (.twist 0) Y) : OpenIsomorphism D D where
  toEquiv := Equiv.refl _
  vertexEquiv := Equiv.refl _
  map_pair _ _ h := h
  map_inner _ := ⟨0, fun k _ h => by rw [add_zero]; exact h⟩
  map_leg _ _ n h := ⟨n, h⟩

/-- An isomorphism sends the slot `k` of a trivalent vertex `v` to the slot `k + r` of the image
of `v`, for one `r`: it keeps the cyclic order. -/
theorem exists_apply_inner (f : OpenIsomorphism D D') (v : {v : ℕ // HalfEdge.inner v 0 ∈ D.ends}) :
    ∃ r : Fin 3, ∀ k : Fin 3, (f.toEquiv ⟨.inner v k, D.inner_mem v 0 k v.2⟩ :
      HalfEdge (.twist 0) Y) = .inner (f.vertexEquiv v) (k + r) := by
  obtain ⟨r, hr⟩ := f.map_inner v
  exact ⟨r, fun k => hr k _ rfl⟩

/-- The inverse of an isomorphism is an isomorphism. -/
def symm (f : OpenIsomorphism D D') : OpenIsomorphism D' D where
  toEquiv := f.toEquiv.symm
  vertexEquiv := f.vertexEquiv.symm
  map_pair e e' h := by
    have key := f.map_pair (f.toEquiv.symm e) ⟨_, pair_mem D (f.toEquiv.symm e).2⟩ rfl
    rw [Equiv.apply_symm_apply, h] at key
    rw [Subtype.ext key, Equiv.symm_apply_apply]
  map_inner w := by
    obtain ⟨r, hr⟩ := exists_apply_inner f (f.vertexEquiv.symm w)
    refine ⟨-r, fun k e he => ?_⟩
    have key := hr (k + -r)
    rw [Equiv.apply_symm_apply, neg_add_cancel_right, ← he] at key
    rw [← Subtype.ext key, Equiv.symm_apply_apply]
  map_leg e y n he := by
    obtain ⟨a, ha⟩ : ∃ a, f.toEquiv.symm e = a := ⟨_, rfl⟩
    have hfa : f.toEquiv a = e := by rw [← ha, Equiv.apply_symm_apply]
    rw [ha]
    obtain ⟨⟨v, k⟩ | ⟨y', m⟩ | ⟨j, t⟩, hmem⟩ := a
    · exfalso
      obtain ⟨r, hr⟩ := f.map_inner ⟨v, D.inner_mem v k 0 hmem⟩
      have := hr k ⟨_, hmem⟩ rfl
      rw [hfa, he] at this
      cases this
    · obtain ⟨m', hm'⟩ := f.map_leg ⟨_, hmem⟩ y' m rfl
      rw [hfa, he] at hm'
      obtain ⟨rfl, -⟩ := HalfEdge.leg.inj hm'
      exact ⟨m, rfl⟩
    · exact (not_foot j).elim

/-- The composite of two isomorphisms is an isomorphism. -/
def trans (f : OpenIsomorphism D D') (g : OpenIsomorphism D' D'') : OpenIsomorphism D D'' where
  toEquiv := f.toEquiv.trans g.toEquiv
  vertexEquiv := f.vertexEquiv.trans g.vertexEquiv
  map_pair e e' h := g.map_pair _ _ (f.map_pair e e' h)
  map_inner v := by
    obtain ⟨r, hr⟩ := f.map_inner v
    obtain ⟨s, hs⟩ := g.map_inner (f.vertexEquiv v)
    exact ⟨r + s, fun k e he => by
      rw [Equiv.trans_apply, Equiv.trans_apply, ← add_assoc]
      exact hs _ _ (hr k e he)⟩
  map_leg e y n he := by
    obtain ⟨m, hm⟩ := f.map_leg e y n he
    exact g.map_leg _ y m hm

/-- Being isomorphic is an equivalence relation on the open Jacobi diagrams. -/
theorem equivalence_nonempty :
    Equivalence fun D D' : JacobiDiagram (.twist 0) Y => Nonempty (OpenIsomorphism D D') :=
  ⟨fun D => ⟨refl D⟩, fun ⟨f⟩ => ⟨symm f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨trans f g⟩⟩

/-- An isomorphism is determined by its bijection between the half-edges: the bijection between
the trivalent vertices is the one that it induces. -/
theorem toEquiv_injective :
    Function.Injective (OpenIsomorphism.toEquiv : OpenIsomorphism D D' → D.ends ≃ D'.ends) := by
  rintro ⟨φ, ψ, h1, h2, h3⟩ ⟨φ', ψ', h1', h2', h3'⟩ (rfl : φ = φ')
  have : ψ = ψ' := by
    ext v
    obtain ⟨r, hr⟩ := h2 v
    obtain ⟨r', hr'⟩ := h2' v
    have a := hr 0 ⟨_, v.2⟩ rfl
    have b := hr' 0 ⟨_, v.2⟩ rfl
    rw [a] at b
    exact (HalfEdge.inner.inj b).1
  subst this
  rfl

/-- An isomorphism sends the half-edges at trivalent vertices to half-edges at trivalent
vertices, and the legs to legs. -/
theorem isInner_apply (f : OpenIsomorphism D D') (e : D.ends) :
    (f.toEquiv e : HalfEdge (.twist 0) Y).isInner = (e : HalfEdge (.twist 0) Y).isInner := by
  obtain ⟨⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩, he⟩ := e
  · obtain ⟨r, hr⟩ := f.map_inner ⟨v, D.inner_mem v k 0 he⟩
    rw [hr k ⟨_, he⟩ rfl]
    rfl
  · obtain ⟨m, hm⟩ := f.map_leg ⟨_, he⟩ y n rfl
    rw [hm]
    rfl
  · exact (not_foot j).elim

/-- An isomorphism matches the half-edges with a property that it keeps. -/
theorem card_filter_eq (f : OpenIsomorphism D D') (p : HalfEdge (.twist 0) Y → Bool)
    (hp : ∀ e : D.ends, p (f.toEquiv e) = p e) :
    (D.ends.filter (p ·)).card = (D'.ends.filter (p ·)).card := by
  refine Finset.card_bij (fun e he => (f.toEquiv ⟨e, (Finset.mem_filter.1 he).1⟩ :
    HalfEdge (.twist 0) Y)) (fun e he => ?_) (fun e he e' he' h => ?_) (fun e' he' => ?_)
  · exact Finset.mem_filter.2 ⟨(f.toEquiv _).2, by rw [hp]; exact (Finset.mem_filter.1 he).2⟩
  · exact congrArg Subtype.val (f.toEquiv.injective (Subtype.ext h))
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he'
    refine ⟨(f.toEquiv.symm ⟨e', h1⟩ : HalfEdge (.twist 0) Y), Finset.mem_filter.2
      ⟨(f.toEquiv.symm _).2, ?_⟩, ?_⟩
    · rw [← hp, Equiv.apply_symm_apply]
      exact h2
    · simp

/-- Isomorphic diagrams have the same degree, half the number of their vertices. -/
theorem degree_eq (f : OpenIsomorphism D D') : D.degree = D'.degree := by
  unfold JacobiDiagram.degree
  rw [card_filter_eq f (fun e => e.isInner) (isInner_apply f),
    card_filter_eq f (fun e => !e.isInner) fun e => by rw [isInner_apply f]]

/-- A relabelling of the half-edges that carries the pairing of `D` to that of `D'`, rotates the
slots of every trivalent vertex of `D` and keeps the colours of the legs of `D` restricts to an
isomorphism from `D` to `D'`. -/
theorem exists_toEquiv_eq (σ : Equiv.Perm (HalfEdge (.twist 0) Y)) (hσ : IsRelabel σ D D')
    (hv : ∀ v, HalfEdge.inner v 0 ∈ D.ends → ∃ w r, ∀ k, σ (.inner v k) = .inner w (k + r))
    (hl : ∀ y n, HalfEdge.leg y n ∈ D.ends → ∃ m, σ (.leg y n) = .leg y m) :
    ∃ f : OpenIsomorphism D D', ∀ e : D.ends, (f.toEquiv e : HalfEdge (.twist 0) Y) = σ e := by
  have hmem : ∀ e, e ∈ D.ends ↔ σ e ∈ D'.ends := fun e => by
    rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, hσ, σ.apply_eq_iff_eq]
  choose w r hw using hv
  have hwmem : ∀ v (h : HalfEdge.inner v 0 ∈ D.ends), HalfEdge.inner (w v h) 0 ∈ D'.ends := by
    intro v h
    have h1 := (hmem _).1 (D.inner_mem v 0 (-r v h) h)
    rwa [hw v h, neg_add_cancel] at h1
  let ψ : {v : ℕ // HalfEdge.inner v 0 ∈ D.ends} → {v : ℕ // HalfEdge.inner v 0 ∈ D'.ends} :=
    fun v => ⟨w v v.2, hwmem v v.2⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨v, hv⟩ ⟨v', hv'⟩ h
      have h1 : w v hv = w v' hv' := congrArg Subtype.val h
      have h2 : σ (.inner v (r v' hv' - r v hv)) = σ (.inner v' 0) := by
        rw [hw v hv, hw v' hv', h1, sub_add_cancel, zero_add]
      exact Subtype.ext (HalfEdge.inner.inj (σ.injective h2)).1
    · rintro ⟨w', hw'⟩
      have h1 : σ.symm (.inner w' 0) ∈ D.ends := by
        rw [hmem, Equiv.apply_symm_apply]
        exact hw'
      obtain ⟨e, he⟩ : ∃ e, σ.symm (.inner w' 0) = e := ⟨_, rfl⟩
      have h2 : σ e = .inner w' 0 := by rw [← he, Equiv.apply_symm_apply]
      rw [he] at h1
      rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · have hv0 := D.inner_mem v k 0 h1
        rw [hw v hv0] at h2
        exact ⟨⟨v, hv0⟩, Subtype.ext (HalfEdge.inner.inj h2).1⟩
      · obtain ⟨m, hm⟩ := hl y n h1
        rw [hm] at h2
        cases h2
      · exact (not_foot j).elim
  refine ⟨⟨σ.subtypeEquiv hmem, Equiv.ofBijective ψ hψ, ?_, ?_, ?_⟩, fun e => rfl⟩
  · rintro e e' h
    change D'.pair (σ e) = σ e'
    rw [hσ, h]
  · intro v
    refine ⟨r v v.2, fun k e he => ?_⟩
    change σ e = _
    rw [he, hw v v.2]
    rfl
  · intro e y n he
    obtain ⟨m, hm⟩ := hl y n (he ▸ e.2)
    exact ⟨m, by change σ e = _; rw [he, hm]⟩

/-- Diagrams that are identified in the space of Jacobi diagrams, where `JacobiDiagram.IsIso`
relabels the half-edges, are isomorphic. -/
theorem nonempty_of_isIso (h : IsIso D D') : Nonempty (OpenIsomorphism D D') := by
  obtain ⟨σ, hσ, hv, hl, -⟩ := h
  obtain ⟨f, -⟩ := exists_toEquiv_eq σ hσ (fun v _ => hv v) fun y n _ => hl y n
  exact ⟨f⟩

/-- The isomorphisms are the isomorphisms of the underlying graphs (`JacobiDiagram.GraphIso`)
that keep the cyclic order at every trivalent vertex, with the same bijections. -/
theorem exists_equiv_graphIso_keepsOrder :
    ∃ E : OpenIsomorphism D D' ≃ {g : GraphIso D D' // ∀ v, g.KeepsOrder v},
      ∀ f, (E f).1.toEquiv = f.toEquiv ∧ (E f).1.vertexEquiv = f.vertexEquiv :=
  ⟨{ toFun := fun f =>
      ⟨⟨f.toEquiv, f.vertexEquiv, f.map_pair,
          fun v k => (exists_apply_inner f v).elim fun r hr => ⟨k + r, hr k⟩, f.map_leg⟩,
        exists_apply_inner f⟩
     invFun := fun g =>
      ⟨g.1.toEquiv, g.1.vertexEquiv, g.1.map_pair,
        fun v => (g.2 v).imp fun r hr k e he => by
          obtain ⟨e, hmem⟩ := e
          subst he
          exact hr k,
        g.1.map_leg⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl },
    fun _ => ⟨rfl, rfl⟩⟩

/-- An isomorphism of graphs that reverses the cyclic order at some vertex comes from no
isomorphism of the diagrams. -/
theorem toEquiv_ne_of_not_keepsOrder {g : GraphIso D D'}
    {v : {v : ℕ // HalfEdge.inner v 0 ∈ D.ends}} (hv : ¬ g.KeepsOrder v) (f : OpenIsomorphism D D') :
    ¬ (f.toEquiv = g.toEquiv ∧ f.vertexEquiv = g.vertexEquiv) := by
  rintro ⟨h1, h2⟩
  obtain ⟨r, hr⟩ := exists_apply_inner f v
  exact hv ⟨r, fun k => by rw [← h1, ← h2]; exact hr k⟩

end General

section Examples

/-- The half-edges of the strut. -/
theorem mem_strut_ends (e : HalfEdge (.twist 0) Unit) :
    e ∈ strut.ends ↔ e = .leg () 0 ∨ e = .leg () 1 := by
  simp [strut]

/-- The strut, one edge between two univalent vertices, has the automorphism that exchanges its
two ends. -/
theorem exists_strut_swap :
    ∃ f : OpenIsomorphism strut strut, ∀ e : strut.ends,
      (f.toEquiv e : HalfEdge (.twist 0) Unit) = strut.pair e := by
  refine exists_toEquiv_eq (Function.Involutive.toPerm strut.pair strut.pair_pair)
    (fun e => rfl) (fun v _ => ⟨v, 0, fun k => by rw [add_zero]; rfl⟩) ?_
  rintro ⟨⟩ (_ | _ | n) -
  exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨n + 2, rfl⟩]

/-- The strut has exactly two automorphisms, the identity and the exchange of its two ends: an
isomorphism carries no more data than its bijections. -/
theorem card_strut_automorphisms : Nat.card (OpenIsomorphism strut strut) = 2 := by
  have hfin : Fintype.card (strut.ends ≃ strut.ends) = 2 := by
    rw [Fintype.card_equiv (Equiv.refl _), Fintype.card_coe]
    decide
  have hle : Nat.card (OpenIsomorphism strut strut) ≤ 2 := by
    have := Nat.card_le_card_of_injective _ (toEquiv_injective (D := strut) (D' := strut))
    rwa [Nat.card_eq_fintype_card (α := strut.ends ≃ strut.ends), hfin] at this
  have : Finite (OpenIsomorphism strut strut) := Finite.of_injective _ toEquiv_injective
  obtain ⟨f, hf⟩ := exists_strut_swap
  have hne : f ≠ refl strut := by
    intro h
    have h0 := hf ⟨.leg () 0, (mem_strut_ends _).2 (Or.inl rfl)⟩
    rw [h] at h0
    cases h0
  have hgt : 1 < Nat.card (OpenIsomorphism strut strut) :=
    Finite.one_lt_card_iff_nontrivial.2 ⟨⟨f, refl strut, hne⟩⟩
  omega

/-- The half-edges of the lollipop `wheel 1`. -/
theorem mem_wheel_one_ends (e : HalfEdge (.twist 0) Unit) :
    e ∈ (wheel 1).ends ↔ e = .inner 0 0 ∨ e = .inner 0 1 ∨ e = .inner 0 2 ∨ e = .leg () 0 := by
  simp [wheel]

/-- The lollipop `wheel 1`, a loop at a trivalent vertex with one leg, has no automorphism but the
identity. The flip of the loop exchanges the two ends of the loop and keeps the leg, so it respects
incidence, but it reverses the cyclic order at the vertex: it is not an isomorphism. -/
theorem wheel_one_toEquiv_eq_refl (f : OpenIsomorphism (wheel 1) (wheel 1)) :
    f.toEquiv = Equiv.refl _ := by
  have m0 : HalfEdge.inner 0 0 ∈ (wheel 1).ends := (mem_wheel_one_ends _).2 (Or.inl rfl)
  have ml : HalfEdge.leg () 0 ∈ (wheel 1).ends :=
    (mem_wheel_one_ends _).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hleg : (f.toEquiv ⟨.leg () 0, ml⟩ : HalfEdge (.twist 0) Unit) = .leg () 0 := by
    obtain ⟨m, hm⟩ := f.map_leg ⟨_, ml⟩ () 0 rfl
    have h := (f.toEquiv ⟨_, ml⟩).2
    rw [hm, mem_wheel_one_ends] at h
    rw [hm]
    rcases h with h | h | h | h
    · cases h
    · cases h
    · cases h
    · exact h
  have h0 : (f.toEquiv ⟨.inner 0 0, m0⟩ : HalfEdge (.twist 0) Unit) = .inner 0 0 := by
    have h := f.map_pair ⟨_, ml⟩ ⟨_, m0⟩ rfl
    rw [hleg] at h
    exact h.symm
  obtain ⟨r, hr⟩ := exists_apply_inner f ⟨0, m0⟩
  have hr0 := hr 0
  rw [h0] at hr0
  obtain ⟨hv, hr'⟩ := HalfEdge.inner.inj hr0
  rw [zero_add] at hr'
  subst hr'
  refine Equiv.ext fun e => Subtype.ext ?_
  obtain ⟨e, he⟩ := e
  rcases (mem_wheel_one_ends e).1 he with rfl | rfl | rfl | rfl
  · exact h0
  · rw [hr 1, ← hv, add_zero]
    rfl
  · rw [hr 2, ← hv, add_zero]
    rfl
  · exact hleg

/-- The half-edges of a tripod. -/
theorem mem_tripod_ends {Y : Type*} [DecidableEq Y] (ℓ : Fin 3 → Y) (e : HalfEdge (.twist 0) Y) :
    e ∈ (tripod ℓ).ends ↔ e = .inner 0 0 ∨ e = .inner 0 1 ∨ e = .inner 0 2 ∨
      e = .leg (ℓ 0) 0 ∨ e = .leg (ℓ 1) 1 ∨ e = .leg (ℓ 2) 2 := by
  simp [tripod]

/-- The renumbering `0 ↦ 1 ↦ 2 ↦ 0` of the legs of the tripod. -/
def legRotation : Equiv.Perm ℕ := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The rotation of the half-edges of the tripod, the slot `k` of its vertex going to the
slot `k + 1` and the legs following. -/
def tripodRotation : Equiv.Perm (HalfEdge (.twist 0) Unit) where
  toFun
    | .inner 0 k => .inner 0 (k + 1)
    | .leg y n => .leg y (legRotation n)
    | e => e
  invFun
    | .inner 0 k => .inner 0 (k - 1)
    | .leg y n => .leg y (legRotation.symm n)
    | e => e
  left_inv := by
    rintro (⟨_ | v, k⟩ | ⟨y, n⟩ | e) <;> simp
  right_inv := by
    rintro (⟨_ | v, k⟩ | ⟨y, n⟩ | e) <;> simp

/-- The tripod, a trivalent vertex with three legs, has the automorphism that rotates its legs:
the slot `k` of the vertex goes to the slot `k + 1`. -/
theorem exists_tripod_rotation :
    ∃ f : OpenIsomorphism (tripod fun _ : Fin 3 => ()) (tripod fun _ : Fin 3 => ()),
      ∀ (k : Fin 3) (e : (tripod fun _ : Fin 3 => ()).ends),
        (e : HalfEdge (.twist 0) Unit) = .inner 0 k →
          (f.toEquiv e : HalfEdge (.twist 0) Unit) = .inner 0 (k + 1) := by
  have hσ : IsRelabel tripodRotation (tripod fun _ : Fin 3 => ()) (tripod fun _ : Fin 3 => ()) := by
    rintro (⟨_ | v, k⟩ | ⟨y, _ | _ | _ | n⟩ | ⟨j, t⟩)
    · fin_cases k <;> simp [tripod, tripodRotation, legRotation, Equiv.swap_apply_def]
    · simp [tripod, tripodRotation]
    · simp [tripod, tripodRotation, legRotation, Equiv.swap_apply_def]
    · simp [tripod, tripodRotation, legRotation, Equiv.swap_apply_def]
    · simp [tripod, tripodRotation, legRotation, Equiv.swap_apply_def]
    · simp [tripod, tripodRotation, legRotation, Equiv.swap_apply_def,
        show ¬ n + 1 + 1 + 1 < 3 by omega]
    · exact (not_foot j).elim
  have hv : ∀ v, ∃ w r, ∀ k, tripodRotation (.inner v k) = .inner w (k + r) := by
    rintro (_ | v)
    · exact ⟨0, 1, fun k => rfl⟩
    · exact ⟨v + 1, 0, fun k => by rw [add_zero]; rfl⟩
  obtain ⟨f, hf⟩ := exists_toEquiv_eq tripodRotation hσ (fun v _ => hv v) fun y n _ => ⟨_, rfl⟩
  exact ⟨f, fun k e he => by rw [hf, he]; rfl⟩

/-- The cyclic order at a vertex matters. The tripod whose legs have the colours `0`, `1`, `2` in
the cyclic order at its vertex is not isomorphic to its mirror image, whose legs have the colours
`0`, `2`, `1`: the bijection that matches the colours respects incidence but reverses the cyclic
order. -/
theorem isEmpty_tripod_mirror :
    IsEmpty (OpenIsomorphism (tripod ![(0 : Fin 3), 1, 2]) (tripod ![(0 : Fin 3), 2, 1])) := by
  refine ⟨fun f => ?_⟩
  have m0 : HalfEdge.inner 0 0 ∈ (tripod ![(0 : Fin 3), 1, 2]).ends :=
    (mem_tripod_ends _ _).2 (Or.inl rfl)
  have m1 : HalfEdge.inner 0 1 ∈ (tripod ![(0 : Fin 3), 1, 2]).ends :=
    (mem_tripod_ends _ _).2 (Or.inr (Or.inl rfl))
  have l0 : HalfEdge.leg (0 : Fin 3) 0 ∈ (tripod ![(0 : Fin 3), 1, 2]).ends :=
    (mem_tripod_ends _ _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have l1 : HalfEdge.leg (1 : Fin 3) 1 ∈ (tripod ![(0 : Fin 3), 1, 2]).ends :=
    (mem_tripod_ends _ _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have h0 : (f.toEquiv ⟨_, m0⟩ : HalfEdge (.twist 0) (Fin 3)) = .inner 0 0 := by
    obtain ⟨m, hm⟩ := f.map_leg ⟨_, l0⟩ 0 0 rfl
    have h := (f.toEquiv ⟨_, l0⟩).2
    have hp := f.map_pair ⟨_, l0⟩ ⟨_, m0⟩ rfl
    rw [hm] at h hp
    rw [mem_tripod_ends] at h
    have hm0 : m = 0 := by
      simpa using h
    subst hm0
    exact hp.symm
  have h1 : (f.toEquiv ⟨_, m1⟩ : HalfEdge (.twist 0) (Fin 3)) = .inner 0 2 := by
    obtain ⟨m, hm⟩ := f.map_leg ⟨_, l1⟩ 1 1 rfl
    have h := (f.toEquiv ⟨_, l1⟩).2
    have hp := f.map_pair ⟨_, l1⟩ ⟨_, m1⟩ rfl
    rw [hm] at h hp
    rw [mem_tripod_ends] at h
    have hm2 : m = 2 := by
      simpa using h
    subst hm2
    exact hp.symm
  obtain ⟨r, hr⟩ := exists_apply_inner f ⟨0, m0⟩
  have hr0 := hr 0
  have hr1 := hr 1
  rw [h0] at hr0
  rw [h1] at hr1
  obtain ⟨hv, hr'⟩ := HalfEdge.inner.inj hr0
  rw [zero_add] at hr'
  subst hr'
  exact absurd (HalfEdge.inner.inj hr1).2 (by decide)

end Examples

end JacobiDiagram.OpenIsomorphismSanity
