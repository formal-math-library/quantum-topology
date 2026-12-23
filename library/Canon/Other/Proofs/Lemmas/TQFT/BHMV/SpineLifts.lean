import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpineEuler
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lifts of a spine to a path connected covering

The preimage of a deformation retract in a path connected covering is path connected: a homotopy
from the identity to the retraction lifts, and every point over the retract ends some lifted
track. So in a path connected covering the lifted edges of a spine without circles join all
lifted vertices.

## Main results

* `Canon.IsDeformationRetract.isPathConnected_preimage`: the retract has a connected preimage;
* `Canon.EmbeddedTrivalentGraph.reflTransGen_lift`: the lifted edges join the lifted vertices.
-/

noncomputable section

open Set Filter Topology Relation
open scoped unitInterval

namespace Canon

variable {X : Type} {E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

namespace SpineLifts

/-- Through every point over a path passes a lift of it. -/
theorem exists_lift (hp : IsCoveringMap p) (f : C(I, X)) {s : I} {y : E} (h : p y = f s) :
    ∃ L : C(I, E), p ∘ L = f ∧ L s = y := by
  let back : C(I, I) := ⟨fun t => s * unitInterval.symm t, by fun_prop⟩
  have h0 : back 0 = s := by simp [back]
  have h1 : back 1 = 0 := by simp [back]
  obtain ⟨A, hA, hA0⟩ := hp.exists_path_lifts (f.comp back) y (by simp [h0, h])
  obtain ⟨L, hL, hL0⟩ := hp.exists_path_lifts f (A 1)
    (by rw [← h1]; exact (congrFun hA 1).symm)
  refine ⟨L, hL, ?_⟩
  have := congrFun (hp.eq_of_comp_eq (g₁ := fun t => L (back t)) (g₂ := A) (by fun_prop)
    A.continuous (funext fun t => (congrFun hL (back t)).trans (congrFun hA t).symm) 1
    (by simp [h1, hL0])) 0
  simpa [h0, hA0] using this

/-- Lifts of a path through one point are equal. -/
theorem lift_ext (hp : IsCoveringMap p) {f : C(I, X)} {L L' : C(I, E)} (hL : p ∘ L = f)
    (hL' : p ∘ L' = f) (s : I) (h : L s = L' s) : L = L' :=
  DFunLike.coe_injective (hp.eq_of_comp_eq L.continuous L'.continuous (hL.trans hL'.symm) s h)

/-- Any union of lifts of a path is closed. -/
theorem isClosed_iUnion_lifts [T2Space X] (hp : IsCoveringMap p) (f : C(I, X))
    {S : Set C(I, E)} (hS : ∀ L ∈ S, p ∘ L = f) : IsClosed (⋃ L ∈ S, range L) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun y hy => ?_)
  obtain ⟨φ, hyφ, hφ⟩ := hp.isLocalHomeomorph y
  choose Ls hLs hLy using fun s : {s : I // f s = p y} => exists_lift hp f s.2.symm
  let J : Set I := ⋃ s, Ls s ⁻¹' φ.source
  have hJ : IsOpen J := isOpen_iUnion fun s => φ.open_source.preimage (Ls s).continuous
  have hK : IsClosed (f '' Jᶜ) := (hJ.isClosed_compl.isCompact.image f.continuous).isClosed
  refine ⟨φ.source ∩ p ⁻¹' (f '' Jᶜ)ᶜ, ?_,
    φ.open_source.inter (hK.isOpen_compl.preimage hp.continuous), hyφ, ?_⟩
  · rintro z ⟨hz, hzK⟩ hzS
    obtain ⟨L, hLS, t, rfl⟩ := mem_iUnion₂.1 hzS
    have ht : t ∈ J := by_contra fun ht => hzK ⟨t, ht, (congrFun (hS L hLS) t).symm⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 ht
    have he : Ls s t = L t := φ.injOn hs hz (by
      rw [← hφ]
      exact (congrFun (hLs s) t).trans (congrFun (hS L hLS) t).symm)
    obtain rfl := lift_ext hp (hLs s) (hS L hLS) t he
    exact hy (mem_iUnion₂.2 ⟨_, hLS, s.1, hLy s⟩)
  · rintro ⟨t, ht, hty⟩
    exact ht (mem_iUnion.2 ⟨⟨t, hty⟩, by simp [mem_preimage, hLy ⟨t, hty⟩, hyφ]⟩)

end SpineLifts

/-- The preimage of a deformation retract in a path connected covering is path connected. -/
theorem IsDeformationRetract.isPathConnected_preimage [PathConnectedSpace E] {A : Set X}
    (hA : IsDeformationRetract A) (hp : IsCoveringMap p) : IsPathConnected (p ⁻¹' A) := by
  obtain ⟨H, h0, h1, hfix⟩ := hA
  have := hp.continuous
  let K : C(I × E, X) := H.comp ⟨fun q => (q.1, p q.2), by fun_prop⟩
  have hK0 : ∀ e, K (0, e) = p (ContinuousMap.id E e) := fun e => h0 _
  set G := hp.liftHomotopy K _ hK0
  have hK : ∀ q, p (G q) = H (q.1, p q.2) := congrFun (hp.liftHomotopy_lifts K _ hK0)
  have hG : range (fun e => G (1, e)) = p ⁻¹' A := by
    refine subset_antisymm (range_subset_iff.2 fun e =>
      mem_preimage.2 ((hK (1, e)).symm ▸ h1 (p e) : p (G (1, e)) ∈ A)) fun y hy => ?_
    -- follow the track of `p y` backwards
    obtain ⟨L, hL, hL1⟩ := SpineLifts.exists_lift hp
      (H.comp ⟨fun t : I => (t, p y), by fun_prop⟩) (s := 1) (y := y) (hfix _ hy).symm
    have hL0 : p (L 0) = p y := (congrFun hL 0).trans (h0 _)
    refine ⟨L 0, (congrFun (hp.eq_of_comp_eq (g₁ := fun t => G (t, L 0)) (g₂ := L) (by fun_prop)
      L.continuous (funext fun t => ?_) 0 (hp.liftHomotopy_zero K _ hK0 _)) 1).trans hL1⟩
    exact (hK (t, L 0)).trans ((congrArg (fun x => H (t, x)) hL0).trans (congrFun hL t).symm)
  rw [← hG]
  exact isPathConnected_range (by fun_prop)

namespace EmbeddedTrivalentGraph

variable (Γ : EmbeddedTrivalentGraph X)

/-- An end of an edge is a vertex when there are no circles. -/
theorem exists_vertex_of_end (h : ∀ e, Γ.ends e ≠ none) (e : Fin Γ.numEdges) {s : I}
    (hs : s = 0 ∨ s = 1) : ∃ v, Γ.edge e s = Γ.vertex v := by
  rcases hends : Γ.ends e with _ | ⟨u, w⟩
  · exact absurd hends (h e)
  · rcases hs with rfl | rfl
    exacts [⟨u, (Γ.edge_ends e u w hends).1⟩, ⟨w, (Γ.edge_ends e u w hends).2⟩]

/-- Two parameters of one point lie on one edge at one place or are both ends. -/
theorem eq_and_eq_or_ends {e e' : Fin Γ.numEdges} {s s' : I}
    (hss : Γ.edge e s = Γ.edge e' s') :
    (e = e' ∧ s = s') ∨ ((s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1)) := by
  by_cases hs : s = 0 ∨ s = 1
  · by_cases hs' : s' = 0 ∨ s' = 1
    · exact .inr ⟨hs, hs'⟩
    · rw [not_or] at hs'
      exact .inl (Γ.eq_and_eq_of_interior hs'.1 hs'.2 hss)
  · rw [not_or] at hs
    obtain ⟨rfl, rfl⟩ := Γ.eq_and_eq_of_interior hs.1 hs.2 hss.symm
    exact .inl ⟨rfl, rfl⟩

variable [T2Space X] (hp : IsCoveringMap p)
  (hΓ : IsDeformationRetract Γ.carrier) (hn : ∀ e, Γ.ends e ≠ none)

include hp hΓ

omit hΓ [T2Space X] in
/-- Through a point over a vertex passes one lift of each half edge there. -/
theorem existsUnique_halfLift {v : Fin Γ.numVertices} {y : E} (hy : p y = Γ.vertex v)
    {h : Fin Γ.numEdges × Bool} (hv : Γ.endVertex h = some v) :
    ∃! L : C(I, E), p ∘ L = Γ.edge h.1 ∧ L (bif h.2 then 1 else 0) = y := by
  have hend : Γ.edge h.1 (bif h.2 then 1 else 0) = Γ.vertex v := by
    rcases hends : Γ.ends h.1 with _ | ⟨u, w⟩
    · simp [endVertex, hends] at hv
    · simp only [endVertex, hends, Option.map_some, Option.some.injEq] at hv
      cases hb : h.2 <;> simp [hb] at hv ⊢ <;> subst hv
      exacts [(Γ.edge_ends _ u w hends).1, (Γ.edge_ends _ u w hends).2]
  obtain ⟨L, hL, hLy⟩ := SpineLifts.exists_lift hp (Γ.edge h.1) (hy.trans hend.symm)
  exact ⟨L, ⟨hL, hLy⟩, fun M hM => SpineLifts.lift_ext hp hM.1 hL _ (hM.2.trans hLy.symm)⟩

include hn in
/-- The lifted edges join the lifted vertices. -/
theorem reflTransGen_lift [PathConnectedSpace E] (u v : {y : E // p y ∈ range Γ.vertex}) :
    ReflTransGen (fun a b : {y : E // p y ∈ range Γ.vertex} => ∃ (i : Fin Γ.numEdges)
      (L : C(I, E)), p ∘ L = Γ.edge i ∧
        ((L 0 = a.1 ∧ L 1 = b.1) ∨ (L 0 = b.1 ∧ L 1 = a.1))) u v := by
  set r := fun a b : {y : E // p y ∈ range Γ.vertex} => ∃ (i : Fin Γ.numEdges) (L : C(I, E)),
    p ∘ L = Γ.edge i ∧ ((L 0 = a.1 ∧ L 1 = b.1) ∨ (L 0 = b.1 ∧ L 1 = a.1)) with hr
  by_contra huv
  -- the lifts starting among the vertices joined to `u`, and the others
  let Q : Set E := {y | ∃ hy : p y ∈ range Γ.vertex, ReflTransGen r u ⟨y, hy⟩}
  have hstep : ∀ {i} {L : C(I, E)}, p ∘ L = Γ.edge i → (L 0 ∈ Q ↔ L 1 ∈ Q) := by
    intro i L hL
    have hend : ∀ s : I, s = 0 ∨ s = 1 → p (L s) ∈ range Γ.vertex := fun s hs => by
      obtain ⟨w, hw⟩ := Γ.exists_vertex_of_end hn i hs
      exact ⟨w, hw.symm.trans (congrFun hL s).symm⟩
    exact ⟨fun ⟨_, h⟩ => ⟨hend 1 (.inr rfl), h.tail ⟨i, L, hL, .inl ⟨rfl, rfl⟩⟩⟩,
      fun ⟨_, h⟩ => ⟨hend 0 (.inl rfl), h.tail ⟨i, L, hL, .inr ⟨rfl, rfl⟩⟩⟩⟩
  let P : Set E → Set E := fun R =>
    ⋃ i, ⋃ L ∈ {L : C(I, E) | p ∘ L = Γ.edge i ∧ L 0 ∈ R}, range L
  have hclosed : ∀ R, IsClosed (P R) := fun R => isClosed_iUnion_of_finite fun i =>
    SpineLifts.isClosed_iUnion_lifts hp _ fun L hL => hL.1
  have hmem : ∀ {R i} {L : C(I, E)}, p ∘ L = Γ.edge i → L 0 ∈ R → ∀ s, L s ∈ P R :=
    fun {R i L} hL h0 s => mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨L, ⟨hL, h0⟩, s, rfl⟩⟩
  have hcov : p ⁻¹' Γ.carrier ⊆ P Q ∪ P Qᶜ := by
    intro y hy
    obtain ⟨i, s, hs⟩ : ∃ i s, Γ.edge i s = p y := by
      rcases hy with ⟨w, hw⟩ | hy
      · obtain ⟨⟨h, hh⟩⟩ : Nonempty {h // Γ.endVertex h = some w} :=
          (Nat.card_pos_iff.1 ((Nat.zero_lt_succ 2).trans_eq (Γ.trivalent w).symm)).1
        obtain ⟨L, ⟨hL, hLy⟩, -⟩ := Γ.existsUnique_halfLift hp hw.symm hh
        exact ⟨h.1, _, (congrFun hL _).symm.trans (congrArg p hLy)⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact ⟨i, hi⟩
    obtain ⟨L, hL, rfl⟩ := SpineLifts.exists_lift hp _ hs.symm
    by_cases h0 : L 0 ∈ Q
    · exact .inl (hmem hL h0 s)
    · exact .inr (hmem hL h0 s)
  have hdisj : p ⁻¹' Γ.carrier ∩ (P Q ∩ P Qᶜ) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro y ⟨-, hA, hB⟩
    obtain ⟨i, hA⟩ := mem_iUnion.1 hA
    obtain ⟨L, ⟨hL, h0⟩, s, rfl⟩ := mem_iUnion₂.1 hA
    obtain ⟨i', hB⟩ := mem_iUnion.1 hB
    obtain ⟨L', ⟨hL', h0'⟩, s', hs'⟩ := mem_iUnion₂.1 hB
    have he : Γ.edge i s = Γ.edge i' s' :=
      (congrFun hL s).symm.trans ((congrArg p hs').symm.trans (congrFun hL' s'))
    rcases Γ.eq_and_eq_or_ends he with ⟨rfl, rfl⟩ | ⟨ha, hb⟩
    · exact h0' (SpineLifts.lift_ext hp hL hL' s hs'.symm ▸ h0)
    · have hys : L s ∈ Q := by
        rcases ha with rfl | rfl
        exacts [h0, (hstep hL).1 h0]
      rw [← hs'] at hys
      rcases hb with rfl | rfl
      exacts [h0' hys, h0' ((hstep hL').2 hys)]
  have hne : ∀ (R : Set E) (w : {y : E // p y ∈ range Γ.vertex}),
      (∀ {i} {L : C(I, E)}, p ∘ L = Γ.edge i → (L 0 ∈ R ↔ L 1 ∈ R)) → w.1 ∈ R →
        (p ⁻¹' Γ.carrier ∩ P R).Nonempty := fun R w hR hw => by
    obtain ⟨a, ha⟩ := w.2
    obtain ⟨⟨h, hh⟩⟩ : Nonempty {h // Γ.endVertex h = some a} :=
      (Nat.card_pos_iff.1 ((Nat.zero_lt_succ 2).trans_eq (Γ.trivalent a).symm)).1
    obtain ⟨L, ⟨hL, hLy⟩, -⟩ := Γ.existsUnique_halfLift hp ha.symm hh
    refine ⟨w.1, .inl ⟨a, ha⟩, hLy ▸ hmem hL ?_ _⟩
    rw [← hLy] at hw
    cases hb : h.2 <;> simp [hb] at hw
    exacts [hw, (hR hL).2 hw]
  have := isPreconnected_closed_iff.1
    (hΓ.isPathConnected_preimage hp).isConnected.isPreconnected _ _ (hclosed Q) (hclosed Qᶜ) hcov
    (hne Q u hstep ⟨u.2, .refl⟩) (hne Qᶜ v (fun hL => (hstep hL).not) fun ⟨_, h⟩ => huv h)
  rw [hdisj] at this
  exact not_nonempty_empty this

end EmbeddedTrivalentGraph

end Canon
