import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Separation

/-!
# The tree of a collared set

The pieces of the complement of a compact collared set are the vertices of a tree whose edges are
the pieces of the set, each running from its negative to its positive side. The fundamental group
acts without inversions, keeping the orientation, and the set and its complement are labelled by
edges and vertices.

## Main definitions

* `Canon.TwoSidedCut.IsPositive`: the oriented edges.
* `Canon.TwoSidedCut.graph`: the tree.
* `Canon.TwoSidedCut.endsLabelling`: the labelling of the set by pairs of adjacent vertices.

## Main results

* `Canon.TwoSidedCut.isTree_graph`, `Canon.TwoSidedCut.noInversion`
* `Canon.TwoSidedCut.ends_injective`: an edge is given by its ends.
* `Canon.TwoSidedCut.mem_pi1Image_of_smul_ends`: the stabiliser of an edge.
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M}

/-- The negative end of an edge. -/
abbrev minus : Piece x₀ C.surface → Piece x₀ C.surfaceᶜ := C.side (neg_ne_zero.2 one_ne_zero)

/-- The positive end of an edge. -/
abbrev plus : Piece x₀ C.surface → Piece x₀ C.surfaceᶜ := C.side one_ne_zero

theorem minus_smul (g : FundamentalGroup M x₀) (e : Piece x₀ C.surface) :
    C.minus (g • e) = g • C.minus e :=
  C.smul_side g _ e

theorem plus_smul (g : FundamentalGroup M x₀) (e : Piece x₀ C.surface) :
    C.plus (g • e) = g • C.plus e :=
  C.smul_side g _ e

/-- An edge runs from the first vertex to the second. -/
def IsPositive (u v : Piece x₀ C.surfaceᶜ) : Prop :=
  ∃ e, C.minus e = u ∧ C.plus e = v

variable (x₀) in
/-- The graph of the collared set. -/
def graph : SimpleGraph (Piece x₀ C.surfaceᶜ) := SimpleGraph.fromRel C.IsPositive

variable (x₀) in
/-- The set is labelled by the ends of its edges. -/
def endsLabelling :
    Labelling (fun (g : FundamentalGroup M x₀) (e : Piece x₀ C.surfaceᶜ × Piece x₀ C.surfaceᶜ) =>
      g • e) C.surface where
  toFun _ hx p := (C.minus (Piece.of hx p), C.plus (Piece.of hx p))
  map_loop _ hx g p := by
    rw [Prod.smul_mk, ← C.minus_smul, ← C.plus_smul, Piece.smul_of, inv_inv]
  map_path _ _ hx hy p η hη := by rw [Piece.of_trans hx hy p η hη]

theorem endsLabelling_apply {x : M} (hx : x ∈ C.surface) (p : Quotient x₀ x) :
    (C.endsLabelling x₀).toFun x hx p = (C.minus (Piece.of hx p), C.plus (Piece.of hx p)) :=
  rfl

theorem preservesAdj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) (C.graph x₀) :=
  fun g u v h => by
    rw [graph, SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨fun he => h.1 (smul_left_cancel g he), h.2.imp ?_ ?_⟩ <;>
      exact fun ⟨e, h1, h2⟩ => ⟨g • e, by rw [C.minus_smul, h1], by rw [C.plus_smul, h2]⟩

theorem isPositive_smul_iff (g : FundamentalGroup M x₀) (u v : Piece x₀ C.surfaceᶜ) :
    C.IsPositive (g • u) (g • v) ↔ C.IsPositive u v := by
  refine ⟨fun ⟨e, h1, h2⟩ => ⟨g⁻¹ • e, ?_, ?_⟩, fun ⟨e, h1, h2⟩ => ⟨g • e, ?_, ?_⟩⟩ <;>
    simp [C.minus_smul, C.plus_smul, h1, h2]

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]

variable (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
  l.Homotopic (Path.refl a))

include hloc

theorem minus_ne_plus (e e' : Piece x₀ C.surface) :
    ¬ (C.minus e = C.plus e' ∧ C.plus e = C.minus e') := fun ⟨h1, h2⟩ => by
  obtain ⟨f, hm, hp, hrest⟩ := C.exists_sideFunction hloc e
  by_cases he : e' = e
  · subst he
    exact hm ((congrArg f h1).mpr hp)
  · exact hm ((congrArg f h1).mpr ((hrest e' he).1 ((congrArg f h2).mp hp)))

theorem minus_ne_plus_self (e : Piece x₀ C.surface) : C.minus e ≠ C.plus e := fun h =>
  C.minus_ne_plus hloc e e ⟨h, h.symm⟩

/-- An edge is given by its ends. -/
theorem ends_injective {e e' : Piece x₀ C.surface} (h1 : C.minus e = C.minus e')
    (h2 : C.plus e = C.plus e') : e = e' := by
  by_contra he
  obtain ⟨f, hm, hp, hrest⟩ := C.exists_sideFunction hloc e
  exact hm ((congrArg f h1).mpr ((hrest e' (Ne.symm he)).2 ((congrArg f h2).mp hp)))

theorem graph_adj_iff {u v : Piece x₀ C.surfaceᶜ} :
    (C.graph x₀).Adj u v ↔ C.IsPositive u v ∨ C.IsPositive v u := by
  rw [graph, SimpleGraph.fromRel_adj]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  obtain ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ := h <;> exact C.minus_ne_plus_self hloc e (h1.trans h2.symm)

theorem adj_ends (e : Piece x₀ C.surface) : (C.graph x₀).Adj (C.minus e) (C.plus e) :=
  (C.graph_adj_iff hloc).2 (.inl ⟨e, rfl, rfl⟩)

theorem isPositive_iff_not {u v : Piece x₀ C.surfaceᶜ} (h : (C.graph x₀).Adj u v) :
    C.IsPositive u v ↔ ¬ C.IsPositive v u := by
  refine ⟨fun ⟨e, h1, h2⟩ ⟨e', h1', h2'⟩ => ?_, ((C.graph_adj_iff hloc).1 h).resolve_right⟩
  exact C.minus_ne_plus hloc e e' ⟨h1.trans h2'.symm, h2.trans h1'.symm⟩

theorem noInversion : TreeSplitting.NoInversion (FundamentalGroup M x₀) (C.graph x₀) :=
  fun g u v h hu hv => by
    have key : ∀ {u v}, C.IsPositive u v → g • u = v → g • v = u → False := fun {u v} h hu hv => by
      obtain ⟨e, h1, h2⟩ := h
      exact C.minus_ne_plus hloc (g • e) e
        ⟨by rw [C.minus_smul, h1, hu, h2], by rw [C.plus_smul, h2, hv, h1]⟩
    rcases (C.graph_adj_iff hloc).1 h with h | h
    exacts [key h hu hv, key h hv hu]

/-- A group element fixing both ends of an edge is the class of a loop in the set. -/
theorem mem_pi1Image_of_smul_ends (g : FundamentalGroup M x₀) {x : M} (hx : x ∈ C.surface)
    (γ : Path x₀ x) :
    g • (C.endsLabelling x₀).toFun x hx (qmk γ) = (C.endsLabelling x₀).toFun x hx (qmk γ) ↔
      g ∈ CharacterVariety.pi1Image C.surface ⟨x, hx⟩ γ := by
  rw [endsLabelling_apply, Prod.smul_mk, Prod.mk.injEq, ← C.minus_smul, ← C.plus_smul,
    ← Piece.smul_mk_eq_iff]
  exact ⟨fun h => C.ends_injective hloc h.1 h.2, fun h => ⟨by rw [h], by rw [h]⟩⟩

/-- The graph of a collared set is a tree. -/
theorem isTree_graph : (C.graph x₀).IsTree := by
  classical
  let comp : ∀ x ∈ (univ : Set M), Quotient x₀ x → (C.graph x₀).ConnectedComponent := fun x _ p =>
    if h : x ∈ C.surface then (C.graph x₀).connectedComponentMk (C.minus (Piece.of h p))
    else (C.graph x₀).connectedComponentMk (Piece.of (W := C.surfaceᶜ) h p)
  have hsurf : IsClosed C.surface := C.isCompact.isClosed
  have hloc' : ∀ z ∈ (univ : Set M), ∃ O ∈ 𝓝 z, ∀ (x y : M) (hx : x ∈ univ) (hy : y ∈ univ)
      (p : Quotient x₀ x) (η : Path x y), (∀ t, η t ∈ O ∩ univ) →
      comp y hy (p.trans (qmk η)) = comp x hx p := fun z _ => by
    by_cases hz : z ∈ C.surface
    · refine ⟨range C.collar, C.isOpenEmbedding.isOpen_range.mem_nhds (C.surface_subset_range hz),
        fun x y hx hy p η hη => ?_⟩
      have key : ∀ {w : M} (hw : w ∈ range C.collar) (q : Quotient x₀ w), comp w trivial q =
          (C.graph x₀).connectedComponentMk (C.minus (C.collarLabelling.toFun w hw q)) := by
        rintro _ ⟨⟨s, t⟩, rfl⟩ q
        rw [C.collarLabelling_collar]
        by_cases hs : C.collar (s, t) ∈ C.surface
        · obtain rfl := C.collar_mem_surface_iff.1 hs
          simp only [comp, dif_pos hs]
          congr 2
          have h := C.edgeAt_of_mem (x₀ := x₀) (x := C.collar (s, 0)) (hx := hs) (z := (s, 0))
            (Prod.ext (Subtype.ext (C.collar_zero s).symm) rfl) rfl q
          rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h
          exact h.symm
        · simp only [comp, dif_neg hs]
          have ht : t ≠ 0 := fun h => hs (C.collar_mem_surface_iff.2 h)
          rcases lt_or_gt_of_ne ht with h | h
          · rw [minus, C.side_edgeAt _ ht (by linarith)]
          · rw [← C.side_edgeAt one_ne_zero ht (by linarith)]
            exact SimpleGraph.ConnectedComponent.sound (C.adj_ends hloc _).symm.reachable
      have hx' : x ∈ range C.collar := η.source ▸ (hη 0).1
      have hy' : y ∈ range C.collar := η.target ▸ (hη 1).1
      rw [key hx', key hy', C.collarLabelling.map_path x y hx' hy' p η fun t => (hη t).1]
    · refine ⟨C.surfaceᶜ, hsurf.isOpen_compl.mem_nhds hz, fun x y hx hy p η hη => ?_⟩
      have hx' : x ∈ C.surfaceᶜ := η.source ▸ (hη 0).1
      have hy' : y ∈ C.surfaceᶜ := η.target ▸ (hη 1).1
      simp only [comp, dif_neg hx', dif_neg hy']
      rw [Piece.of_trans hx' hy' p η fun t => (hη t).1]
  refine ⟨?_, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun u v huv => ?_⟩
  · have : Nonempty (Piece x₀ C.surfaceᶜ) := by
      by_cases h : x₀ ∈ C.surface
      · exact ⟨C.plus (Piece.of h (.refl x₀))⟩
      · exact ⟨Piece.of (W := C.surfaceᶜ) h (.refl x₀)⟩
    refine ⟨fun v w => SimpleGraph.ConnectedComponent.exact ?_⟩
    obtain ⟨x, hx, p, rfl⟩ := v.exists_of
    obtain ⟨y, hy, q, rfl⟩ := w.exists_of
    obtain ⟨η, hη⟩ := Path.Homotopic.Quotient.mk_surjective (p.symm.trans q)
    have h := apply_trans_eq_of_local comp hloc' trivial trivial p η fun _ => trivial
    rw [hη, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans] at h
    simp only [comp, dif_neg (show y ∉ C.surface from hy),
      dif_neg (show x ∉ C.surface from hx)] at h
    exact h.symm
  · have key : ∀ e, (C.graph x₀).IsBridge s(C.minus e, C.plus e) := fun e => by
      obtain ⟨f, hm, hp, hrest⟩ := C.exists_sideFunction hloc e
      refine SimpleGraph.isBridge_iff.2 fun hr => hm ?_
      have hf : ∀ {a b}, ((C.graph x₀).deleteEdges {s(C.minus e, C.plus e)}).Reachable a b →
          (f a ↔ f b) := by
        intro a b h
        obtain ⟨W⟩ := h
        induction W with
        | nil => rfl
        | @cons a c b hac _ ih =>
          refine Iff.trans ?_ ih
          rw [SimpleGraph.deleteEdges_adj] at hac
          rcases (C.graph_adj_iff hloc).1 hac.1 with ⟨e', rfl, rfl⟩ | ⟨e', rfl, rfl⟩
          · exact hrest e' fun h => hac.2 (by simp [h])
          · exact (hrest e' fun h => hac.2 (by simp [h, Sym2.eq_swap])).symm
      exact (hf hr).2 hp
    rcases (C.graph_adj_iff hloc).1 huv with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    exacts [key e, Sym2.eq_swap ▸ key e]

end Canon.TwoSidedCut

end
