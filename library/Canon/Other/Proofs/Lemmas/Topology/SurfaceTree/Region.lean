import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Cover
import Mathlib.Topology.TietzeExtension

/-!
# The closed region of a piece in a universal cover

A piece of the complement of a collared set, with the pieces of the set next to it, is closed in
the universal cover. Beyond each of these pieces of the set lies a closed branch; when continuous
maps into the pieces of the set extend from closed sets, the cover retracts onto the closed
region, so this is simply connected and has no more homotopy than the cover.

## Main definitions

* `Canon.TwoSidedCut.region`: the closed region of a piece.

## Main results

* `Canon.TwoSidedCut.mem_region_iff_of_mem_slab`: in a slab it is a closed half.
* `Canon.TwoSidedCut.exists_retraction_region`: the retraction.
-/

noncomputable section

open Set Topology Filter

namespace Canon

namespace TreeSplitting

variable {V : Type*} {T : SimpleGraph V}

/-- A vertex other than `r` lies beyond some neighbour of `r`. -/
theorem exists_adj_mem_half (hT : T.IsTree) {r v : V} (h : v ≠ r) :
    ∃ s, T.Adj r s ∧ v ∈ half T s r := by
  obtain ⟨q, hq⟩ := (hT.1.preconnected r v).exists_walk_length_eq_dist
  cases q with
  | nil => exact absurd rfl h
  | @cons _ s _ hrs q =>
    refine ⟨s, hrs, (TreePotential.onSide_iff_mem_half hT hrs.symm).1 ?_⟩
    have h1 := SimpleGraph.dist_le q
    have h2 := hT.1.dist_triangle (u := r) (v := s) (w := v)
    rw [SimpleGraph.Walk.length_cons] at hq
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hrs] at h2
    simp only [TreePotential.OnSide, SimpleGraph.dist_comm (u := v)]
    omega

/-- A vertex lies beyond at most one neighbour of `r`. -/
theorem eq_of_mem_half (hT : T.IsTree) {r s s' v : V} (hs : T.Adj r s) (hs' : T.Adj r s')
    (h : v ∈ half T s r) (h' : v ∈ half T s' r) : s = s' := by
  by_contra hne
  have o := (TreePotential.onSide_iff_mem_half hT hs.symm).2 h
  have o' := (TreePotential.onSide_iff_mem_half hT hs'.symm).2 h'
  have os : TreePotential.OnSide T r s s' :=
    TreePotential.onSide_of_adj hT hs hs' (by simp [Ne.symm hne, hs.ne])
      (TreePotential.onSide_self hs)
  have h1 := TreePotential.dist_eq_add hT hs.symm o os
  simp only [TreePotential.OnSide, SimpleGraph.dist_comm (u := s')] at o o' os
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hs'] at os
  omega

end TreeSplitting

namespace TwoSidedCut

open TreeSplitting

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M)
  (hp : IsUniversalCover p) (w₀ : W)

/-- The closed region of a piece of the complement: the piece and the pieces of the set at it. -/
def region (r : Piece (p w₀) C.surfaceᶜ) : Set W :=
  hp.pieceSet w₀ r ∪ {w | ∃ h : p w ∈ C.surface,
    C.minus (hp.pieceAt w₀ C.surface w h) = r ∨ C.plus (hp.pieceAt w₀ C.surface w h) = r}

/-- In the slab of a piece of the set the closed region is a closed half or empty. -/
theorem mem_region_iff_of_mem_slab {r : Piece (p w₀) C.surfaceᶜ} {e : Piece (p w₀) C.surface}
    {w : W} (hw : p w ∈ range C.collar) (he : C.edgeOver hp w₀ w hw = e) :
    w ∈ C.region hp w₀ r ↔
      C.height w hw ≤ 0 ∧ C.minus e = r ∨ 0 ≤ C.height w hw ∧ C.plus e = r := by
  by_cases hS : p w ∈ C.surface
  · have h0 := (C.height_eq_zero_iff hw).2 hS
    have he' : hp.pieceAt w₀ C.surface w hS = e := (C.edgeOver_of_mem hp w₀ hS).symm.trans he
    simp only [h0, le_refl, true_and]
    refine ⟨?_, fun h => .inr ⟨hS, he'.symm ▸ h⟩⟩
    rintro (⟨h, -⟩ | ⟨h, h'⟩)
    exacts [absurd hS h, he' ▸ h']
  · have hne : C.height w hw ≠ 0 := fun h => hS ((C.height_eq_zero_iff hw).1 h)
    have hmem : w ∈ C.region hp w₀ r ↔ hp.pieceAt w₀ C.surfaceᶜ w hS = r :=
      ⟨fun h => h.elim (fun ⟨_, h⟩ => h) fun ⟨h, _⟩ => absurd h hS, fun h => .inl ⟨hS, h⟩⟩
    rw [hmem]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [C.pieceAt_eq_side hp w₀ (neg_ne_zero.2 one_ne_zero) hw hS (by linarith), he]
      simp [h.le, not_le.2 h]
    · rw [C.pieceAt_eq_side hp w₀ one_ne_zero hw hS (by linarith), he]
      simp [h.le, not_le.2 h]

variable [LocallyPathConnectedSpace W] [T2Space M]

theorem isOpen_pieceSet_compl (r : Piece (p w₀) C.surfaceᶜ) : IsOpen (hp.pieceSet w₀ r) :=
  isOpen_iff_eventually.2 fun _ ⟨hw, h⟩ =>
    (hp.eventually_pieceAt_eq w₀ C.isCompact.isClosed.isOpen_compl hw).mono
      fun _ ⟨hz, hz'⟩ => ⟨hz, hz'.trans h⟩

theorem isClosed_region (r : Piece (p w₀) C.surfaceᶜ) : IsClosed (C.region hp w₀ r) := by
  refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun w hw => ?_)
  by_cases hS : p w ∈ C.surface
  · filter_upwards [(C.isOpen_slab hp w₀ _).mem_nhds
      ⟨C.surface_subset_range hS, C.edgeOver_of_mem hp w₀ hS⟩] with z ⟨hz, hze⟩ hzR
    exact hw (.inr ⟨hS, ((C.mem_region_iff_of_mem_slab hp w₀ hz hze).1 hzR).imp And.right
      And.right⟩)
  · filter_upwards [hp.eventually_pieceAt_eq w₀ C.isCompact.isClosed.isOpen_compl hS]
      with z ⟨hz, hze⟩ hzR
    rcases hzR with ⟨_, h⟩ | ⟨h, -⟩
    · exact hw (.inl ⟨hS, hze.symm.trans h⟩)
    · exact hz h

theorem isClosed_pieceSet (e : Piece (p w₀) C.surface) : IsClosed (hp.pieceSet w₀ e) := by
  refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun w hw => ?_)
  by_cases hS : p w ∈ C.surface
  · filter_upwards [(C.isOpen_slab hp w₀ _).mem_nhds
      ⟨C.surface_subset_range hS, C.edgeOver_of_mem hp w₀ hS⟩] with z ⟨hz, hze⟩ ⟨hzS, hz'⟩
    exact hw ⟨hS, hze.symm.trans ((C.edgeOver_of_mem hp w₀ hzS).trans hz')⟩
  · filter_upwards [(C.isCompact.isClosed.isOpen_compl.preimage hp.isCoveringMap.continuous
      ).mem_nhds hS] with z hz hz' using hz hz'.1

section Retraction

variable [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

open scoped Classical in
/-- The end of a piece of the set other than `r`. -/
private def otherEnd (r : Piece (p w₀) C.surfaceᶜ) (e : Piece (p w₀) C.surface) :
    Piece (p w₀) C.surfaceᶜ :=
  if C.minus e = r then C.plus e else C.minus e

open scoped Classical in
/-- The vertex off `r` of a point of the cover. -/
private def farVertex (r : Piece (p w₀) C.surfaceᶜ) (w : W) : Piece (p w₀) C.surfaceᶜ :=
  if h : p w ∈ C.surface then C.otherEnd w₀ r (hp.pieceAt w₀ C.surface w h)
  else hp.pieceAt w₀ C.surfaceᶜ w h

/-- What lies beyond a piece of the set at `r`. -/
private def branch (r : Piece (p w₀) C.surfaceᶜ) (e : Piece (p w₀) C.surface) : Set W :=
  {w | w ∉ hp.pieceSet w₀ r ∧
    C.farVertex hp w₀ r w ∈ half (C.graph (p w₀)) (C.otherEnd w₀ r e) r}

omit [LocallyPathConnectedSpace W] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] in
private theorem pieceSet_subset_branch {r : Piece (p w₀) C.surfaceᶜ}
    (e : Piece (p w₀) C.surface) : hp.pieceSet w₀ e ⊆ C.branch hp w₀ r e := fun w ⟨hS, hw⟩ =>
  ⟨fun h => h.1 hS, by rw [farVertex, dif_pos hS, hw]; exact self_mem_half _ _⟩

include hloc

omit [TopologicalSpace W] [LocallyPathConnectedSpace W] in
private theorem otherEnd_ne (r : Piece (p w₀) C.surfaceᶜ) (e : Piece (p w₀) C.surface) :
    C.otherEnd w₀ r e ≠ r := by
  rw [otherEnd]
  split_ifs with h
  · exact fun h' => C.minus_ne_plus_self hloc e (h.trans h'.symm)
  · exact h

omit [TopologicalSpace W] [LocallyPathConnectedSpace W] in
private theorem adj_otherEnd {r : Piece (p w₀) C.surfaceᶜ} {e : Piece (p w₀) C.surface}
    (he : C.minus e = r ∨ C.plus e = r) : (C.graph (p w₀)).Adj r (C.otherEnd w₀ r e) := by
  rw [otherEnd]
  split_ifs with h
  · exact h ▸ C.adj_ends hloc e
  · exact (he.resolve_left h) ▸ (C.adj_ends hloc e).symm

omit [TopologicalSpace W] [LocallyPathConnectedSpace W] in
private theorem eq_of_otherEnd_eq {r : Piece (p w₀) C.surfaceᶜ} {e e' : Piece (p w₀) C.surface}
    (he : C.minus e = r ∨ C.plus e = r) (he' : C.minus e' = r ∨ C.plus e' = r)
    (h : C.otherEnd w₀ r e = C.otherEnd w₀ r e') : e = e' := by
  rw [otherEnd, otherEnd] at h
  split_ifs at h with h1 h2 h3
  · exact C.ends_injective hloc (h1.trans h2.symm) h
  · exact (C.minus_ne_plus hloc e e' ⟨h1.trans (he'.resolve_left h2).symm, h⟩).elim
  · exact (C.minus_ne_plus hloc e' e ⟨h3.trans (he.resolve_left h1).symm, h.symm⟩).elim
  · exact C.ends_injective hloc h ((he.resolve_left h1).trans (he'.resolve_left h3).symm)

omit [LocallyPathConnectedSpace W] in
private theorem exists_mem_branch {r : Piece (p w₀) C.surfaceᶜ} {w : W}
    (hw : w ∉ hp.pieceSet w₀ r) :
    ∃ e, (C.minus e = r ∨ C.plus e = r) ∧ w ∈ C.branch hp w₀ r e := by
  have hne : C.farVertex hp w₀ r w ≠ r := by
    rw [farVertex]
    split_ifs with h
    · exact C.otherEnd_ne w₀ hloc r _
    · exact fun he => hw ⟨h, he⟩
  obtain ⟨s, hs, hv⟩ := exists_adj_mem_half (C.isTree_graph hloc) hne
  rcases (C.graph_adj_iff hloc).1 hs with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
  · exact ⟨e, .inl h1, hw, by rwa [otherEnd, if_pos h1, h2]⟩
  · refine ⟨e, .inr h2, hw, ?_⟩
    rwa [otherEnd, if_neg fun h => hs.ne (h.symm.trans h1), h1]

omit [LocallyPathConnectedSpace W] in
private theorem eq_of_mem_branch {r : Piece (p w₀) C.surfaceᶜ} {e e' : Piece (p w₀) C.surface}
    (he : C.minus e = r ∨ C.plus e = r) (he' : C.minus e' = r ∨ C.plus e' = r) {w : W}
    (h : w ∈ C.branch hp w₀ r e) (h' : w ∈ C.branch hp w₀ r e') : e = e' :=
  C.eq_of_otherEnd_eq w₀ hloc he he' (eq_of_mem_half (C.isTree_graph hloc)
    (C.adj_otherEnd w₀ hloc he) (C.adj_otherEnd w₀ hloc he') h.2 h'.2)

omit [LocallyPathConnectedSpace W] in
private theorem branch_inter_region {r : Piece (p w₀) C.surfaceᶜ} {e : Piece (p w₀) C.surface}
    (he : C.minus e = r ∨ C.plus e = r) {w : W} (hw : w ∈ C.branch hp w₀ r e)
    (hR : w ∈ C.region hp w₀ r) : w ∈ hp.pieceSet w₀ e := by
  obtain ⟨hS, hinc⟩ := hR.resolve_left hw.1
  have hv := hw.2
  rw [farVertex, dif_pos hS] at hv
  exact ⟨hS, C.eq_of_otherEnd_eq w₀ hloc hinc he (eq_of_mem_half (C.isTree_graph hloc)
    (C.adj_otherEnd w₀ hloc hinc) (C.adj_otherEnd w₀ hloc he) (self_mem_half _ _) hv)⟩

/-- Near a point off the piece `r` the branch does not change, but for that piece. -/
private theorem eventually_mem_branch_iff {r : Piece (p w₀) C.surfaceᶜ}
    {e : Piece (p w₀) C.surface} {w : W} (hw : w ∉ hp.pieceSet w₀ r) :
    ∀ᶠ z in 𝓝 w, z ∈ hp.pieceSet w₀ r ∨
      (z ∈ C.branch hp w₀ r e ↔ w ∈ C.branch hp w₀ r e) := by
  suffices key : ∀ᶠ z in 𝓝 w, z ∈ hp.pieceSet w₀ r ∨
      (C.farVertex hp w₀ r z ∈ half (C.graph (p w₀)) (C.otherEnd w₀ r e) r ↔
        C.farVertex hp w₀ r w ∈ half (C.graph (p w₀)) (C.otherEnd w₀ r e) r) by
    filter_upwards [key] with z hz
    by_cases hzr : z ∈ hp.pieceSet w₀ r
    · exact .inl hzr
    · exact .inr ⟨fun h => ⟨hw, (hz.resolve_left hzr).1 h.2⟩,
        fun h => ⟨hzr, (hz.resolve_left hzr).2 h.2⟩⟩
  by_cases hS : p w ∈ C.surface
  · filter_upwards [(C.isOpen_slab hp w₀ _).mem_nhds
      ⟨C.surface_subset_range hS, C.edgeOver_of_mem hp w₀ hS⟩] with z ⟨hz, hze⟩
    rw [show C.farVertex hp w₀ r w = C.otherEnd w₀ r (hp.pieceAt w₀ C.surface w hS) from
      dif_pos hS]
    set e' := hp.pieceAt w₀ C.surface w hS
    by_cases hzS : p z ∈ C.surface
    · right
      rw [show C.farVertex hp w₀ r z = C.otherEnd w₀ r (hp.pieceAt w₀ C.surface z hzS) from
        dif_pos hzS, ← C.edgeOver_of_mem hp w₀ hzS, hze]
    by_cases hzr : z ∈ hp.pieceSet w₀ r
    · exact .inl hzr
    right
    have hfar : C.farVertex hp w₀ r z = hp.pieceAt w₀ C.surfaceᶜ z hzS := dif_neg hzS
    have hne : hp.pieceAt w₀ C.surfaceᶜ z hzS ≠ r := fun h => hzr ⟨hzS, h⟩
    have hends : hp.pieceAt w₀ C.surfaceᶜ z hzS = C.minus e' ∨
        hp.pieceAt w₀ C.surfaceᶜ z hzS = C.plus e' := by
      rcases lt_or_gt_of_ne (fun h => hzS ((C.height_eq_zero_iff hz).1 h)) with h | h
      · exact .inl (hze ▸
          C.pieceAt_eq_side hp w₀ (neg_ne_zero.2 one_ne_zero) hz hzS (by linarith))
      · exact .inr (hze ▸ C.pieceAt_eq_side hp w₀ one_ne_zero hz hzS (by linarith))
    rw [hfar]
    by_cases h1 : C.minus e' = r
    · rw [show C.otherEnd w₀ r e' = C.plus e' from if_pos h1,
        hends.resolve_left fun h => hne (h.trans h1)]
    · rw [show C.otherEnd w₀ r e' = C.minus e' from if_neg h1]
      by_cases h2 : C.plus e' = r
      · rw [hends.resolve_right fun h => hne (h.trans h2)]
      rcases hends with h | h <;> rw [h]
      have hne' : ∀ {u v}, u ≠ r → v ≠ r →
          s(u, v) ≠ s(C.otherEnd w₀ r e, r) := fun hu hv h' =>
        (Sym2.eq_iff.1 h').elim (fun h' => hv h'.2) fun h' => hu h'.1
      exact ⟨fun hh => half_step hh (C.adj_ends hloc e').symm (hne' h2 h1),
        fun hh => half_step hh (C.adj_ends hloc e') (hne' h1 h2)⟩
  · filter_upwards [hp.eventually_pieceAt_eq w₀ C.isCompact.isClosed.isOpen_compl hS]
      with z ⟨hz, hze⟩
    right
    rw [farVertex, farVertex, dif_neg hS, dif_neg (show p z ∉ C.surface from hz), hze]

private theorem isClosed_branch {r : Piece (p w₀) C.surfaceᶜ} {e : Piece (p w₀) C.surface} :
    IsClosed (C.branch hp w₀ r e) := by
  refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun w hw => ?_)
  by_cases hwr : w ∈ hp.pieceSet w₀ r
  · exact Filter.mem_of_superset ((C.isOpen_pieceSet_compl hp w₀ r).mem_nhds hwr)
      fun z hz hzB => hzB.1 hz
  · exact (C.eventually_mem_branch_iff hp w₀ hloc hwr).mono fun z hz hzB =>
      hz.elim hzB.1 fun h => hw (h.1 hzB)

/-- When maps into the pieces of the set at `r` extend from closed sets, the universal cover
retracts onto the closed region of `r`. -/
theorem exists_retraction_region [NormalSpace W] (r : Piece (p w₀) C.surfaceᶜ)
    (hext : ∀ e, C.minus e = r ∨ C.plus e = r →
      TietzeExtension.{u} (hp.pieceSet w₀ e)) :
    ∃ ρ : C(W, C.region hp w₀ r), ∀ w, ∀ hw : w ∈ C.region hp w₀ r, ρ w = ⟨w, hw⟩ := by
  classical
  -- on each branch a map onto the piece of the set, the identity on it
  have hg : ∀ e, C.minus e = r ∨ C.plus e = r → ∃ g : W → W, ContinuousOn g (C.branch hp w₀ r e) ∧
      (∀ z ∈ hp.pieceSet w₀ e, g z = z) ∧
      ∀ z ∈ C.branch hp w₀ r e, g z ∈ hp.pieceSet w₀ e := fun e he => by
    have := hext e he
    have hB := C.isClosed_branch hp w₀ hloc (r := r) (e := e)
    have : NormalSpace (C.branch hp w₀ r e) := hB.isClosedEmbedding_subtypeVal.normalSpace
    let s : Set (C.branch hp w₀ r e) := Subtype.val ⁻¹' hp.pieceSet w₀ e
    obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (s := s)
      ((C.isClosed_pieceSet hp w₀ e).preimage continuous_subtype_val)
      ⟨fun z => (⟨z.1.1, z.2⟩ : hp.pieceSet w₀ e), by fun_prop⟩
    refine ⟨fun z => if h : z ∈ C.branch hp w₀ r e then (G ⟨z, h⟩ : W) else z, ?_, fun z hz => ?_,
      fun z hz => by simp only [dif_pos hz]; exact (G _).2⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp G.continuous).congr fun z => ?_
      simp [domRestrict_apply, z.2]
    · simp only [dif_pos (C.pieceSet_subset_branch hp w₀ e hz)]
      have h := DFunLike.congr_fun hG ⟨⟨z, C.pieceSet_subset_branch hp w₀ e hz⟩, hz⟩
      exact congrArg Subtype.val h
  choose g hgc hgid hgmem using hg
  choose edge hedge hmem using fun (w : W) (hw : w ∉ hp.pieceSet w₀ r) =>
    C.exists_mem_branch hp w₀ hloc hw
  let ρ : W → W := fun w => if h : w ∈ C.region hp w₀ r then w else
    g (edge w fun h' => h (.inl h')) (hedge w fun h' => h (.inl h')) w
  have hρ : ∀ w, ρ w ∈ C.region hp w₀ r := fun w => by
    by_cases h : w ∈ C.region hp w₀ r
    · simp only [ρ, dif_pos h]; exact h
    · simp only [ρ, dif_neg h]
      obtain ⟨hS, he⟩ := hgmem _ _ _ (hmem w fun h' => h (.inl h'))
      exact .inr ⟨hS, by rw [he]; exact hedge w _⟩
  refine ⟨⟨fun w => ⟨ρ w, hρ w⟩, ?_⟩, fun w hw => Subtype.ext (dif_pos hw)⟩
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun w => ?_) _
  by_cases hwr : w ∈ hp.pieceSet w₀ r
  · refine continuousAt_id.congr (eventuallyEq_of_mem
      ((C.isOpen_pieceSet_compl hp w₀ r).mem_nhds hwr) fun z hz => ?_)
    simp [ρ, show z ∈ C.region hp w₀ r from .inl hz]
  set e := edge w hwr
  have hB : ∀ z ∈ C.branch hp w₀ r e, ρ z = g e (hedge w hwr) z := fun z hz => by
    by_cases hzR : z ∈ C.region hp w₀ r
    · simp only [ρ, dif_pos hzR]
      exact (hgid _ _ z (C.branch_inter_region hp w₀ hloc (hedge w hwr) hz hzR)).symm
    · simp only [ρ, dif_neg hzR]
      have hee := C.eq_of_mem_branch hp w₀ hloc (hedge z fun h' => hzR (.inl h')) (hedge w hwr)
        (hmem z fun h' => hzR (.inl h')) hz
      congr 1
  have hR : ContinuousOn ρ (C.region hp w₀ r) := continuousOn_id.congr fun z hz => dif_pos hz
  refine (hR.union_of_isClosed ((hgc e (hedge w hwr)).congr hB) (C.isClosed_region hp w₀ r)
    (C.isClosed_branch hp w₀ hloc)).continuousAt ?_
  filter_upwards [C.eventually_mem_branch_iff hp w₀ hloc hwr] with z hz
  exact hz.imp .inl fun h => h.2 (hmem w hwr)

end Retraction

end TwoSidedCut

end Canon

end
