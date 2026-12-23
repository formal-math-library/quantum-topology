import Canon.Other.Proofs.Lemmas.Topology.LiftedRegions
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# The labels of the tree of a collared set

The labellings of a collared set and of its complement by the edges and vertices of its tree have
sides, and classes with one unordered edge differ by a path in the set. On the collar the two
ends of the edge label the two sides.

## Main definitions

* `Canon.TwoSidedCut.endLabelling`: one end of the edge, a labelling of the collar.

## Main results

* `Canon.TwoSidedCut.hasSides`
* `Canon.TwoSidedCut.exists_path_of_ends_eq`
* `Canon.TwoSidedCut.exists_ends_eq_of_adj`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] (C : TwoSidedCut M) {x₀ : M}

variable (x₀) in
/-- The end on the side of `a` of the edge of a point of the collar. -/
def endLabelling {a : ℝ} (ha : a ≠ 0) :
    Labelling (fun (g : FundamentalGroup M x₀) (v : Piece x₀ C.surfaceᶜ) => g • v)
      (range C.collar) where
  toFun x hx p := C.side ha (C.collarLabelling.toFun x hx p)
  map_loop x hx g p := by rw [C.collarLabelling.map_loop, C.smul_side]
  map_path x y hx hy p η hη := by rw [C.collarLabelling.map_path x y hx hy p η hη]

theorem endLabelling_apply {a : ℝ} (ha : a ≠ 0) {x : M} (hx : x ∈ range C.collar)
    (p : Quotient x₀ x) :
    (C.endLabelling x₀ ha).toFun x hx p = C.side ha (C.collarLabelling.toFun x hx p) :=
  rfl

/-- On its side of the set an end is the vertex. -/
theorem endLabelling_eq_of {a : ℝ} (ha : a ≠ 0) {x : M} (hx : x ∈ range C.collar)
    (hxS : x ∈ C.surfaceᶜ) (h : 0 < a * (C.coord ⟨x, hx⟩).2) (p : Quotient x₀ x) :
    (C.endLabelling x₀ ha).toFun x hx p = Piece.of hxS p := by
  obtain ⟨⟨s, t⟩, rfl⟩ := hx
  have hco : C.coord ⟨C.collar (s, t), (mem_range_self (s, t))⟩ = (s, t) :=
    C.isOpenEmbedding.injective (C.collar_coord _)
  rw [hco] at h
  show C.side ha (C.collarLabelling.toFun _ (mem_range_self (s, t)) p) = _
  rw [C.collarLabelling_collar, C.side_edgeAt ha (right_ne_zero_of_mul h.ne') h]

theorem locallyPathConnectedSpace_surface [LocallyPathConnectedSpace M] :
    LocallyPathConnectedSpace C.surface := by
  have : LocallyPathConnectedSpace (C.surface × ℝ) :=
    C.isOpenEmbedding.locallyPathConnectedSpace
  exact (isOpenMap_fst.isQuotientMap continuous_fst fun s => ⟨(s, (0 : ℝ)), rfl⟩
    ).locallyPathConnectedSpace

/-- The labellings by the tree have sides: the negative end is on the negative side. -/
theorem hasSides [LocallyPathConnectedSpace M]
    (hsc : ∀ x : M, ∃ U, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U) :
    (Piece.labelling x₀ C.surfaceᶜ).HasSides (C.endsLabelling x₀) := by
  intro x hx
  have := C.locallyPathConnectedSpace_surface
  obtain ⟨U, hU, hxU, hUs⟩ := hsc x
  have hx0 : C.collar (⟨x, hx⟩, 0) = x := C.collar_zero _
  have hmem : C.collar ⁻¹' U ∈ 𝓝 ((⟨x, hx⟩, 0) : C.surface × ℝ) :=
    C.isOpenEmbedding.continuous.continuousAt (hU.mem_nhds (hx0.symm ▸ hxU))
  rw [nhds_prod_eq] at hmem
  obtain ⟨N₀, hN₀, J, hJ, hsub⟩ := Filter.mem_prod_iff.1 hmem
  obtain ⟨N, ⟨hN, hxN, hNc⟩, hNN⟩ := (isOpen_isPathConnected_basis _).mem_iff.1 hN₀
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.1 hJ
  set O := C.collar '' (N ×ˢ Ioo (-ε) ε) with hO
  have hOU : O ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsub ⟨hNN hz.1, hεJ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hz.2)⟩
  have hOR : O ⊆ range C.collar := image_subset_range _ _
  have hpc : ∀ {J : Set ℝ}, Convex ℝ J → J.Nonempty → IsPathConnected (C.collar '' (N ×ˢ J)) :=
    fun hJ hne => (hNc.prod (hJ.isPathConnected hne)).image C.isOpenEmbedding.continuous
  refine ⟨O, C.isOpenEmbedding.isOpenMap _ (hN.prod isOpen_Ioo),
    ⟨(⟨x, hx⟩, 0), ⟨hxN, by constructor <;> linarith⟩, hx0⟩,
    hpc (convex_Ioo _ _) ⟨0, by constructor <;> linarith⟩, fun a b η η' hη hη' => ?_,
    fun y hy => ?_, C.collar '' (N ×ˢ Ioo (-ε) 0), C.collar '' (N ×ˢ Ioo 0 ε), ?_, ?_, ?_⟩
  · have := hUs.simplyConnectedSpace
    let lift : Path a b → ∀ h : a ∈ U ∧ b ∈ U, ∀ ζ : Path a b, (∀ t, ζ t ∈ U) →
        Path (⟨a, h.1⟩ : U) ⟨b, h.2⟩ := fun _ h ζ hζ =>
      ⟨⟨fun t => ⟨ζ t, hζ t⟩, ζ.continuous.subtype_mk _⟩, Subtype.ext ζ.source,
        Subtype.ext ζ.target⟩
    have hab : a ∈ U ∧ b ∈ U := ⟨η.source ▸ hOU (hη 0), η.target ▸ hOU (hη 1)⟩
    exact (SimplyConnectedSpace.paths_homotopic (lift η hab η fun t => hOU (hη t))
      (lift η hab η' fun t => hOU (hη' t))).map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))
  · obtain ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, hyS⟩ := hy
    obtain rfl := C.collar_mem_surface_iff.1 hyS
    rw [C.collar_zero]
    obtain ⟨η, hη⟩ := hNc.joinedIn ⟨x, hx⟩ hxN s hs
    refine ⟨η.map continuous_subtype_val, fun u => ⟨⟨(η u, 0), ⟨hη u, ?_⟩, C.collar_zero _⟩,
      (η u).2⟩⟩
    exact ht
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | h | h
    · exact .inl (.inr ⟨_, ⟨hs, ht.1, h⟩, rfl⟩)
    · exact .inl (.inl (C.collar_mem_surface_iff.2 h))
    · exact .inr ⟨_, ⟨hs, h, ht.2⟩, rfl⟩
  all_goals refine ⟨hpc (convex_Ioo _ _) (nonempty_Ioo.2 (by linarith)), ?_, ?_, ?_⟩
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨⟨_, ⟨hs, ht.1, ht.2.trans hε⟩, rfl⟩, fun h => ht.2.ne (C.collar_mem_surface_iff.1 h)⟩
  · suffices C.collar (⟨x, hx⟩, 0) ∈ closure (C.collar '' _) by rwa [hx0] at this
    refine image_closure_subset_closure_image C.isOpenEmbedding.continuous ⟨_, ?_, rfl⟩
    rw [closure_prod_eq, closure_Ioo (by linarith : -ε ≠ 0)]
    exact ⟨subset_closure hxN, by linarith, le_rfl⟩
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hy η hη q
    have h := C.endLabelling_eq_of (neg_ne_zero.2 (one_ne_zero (α := ℝ))) (mem_range_self (s, t))
      hy (by
      rw [C.isOpenEmbedding.injective (C.collar_coord ⟨_, (mem_range_self (s, t))⟩)]
      linarith [ht.2]) (q.trans (qmk η))
    rw [endLabelling_apply, C.collarLabelling.map_path x _ (C.surface_subset_range hx) _ q η
      fun u => hOR (hη u)] at h
    refine h.symm.trans ?_
    show C.minus (C.edgeAt _) = C.minus (Piece.of hx q)
    rw [C.edgeAt_of_mem (C.isOpenEmbedding.injective
      ((C.collar_coord ⟨x, _⟩).trans hx0.symm))]
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨⟨_, ⟨hs, (neg_lt_zero.2 hε).trans ht.1, ht.2⟩, rfl⟩,
      fun h => ht.1.ne' (C.collar_mem_surface_iff.1 h)⟩
  · suffices C.collar (⟨x, hx⟩, 0) ∈ closure (C.collar '' _) by rwa [hx0] at this
    refine image_closure_subset_closure_image C.isOpenEmbedding.continuous ⟨_, ?_, rfl⟩
    rw [closure_prod_eq, closure_Ioo hε.ne]
    exact ⟨subset_closure hxN, le_rfl, hε.le⟩
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ hy η hη q
    have h := C.endLabelling_eq_of (one_ne_zero (α := ℝ)) (mem_range_self (s, t)) hy (by
      rw [C.isOpenEmbedding.injective (C.collar_coord ⟨_, (mem_range_self (s, t))⟩)]
      linarith [ht.1]) (q.trans (qmk η))
    rw [endLabelling_apply, C.collarLabelling.map_path x _ (C.surface_subset_range hx) _ q η
      fun u => hOR (hη u)] at h
    refine h.symm.trans ?_
    show C.plus (C.edgeAt _) = C.plus (Piece.of hx q)
    rw [C.edgeAt_of_mem (C.isOpenEmbedding.injective
      ((C.collar_coord ⟨x, _⟩).trans hx0.symm))]

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- Classes with one unordered edge differ by a path in the set. -/
theorem exists_path_of_ends_eq
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    (x : M) (hx : x ∈ C.surface) (q : Quotient x₀ x) (y : M) (hy : y ∈ C.surface)
    (q' : Quotient x₀ y)
    (h : s(((C.endsLabelling x₀).toFun y hy q').1, ((C.endsLabelling x₀).toFun y hy q').2) =
      s(((C.endsLabelling x₀).toFun x hx q).1, ((C.endsLabelling x₀).toFun x hx q).2)) :
    ∃ η : Path x y, (∀ t, η t ∈ C.surface) ∧ q' = q.trans (qmk η) := by
  rw [endsLabelling_apply, endsLabelling_apply] at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Piece.of_eq_of_iff.1 (C.ends_injective hloc h1 h2).symm
  · exact (C.minus_ne_plus hloc (Piece.of hy q') (Piece.of hx q) ⟨h1, h2⟩).elim

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- Every edge of the tree is the unordered label of some class of the set. -/
theorem exists_ends_eq_of_adj {u v : Piece x₀ C.surfaceᶜ} (h : (C.graph x₀).Adj u v) :
    ∃ (y : M) (hy : y ∈ C.surface) (q : Quotient x₀ y),
      s(((C.endsLabelling x₀).toFun y hy q).1, ((C.endsLabelling x₀).toFun y hy q).2) =
        s(u, v) := by
  rw [graph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;> obtain ⟨y, hy, q, rfl⟩ := e.exists_of <;>
    exact ⟨y, hy, q, by simp [endsLabelling_apply, Sym2.eq_swap]⟩

end Canon.TwoSidedCut

end
