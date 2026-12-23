import Canon.Topology.CWComplex.Classical.SurfaceSkeleton
import Mathlib.Analysis.Normed.Module.RCLike.Real

open Set Metric Topology Topology.CWComplex
open scoped Manifold

noncomputable section

namespace Topology.CWComplex.Sanity

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]

/-- Open edges avoid the vertices. -/
theorem openCell_one_disjoint_vertices (e : cell C 1) : Disjoint (openCell 1 e) (vertices C) := by
  unfold vertices
  rw [disjoint_iUnion_right]
  intro v
  rw [RelCWComplex.closedCell_zero_eq_singleton, ← RelCWComplex.openCell_zero_eq_singleton]
  exact RelCWComplex.disjoint_openCell_of_ne (by simp)

/-- A loop edge at `v` contributes two to the valency of `v`: a vertex carrying a loop has valency
greater than `1`. Catches counting incident edges rather than half-edges. Catalogue:
qt-def-vertex-degree. -/
theorem one_lt_valency_of_cellFrontier_eq {v : cell C 0} {e : cell C 1}
    (h : cellFrontier 1 e = {map 0 v ![]}) : 1 < valency v := by
  have hend : ∀ s ∈ ({-1, 1} : Set (Fin 1 → ℝ)), map 1 e s = map 0 v ![] := fun s hs ↦ by
    have : map 1 e s ∈ cellFrontier 1 e := by
      rw [RelCWComplex.cellFrontier_one_eq]
      exact mem_image_of_mem _ hs
    rw [h] at this
    exact this
  have hs : ∀ b : Bool, (OrientedEdge.src ((e, b) : OrientedEdge C) : X) = map 0 v ![] := by
    intro b
    cases b
    · exact hend 1 (by simp)
    · exact hend (-1) (by simp)
  rw [valency, ENat.one_lt_card_iff_nontrivial]
  exact ⟨⟨⟨(e, true), hs true⟩, ⟨(e, false), hs false⟩, fun h' ↦ by
    simpa using congrArg (fun ε ↦ ε.1.2) h'⟩⟩

/-- The handshake identity: in a finite graph the valencies add up to twice the number of edges.
Catches counting loops once, or counting only one end of each edge. Catalogue:
qt-def-vertex-degree. -/
theorem sum_valency [Fintype (cell C 0)] [Fintype (cell C 1)] :
    ∑ v : cell C 0, valency v = 2 * (Fintype.card (cell C 1) : ℕ∞) := by
  classical
  have hex : ∀ ε : OrientedEdge C, ∃ v : cell C 0, (ε.src : X) = map 0 v ![] := fun ε ↦ by
    have h := ε.src.2
    unfold vertices at h
    obtain ⟨v, hv⟩ := mem_iUnion.1 h
    rw [RelCWComplex.closedCell_zero_eq_singleton] at hv
    exact ⟨v, hv⟩
  let f : OrientedEdge C → cell C 0 := fun ε ↦ (hex ε).choose
  have hf : ∀ ε v, (ε.src : X) = map 0 v ![] ↔ f ε = v := fun ε v ↦ by
    constructor
    · intro h
      exact RelCWComplex.injective_map_zero C ((hex ε).choose_spec.symm.trans h)
    · rintro rfl
      exact (hex ε).choose_spec
  have hv : ∀ v, valency v = (Fintype.card {ε : OrientedEdge C // f ε = v} : ℕ∞) := fun v ↦ by
    rw [valency, ← ENat.card_eq_coe_fintype_card]
    exact ENat.card_congr (Equiv.subtypeEquivRight fun ε ↦ hf ε v)
  have hsum : ∑ v, Fintype.card {ε : OrientedEdge C // f ε = v} =
      Fintype.card (OrientedEdge C) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simp_rw [hv]
  rw [← Nat.cast_sum, hsum, Fintype.card_prod, Fintype.card_bool]
  push_cast
  ring

end Topology.CWComplex.Sanity

namespace HQFT.Cobordism.Sanity

open HQFT.Cobordism HQFT.Cobordism.Skeleton Topology.CWComplex.Sanity

universe u

variable {W : Cobordism.{u} 1}

/-- The boundary of `W` is its manifold boundary. Catches a boundary omitting one of the two bases.
Catalogue: qt-def-skeleton-of-a-surface-with-based-boundary. -/
theorem boundary_eq_modelBoundary : W.boundary = (𝓡∂ 2).boundary W.W :=
  W.range_union

/-- The base points of `∂W` are Turaev's base points of the X-cobordism, for every X-structure.
Catches base points taken on one base only. Catalogue:
qt-def-skeleton-of-a-surface-with-based-boundary. -/
theorem boundaryBasepoints_eq {Y : Type*} [TopologicalSpace Y] {y : Y} (V : XCobordism.{u} Y y 1) :
    V.toCobordism.boundaryBasepoints = V.basepoints :=
  rfl

/-- A nonempty closed surface has no empty skeleton: some component of its complement would be the
whole compact surface, neither an open disc nor a half-open disc. Catches dropping or weakening the
condition on the components of `W \ Γ`. Catalogue:
qt-def-skeleton-of-a-surface-with-based-boundary. -/
theorem Skeleton.carrier_nonempty [Nonempty W.W] (hW : W.boundary = ∅) (Γ : W.Skeleton) :
    Γ.carrier.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  obtain ⟨x⟩ := ‹Nonempty W.W›
  have hx : x ∉ Γ.carrier := by rw [hne]; exact notMem_empty x
  rcases Γ.component x hx with ⟨-, ⟨φ⟩⟩ | ⟨φ, hφ⟩
  · have hU : IsCompact (connectedComponentIn Γ.carrierᶜ x) := by
      rw [hne, compl_empty, connectedComponentIn_univ]
      exact isClosed_connectedComponent.isCompact
    have : CompactSpace (connectedComponentIn Γ.carrierᶜ x) := isCompact_iff_compactSpace.1 hU
    have hB : IsCompact (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isCompact_iff_compactSpace.2 φ.compactSpace
    have hcl := hB.isClosed.closure_eq
    rw [closure_ball _ one_ne_zero] at hcl
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp
    rw [hcl] at hmem
    simp at hmem
  · have hq : ((0 : ℝ), (1 / 2 : ℝ)) ∈ (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
      simp only [mem_prod, mem_Ico, mem_Ioo]
      norm_num
    have := (hφ (φ.symm ⟨_, hq⟩)).2 (by simp)
    rw [hW] at this
    exact this

/-- A point of `∂W` off the skeleton lies in a half-open disc component, on its edge `0 × (0, 1)`.
Catches open-disc components allowed to meet `∂W`. Catalogue:
qt-def-skeleton-of-a-surface-with-based-boundary. -/
theorem Skeleton.exists_halfDisc (Γ : W.Skeleton) {x : W.W} (hx : x ∉ Γ.carrier)
    (hb : x ∈ W.boundary) :
    ∃ h : connectedComponentIn Γ.carrierᶜ x ≃ₜ (Ico (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)),
      (h ⟨x, mem_connectedComponentIn hx⟩ : ℝ × ℝ).1 = 0 := by
  rcases Γ.component x hx with ⟨hd, -⟩ | ⟨h, hh⟩
  · exact absurd hb (Set.disjoint_left.1 hd (mem_connectedComponentIn hx))
  · exact ⟨h, (hh _).1 hb⟩

/-- A vertex of a skeleton is a foot exactly when it lies on `∂W`. Catches a foot notion forgetting
`∂W` (any 1-valent vertex). Catalogue: qt-def-foot-and-leg-of-a-skeleton. -/
theorem Skeleton.isFoot_iff (Γ : W.Skeleton) (v : cell Γ.carrier 0) :
    Γ.IsFoot v ↔ map 0 v ![] ∈ W.boundary := by
  refine ⟨And.left, fun hv ↦ ⟨hv, ?_⟩⟩
  have hmem : map 0 v ![] ∈ Γ.carrier :=
    closedCell_subset_complex 0 v (by rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl)
  obtain ⟨w, hw, hw1⟩ := Γ.boundary_vertex _ hmem hv
  obtain rfl := RelCWComplex.injective_map_zero _ hw
  exact hw1

/-- The only vertices on a leg are on `∂W`. Catches a leg taken as the closed edge. Catalogue:
qt-def-foot-and-leg-of-a-skeleton. -/
theorem Skeleton.leg_inter_vertices_subset (Γ : W.Skeleton) (e : cell Γ.carrier 1) :
    Γ.leg e ∩ vertices Γ.carrier ⊆ W.boundary := by
  rintro x ⟨hx | hx, hv⟩
  · exact absurd hv (Set.disjoint_left.1 (openCell_one_disjoint_vertices e) hx)
  · exact hx.2

/-- A leg lies in the skeleton. Catches a leg reaching beyond its edge. Catalogue:
qt-def-foot-and-leg-of-a-skeleton. -/
theorem Skeleton.leg_subset (Γ : W.Skeleton) (e : cell Γ.carrier 1) : Γ.leg e ⊆ Γ.carrier :=
  union_subset (openCell_subset_complex 1 e)
    (inter_subset_left.trans (cellFrontier_subset_complex 1 e))

/-- An edge that is a leg has an endpoint on `∂W`. Catches a leg notion not requiring the foot to
be an endpoint of the edge. Catalogue: qt-def-foot-and-leg-of-a-skeleton. -/
theorem Skeleton.IsLeg.nonempty (Γ : W.Skeleton) {e : cell Γ.carrier 1} (h : Γ.IsLeg e) :
    (cellFrontier 1 e ∩ W.boundary).Nonempty := by
  obtain ⟨v, hv, hve⟩ := h
  exact ⟨_, hve, hv.1⟩

/-- A trivalent skeleton has a vertex of valency `3`. Catches dropping the existence of an interior
vertex away from the legs (an arc between two feet would be trivalent). Catalogue:
qt-def-trivalent-skeleton. -/
theorem Skeleton.IsTrivalent.exists_valency_eq_three {Γ : W.Skeleton} (h : Γ.IsTrivalent) :
    ∃ v : cell Γ.carrier 0, valency v = 3 := by
  obtain ⟨v, hv, -⟩ := h.exists_interior
  exact ⟨v, h.valency_eq v hv⟩

/-- Every vertex of a trivalent skeleton has valency `1` (the feet) or `3`. Catches a trivalence
condition on all vertices or on no vertex. Catalogue: qt-def-trivalent-skeleton. -/
theorem Skeleton.IsTrivalent.valency_eq_one_or_three {Γ : W.Skeleton} (h : Γ.IsTrivalent)
    (v : cell Γ.carrier 0) : valency v = 1 ∨ valency v = 3 := by
  by_cases hv : map 0 v ![] ∈ W.boundary
  · left
    have hmem : map 0 v ![] ∈ Γ.carrier :=
      closedCell_subset_complex 0 v (by rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl)
    obtain ⟨w, hw, hw1⟩ := Γ.boundary_vertex _ hmem hv
    obtain rfl := RelCWComplex.injective_map_zero _ hw
    exact hw1
  · exact Or.inr (h.valency_eq v hv)

/-- The biangular move adds exactly two vertices (Turaev). Catches a move that keeps the vertex set
or reuses an old vertex. Catalogue: qt-def-biangular-bigon-move-on-a-skeleton. -/
theorem Skeleton.IsBigonMove.encard_vertices {Γ Γ' : W.Skeleton} (h : Γ.IsBigonMove Γ') :
    (vertices Γ'.carrier).encard = (vertices Γ.carrier).encard + 2 := by
  obtain ⟨φ, ⟨hφ, -, ⟨e, he⟩, -⟩, -, hV⟩ := h
  have hseg : ∀ r ∈ Icc (-1 : ℝ) 1, φ r ∉ vertices Γ.carrier := fun r hr hv ↦
    Set.disjoint_left.1 (openCell_one_disjoint_vertices e) (he ⟨r, ⟨r, hr, rfl⟩, rfl⟩) hv
  have h1 : φ 1 ∉ insert (φ (-1)) (vertices Γ.carrier) := by
    rintro (h | h)
    · have := congrArg Complex.re (hφ.injective h)
      norm_num at this
    · exact hseg 1 (by norm_num) (by simpa using h)
  have h2 : φ (-1) ∉ vertices Γ.carrier := by simpa using hseg (-1) (by norm_num)
  rw [hV, encard_insert_of_notMem h1, encard_insert_of_notMem h2, add_assoc]
  rfl

/-- The biangular move creates a new point of the skeleton (on the bigon), off the old skeleton.
Catches an edge chart not required to meet `Γ` only in the diameter. Catalogue:
qt-def-biangular-bigon-move-on-a-skeleton. -/
theorem Skeleton.IsBigonMove.exists_new {Γ Γ' : W.Skeleton} (h : Γ.IsBigonMove Γ') :
    ∃ x ∈ Γ'.carrier, x ∉ Γ.carrier := by
  obtain ⟨φ, ⟨hφ, -, -, hΓ⟩, hC, -⟩ := h
  refine ⟨φ Complex.I, by rw [hC]; exact Or.inr ⟨_, by simp, rfl⟩, fun hI ↦ ?_⟩
  have hmem : φ Complex.I ∈ Γ.carrier ∩ φ '' closedBall 0 1 := ⟨hI, _, by simp, rfl⟩
  rw [hΓ] at hmem
  obtain ⟨_, ⟨r, -, rfl⟩, hr⟩ := hmem
  have := congrArg Complex.im (hφ.injective hr)
  simp at this

/-- The contraction move removes exactly one vertex (Turaev). Catches contracting a loop (no vertex
is lost) or a map that is not injective off the edge. Catalogue:
qt-def-contraction-move-on-a-skeleton. -/
theorem Skeleton.IsContractionMove.encard_vertices {Γ Γ' : W.Skeleton}
    (h : Γ.IsContractionMove Γ') :
    (vertices Γ'.carrier).encard + 1 = (vertices Γ.carrier).encard := by
  obtain ⟨e, φ, f, p, hnt, -, -, -, -, -, -, hp, hinj, hpn, -, hV⟩ := h
  have hVE : vertices Γ.carrier ∩ closedCell 1 e = cellFrontier 1 e := by
    apply subset_antisymm
    · rintro x ⟨hv, hx⟩
      rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell] at hx
      rcases hx with hx | hx
      · exact hx
      · exact absurd hv (Set.disjoint_left.1 (openCell_one_disjoint_vertices e) hx)
    · intro x hx
      refine ⟨?_, RelCWComplex.cellFrontier_subset_closedCell 1 e hx⟩
      obtain ⟨a, b, hab⟩ := CWComplex.exists_cellFrontier_one_eq e
      rw [hab] at hx
      unfold vertices
      rcases hx with hx | hx
      · exact mem_iUnion.2 ⟨a, hx⟩
      · exact mem_iUnion.2 ⟨b, hx⟩
  have hV2 : (cellFrontier 1 e).encard = 2 := by
    obtain ⟨a, b, hab⟩ := CWComplex.exists_cellFrontier_one_eq e
    rw [hab, RelCWComplex.closedCell_zero_eq_singleton, RelCWComplex.closedCell_zero_eq_singleton,
      singleton_union] at hnt ⊢
    refine encard_pair fun hab' ↦ hnt.not_subsingleton ?_
    rw [hab', insert_eq_of_mem (mem_singleton _)]
    exact subsingleton_singleton
  have hfp : f '' cellFrontier 1 e = {p} :=
    (hnt.nonempty.image f).subset_singleton_iff.1
      (hp ▸ image_mono (RelCWComplex.cellFrontier_subset_closedCell 1 e))
  have hdiff : vertices Γ.carrier \ closedCell 1 e ⊆ (closedCell 1 e)ᶜ := fun x hx ↦ hx.2
  have hdisj : Disjoint ({p} : Set W.W) (f '' (vertices Γ.carrier \ closedCell 1 e)) :=
    disjoint_singleton_left.2 fun hm ↦ hpn (image_mono hdiff hm)
  have hsplit := (inter_union_sdiff (vertices Γ.carrier) (closedCell 1 e)).symm
  rw [hV, hsplit, image_union, hVE, hfp, encard_union_eq hdisj, encard_singleton,
    (hinj.mono hdiff).encard_image, encard_union_eq (disjoint_left.2 fun x hx hx' ↦ hx'.2
      ((RelCWComplex.cellFrontier_subset_closedCell 1 e) hx)), hV2]
  ring

/-- The contraction move is local: outside a disc chart the new skeleton is the old one. Catches a
collapsing map that moves points away from the disc. Catalogue:
qt-def-contraction-move-on-a-skeleton. -/
theorem Skeleton.IsContractionMove.eq_outside {Γ Γ' : W.Skeleton} (h : Γ.IsContractionMove Γ') :
    ∃ φ : ℂ → W.W, IsOpenEmbedding φ ∧
      Γ'.carrier \ φ '' ball 0 1 = Γ.carrier \ φ '' ball 0 1 := by
  obtain ⟨e, φ, f, p, -, -, hφ, -, hsub, hid, -, hp, hinj, hpn, hC, -⟩ := h
  refine ⟨φ, hφ, subset_antisymm ?_ fun x hx ↦ ⟨?_, hx.2⟩⟩
  · rintro y ⟨hy, hyD⟩
    rw [hC] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases hxD : x ∈ φ '' ball 0 1
    · exfalso
      have hfy : f (f x) = f x := hid _ hyD
      have hyE : f x ∉ closedCell 1 e := fun hE ↦ hyD (hsub hE)
      by_cases hxE : x ∈ closedCell 1 e
      · have hpx : f x = p := by
          have := mem_image_of_mem f hxE
          rw [hp] at this
          exact this
        exact hpn ⟨f x, hyE, hfy.trans hpx⟩
      · have := hinj hyE hxE hfy
        rw [this] at hyD
        exact hyD hxD
    · rw [hid x hxD]
      exact ⟨hx, hxD⟩
  · rw [hC]
    exact ⟨x, hx.1, hid x hx.2⟩

/-- The loop move adds exactly one vertex, the base of the loop. Catches a move that keeps the
vertex set. Catalogue: qt-def-loop-move-on-a-skeleton. -/
theorem Skeleton.IsLoopMove.encard_vertices {Γ Γ' : W.Skeleton} (h : Γ.IsLoopMove Γ') :
    (vertices Γ'.carrier).encard = (vertices Γ.carrier).encard + 1 := by
  obtain ⟨φ, ⟨-, -, ⟨e, he⟩, -⟩, -, hV⟩ := h
  have h0 : φ 0 ∈ openCell 1 e := he ⟨_, ⟨0, by norm_num, Complex.ofReal_zero⟩, rfl⟩
  rw [hV, encard_insert_of_notMem (Set.disjoint_left.1 (openCell_one_disjoint_vertices e) h0)]

/-- The loop move creates a new point of the skeleton (the top of the loop), off the old skeleton.
Catches an edge chart not required to meet `Γ` only in the diameter, or a loop inside `Γ`.
Catalogue: qt-def-loop-move-on-a-skeleton. -/
theorem Skeleton.IsLoopMove.exists_new {Γ Γ' : W.Skeleton} (h : Γ.IsLoopMove Γ') :
    ∃ x ∈ Γ'.carrier, x ∉ Γ.carrier := by
  obtain ⟨φ, ⟨hφ, -, -, hΓ⟩, hC, -⟩ := h
  have hI : Complex.I ∈ sphere (Complex.I / 2) (1 / 2) := by
    rw [mem_sphere_iff_norm, show Complex.I - Complex.I / 2 = Complex.I / 2 by ring]
    simp
  refine ⟨φ Complex.I, by rw [hC]; exact Or.inr ⟨_, hI, rfl⟩, fun hIΓ ↦ ?_⟩
  have hmem : φ Complex.I ∈ Γ.carrier ∩ φ '' closedBall 0 1 := ⟨hIΓ, _, by simp, rfl⟩
  rw [hΓ] at hmem
  obtain ⟨_, ⟨r, -, rfl⟩, hr⟩ := hmem
  have := congrArg Complex.im (hφ.injective hr)
  simp at this

/-- No vertex of the dual skeleton `Γ_T` is a 0-cell of `T`. Catches vertices allowed on the
closed cells (e.g. at the 0-cells).
Catalogue: qt-con-dual-graph-spine-of-a-cellular-decomposition. -/
theorem Skeleton.IsDualSkeleton.vertex_notMem_vertices {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] (h : Γ.IsDualSkeleton) (v : cell Γ.carrier 0) :
    map 0 v ![] ∉ vertices (univ : Set W.W) := by
  intro hv
  unfold vertices at hv
  obtain ⟨w, hw⟩ := mem_iUnion.1 hv
  rw [RelCWComplex.closedCell_zero_eq_singleton, ← RelCWComplex.openCell_zero_eq_singleton] at hw
  rcases h.vertex_mem v with ⟨Δ, hΔ⟩ | ⟨e, -, he⟩
  · exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (by simp)) hΔ hw
  · exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (by simp)) he hw

/-- `Γ_T` has as many edges as `T` has 1-cells. Catches a dual edge set indexed by the interior
1-cells only. Catalogue: qt-con-dual-graph-spine-of-a-cellular-decomposition. -/
theorem Skeleton.IsDualSkeleton.card_edges {Γ : W.Skeleton} [CWComplex (univ : Set W.W)]
    (h : Γ.IsDualSkeleton) : Nat.card (cell Γ.carrier 1) = Nat.card (cell (univ : Set W.W) 1) := by
  obtain ⟨τ, -⟩ := h.dualEdge
  exact Nat.card_congr τ

/-- Each closed edge `ε` of `Γ_T` crosses the 1-skeleton of `T` in a single point, which lies in the
open 1-cell `τ ε` dual to `ε` (not in a 2-cell, not at a 0-cell). Catches dropping or widening the
clause placing `ε` in `τ ε` and its adjacent faces (a dual edge could then cross any 1-cell).
Catalogue: qt-con-dual-graph-spine-of-a-cellular-decomposition. -/
theorem Skeleton.IsDualSkeleton.exists_crossing {Γ : W.Skeleton} [CWComplex (univ : Set W.W)]
    (h : Γ.IsDualSkeleton) :
    ∃ τ : cell Γ.carrier 1 ≃ cell (univ : Set W.W) 1, ∀ ε, ∃ x,
      closedCell 1 ε ∩ (skeleton (univ : Set W.W) 1 : Set W.W) = {x} ∧ x ∈ openCell 1 (τ ε) := by
  obtain ⟨τ, hτ⟩ := h.dualEdge
  refine ⟨τ, fun ε ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, hsub, -⟩ := hτ ε
  have hxs : x ∈ closedCell 1 ε ∩ (skeleton (univ : Set W.W) 1 : Set W.W) := by
    rw [hx]; exact mem_singleton x
  refine ⟨x, hx, ?_⟩
  rcases hsub hxs.1 with hx1 | hx2
  · exact hx1
  · obtain ⟨Δ, -, hΔ⟩ := mem_iUnion₂.1 hx2
    exact absurd hΔ (Set.disjoint_left.1
      (RelCWComplex.disjoint_skeleton_openCell (by norm_num)) hxs.2)

/-- The dual edge of a 1-cell lying in the closures of two distinct 2-cells is not a loop: it has an
endpoint in each of the two faces (Turaev: `e*` joins the centres of the faces on both sides of
`e`). Catches a dual edge allowed to touch its 1-cell from one side instead of crossing it.
Catalogue: qt-con-dual-graph-spine-of-a-cellular-decomposition. -/
theorem Skeleton.IsDualSkeleton.cellFrontier_nontrivial {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] (h : Γ.IsDualSkeleton) :
    ∃ τ : cell Γ.carrier 1 ≃ cell (univ : Set W.W) 1, ∀ ε (Δ₁ Δ₂ : cell (univ : Set W.W) 2),
      Δ₁ ≠ Δ₂ → openCell 1 (τ ε) ⊆ closedCell 2 Δ₁ → openCell 1 (τ ε) ⊆ closedCell 2 Δ₂ →
        (cellFrontier 1 ε).Nontrivial := by
  obtain ⟨τ, hτ⟩ := h.dualEdge
  refine ⟨τ, fun ε Δ₁ Δ₂ hne h₁ h₂ ↦ ?_⟩
  obtain ⟨x₁, hx₁, hΔ₁⟩ := (hτ ε).2.2 Δ₁ h₁
  obtain ⟨x₂, hx₂, hΔ₂⟩ := (hτ ε).2.2 Δ₂ h₂
  refine ⟨x₁, hx₁, x₂, hx₂, fun hx ↦ ?_⟩
  rw [hx] at hΔ₁
  exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (by simpa using hne)) hΔ₁ hΔ₂

/-- Distinct 0-cells of `T` lie in distinct components of `W \ Γ_T` (each component is the open star
of one 0-cell). Catches a dual edge touching a 1-cell that has the same 2-cell on both sides: on
`S²` with 0-cells `p`, `q`, one 1-cell `a` and a 2-cell attached along `a a⁻¹`, a loop at the face centre
touching `a` leaves `p` and `q` in one component.
Catalogue: qt-con-dual-graph-spine-of-a-cellular-decomposition. -/
theorem Skeleton.IsDualSkeleton.eq_of_mem_connectedComponentIn {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] (h : Γ.IsDualSkeleton) {v w : cell (univ : Set W.W) 0}
    (hw : map 0 w ![] ∈ connectedComponentIn Γ.carrierᶜ (map 0 v ![])) : v = w := by
  have hv : map 0 v ![] ∉ Γ.carrier := connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩
  obtain ⟨u, -, hu⟩ := h.existsUnique_vertex _ hv
  exact (hu v (mem_connectedComponentIn hv)).trans (hu w hw).symm

/-- The base points of `W` are 0-cells of `T_Γ`, as a CW-decomposition requires. Catches centres
not moved to the base points. Catalogue: qt-con-the-cw-decomposition-t-dual-to-a-skeleton. -/
theorem Skeleton.IsDualDecomposition.basepoints_subset {Γ : W.Skeleton}
    [CWComplex (univ : Set W.W)] (h : Γ.IsDualDecomposition) :
    W.boundaryBasepoints ⊆ vertices (univ : Set W.W) := by
  intro b hb
  have hbΓ : b ∉ Γ.carrier := fun hbΓ ↦ Set.disjoint_left.1 Γ.disjoint_basepoints hbΓ hb
  obtain ⟨v, hv, -⟩ := h.existsUnique_vertex b hbΓ
  have hb' : b ∈ connectedComponentIn Γ.carrierᶜ (map 0 v ![]) := by
    rw [← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hbΓ
  rw [← h.vertex_eq_basepoint v b hb hb']
  unfold vertices
  exact mem_iUnion.2 ⟨v, by rw [RelCWComplex.closedCell_zero_eq_singleton]; rfl⟩

/-- `T_Γ` has as many 1-cells as `Γ` has edges. Catches dual 1-cells for the non-legs only.
Catalogue: qt-con-the-cw-decomposition-t-dual-to-a-skeleton. -/
theorem Skeleton.IsDualDecomposition.card_edges {Γ : W.Skeleton} [CWComplex (univ : Set W.W)]
    (h : Γ.IsDualDecomposition) :
    Nat.card (cell (univ : Set W.W) 1) = Nat.card (cell Γ.carrier 1) := by
  obtain ⟨τ, -⟩ := h.dualEdge
  exact Nat.card_congr τ

/-- The 2-cells of `T_Γ` are in bijection with the vertices of `Γ` that are not feet (Turaev).
Catches 2-cells holding several or no non-foot vertices, or non-foot vertices off the open 2-cells.
Catalogue: qt-con-the-cw-decomposition-t-dual-to-a-skeleton. -/
theorem Skeleton.IsDualDecomposition.card_faces {Γ : W.Skeleton} [CWComplex (univ : Set W.W)]
    (h : Γ.IsDualDecomposition) :
    Nat.card (cell (univ : Set W.W) 2) = Nat.card {v : cell Γ.carrier 0 // ¬ Γ.IsFoot v} := by
  have hface : ∀ v : {v : cell Γ.carrier 0 // ¬ Γ.IsFoot v},
      ∃ Δ : cell (univ : Set W.W) 2, map 0 v.1 ![] ∈ openCell 2 Δ := fun v ↦ h.exists_face v.1 v.2
  let f : {v : cell Γ.carrier 0 // ¬ Γ.IsFoot v} → cell (univ : Set W.W) 2 :=
    fun v ↦ (hface v).choose
  have hf : ∀ v Δ, map 0 v.1 ![] ∈ openCell 2 Δ → f v = Δ := fun v Δ hΔ ↦ by
    by_contra hne
    exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (by simpa using hne))
      (hface v).choose_spec hΔ
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun v w hvw ↦ ?_, fun Δ ↦ ?_⟩)).symm
  · obtain ⟨u, -, hu⟩ := h.existsUnique_face (f v)
    have hw : map 0 w.1 ![] ∈ openCell 2 (f v) := hvw ▸ (hface w).choose_spec
    exact Subtype.ext ((hu v.1 ⟨v.2, (hface v).choose_spec⟩).trans (hu w.1 ⟨w.2, hw⟩).symm)
  · obtain ⟨v, ⟨hv, hvΔ⟩, -⟩ := h.existsUnique_face Δ
    exact ⟨⟨v, hv⟩, hf _ Δ hvΔ⟩

end HQFT.Cobordism.Sanity
