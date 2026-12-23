/-
The piece of a shadow in a four-cell.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.PlateCharts
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.GraphComplex
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.VertexGraph

/-!
# The piece of a shadow in a four-cell

The top facet of the chart of a four-cell holds the wall around it.  A model in the cube that
ends in the graph of the vertex there is carried by the chart to a piece of a shadow in the cell.

## Main definitions and results

* `HandleCalculus.Shadow.facetCoord`: the coordinates of a point of the top facet.
* `HandleCalculus.Shadow.BlockDecomposition.IsVertexPiece`: what is asked of a piece.
* `HandleCalculus.Shadow.BlockDecomposition.exists_facetComplex`: the graph of a vertex in the
  coordinates of the facet.
* `HandleCalculus.Shadow.BlockDecomposition.isVertexPiece_image`: a model gives a piece.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Function Filter Topology Geometry Geometry.SimplicialComplex
open Canon (IsPiecewiseAffineOn)
open Canon.GluingSpines

variable {E : Type*}

/-- The first three coordinates of a point in a chart of a four-cell. -/
def facetCoord (φ : (Fin 4 → ℝ) → E) (x : E) : Fin 3 → ℝ :=
  Fin.init (invFunOn φ (Icc (-1) 1) x)

variable {φ : (Fin 4 → ℝ) → E}

/-- The coordinates of the image of a point. -/
theorem facetCoord_apply (hφ : InjOn φ (Icc (-1) 1)) {p : Fin 4 → ℝ}
    (hp : p ∈ Icc (-1 : Fin 4 → ℝ) 1) : facetCoord φ (φ p) = Fin.init p := by
  rw [facetCoord, hφ.leftInvOn_invFunOn hp]

/-- The coordinates are injective on the top facet. -/
theorem injOn_facetCoord (hφ : InjOn φ (Icc (-1) 1)) : InjOn (facetCoord φ) (φ '' openTop) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he
  rw [facetCoord_apply hφ hp.1, facetCoord_apply hφ hq.1] at he
  rw [← snoc_init_openTop hp, he, snoc_init_openTop hq]

/-- The coordinates of a point of the top facet lie in the open cube. -/
theorem abs_facetCoord_lt (hφ : InjOn φ (Icc (-1) 1)) {x : E} (hx : x ∈ φ '' openTop) (i : Fin 3) :
    |facetCoord φ x i| < 1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  rw [facetCoord_apply hφ hp.1]
  exact hp.2.2 i.castSucc (Fin.castSucc_lt_last i).ne

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinates are piecewise affine on the cell. -/
theorem isPiecewiseAffineOn_facetCoord [FiniteDimensional ℝ E]
    (hφ : IsPLEmbeddingOn (Icc (-1) 1) φ) :
    IsPiecewiseAffineOn (facetCoord φ) (φ '' Icc (-1) 1) :=
  (isPiecewiseAffineOn_init univ).comp
    (isPiecewiseAffineOn_invFunOn (isCompactPolyhedron_cube 4)
      (isPiecewiseAffineOn_of_isPLEmbeddingOn hφ) hφ.1) (mapsTo_univ _ _)

variable {W N : Set E}

namespace BlockDecomposition

variable (B : BlockDecomposition W N)

/-- A piece of a shadow in the four-cell of `v` with chart `φ`: on the three-cells there it is
the graph of the vertex, a product near the top facet and a model elsewhere, and the cell
collapses onto it and the three-cells. -/
structure IsVertexPiece (T : Finset E → Set E) (φ : (Fin 4 → ℝ) → E) (v : E) (Z : Set E) :
    Prop where
  /-- The piece is a compact polyhedron. -/
  compact : IsCompactPolyhedron Z
  /-- It has a point. -/
  nonempty : Z.Nonempty
  /-- It lies in the cell. -/
  subset : Z ⊆ B.cell {v}
  /-- It meets a three-cell in the tree. -/
  inter_cell : ∀ e : B.EdgesAt v, Z ∩ B.cell e = T e
  /-- It is a product along the collar of the top facet. -/
  exists_collar : ∃ d > 0, ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
    (φ p ∈ Z ↔ φ (Fin.snoc (Fin.init p) 1) ∈ Z)
  /-- Away from the three-cells it is a model. -/
  exists_isLocalModel : ∀ x ∈ Z, x ∉ B.vertexWall v → B.cell {v} ∈ 𝓝[W] x ∧
    ∃ m ∈ shadowModels, IsLocalModel Z (B.cell {v}) m x
  /-- The cell collapses onto it and the three-cells. -/
  collapses : PolyhedronCollapses (B.cell {v}) (Z ∪ B.vertexWall v)

variable {B} {ψ : Finset E → (Fin 2 → ℝ) → E} {T : Finset E → Set E} {v : E}

/-- The wall around a four-cell lies in its top facet. -/
theorem vertexWall_subset_openTop
    (htop : ∀ t ∈ B.simplices, ({v} : Finset E) ⊂ t → B.cell t ⊆ φ '' openTop) :
    B.vertexWall v ⊆ φ '' openTop := by
  refine iUnion_subset fun e => htop e e.2.1 ?_
  refine (Finset.singleton_subset_iff.2 e.2.2.2).ssubset_of_ne fun h => ?_
  have hc := e.2.2.1
  rw [← h, Finset.card_singleton] at hc
  omega

variable (hT : ∀ e ∈ B.simplices, e.card = 2 → B.IsEdgeTree ψ e (T e))

include hT

/-- The graph of a vertex lies in the wall. -/
theorem vertexGraph_subset_wall (v : E) : B.vertexGraph T v ⊆ B.vertexWall v :=
  iUnion_mono fun e => (hT e e.2.1 e.2.2.1).subset

/-- The graph of a vertex, in the coordinates of the facet, is the polyhedron of a complex with
at most three edges at a vertex, in the open cube. -/
theorem exists_facetComplex [FiniteDimensional ℝ E] (hφ : IsPLEmbeddingOn (Icc (-1) 1) φ)
    (htop : ∀ t ∈ B.simplices, ({v} : Finset E) ⊂ t → B.cell t ⊆ φ '' openTop) :
    ∃ G : SimplicialComplex ℝ (Fin 3 → ℝ), G.faces.Finite ∧
      G.space = facetCoord φ '' B.vertexGraph T v ∧ (∀ x ∈ G.space, ∀ i, |x i| < 1) ∧
      (∀ s ∈ G.faces, s.card ≤ 2) ∧
      ∀ x, {x} ∈ G.faces → ∃ D : Finset (Fin 3 → ℝ), IsStarAt G.space x D ∧
        D.card = {s ∈ G.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
        1 ≤ {s ∈ G.faces | s.card = 2 ∧ x ∈ s}.ncard ∧
        {s ∈ G.faces | s.card = 2 ∧ x ∈ s}.ncard ≤ 3 := by
  have hsub := (vertexGraph_subset_wall hT v).trans (vertexWall_subset_openTop htop)
  have hsub' : B.vertexGraph T v ⊆ φ '' Icc (-1) 1 := hsub.trans (image_mono (sep_subset _ _))
  obtain ⟨G, hG, hGs, hG2, hG3⟩ := ((isLeafedGraph_vertexGraph hT v).image
    ((isPiecewiseAffineOn_facetCoord hφ).mono hsub')
    ((injOn_facetCoord hφ.1).mono hsub)).exists_complex
  refine ⟨G, hG, hGs, ?_, hG2, hGs.symm ▸ hG3⟩
  rw [hGs]
  rintro _ ⟨x, hx, rfl⟩ i
  exact abs_facetCoord_lt hφ.1 (hsub hx) i

/-- A model in the cube that ends in the graph of the vertex gives a piece. -/
theorem isVertexPiece_image [FiniteDimensional ℝ E]
    (hψ : ∀ t ∈ B.simplices, t.card = 3 →
      IsPLEmbeddingOn (Icc (-1) 1) (ψ t) ∧ ψ t '' Icc (-1) 1 = B.cell t)
    (hφ : IsPLEmbeddingOn (Icc (-1) 1) φ) (himg : φ '' Icc (-1) 1 = B.cell {v})
    (htop : ∀ t ∈ B.simplices, ({v} : Finset E) ⊂ t → B.cell t ⊆ φ '' openTop)
    (hn : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, (∀ i, |p i| < 1) → B.cell {v} ∈ 𝓝[W] (φ p))
    {Y : Set (Fin 4 → ℝ)} (hY : IsCompactPolyhedron Y) (hne : Y.Nonempty)
    (hYC : Y ⊆ Icc (-1) 1)
    (hYint : ∀ x ∈ Y, (∀ i : Fin 3, |x i.castSucc| < 1) ∧ -1 < x 3) {d : ℝ} (hd : 0 < d)
    (hYd : ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, 1 - d ≤ p 3 →
      (p ∈ Y ↔ Fin.init p ∈ facetCoord φ '' B.vertexGraph T v))
    (hYm : ∀ x ∈ Y, x 3 < 1 → ∃ m ∈ shadowModels, IsLocalModel Y (Icc (-1) 1) m x)
    (hYc : ∀ A : Set (Fin 3 → ℝ), A ⊆ Icc (-1) 1 →
      PolyhedronCollapses A (facetCoord φ '' B.vertexGraph T v) →
      PolyhedronCollapses (Icc (-1 : Fin 4 → ℝ) 1) (Y ∪ {p | p 3 = 1 ∧ Fin.init p ∈ A})) :
    B.IsVertexPiece T φ v (φ '' Y) := by
  set Γ := B.vertexGraph T v
  have hwall := vertexWall_subset_openTop htop
  have hΓ : Γ ⊆ B.vertexWall v := vertexGraph_subset_wall hT v
  have hinj := injOn_facetCoord hφ.1
  -- the points of the top facet in the piece
  have hmem : ∀ p ∈ openTop, p ∈ Y ↔ φ p ∈ Γ := fun p hp => by
    rw [hYd p hp.1 (by linarith [hp.2.1]), ← facetCoord_apply hφ.1 hp.1,
      hinj.mem_image_iff (hΓ.trans hwall) (mem_image_of_mem φ hp)]
  refine
    { compact := isCompactPolyhedron_image hY
        ((isPiecewiseAffineOn_of_isPLEmbeddingOn hφ).mono hYC)
      nonempty := hne.image φ
      subset := himg ▸ image_mono hYC
      inter_cell := fun e => ?_
      exists_collar := ⟨min d 1, lt_min hd one_pos, fun p hp h3 => ?_⟩
      exists_isLocalModel := ?_
      collapses := ?_ }
  · have he : B.cell e ⊆ B.vertexWall v := subset_iUnion_of_subset e subset_rfl
    rw [← vertexGraph_inter_cell hT e]
    ext x
    refine and_congr_left fun hx => ?_
    obtain ⟨p, hp, rfl⟩ := hwall (he hx)
    rw [hφ.1.mem_image_iff hYC hp.1, hmem p hp]
  · have hq : (Fin.snoc (Fin.init p) 1 : Fin 4 → ℝ) ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
      simpa using snoc_init_mem_cube hp (h := 0) ⟨le_rfl, zero_le_two⟩
    have hq3 : (Fin.snoc (Fin.init p) 1 : Fin 4 → ℝ) 3 = 1 := Fin.snoc_last (α := fun _ => ℝ) _ _
    rw [hφ.1.mem_image_iff hYC hp, hφ.1.mem_image_iff hYC hq,
      hYd p hp (by linarith [min_le_left d 1]), hYd _ hq (by rw [hq3]; linarith), Fin.init_snoc]
  · rintro _ ⟨p, hp, rfl⟩ hpw
    have h3 : p 3 < 1 := by
      refine ((hYC hp).2 3).lt_of_ne fun h => hpw (hΓ ?_)
      refine (hmem p ⟨hYC hp, h, fun i hi => ?_⟩).1 hp
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, j.castSucc = i :=
        ⟨i.castPred hi, Fin.castSucc_castPred i hi⟩
      exact (hYint p hp).1 j
    have hint : ∀ i, |p i| < 1 := fun i => by
      induction i using Fin.lastCases with
      | last => exact abs_lt.2 ⟨(hYint p hp).2, h3⟩
      | cast i => exact (hYint p hp).1 i
    refine ⟨hn p (hYC hp) hint, ?_⟩
    obtain ⟨m, hm, hmY⟩ := hYm p hp h3
    exact ⟨m, hm, himg ▸ hmY.image hφ hYC (hYC hp)⟩
  · set A := facetCoord φ '' B.vertexWall v
    have hcol := vertexWall_collapses hT hψ v
    have hwallC : IsCompactPolyhedron (B.vertexWall v) := by
      obtain ⟨S, -, hS, hSP, -, -⟩ := hcol
      exact ⟨S, hS, hSP⟩
    have hpa := (isPiecewiseAffineOn_facetCoord hφ).mono
      (hwall.trans (image_mono (sep_subset _ _)))
    have hemb := isPLEmbeddingOn_of_injOn hwallC hpa (hinj.mono hwall)
    have hAsub : A ⊆ Icc (-1) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨fun i => (abs_lt.1 (abs_facetCoord_lt hφ.1 (hwall hx) i)).1.le,
        fun i => (abs_lt.1 (abs_facetCoord_lt hφ.1 (hwall hx) i)).2.le⟩
    have h := polyhedronCollapses_image hφ subset_rfl
      (hYc A hAsub (polyhedronCollapses_image hemb subset_rfl hcol))
    rw [himg, image_union] at h
    convert h using 2
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := hwall hx
      exact ⟨p, ⟨hp.2.1, _, hx, facetCoord_apply hφ.1 hp.1⟩, rfl⟩
    · rintro ⟨p, ⟨hp3, y, hy, hyp⟩, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hwall hy
      rw [facetCoord_apply hφ.1 hq.1] at hyp
      convert hy using 2
      rw [← snoc_init_openTop hq, hyp, ← hp3]
      exact (Fin.snoc_init_self p).symm

end BlockDecomposition

end HandleCalculus.Shadow
