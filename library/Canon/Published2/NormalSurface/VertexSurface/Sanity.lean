/-
Tests for vertex surfaces.
-/
import Canon.NormalSurface.Normal.Sanity
import Canon.Published2.NormalSurface.VertexSolution.Sanity
import Canon.Published2.NormalSurface.VertexSurface

/-!
# Tests for vertex surfaces

Vertex links are vertex surfaces, and so are parallel copies of a disc in a tetrahedron.  The empty
surface and two discs that cut off different corners of a tetrahedron are normal surfaces, but no
vertex surfaces.
-/

namespace Published2.NormalSurface.VertexSurfaceTest

open Set AbstractSimplicialComplex TriangulationB TriangulationB.NormalSurfaceSanity
open Published2.NormalSurfaceTest
open _root_.NormalSurface (IsNormal coordinates hakenCone mem_hull_singleton
  twoTetrahedra tetTop)
open _root_.NormalSurface.NormalSanity (coordinates_mem_hakenCone
  isMinimalVertexSolution_coordinates_vertexLink)

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {S A B : Set X}

/-! ### Disjoint unions -/

/-- The pieces of the union of two disjoint normal surfaces are the pieces of both. -/
theorem pieces_union (hA : IsNormal T A) (hB : IsNormal T B) (hd : Disjoint A B)
    (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) :
    pieces ((A ∪ B) ∩ T.simplex s.1) = pieces (A ∩ T.simplex s.1) ∪ pieces (B ∩ T.simplex s.1) := by
  have hdisc : ∀ δ ∈ pieces (A ∩ T.simplex s.1) ∪ pieces (B ∩ T.simplex s.1),
      ∃ k, T.IsElementaryDisc s k δ := fun δ hδ => hδ.elim ((hA.2.2 s).2 δ) ((hB.2.2 s).2 δ)
  have hsub : ∀ {C δ : Set X}, δ ∈ pieces (C ∩ T.simplex s.1) → δ ⊆ C := by
    rintro C _ ⟨x, -, rfl⟩
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  rw [union_inter_distrib_right, ← sUnion_pieces (A ∩ T.simplex s.1),
    ← sUnion_pieces (B ∩ T.simplex s.1), ← sUnion_union, pieces_sUnion
      ((hA.2.2 s).1.union (hB.2.2 s).1), sUnion_pieces, sUnion_pieces]
  · ext δ
    refine and_iff_left_of_imp fun hδ => ?_
    obtain ⟨k, hk⟩ := hdisc δ hδ
    exact nonempty_of_isElementaryDisc hk
  · intro δ hδ
    obtain ⟨k, hk⟩ := hdisc δ hδ
    exact isClosed_of_isElementaryDisc hk
  · intro δ hδ
    obtain ⟨k, hk⟩ := hdisc δ hδ
    exact isPreconnected_of_isElementaryDisc hk
  · rintro δ (hδ | hδ) δ' (hδ' | hδ') hne
    · exact eq_of_mem_pieces_of_inter_nonempty hδ hδ' hne
    · exact (hne.not_disjoint (hd.mono (hsub hδ) (hsub hδ'))).elim
    · exact (hne.not_disjoint (hd.symm.mono (hsub hδ) (hsub hδ'))).elim
    · exact eq_of_mem_pieces_of_inter_nonempty hδ hδ' hne

/-- The union of two disjoint normal surfaces is a normal surface. -/
theorem isNormal_union (hA : IsNormal T A) (hB : IsNormal T B) (hd : Disjoint A B) :
    IsNormal T (A ∪ B) := by
  have : T2Space X := T.toHomeomorph.symm.isEmbedding.t2Space
  refine ⟨hA.1.union hB.1 hd, union_subset hA.2.1 hB.2.1, fun s => ?_⟩
  rw [pieces_union hA hB hd]
  exact ⟨(hA.2.2 s).1.union (hB.2.2 s).1, fun δ hδ =>
    hδ.elim ((hA.2.2 s).2 δ) ((hB.2.2 s).2 δ)⟩

/-- The normal coordinates of a disjoint union are the sum of the normal coordinates. -/
theorem coordinates_union (hA : IsNormal T A) (hB : IsNormal T B) (hd : Disjoint A B) :
    coordinates T (A ∪ B) = coordinates T A + coordinates T B := by
  ext ⟨s, k⟩
  have hne : Disjoint (pieces (A ∩ T.simplex s.1)) (pieces (B ∩ T.simplex s.1)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, -, hy⟩
    exact hd.notMem_of_mem_left hx.1
      (connectedComponentIn_subset _ _ (hy ▸ mem_connectedComponentIn hx)).1
  simp only [coordinates, normalCoord, Pi.add_apply, pieces_union hA hB hd]
  rw [← Nat.cast_add, ← ncard_union_eq (hne.mono (sep_subset _ _) (sep_subset _ _))
    (finite_setOf_isElementaryDisc hA (s, k)) (finite_setOf_isElementaryDisc hB (s, k))]
  congr 2
  exact union_inter_distrib_right _ _ _

/-- Only the empty normal surface has the normal coordinates zero. -/
theorem coordinates_eq_zero_iff (hS : IsNormal T S) : coordinates T S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨s, hs⟩ := mem_iUnion.1 (hS.2.1 hx)
    obtain ⟨k, hk⟩ := (hS.2.2 s).2 _ ⟨x, ⟨hx, hs⟩, rfl⟩
    have h0 : T.normalCoord S (s, k) = 0 := Int.natCast_eq_zero.1 (congrFun h (s, k))
    rw [normalCoord, ncard_eq_zero (finite_setOf_isElementaryDisc hS (s, k))] at h0
    exact h0.subset ⟨⟨x, ⟨hx, hs⟩, rfl⟩, hk⟩
  · rintro rfl
    ext i
    simp [coordinates, normalCoord_empty]

/-! ### Vertex surfaces -/

/-- A normal surface is a vertex surface exactly if it is not empty and its coordinates span a face
of the Haken normal cone. -/
theorem isVertexSurface_iff : IsVertexSurface T S ↔ IsNormal T S ∧ S.Nonempty ∧
    (PointedCone.hull ℝ {fun i => (coordinates T S i : ℝ)}).IsFaceOf (hakenCone T.complex) :=
  and_congr_right fun h => and_congr_left fun _ => (not_congr (coordinates_eq_zero_iff h)).trans
    nonempty_iff_ne_empty.symm

/-- If a multiple of a vertex surface `S` has the sum of the coordinates of the normal surfaces `A`
and `B`, then the coordinates of `A` are a multiple of those of `S`. -/
theorem exists_eq_mul_of_add (h : IsVertexSurface T S) (hA : IsNormal T A) (hB : IsNormal T B)
    {n : ℕ} (hn : n • coordinates T S = coordinates T A + coordinates T B) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, (coordinates T A i : ℝ) = c * coordinates T S i :=
  isVertexSolution_of_add h.2 (coordinates_mem_hakenCone hA)
    (coordinates_mem_hakenCone hB) hn

/-- If the disjoint union of two normal surfaces is a vertex surface, each of them is a vertex
surface or empty. -/
theorem isVertexSurface_left (hA : IsNormal T A) (hB : IsNormal T B) (hd : Disjoint A B)
    (hne : A.Nonempty) (h : IsVertexSurface T (A ∪ B)) : IsVertexSurface T A := by
  obtain ⟨c, hc, hcA⟩ := exists_eq_mul_of_add h hA hB ((one_nsmul _).trans
    (coordinates_union hA hB hd))
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine hne.ne_empty ((coordinates_eq_zero_iff hA).1 (funext fun i => ?_))
    have := hcA i
    rw [zero_mul] at this
    exact_mod_cast this
  refine isVertexSurface_iff.2 ⟨hA, hne, ?_⟩
  have hhull : PointedCone.hull ℝ {fun i => (coordinates T A i : ℝ)} =
      PointedCone.hull ℝ {fun i => (coordinates T (A ∪ B) i : ℝ)} := by
    ext x
    rw [mem_hull_singleton, mem_hull_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a * c, mul_nonneg ha hc, funext fun i => by simp [hcA i, mul_assoc]⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a / c, div_nonneg ha hc, funext fun i => by simp [hcA i]; field_simp⟩
  exact hhull ▸ h.2.2

/-- Example.  The link of a vertex of the common triangle of two tetrahedra is a vertex surface. -/
theorem isVertexSurface_vertexLink :
    IsVertexSurface (ofComplex twoTetrahedra) {x | x.1 1 = 1 / 2} :=
  ⟨isNormalSurface_vertexLink,
    isVertexSolution_of_isMinimal isMinimalVertexSolution_coordinates_vertexLink⟩

/-- Example.  Two parallel triangles in a tetrahedron form a vertex surface, though their
coordinates are twice those of one triangle. -/
theorem isVertexSurface_parallel :
    coordinates (ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        {x | x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} = 2 • Pi.single (tetTop, 0) 1 ∧
      IsVertexSurface (ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        {x | x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} := by
  have h : coordinates (ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 0 = 1 / 3 ∨ x.1 0 = 2 / 3} = 2 • Pi.single (tetTop, 0) 1 := by
    ext i
    rw [coordinates, normalCoord_parallel]
    by_cases hi : i = (tetTop, 0)
    · simp [hi]
    · simp [Pi.single_eq_of_ne hi]
  exact ⟨h, isNormalSurface_parallel, h ▸ isVertexSolution_smul_single (tetTop, 0) two_pos⟩

/-- Non-example.  The empty surface is normal, but no vertex surface. -/
theorem not_isVertexSurface_empty :
    ¬ IsVertexSurface (ofComplex (⊤ : AbstractSimplicialComplex (Fin 4))) ∅ := fun h =>
  not_nonempty_empty (isVertexSurface_iff.1 h).2.1

/-- Non-example.  Two triangles that cut off different vertices of a tetrahedron form a normal
surface, but no vertex surface. -/
theorem not_isVertexSurface_corners :
    IsNormal (ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        ({x | x.1 0 = 2 / 3} ∪ {x | x.1 1 = 2 / 3}) ∧
      ¬ IsVertexSurface (ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
        ({x | x.1 0 = 2 / 3} ∪ {x | x.1 1 = 2 / 3}) := by
  have h0 := isNormalSurface_level 0 (t := 2 / 3) (by norm_num) (by norm_num)
  have h1 := isNormalSurface_level 1 (t := 2 / 3) (by norm_num) (by norm_num)
  have hd : Disjoint {x : ↥(⊤ : AbstractSimplicialComplex (Fin 4)).stdRealization | x.1 0 = 2 / 3}
      {x | x.1 1 = 2 / 3} := by
    refine disjoint_left.2 fun x (hx : x.1 0 = 2 / 3) (hx' : x.1 1 = 2 / 3) => ?_
    obtain ⟨hnn, hs⟩ := _root_.NormalSurface.coe_mem_stdSimplex x
    rw [Fin.sum_univ_four, hx, hx'] at hs
    linarith [hnn 2, hnn 3]
  refine ⟨isNormal_union h0 h1 hd, fun h => ?_⟩
  have h2 := h.2
  have hc : ∀ v : Fin 4, coordinates (ofComplex (⊤ : AbstractSimplicialComplex (Fin 4)))
      {x | x.1 v = 2 / 3} = Pi.single (tetTop, Fin.castLE (by norm_num) v) 1 := fun v => by
    ext i
    rw [coordinates, normalCoord_level v (by norm_num) (by norm_num)]
    simp only [Pi.single_apply]
    split_ifs <;> rfl
  rw [coordinates_union h0 h1 hd, hc, hc] at h2
  exact not_isVertexSolution_add (by simp) h2

end Published2.NormalSurface.VertexSurfaceTest
