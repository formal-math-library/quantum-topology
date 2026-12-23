import Canon.Topology.ThreeManifold.NormalCoordinates.Index

namespace NormalCoordinateIndexSanity

open Geometry Geometry.SimplicialComplex

/-- The vertices of the standard simplex `Δⁿ`: the basis vectors of `ℝ^{n+1}`.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
noncomputable abbrev vtx (n : ℕ) : Fin (n + 1) → (Fin (n + 1) →₀ ℝ) :=
  fun i => Finsupp.single i 1

/-- Distinct indices give distinct vertices.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
theorem vtx_injective (n : ℕ) : Function.Injective (vtx n) :=
  Finsupp.single_left_injective one_ne_zero

/-- The faces of `Δⁿ` are the images of the nonempty sets of indices.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
theorem mem_stdSimplex_faces {n : ℕ} {σ : Finset (Fin (n + 1) →₀ ℝ)} :
    σ ∈ (stdSimplex n).faces ↔ ∃ s : Finset (Fin (n + 1)), s.Nonempty ∧ s.image (vtx n) = σ :=
  Iff.rfl

/-- The faces of `∂Δⁿ` are the images of the nonempty proper sets of indices.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
theorem mem_stdSimplexBoundary_faces {n : ℕ} {σ : Finset (Fin (n + 1) →₀ ℝ)} :
    σ ∈ (stdSimplexBoundary n).faces ↔
      ∃ s : Finset (Fin (n + 1)), (s.Nonempty ∧ s ≠ Finset.univ) ∧ s.image (vtx n) = σ :=
  Iff.rfl

/-- The tetrahedra of `Δⁿ` are the four-element sets of indices.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
noncomputable def tetEquiv (n : ℕ) :
    {s : Finset (Fin (n + 1)) // s.card = 4} ≃ (stdSimplex n).Tetrahedron :=
  Equiv.ofBijective
    (fun s => ⟨s.1.image (vtx n),
      mem_stdSimplex_faces.2 ⟨s.1, Finset.card_pos.1 (by rw [s.2]; norm_num), rfl⟩,
      by rw [Finset.card_image_of_injective _ (vtx_injective n), s.2]⟩)
    ⟨fun a b h => Subtype.ext
        (Finset.image_injective (vtx_injective n) (congrArg Subtype.val h)),
      fun ⟨σ, hσ, hc⟩ => by
        obtain ⟨s, -, rfl⟩ := mem_stdSimplex_faces.1 hσ
        rw [Finset.card_image_of_injective _ (vtx_injective n)] at hc
        exact ⟨⟨s, hc⟩, rfl⟩⟩

/-- `Δⁿ` has `C(n+1, 4)` tetrahedra: every four of its `n + 1` vertices span one.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
theorem nat_card_tetrahedron_stdSimplex (n : ℕ) :
    Nat.card (stdSimplex n).Tetrahedron = (n + 1).choose 4 := by
  rw [← Nat.card_congr (tetEquiv n), Nat.card_eq_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin]

/-- The one tetrahedron of `Δ³`.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
noncomputable def tet3 : (stdSimplex 3).Tetrahedron :=
  tetEquiv 3 ⟨Finset.univ, by simp⟩

/-- The vertices of `Δⁿ` as an embedding.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
noncomputable def vtxEmb (n : ℕ) : Fin (n + 1) ↪ (Fin (n + 1) →₀ ℝ) :=
  ⟨vtx n, vtx_injective n⟩

/-- The vertex set of the tetrahedron of `Δ³` is the image of `Fin 4`.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
theorem tet3_val : tet3.1 = (Finset.univ : Finset (Fin 4)).map (vtxEmb 3) := by
  rw [Finset.map_eq_image]
  rfl

/-- `Δ³` has exactly one tetrahedron, and seven normal coordinates (`t = 1`, `7t = 7`).

See more: Joel Hass, Jeffrey C. Lagarias and Nicholas Pippenger, The computational complexity of
knot and link problems, §5, pdf p. 11.
Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
example : Nat.card (stdSimplex 3).Tetrahedron = 1 ∧
    Nat.card (stdSimplex 3).NormalCoordinateIndex = 7 := by
  refine ⟨by rw [nat_card_tetrahedron_stdSimplex]; rfl, ?_⟩
  rw [nat_card_normalCoordinateIndex, nat_card_tetrahedron_stdSimplex]
  rfl

/-- `Δ⁴` has five tetrahedra and thirty-five normal coordinates (`t = 5`, `7t = 35`): not its
thirty-one faces, not its one top simplex, not fourteen ordered splittings per tetrahedron.

See more: Joel Hass, Jeffrey C. Lagarias and Nicholas Pippenger, The computational complexity of
knot and link problems, §5, pdf p. 11.
Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
example : Nat.card (stdSimplex 4).Tetrahedron = 5 ∧
    Nat.card (stdSimplex 4).NormalCoordinateIndex = 35 := by
  refine ⟨by rw [nat_card_tetrahedron_stdSimplex]; rfl, ?_⟩
  rw [nat_card_normalCoordinateIndex, nat_card_tetrahedron_stdSimplex]
  rfl

/-- Of the thirty-five coordinates of `Δ⁴`, twenty count triangles and fifteen count
quadrilaterals (`4t` and `3t` with `t = 5`; see pdf p. 11, where the normal coordinates
are split into triangle and quadrilateral counts, four triangles and three quadrilaterals
per tetrahedron).

See more: Joel Hass, Jeffrey C. Lagarias and Nicholas Pippenger, The computational complexity of
knot and link problems, §5, pdf p. 11.
Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
example : Nat.card {i : (stdSimplex 4).NormalCoordinateIndex // i.2.IsTriangle} = 20 ∧
    Nat.card {i : (stdSimplex 4).NormalCoordinateIndex // i.2.IsQuadrilateral} = 15 := by
  rw [nat_card_isTriangle_normalCoordinateIndex,
    nat_card_isQuadrilateral_normalCoordinateIndex, nat_card_tetrahedron_stdSimplex]
  exact ⟨rfl, rfl⟩

/-- Non-example: the boundary `∂Δ³` of a tetrahedron, a triangulated sphere of dimension two, has
no tetrahedron and so no normal coordinate.

See more: Joel Hass, Jeffrey C. Lagarias and Nicholas Pippenger, The computational complexity of
knot and link problems, §5, pdf p. 11.
Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
example : IsEmpty (stdSimplexBoundary 3).Tetrahedron ∧
    Nat.card (stdSimplexBoundary 3).NormalCoordinateIndex = 0 := by
  have h : IsEmpty (stdSimplexBoundary 3).Tetrahedron := by
    refine ⟨fun ⟨σ, hσ, hc⟩ => ?_⟩
    obtain ⟨s, ⟨-, hne⟩, rfl⟩ := mem_stdSimplexBoundary_faces.1 hσ
    rw [Finset.card_image_of_injective _ (vtx_injective 3)] at hc
    exact hne (Finset.eq_univ_of_card s (by simpa using hc))
  refine ⟨h, ?_⟩
  rw [nat_card_normalCoordinateIndex, Nat.card_of_isEmpty]

/-- A coordinate index of `Δ³`: its tetrahedron with the triangle type cutting off vertex `0`.

Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
noncomputable def triangleAt0 : (stdSimplex 3).NormalCoordinateIndex :=
  ⟨tet3, ⟨Sym2.map (Finset.map (vtxEmb 3)) s({0}, {1, 2, 3}), by
    rw [tet3_val, PLManifold.vertexSplittings_map]
    exact Finset.mem_image_of_mem _ (by decide)⟩⟩

/-- The coordinate index `triangleAt0` is of triangle type, not of quadrilateral type, and its
disk type separates vertex `0` from vertex `1` but not vertex `1` from vertex `2` (pdf p. 11,
where a triangle disk type cuts off a single vertex of the tetrahedron).

See more: Joel Hass, Jeffrey C. Lagarias and Nicholas Pippenger, The computational complexity of
knot and link problems, §5, pdf p. 11.
Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
example : triangleAt0.2.IsTriangle ∧ ¬ triangleAt0.2.IsQuadrilateral ∧
    triangleAt0.2.Separates (vtxEmb 3 0) (vtxEmb 3 1) ∧
    ¬ triangleAt0.2.Separates (vtxEmb 3 1) (vtxEmb 3 2) := by
  simp only [triangleAt0, PLManifold.DiskType.IsTriangle, PLManifold.DiskType.IsQuadrilateral,
    PLManifold.DiskType.Separates, Sym2.map_mk, Sym2.lift_mk, Finset.card_map,
    Finset.mem_map']
  decide

/-- Among the seven coordinates at the tetrahedron of `Δ³`, four are of triangle type.

See more: Joel Hass, Jeffrey C. Lagarias and Nicholas Pippenger, The computational complexity of
knot and link problems, §5, pdf p. 11.
Catalogue: qt-def-normal-coordinates-of-a-normal-surface. -/
example : Fintype.card {d : PLManifold.DiskType tet3.1 // d.IsTriangle} = 4 :=
  PLManifold.card_isTriangle_of_card_eq_four tet3.2.2

/-! ### Counts in the standard simplices, stated on the notions by name -/

/-- The four-element sets of indices of `Δⁿ` and its tetrahedra have the same number.
Helper of the tests below. -/
theorem nat_card_tetrahedron_eq (n : ℕ) :
    Nat.card (Geometry.SimplicialComplex.Tetrahedron (stdSimplex n)) = (n + 1).choose 4 :=
  nat_card_tetrahedron_stdSimplex n

/-- The solid tetrahedron `Δ³` has exactly one tetrahedron: itself; not its four triangles, its
six edges or its fifteen faces. -/
theorem nat_card_tetrahedron_stdSimplex_three :
    Nat.card (Geometry.SimplicialComplex.Tetrahedron (Geometry.SimplicialComplex.stdSimplex 3)) =
      1 := by
  rw [nat_card_tetrahedron_eq]
  rfl

/-- The four-simplex `Δ⁴` has five tetrahedra, its facets: the four-simplex itself, with five
vertices, is not counted, nor are its ten triangles. -/
theorem nat_card_tetrahedron_stdSimplex_four :
    Nat.card (Geometry.SimplicialComplex.Tetrahedron (Geometry.SimplicialComplex.stdSimplex 4)) =
      5 := by
  rw [nat_card_tetrahedron_eq]
  rfl

/-- The boundary of a tetrahedron, a triangulated sphere with four triangles, has no
tetrahedron. -/
theorem isEmpty_tetrahedron_stdSimplexBoundary_three :
    IsEmpty (Geometry.SimplicialComplex.Tetrahedron
      (Geometry.SimplicialComplex.stdSimplexBoundary 3)) := by
  refine ⟨fun ⟨σ, hσ, hc⟩ => ?_⟩
  obtain ⟨s, ⟨-, hne⟩, rfl⟩ := mem_stdSimplexBoundary_faces.1 hσ
  rw [Finset.card_image_of_injective _ (vtx_injective 3)] at hc
  exact hne (Finset.eq_univ_of_card s (by simpa using hc))

/-- The four-simplex itself, with its five vertices, is not one of the tetrahedra of `Δ⁴`. -/
theorem tetrahedron_ne_top_stdSimplex_four
    (σ : Geometry.SimplicialComplex.Tetrahedron (Geometry.SimplicialComplex.stdSimplex 4)) :
    σ.1 ≠ (Finset.univ : Finset (Fin 5)).image fun i => Finsupp.single i (1 : ℝ) := by
  intro h
  have h4 := σ.2.2
  rw [h, Finset.card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero)] at h4
  exact absurd h4 (by decide)

/-- The solid tetrahedron `Δ³` has seven normal coordinates, the seven disk types of its one
tetrahedron: four triangle types and three quadrilateral types. -/
theorem nat_card_normalCoordinateIndex_stdSimplex_three :
    Nat.card (Geometry.SimplicialComplex.NormalCoordinateIndex
      (Geometry.SimplicialComplex.stdSimplex 3)) = 7 := by
  rw [nat_card_normalCoordinateIndex, nat_card_tetrahedron_eq]
  rfl

/-- The four-simplex `Δ⁴` has thirty-five normal coordinates, seven for each of its five
tetrahedra. -/
theorem nat_card_normalCoordinateIndex_stdSimplex_four :
    Nat.card (Geometry.SimplicialComplex.NormalCoordinateIndex
      (Geometry.SimplicialComplex.stdSimplex 4)) = 35 := by
  rw [nat_card_normalCoordinateIndex, nat_card_tetrahedron_eq]
  rfl

/-- Of the seven normal coordinates of `Δ³`, exactly three are of quadrilateral type: a normal
coordinate is not only a choice of a vertex to cut off. -/
theorem nat_card_isQuadrilateral_normalCoordinateIndex_stdSimplex_three :
    Nat.card {i : Geometry.SimplicialComplex.NormalCoordinateIndex
      (Geometry.SimplicialComplex.stdSimplex 3) // i.2.IsQuadrilateral} = 3 := by
  rw [nat_card_isQuadrilateral_normalCoordinateIndex, nat_card_tetrahedron_eq]
  rfl

/-- Of the seven normal coordinates of `Δ³`, exactly four are of triangle type. -/
theorem nat_card_isTriangle_normalCoordinateIndex_stdSimplex_three :
    Nat.card {i : Geometry.SimplicialComplex.NormalCoordinateIndex
      (Geometry.SimplicialComplex.stdSimplex 3) // i.2.IsTriangle} = 4 := by
  rw [nat_card_isTriangle_normalCoordinateIndex, nat_card_tetrahedron_eq]
  rfl

/-- The boundary of a tetrahedron has no normal coordinate. -/
theorem isEmpty_normalCoordinateIndex_stdSimplexBoundary_three :
    IsEmpty (Geometry.SimplicialComplex.NormalCoordinateIndex
      (Geometry.SimplicialComplex.stdSimplexBoundary 3)) := by
  have := isEmpty_tetrahedron_stdSimplexBoundary_three
  exact ⟨fun i => isEmptyElim i.1⟩


end NormalCoordinateIndexSanity
