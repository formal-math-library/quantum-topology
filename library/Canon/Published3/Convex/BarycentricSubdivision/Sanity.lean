/-
Tests of the barycentric subdivision.
-/
import Canon.Published3.Convex.BarycentricSubdivision
import Canon.Published3.Convex.FaceChain.Sanity

/-!
# Tests of the barycentric subdivision

The subdivision is affine in the weights, takes the vertices of the order complex to the centres of
the cells, and subdivides every cell.
-/

namespace Published3.BarycentricSubdivisionSanity

open Set

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
  {P : ι → Set E} (hP : IsPolytopalComplex P)

/-- The image of a system of weights is the mean of the centres with these weights. -/
theorem coe_apply (w : chainWeights (polytopeCells P)) :
    (barycentricSubdivision hP w : E) = ∑ᶠ F, w.1 F • polytopeCentre (F : Set E) :=
  rfl

/-- The vertices of the order complex go to the centres of the cells. -/
theorem apply_vertex [DecidableEq (polytopeCells P)] (F : polytopeCells P) :
    (barycentricSubdivision hP ⟨Pi.single F 1, FaceChainSanity.single_mem F⟩ : E) =
      polytopeCentre (F : Set E) :=
  FaceChainSanity.chainPoint_single F

/-- **The map is affine on the simplices.**  The image of a mean of weights on one chain of cells is
the mean of the images. -/
theorem apply_mean (w w' : chainWeights (polytopeCells P)) (t : ℝ)
    (h : (1 - t) • w.1 + t • w'.1 ∈ chainWeights (polytopeCells P)) :
    (barycentricSubdivision hP ⟨_, h⟩ : E) =
      (1 - t) • (barycentricSubdivision hP w : E) + t • (barycentricSubdivision hP w' : E) := by
  have := hP.finite_cells.to_subtype
  exact FaceChainSanity.chainPoint_add_smul w.1 w'.1 (1 - t) t

/-- **Cells.**  A point lies in a cell exactly when all its weights are on cells in this one. -/
theorem apply_mem_cell_iff {G : Set E} (hG : G ∈ polytopeCells P)
    (w : chainWeights (polytopeCells P)) :
    (barycentricSubdivision hP w : E) ∈ G ↔ ∀ F : polytopeCells P, w.1 F ≠ 0 → (F : Set E) ⊆ G := by
  constructor
  · intro h
    obtain ⟨w', hw', hsub, he⟩ := hP.exists_chainPoint_eq hG h
    exact hP.bijOn_chainPoint.injOn w.2 hw' he.symm ▸ hsub
  · intro h
    obtain ⟨s, -, hs⟩ := hP.isPolytope_cell hG
    refine Convex.finsum_mem (hs ▸ convex_convexHull ℝ _) w.2.1 w.2.2.2.2 fun F hF => h F hF ?_
    obtain ⟨t, ht, hF⟩ := hP.isPolytope_cell F.2
    exact hF ▸ Polytope.centre_mem ht

/-- The simplex of a chain of cells goes to the convex hull of the centres of these cells. -/
theorem apply_mem_convexHull {C : Set (polytopeCells P)} (w : chainWeights (polytopeCells P))
    (hw : ∀ F, w.1 F ≠ 0 → F ∈ C) : (barycentricSubdivision hP w : E) ∈
      convexHull ℝ ((fun F : polytopeCells P => polytopeCentre (F : Set E)) '' C) :=
  (convex_convexHull ℝ _).finsum_mem w.2.1 w.2.2.2.2 fun F hF =>
    subset_convexHull ℝ _ ⟨F, hw F hF, rfl⟩

end Published3.BarycentricSubdivisionSanity
