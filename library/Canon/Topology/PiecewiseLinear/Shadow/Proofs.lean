/-
Existence of shadows of four-dimensional two-handlebodies.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Assembly
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Descent
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.Models
import Canon.Topology.PiecewiseLinear.Shadow.Statements

/-!
# Existence of shadows: proof

## Main results

* `Geometry.SimplicialComplex.exists_isPLSimplePolyhedron_polyhedronCollapses_proved`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex HandleCalculus HandleCalculus.Shadow

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A compact oriented PL 4-manifold with handles of index at most two collapses onto a locally
flat simple polyhedron.

Route: departure: Turaev projects the attaching link of the two-handles onto a shadow of the other
handles and glues in their cores; here the shadow is drawn cell by cell.  A handle decomposition of
index at most two gives a collapse onto a complex of dimension two, hence a collapse onto a union of
four-cells dual to its vertices (`HandleCalculus.Shadow.exists_descent`, in the finite-dimensional
span of `W`); in such cells a shadow is drawn from trees in the three-cells of the edges and
diagrams of their ends in the top facets, and the cells collapse onto it
(`HandleCalculus.Shadow.BlockDecomposition.exists_shadow`).  The orientation is not used. -/
theorem exists_isPLSimplePolyhedron_polyhedronCollapses_proved (W : SimplicialComplex ℝ E)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hne : W.space.Nonempty)
    (_ω : W.Orientation 4) (hI : HasHandleDecomposition W 4 {0, 1, 2}) :
    ∃ X : Set E, X ⊆ W.space ∧ IsPLSimplePolyhedron X ∧ IsLocallyFlatInHyperplane X W.space ∧
      PolyhedronCollapses W.space X := by
  obtain ⟨F, hF, P, N, hPW, hP, ⟨B⟩, hPN⟩ :=
    exists_descent W hW hne (by rintro i (rfl | rfl | rfl) <;> norm_num) hI
  obtain ⟨X, hXne, hXN, hX, hmodel, hNX⟩ := B.exists_shadow
  have hXP : X ⊆ P := hXN.trans B.subset
  have hj : InjOn F.subtype.toAffineMap P := fun x _ y _ e => Subtype.ext e
  have hemb : IsPLEmbeddingOn P F.subtype.toAffineMap := isPLEmbeddingOn_affine hP _ hj
  have himage : F.subtype.toAffineMap '' P = W.space := hPW
  have hXW : F.subtype.toAffineMap '' X ⊆ W.space := himage ▸ image_mono hXP
  have hcpt : IsCompactPolyhedron (F.subtype.toAffineMap '' X) := by
    obtain ⟨T, hT, rfl⟩ := hX
    obtain ⟨img, himg, -⟩ := exists_imageComplex T F.subtype.toAffineMap
      (hj.mono hXP) fun s _ => ⟨F.subtype.toAffineMap, fun x _ => rfl⟩
    exact ⟨img T, (himg T subset_rfl).1 ▸ hT.image _, (himg T subset_rfl).2⟩
  have hloc : ∀ y ∈ F.subtype.toAffineMap '' X, ∃ m ∈ shadowModels,
      IsLocalModel (F.subtype.toAffineMap '' X) W.space m y := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hloc⟩ := hmodel x hx
    exact ⟨m, hm, himage ▸ hloc.image hemb hXP (hXP hx)⟩
  obtain ⟨hsimple, hflat⟩ := isPLSimplePolyhedron_of_isLocalModel (hXne.image _) hcpt hXW hloc
  exact ⟨_, hXW, hsimple, hflat, himage ▸
    polyhedronCollapses_image hemb subset_rfl (polyhedronCollapses_trans hPN hNX)⟩

end Geometry.SimplicialComplex
