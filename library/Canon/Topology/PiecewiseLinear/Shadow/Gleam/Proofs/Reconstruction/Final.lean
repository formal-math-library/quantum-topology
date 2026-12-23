/-
The reconstruction of a manifold from its shadow and gleams.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.LastTriangle
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.DiscEdges
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Reconstruct
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Reduction

/-!
# The gleams determine the manifold

A piecewise affine bijection of two shadows that keeps the gleams extends to an orientation
keeping bijection of the manifolds.

## Main results

* `HandleCalculus.exists_bijOn_of_gleam`: in spaces of finite dimension.
* `HandleCalculus.exists_plEquiv_of_gleam`: in normed spaces of any dimension.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (restrict fullSet IsVertexIso)

namespace HandleCalculus

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]

/-- **Reconstruction in spaces of finite dimension.** -/
theorem exists_bijOn_of_gleam (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (W' : SimplicialComplex ℝ F) (ω' : W'.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hW' : W'.IsCombinatorialManifoldWithBoundary 4)
    (X : Set E) (X' : Set F) (f : E → F) (hX : IsFlatSimpleSubpolyhedron X W.space)
    (hWX : PolyhedronCollapses W.space X) (hX' : IsFlatSimpleSubpolyhedron X' W'.space)
    (hW'X : PolyhedronCollapses W'.space X') (hf : IsPiecewiseAffineBijOn f X X')
    (hgleam : ∀ x ∈ discPoints X, ∀ (L : RegionLineField ω X (regionAt X x))
      (L' : RegionLineField ω' X' (regionAt X' (f x))), L.gleam = L'.gleam) :
    ∃ g : E → F, IsPiecewiseAffineBijOn g W.space W'.space ∧ HasSign ω ω' g W.space 1 ∧
      EqOn g f X := by
  obtain ⟨K, K', c, c', hc, hc', c₁, c₁', hc₁, hc₁', hK, hK', hKW, hKW', hfull, hfull', -, -,
    hiso, haff, hcc, -, hcent, hdisc⟩ := exists_derived_setting_discEdge hW hX hW' hX' hf
  have hWc : ∀ s ∈ W.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hW hs
  have hW'c : ∀ s ∈ W'.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hW' hs
  have hXK : IsFlatSimpleSubpolyhedron X K.space := hKW.space_eq.symm ▸ hX
  have hXK' : IsFlatSimpleSubpolyhedron X' K'.space := hKW'.space_eq.symm ▸ hX'
  exact exists_bijOn_of_moves hW ω hW' ω' hWc hW'c hX hWX hX' hW'X hf hK hK' hKW hKW' hfull hfull'
    hiso haff hcc hc₁ hc₁' hcent
    (fun H hH e σ σ' he hec hσ hσc hσ' hσ'c hne heσ heσ' honly ↦
      exists_blockExtends_move hK hK' hXK hXK' hfull hfull' hiso hf haff hcc hc₁ hc₁' hcent hH he
        hec hσ hσc hσ' hσ'c hne heσ heσ' honly)
    fun H hH σ₀ hσ₀ hσ₀c hothers ↦
      exists_last_blockExtends hW ω hW' ω' hWc hW'c hK hK' hKW hKW' hX hX' hfull hfull' hiso hf
        haff hcc hc₁ hc₁' hcent hH hσ₀ hσ₀c hothers hgleam (hdisc σ₀ hσ₀ hσ₀c)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **The gleams determine the manifold.** -/
theorem exists_plEquiv_of_gleam
    (W : SimplicialComplex ℝ E) (ω : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (X : Set E)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X) :
    ∀ (W' : SimplicialComplex ℝ F) (ω' : W'.Orientation 4) (T : SimplicialComplex ℝ E)
      (T' : SimplicialComplex ℝ F) (e : PLEquiv T T'),
      W'.IsCombinatorialManifoldWithBoundary 4 → T.space = X →
      IsFlatSimpleSubpolyhedron T'.space W'.space → PolyhedronCollapses W'.space T'.space →
      (∀ (x : T.space), (x : E) ∈ discPoints X →
        ∀ (L : RegionLineField ω X (regionAt X x))
          (L' : RegionLineField ω' T'.space (regionAt T'.space (e.toEquiv x))),
          L.gleam = L'.gleam) →
      ∃ Φ : PLEquiv W W', ω.IsPreservedBy ω' Φ ∧
        (∀ (x : T.space) (hx : (x : E) ∈ W.space), (Φ.toEquiv ⟨x, hx⟩ : F) = e.toEquiv x) ∧
        ∀ w : W.space,
          (w : E) ∈ (W.boundary 4).space ↔ (Φ.toEquiv w : F) ∈ (W'.boundary 4).space :=
  exists_plEquiv_of_finiteDimensional
    (fun W ω W' ω' hW hW' X X' f hX hWX hX' hW'X hf hgleam ↦
      exists_bijOn_of_gleam W ω W' ω' hW hW' X X' f hX hWX hX' hW'X hf hgleam) W ω hW hX hWX

end HandleCalculus
