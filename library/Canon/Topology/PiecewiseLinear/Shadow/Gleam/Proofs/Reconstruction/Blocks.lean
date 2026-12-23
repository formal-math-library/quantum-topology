/-
The reconstruction of the manifold from bijections of the blocks of its shadow.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.VertexGraph
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Assembly
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.NhdGluing

/-!
# From blocks to manifolds

In the setting of two shadows, bijections of the blocks that extend the bijection of the shadows,
agree on common cells and keep orientations near the vertices give an orientation keeping
bijection of the manifolds that extends it.

## Main results

* `HandleCalculus.exists_manifold_derivedNhd`: the neighbourhood is a combinatorial manifold.
* `HandleCalculus.exists_bijOn_of_blocks`: the bijection of the manifolds.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]

/-- The derived neighbourhood of a shadow is the space of a combinatorial manifold. -/
theorem exists_manifold_derivedNhd {W T : SimplicialComplex ℝ E}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (ω : W.Orientation 4) {X : Set E}
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X)
    (hT : T.faces.Finite) (hTs : T.space = W.space) (hfull : fullSet T X = X)
    {c : Finset E → E} (hc : IsCentreMap T c) :
    ∃ P : SimplicialComplex ℝ E, P.IsCombinatorialManifoldWithBoundary 4 ∧
      P.space = derivedNhd T c X := by
  obtain ⟨g, hg, -⟩ := exists_bijOn_derivedNhd_of_collapses (m := 2) hW ω
    (disjoint_plBoundary_of_flat hX) hWX hT hTs hfull hc
  obtain ⟨P, hP, hPs⟩ := isCompactPolyhedron_derivedNhd (c := c) (V := X) hT
  obtain ⟨q, hq, -⟩ := exists_symm_space hW.1 hg
  exact ⟨P, isCombinatorialManifoldWithBoundary_of_bijOn hW hP (f := q) (hPs.symm ▸ hq), hPs⟩

/-- **The manifolds from the blocks.** -/
theorem exists_bijOn_of_blocks {W K : SimplicialComplex ℝ E} {W' K' : SimplicialComplex ℝ F}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (ω : W.Orientation 4)
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) (ω' : W'.Orientation 4)
    (hWc : ∀ s ∈ W.faces, s.card ≤ 5) (hW'c : ∀ s ∈ W'.faces, s.card ≤ 5)
    {X : Set E} (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X)
    {X' : Set F} (hX' : IsFlatSimpleSubpolyhedron X' W'.space)
    (hW'X : PolyhedronCollapses W'.space X') {f : E → F} (hf : MapsTo f X X')
    (hK : K.IsCombinatorialManifoldWithBoundary 4) (hK' : K'.IsCombinatorialManifoldWithBoundary 4)
    (hKW : IsSubdivision K W) (hKW' : IsSubdivision K' W')
    {c c₁ : Finset E → E} {c' c₁' : Finset F → F} (hc : IsCentreMap K c)
    (hc' : IsCentreMap K' c') (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hc₁' : IsCentreMap (derived K' c' hc') c₁') (hfull : fullSet K X = X)
    (hfull' : fullSet K' X' = X') (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s)) {H₀ : E → F}
    (hH₀ : IsPiecewiseAffineBijOn H₀
      (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ})
      (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2},
        dualCell (derived K' c' hc') c₁' {f (c τ)}))
    (hH₀f : EqOn H₀ f (X ∩
      ⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ}))
    (hH₀s : HasSign (inducedOrientation ω hWc hKW.exists_face)
      (inducedOrientation ω' hW'c hKW'.exists_face) H₀
      (⋃ τ ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2}, dualCell (derived K c hc) c₁ {c τ}) 1)
    (hH₀j : ∀ ρ ∈ (restrict K X).faces, ∀ σ ∈ (restrict K X).faces, ρ.card ≤ 2 → σ.card = 3 →
      ρ ⊆ σ → H₀ '' dualCell (derived K c hc) c₁ {c ρ, c σ} =
        dualCell (derived K' c' hc') c₁' {f (c ρ), f (c σ)})
    {H₂ : Finset E → E → F}
    (hH₂ : ∀ σ ∈ (restrict K X).faces, σ.card = 3 →
      IsPiecewiseAffineBijOn (H₂ σ) (dualCell (derived K c hc) c₁ {c σ})
          (dualCell (derived K' c' hc') c₁' {f (c σ)}) ∧
        EqOn (H₂ σ) f (X ∩ dualCell (derived K c hc) c₁ {c σ}) ∧
        ∀ ρ ∈ (restrict K X).faces, ρ.card ≤ 2 → ρ ⊆ σ →
          EqOn (H₂ σ) H₀ (dualCell (derived K c hc) c₁ {c ρ, c σ})) :
    ∃ g : E → F, IsPiecewiseAffineBijOn g W.space W'.space ∧ HasSign ω ω' g W.space 1 ∧
      EqOn g f X := by
  have hT : (derived K c hc).faces.Finite := finite_derived hK.1
  have hT' : (derived K' c' hc').faces.Finite := finite_derived hK'.1
  have hTs : (derived K c hc).space = W.space :=
    (isSubdivision_derived hc).space_eq.trans hKW.space_eq
  have hTs' : (derived K' c' hc').space = W'.space :=
    (isSubdivision_derived hc').space_eq.trans hKW'.space_eq
  have hX₁ := fullSet_derived hc hfull
  have hX₁' := fullSet_derived hc' hfull'
  obtain ⟨P, hP, hPN⟩ := exists_manifold_derivedNhd hW ω hX hWX hT hTs hX₁ hc₁
  obtain ⟨H, hH, hHs, hHf⟩ := exists_bijOn_derivedNhd_of_blocks hc hc' hK.1 hK'.1
    (fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hK hs)
    (fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hK' hs)
    _ _ hc₁ hc₁' hfull hX₁ hfull' hiso hcc
    (fun s hs ↦ card_le_three_of_subset hfull hX.1 hs.1 hs.2) hP hPN hH₀ hH₀f hH₀s hH₀j hH₂
  obtain ⟨Q, hQ, hQs⟩ :=
    isCompactPolyhedron_derivedNhd (T := derived K' c' hc') (c := c₁') (V := X') hT'
  have hsign : HasSign ω ω' H P.space 1 :=
    HasSign.of_induced hW.1 hWc hW'c hK.1 hK'.1 hKW hKW' hP.1
      (hPN.trans_subset ((derivedNhd_subset_space hc₁).trans
        (isSubdivision_derived hc).space_eq.subset))
      hQ (hQs.trans_subset ((derivedNhd_subset_space hc₁').trans
        (isSubdivision_derived hc').space_eq.subset)) (by rwa [hPN, hQs]) (by rwa [hPN])
  exact exists_bijOn_of_nhd hW ω hX hWX hW' ω' hX' hW'X hf hT hTs hX₁ hc₁ hT' hTs' hX₁' hc₁' hH
    (hPN ▸ hsign) hHf

end HandleCalculus
