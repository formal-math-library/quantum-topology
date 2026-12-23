/-
Reconstruction of the manifold from moves and last triangles of the regions.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.LowUnion
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.LowExtension
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Blocks
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Distribution

/-!
# From low extensions to manifolds

In the setting of two shadows a low extension always exists.  If moves along disc edges mend the
triangles one at a time and the last triangle of each region extends as soon as the others do,
some low extension extends over all blocks, and so to the manifolds.

## Main results

* `HandleCalculus.exists_isLowExtension`: the low extension.
* `HandleCalculus.exists_bijOn_of_moves`: the bijection of the manifolds.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (restrict fullSet IsVertexIso)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E} {X' : Set F}
  {f : E → F}

/-- Low extensions exist. -/
theorem exists_isLowExtension (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hK' : K'.IsCombinatorialManifoldWithBoundary 4) (ω : K.Orientation 4) (ω' : K'.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hX' : IsFlatSimpleSubpolyhedron X' K'.space)
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X')) (hf : IsPiecewiseAffineBijOn f X X')
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r)) :
    ∃ H, IsLowExtension hc hc' c₁ c₁' ω ω' X f H := by
  obtain ⟨H, h, hHf, hHs, hHj⟩ := exists_lowUnion hK hK' ω ω' hX hX' hfull hfull' hiso hf haff hcc
    hc₁ hc₁' hcent
  exact ⟨H, h, hHf, hHs, fun ρ hρ hρc ↦ by simpa using hHj ρ hρ ρ hρ hρc subset_rfl,
    fun ρ hρ σ hσ hρc _ hρσ ↦ hHj ρ hρ σ hσ hρc hρσ⟩

/-- **From moves and last triangles to the manifolds.** -/
theorem exists_bijOn_of_moves {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F}
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (ω : W.Orientation 4)
    (hW' : W'.IsCombinatorialManifoldWithBoundary 4) (ω' : W'.Orientation 4)
    (hWc : ∀ s ∈ W.faces, s.card ≤ 5) (hW'c : ∀ s ∈ W'.faces, s.card ≤ 5)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (hWX : PolyhedronCollapses W.space X)
    (hX' : IsFlatSimpleSubpolyhedron X' W'.space) (hW'X : PolyhedronCollapses W'.space X')
    (hf : IsPiecewiseAffineBijOn f X X') (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hK' : K'.IsCombinatorialManifoldWithBoundary 4) (hKW : IsSubdivision K W)
    (hKW' : IsSubdivision K' W') (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    (hmove : ∀ H, IsLowExtension hc hc' c₁ c₁' (inducedOrientation ω hWc hKW.exists_face)
        (inducedOrientation ω' hW'c hKW'.exists_face) X f H →
      ∀ e σ σ', e ∈ (restrict K X).faces → e.card = 2 → σ ∈ (restrict K X).faces → σ.card = 3 →
      σ' ∈ (restrict K X).faces → σ'.card = 3 → σ ≠ σ' → e ⊆ σ → e ⊆ σ' →
      (∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ') →
      ∃ H', IsLowExtension hc hc' c₁ c₁' (inducedOrientation ω hWc hKW.exists_face)
          (inducedOrientation ω' hW'c hKW'.exists_face) X f H' ∧
        BlockExtends hc hc' c₁ c₁' X f σ H' ∧
        ∀ τ ∈ (restrict K X).faces, τ.card = 3 → ¬ e ⊆ τ →
          BlockExtends hc hc' c₁ c₁' X f τ H → BlockExtends hc hc' c₁ c₁' X f τ H')
    (hlast : ∀ H, IsLowExtension hc hc' c₁ c₁' (inducedOrientation ω hWc hKW.exists_face)
        (inducedOrientation ω' hW'c hKW'.exists_face) X f H →
      ∀ σ₀ ∈ (restrict K X).faces, σ₀.card = 3 →
      (∀ τ ∈ (restrict K X).faces, τ.card = 3 → τ ≠ σ₀ → c τ ∈ regionAt X (c σ₀) →
        BlockExtends hc hc' c₁ c₁' X f τ H) →
      BlockExtends hc hc' c₁ c₁' X f σ₀ H) :
    ∃ g : E → F, IsPiecewiseAffineBijOn g W.space W'.space ∧ HasSign ω ω' g W.space 1 ∧
      EqOn g f X := by
  have hXK : IsFlatSimpleSubpolyhedron X K.space := hKW.space_eq.symm ▸ hX
  have hXK' : IsFlatSimpleSubpolyhedron X' K'.space := hKW'.space_eq.symm ▸ hX'
  obtain ⟨H₀, hH₀⟩ := exists_isLowExtension hK hK' (inducedOrientation ω hWc hKW.exists_face)
    (inducedOrientation ω' hW'c hKW'.exists_face) hXK hXK' hfull hfull' hiso hf haff hcc hc₁ hc₁'
    hcent
  obtain ⟨H, hH, hall⟩ := exists_forall_triangle (Ext := BlockExtends hc hc' c₁ c₁' X f) hK.1 hfull
    hX.1 hc hH₀ hmove hlast
  have hchoice : ∀ σ, ∃ H₂ : E → F, σ ∈ (restrict K X).faces → σ.card = 3 →
      IsPiecewiseAffineBijOn H₂ (dualCell (derived K c hc) c₁ {c σ})
          (dualCell (derived K' c' hc') c₁' {f (c σ)}) ∧
        EqOn H₂ f (X ∩ dualCell (derived K c hc) c₁ {c σ}) ∧
        ∀ ρ ∈ (restrict K X).faces, ρ.card ≤ 2 → ρ ⊆ σ →
          EqOn H₂ H (dualCell (derived K c hc) c₁ {c ρ, c σ}) := fun σ ↦ by
    by_cases h : σ ∈ (restrict K X).faces ∧ σ.card = 3
    · obtain ⟨H₂, hH₂⟩ := hall σ h.1 h.2
      exact ⟨H₂, fun _ _ ↦ hH₂⟩
    · exact ⟨H, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
  choose H₂ hH₂ using hchoice
  exact exists_bijOn_of_blocks hW ω hW' ω' hWc hW'c hX hWX hX' hW'X hf.bijOn.mapsTo hK hK' hKW
    hKW' hc hc' hc₁ hc₁' hfull hfull' hiso hcc hH.bijOn hH.eqOn hH.sign hH.image hH₂

end HandleCalculus
