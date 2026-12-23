/-
Positive product charts of triangle blocks and the turning of maps in them.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.PositiveChart

/-!
# Product charts of triangle blocks

A chart of the block of a triangle splits it into the part inside and the part around.  A map that
keeps the cells over the rim of the part inside turns the part around a number of times for each
turn along the rim.

## Main definitions and results

* `ShadowSignature.IsTriangleChart`: product charts.
* `ShadowSignature.HasBlockTurning`: the turning of a map in a chart.
* `ShadowSignature.exists_positiveTriangleChart`: positive product charts exist.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet)
open Canon.MarkedSphere (toComplex)
open HandleCalculus

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}

/-- A chart of the block of `σ` by the cube, the product of the squares `α` inside and `β`
around. -/
structure IsTriangleChart (hc₁ : IsCentreMap (derived K c hc) c₁) (X : Set E) (σ : Finset E)
    (g : (Fin 4 → ℝ) → E) (α β : (Fin 2 → ℝ) → E) : Prop where
  /-- It is a bijection onto the block. -/
  bijOn : IsPiecewiseAffineBijOn g (Icc (-1) 1) (dualCell (derived K c hc) c₁ {c σ})
  /-- The square inside. -/
  bijOn_low : IsPiecewiseAffineBijOn α (plBall 2)
    (chainSet (derived K c hc) c₁ (lowChains K c σ))
  /-- Its middle is the centre. -/
  low_zero : α 0 = c σ
  /-- Its boundary is the rim. -/
  low_rim : α '' plSphere 1 = chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})
  /-- The square around. -/
  bijOn_up : IsPiecewiseAffineBijOn β (plBall 2) (chainSet (derived K c hc) c₁ (upChains K c σ))
  /-- Its middle is the centre. -/
  up_zero : β 0 = c σ
  /-- Its boundary is the rim around. -/
  up_rim : β '' plSphere 1 = chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}})
  /-- The chart is the product of the squares. -/
  split : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, splitMap σ hc₁ (g q) =
    (α (toComplex.symm (LineField.planeCoord q)), β (toComplex.symm (normalCoord q)))
  /-- The polyhedron is the plane of the part inside. -/
  mem_iff : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0

/-- The map `H` turns the normal coordinate of `g` by `n` for each turn of the plane one on the
rim. -/
def HasBlockTurning (g : (Fin 4 → ℝ) → E) (H : E → E) (n : ℝ) : Prop :=
  ∀ γ : unitInterval → ℂ, Continuous γ → (∀ t, toComplex.symm (γ t) ∈ plSphere 1) → γ 1 = γ 0 →
    ∀ z : ℂ, toComplex.symm z ∈ plBall 2 → z ≠ 0 →
      Complex.logChange (fun t : unitInterval => normalCoord
        (Function.invFunOn g (Icc (-1) 1) (H (g (LineField.sheetCoord.symm (γ t, z)))))) =
        n * Complex.logChange γ

/-- **Positive product charts.** -/
theorem exists_positiveTriangleChart [FiniteDimensional ℝ E]
    (hK : K.IsCombinatorialManifoldWithBoundary 4) (ω : K.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
    (hc₁ : IsCentreMap (derived K c hc) c₁) {σ : Finset E} (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3)
    (hσX : (σ : Set E) ⊆ X) :
    ∃ g α β, IsTriangleChart hc₁ X σ g α β ∧ ω.IsPositiveCube g := by
  obtain ⟨g, α, β, hpos, hg, hα, hα0, hαR, hβ, hβ0, hβR, hsplit, hgX, -, -⟩ :=
    exists_positive_triangleChart hK ω hK rfl hX hfull hc₁ hσ hσ3 hσX
  exact ⟨g, α, β, ⟨hg, hα, hα0, hαR, hβ, hβ0, hβR, hsplit, hgX⟩, hpos⟩

end ShadowSignature
