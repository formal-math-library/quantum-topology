import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapePieces
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Theories

/-!
# The boundary of a birth from its two halves

For a target, the boundary of a birth is read from configurations with fillers as soon as the two
halves move in theories of configurations with their outer part read from configurations, and a
family on the cut shape extends both and agrees on the boundary with the births up to homotopy.
The reading is that of every compatible theory.

## Main results

* `TangleGeneral.DimensionOne.exists_reading_of_halves`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)
open CartesianMonoidalCategory (lift fst)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (relBoundary)
open TangleGeneral.Values (configurationFiller)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k : ℕ} {S Q : SSet.{0}} {Z V W A B : Diagram (k + 1)}

/-- **The boundary of a birth is read from its two halves.**  `G` is locally `P₀` with the cell
`i` attached, drawn by `h`; the halves move in `G` by `x₁` and their outer part in `V` by `x₀`,
read from configurations by `α`; `z` is a family on the cut shape extending both, homotopic on the
boundary to `ρ`. -/
theorem exists_reading_of_halves (hZ : Local.IsTarget Z) {b : A ⋙ tensorRight S ⟶ V} {i : A ⟶ B} {c : B ⋙ tensorRight S ⟶ W} {j : V ⟶ W}
    (w₁ : b ≫ j = Functor.whiskerRight i (tensorRight S) ≫ c)
    {β : Q ⟶ mapSpace A Z} (e : S ⊗ mapSpace V Z ⟶ Q)
    (he : e ≫ β = mapSpace.tensorEquiv A Z S _ (mapSpace.precomp b Z))
    -- theories
    {P₀ G : Diagram (k + 1)} {a : A ⟶ P₀} {u : P₀ ⟶ G} {κ : B ⟶ G} (wκ : a ≫ u = i ≫ κ)
    [Mono (pushout.desc u κ wκ)] (hG : Local.IsLocal (pushout.desc u κ wκ))
    {g : P₀ ⋙ tensorRight S ⟶ V} {h : G ⋙ tensorRight S ⟶ W}
    (hg : g ≫ j = Functor.whiskerRight u (tensorRight S) ≫ h)
    (hc : Functor.whiskerRight κ (tensorRight S) ≫ h = c)
    (γ : Q ⟶ mapSpace P₀ Z) (hγa : γ ≫ mapSpace.precomp a Z = β)
    (hγ : e ≫ γ = mapSpace.tensorEquiv P₀ Z S _ (mapSpace.precomp g Z))
    (σ : Q ⟶ S) (hσ : e ≫ σ = fst S (mapSpace V Z))
    -- the halves
    {x₁ : halfPieces k ⋙ tensorRight S ⟶ G}
    {y : (halfOverlap k).toDiagram ⋙ tensorRight S ⟶ P₀}
    (hy : Functor.whiskerRight (halfOverlap k).ι (tensorRight S) ≫ x₁ = y ≫ u)
    {x₀ : (birthShapeOuter k).toDiagram ⋙ tensorRight S ⟶ V}
    (α : Q ⟶ mapSpace (birthShapeOuter k).toDiagram Z)
    (hα : e ≫ α = mapSpace.tensorEquiv _ Z S _ (mapSpace.precomp x₀ Z))
    (hαy : α ≫ mapSpace.precomp (Sub.lift ((halfOverlap k).ι ≫ halfPiecesMap k)
      (birthShapeOuter k) fun z ↦ z.2) Z = lift σ γ ≫ valueAt y)
    -- the family on the shape
    {z : (birthShape k).toDiagram ⋙ tensorRight S ⟶ W}
    (hz₀ : Functor.whiskerRight
      (Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k))) (tensorRight S) ≫ z =
        x₀ ≫ j)
    (hz₁ : Functor.whiskerRight (Sub.lift (halfPiecesMap k) (birthShape k)
      fun w ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces w)) (tensorRight S) ≫ z =
        overParameter x₁ ≫ h)
    {ρ : (relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).toDiagram ⋙
      tensorRight S ⟶ W}
    (hρ : Canon.IsHomotopic
      (mapSpace.precomp (Functor.whiskerRight (boundaryToShape k) (tensorRight S) ≫ z) Z)
      (mapSpace.precomp ρ Z)) :
    ∃ φ : pullback β (mapSpace.precomp i Z) ⟶
        mapSpace (relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).toDiagram Z,
      Canon.IsHomotopic
        ((mapSpace.tensorEquiv _ Z S _).symm (configurationFiller w₁ e he ≫ φ))
        (mapSpace.precomp ρ Z) ∧
      ∀ {L : SSet.{0}} (ψ : L ⟶ pullback β (mapSpace.precomp i Z)) (θ : L ⟶ mapSpace G Z)
        (q : L ⟶ mapSpace (birthShape k).toDiagram Z),
        θ ≫ mapSpace.precomp u Z = ψ ≫ pullback.fst β (mapSpace.precomp i Z) ≫ γ →
        θ ≫ mapSpace.precomp κ Z = ψ ≫ pullback.snd β (mapSpace.precomp i Z) →
        q ≫ mapSpace.precomp
            (Sub.homOfLE ((birthShapeOuter_le k).trans (birthShapeSplit_le k))) Z =
          ψ ≫ pullback.fst β (mapSpace.precomp i Z) ≫ α →
        q ≫ mapSpace.precomp (Sub.lift (halfPiecesMap k) (birthShape k)
            fun w ↦ birthShapeSplit_le k _ (mem_birthShapeSplit_halfPieces w)) Z =
          lift (ψ ≫ pullback.fst β (mapSpace.precomp i Z) ≫ σ) θ ≫ valueAt x₁ →
        Canon.IsHomotopic (ψ ≫ φ) (q ≫ mapSpace.precomp (boundaryToShape k) Z) := by
  have := mono_halvesDesc k
  obtain ⟨φ, hφ, hθ⟩ := exists_birthReading hZ.fibrant w₁ e he wκ (hG Z hZ) hg hc γ hγa hγ σ hσ
    (halves_comm k) (isLocal_halvesDesc k Z hZ) hy α hα hαy hz₀ hz₁ (r := boundaryToShape k) rfl
  exact ⟨φ, hφ.trans hρ, hθ⟩

end TangleGeneral.DimensionOne
