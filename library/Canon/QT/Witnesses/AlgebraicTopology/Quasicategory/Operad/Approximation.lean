import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation.Sanity

universe u

open CategoryTheory Simplicial

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Approximation

/-- The object `(⟨2⟩, 2)` of `Γ∗` (HA Construction 2.4.3.1): the pointed set `⟨2⟩` with the
marked element `2 ∈ ⟨2⟩°` (`Fin` index `1`). -/
def markedTwoTwo : FinPointed.Marked := ⟨2, 1⟩

/-- The active map `⟨2⟩ → ⟨1⟩` sending both `1, 2` to `1` is a morphism `(⟨2⟩, 2) → (⟨1⟩, 1)`
of `Γ∗`. -/
def markedTwoTwo_fold : markedTwoTwo ⟶ (⟨1, 0⟩ : FinPointed.Marked) :=
  ⟨FinPointed.fold 2, rfl⟩

/-- The object `(⟨1⟩, ⟨2⟩)` of `Fin∗^⊔` (HA Construction 2.4.4.1): a sequence of length two in
`Fin∗`, the source of `Φ : N(Fin∗^⊔) → N(Fin∗)` at `⟨1 + 2⟩`. -/
def amalgOneTwo : Amalg FinPointed := ⟨2, ![FinPointed.of 1, FinPointed.of 2]⟩

/-- The length of `amalgOneTwo` is two. -/
theorem amalgOneTwo_len : amalgOneTwo.len = 2 := rfl

/-- The least system of `Δ[1]` (its equivalences: the edges with equal endpoints), HA
Construction 4.1.7.1; it is `ApproximationSanity.loopSystem`. -/
def leastSystemDeltaOne : SSet.System (Δ[1] : SSet.{u}) := ApproximationSanity.loopSystem

/-- The object `(Δ¹, all edges)` of `WCat` (HA Construction 4.1.7.1): the quasi-category `Δ¹`
with every edge marked, whose localisation inverts `0 → 1`. -/
def deltaOneAllEdges : SSet.WCat.{u} :=
  ⟨ApproximationSanity.stdSimplexOneQCat, ApproximationSanity.allEdges _⟩

/-- The object `G(Δ¹) = (Δ¹, equivalences)` of `WCat`. -/
def deltaOneLeast : SSet.WCat.{u} :=
  ⟨ApproximationSanity.stdSimplexOneQCat, ApproximationSanity.loopSystem⟩

/-- The identity of `Δ¹` is a morphism `G(Δ¹) → (Δ¹, all edges)` of `WCat`. -/
def deltaOneLeast_to_allEdges : deltaOneLeast.{u} ⟶ deltaOneAllEdges.{u} :=
  ⟨𝟙 _, fun _ _ => trivial⟩

end QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Approximation

