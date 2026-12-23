/-
The comparison of a series of links with the Kontsevich integral: the two interfaces.
-/
import Canon.Kontsevich.FramedLink
import Canon.Lemmas.Kontsevich.ClosedBraid.Framed
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.CircleClass
import Canon.Lemmas.StrandChord.BraidRepTwist

/-!
# The value of a series of links on closed braids in a thin ring

A series `Z` of links gives to every link with `k` components a series of Jacobi diagrams on `k`
circles; the intended one is the series of configuration space integrals, corrected on every
component for its Gauss integral.  Its value on closed braids in a thin ring and its invariance
under isotopy are the hypotheses from which it is the framed Kontsevich integral with framing
zero.

## Main definitions

* `LinkSeries`, `HasRingValue`, `AgreesWithKontsevich`
-/

open scoped Manifold
open Jacobi ChordDiagram StrandChord Braid

noncomputable section

namespace ConjectureProofs.RWKKT

/-- A series of Jacobi diagrams on the components of every link in `ℝ³`. -/
abbrev LinkSeries : Type 1 :=
  (k : ℕ) → Kontsevich.Link3 k → ℕ → TangleSpace ℂ (fun _ : Fin k => SiteKind.circle)

/-- A series of chord diagrams on circles as one of Jacobi diagrams on these circles. -/
def circleSeries {k : ℕ} (y : ChordDiagram.Space.Completed ℂ k) (d : ℕ) :
    TangleSpace ℂ (fun _ : Fin k => SiteKind.circle) :=
  SkeinStructure.LoopExpansion.circleClass ℂ k (y d : ChordDiagram.Space ℂ k)

/-- The connected sums of a series with `exp (c i Θ)` along all circles. -/
def frameBy {k : ℕ} (c : Fin k → ℂ) (y : ChordDiagram.Space.Completed ℂ k) :
    ChordDiagram.Space.Completed ℂ k :=
  (List.finRange k).foldr
    (fun i z => Space.Completed.connectedSum i (Kontsevich.framedIntegral.expTheta (c i)) z) y

/-- On the closed braid of a word of `γ` followed by `m` full twists the series is the closure of
the image of `γ` times one series `u` on all strands, corrected on every component for half of
its writhe plus `m` times its number of strands. -/
def HasRingValue (Z : LinkSeries) : Prop :=
  ∃ (Ψ : CompletedChordAlgebra ℂ (Fin 3)) (hΨ : IsAssociator ℂ Ψ)
    (u : CompletedChordAlgebra ℂ (Fin 1)) (m : ℤ),
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1 ∧
    ∀ (k N : ℕ) (γ : BraidGroup (N + 1)) (w : List (Fin (N + 1 - 1) × Bool))
      (f : Fin k → Fin (N + 1)) (C : Kontsevich.Link3 k), IsClosedBraidFrom w f C →
      BraidGroup.mk (N + 1) (FreeGroup.mk w) = γ * dualGarside (N + 1) ^ ((N + 1 : ℤ) * m) →
      ∀ (comp : Fin (N + 1) → Fin k) (o : Fin k → List (Fin (N + 1)))
        (G : ChordDiagram.Space.Completed ℂ k),
      (∀ s i, s ∈ o i ↔ comp s = i) → (∀ i, (o i).Nodup) → (∀ i, f i ∈ o i) →
      (∀ i, (o i).map (strandPerm w) = (o i).rotate 1) →
      (∀ d, (G d : ChordDiagram.Space ℂ k) = ChordAlgebra.closures ℂ comp o
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (N + 1))) d
          ((braidRep hΨ (N + 1) γ).left.val *
            CompletedChordAlgebra.pull ℂ (fun _ => some 0) u))) →
      Z k C = circleSeries (frameBy (fun i => -((ReshetikhinTuraev.linkingMatrix w
          (ReshetikhinTuraev.Component.mk w (f i)) (ReshetikhinTuraev.Component.mk w (f i)) +
            m * ((o i).length : ℤ) : ℤ) : ℂ) / 2) G)

/-- The series of a link is its Kontsevich integral with all framings zero. -/
def AgreesWithKontsevich (Z : LinkSeries) : Prop :=
  ∀ (k : ℕ) (C D : Kontsevich.Link3 k), C.IsotopicB D → D.IsMorse →
    Z k C = circleSeries (Kontsevich.finalFramedIntegral D 0)

/-- The series of a link does not change under isotopies. -/
def IsIsotopyInvariant (Z : LinkSeries) : Prop :=
  ∀ (k : ℕ) (C D : Kontsevich.Link3 k), C.IsotopicB D → Z k C = Z k D

end ConjectureProofs.RWKKT

end
