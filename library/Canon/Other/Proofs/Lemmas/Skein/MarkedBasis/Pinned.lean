import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep

/-!
# Tangles with pinned ends

A tangle is pinned at points of the surface when its ends lie over them, one over each. A pinned
step of isotopy moves no end sideways; only the heights of the ends may change.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The ends of the tangle lie over the points `b`, one over each. -/
def Tangle.IsPinned (T : Tangle F) {k : ℕ} (b : Fin k → F) : Prop :=
  ∃ e : T.End ≃ Fin k, ∀ p, (T.endPoint p).proj.1 = b (e p)

/-- A step of isotopy of stated tangles in which every end stays over its point of the surface. -/
def StatedTangle.IsPinnedStep (α β : StatedTangle F) : Prop :=
  ∃ (a : Fin α.numLoops ≃ Fin β.numLoops) (a' : Fin α.numArcs ≃ Fin β.numArcs)
    (t : Fin α.numLoops ⊕ Fin α.numArcs → Bool)
    (G : Fin α.numLoops ⊕ Fin α.numArcs → ℝ × ℝ → FramedPoint F),
    (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (G c) (univ ×ˢ times c)) ∧
    (∀ x, IsTangle fun c u => G c (x, u)) ∧
    (∀ c, ∀ s ∈ times c, G c (0, s) = α.strands c s) ∧
    IsRenumbering a a' t (fun c u => G c (1, u)) β.strands ∧
    (∀ i e, β.state (a' i, xor (t (.inr i)) e) = α.state (i, e)) ∧
    ∀ x i e, (G (.inr i) (x, endTime e)).proj.1 = (α.arc i (endTime e)).proj.1

end Canon.Skein

end
