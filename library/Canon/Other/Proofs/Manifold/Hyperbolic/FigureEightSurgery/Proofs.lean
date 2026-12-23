import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Classification
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Existence
import Canon.Other.Proofs.Knot.Families.FigureEight
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Manifold.Hyperbolic.Basic

/-!
# Surgery on the figure eight knot: proofs
-/

noncomputable section

namespace Canon

open OnePoint UpperHalfSpace3.FigureEight

/-- Thurston's theorem on the figure eight knot.

Route: Thurston's, with the knot complement the orbit space of the figure-eight group. Every
surgery is a filling of the truncated orbit space (`Surgery.exists_isDehnFilling_truncatedCore`;
new here, handle straightening `Smoothing.handleStraightens` recognises topological solid tori).
Complex conjugation, in place of a reversal of the knot complement, exchanges mirror slopes
(`Surgery.isDehnFilling_mirror`). Instead of tracing the boundary of the surgery invariant, an open
mapping argument on positive shapes realises each non-exceptional pair (`Surgery.exists_mem_strip`,
`Surgery.exists_isDevelopedEnds`), and the completion is the filling
(`Surgery.isHyperbolicThreeManifold_of_isDevelopedEnds`). The six exceptions, which the source only
claims, have no uniformizing group (`not_isHyperbolicThreeManifold_of_exceptional`). -/
theorem isHyperbolicThreeManifold_figureEight_surgery_iff_proved (L : Link)
    (hL : L.IsFigureEight) :
    ∀ p q : ℤ, IsCoprime p q →
      let coefficient (a b : ℤ) : OnePoint ℚ := if b = 0 then ∞ else ((a : ℚ) / b : ℚ)
      (∃ (N : Type) (_ : TopologicalSpace N),
        IsRationalSurgery L.sphereImage (coefficient p q) N) ∧
      ∀ (N : Type) [TopologicalSpace N], IsRationalSurgery L.sphereImage (coefficient p q) N →
        (∀ p' q' : ℤ, |p'| = |p| → |q'| = |q| → ∀ (N' : Type) [TopologicalSpace N'],
          IsRationalSurgery L.sphereImage (coefficient p' q') N' → Nonempty (N ≃ₜ N')) ∧
        (IsHyperbolicThreeManifold N ↔
          (|p|, |q|) ∉ ({(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} : Finset (ℤ × ℤ))) := by
  intro p q hpq coefficient
  obtain ⟨N₀, i, -, h₀⟩ := hL.exists_isRationalSurgery (coefficient p q)
  refine ⟨⟨N₀, i, h₀⟩, fun N _ hN => ?_⟩
  exact Surgery.nonempty_homeomorph_and_isHyperbolic_iff hL hpq hN

end Canon

end
