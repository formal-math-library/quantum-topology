import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OfPieces
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic

/-!
# The square of a flat coupon of a tangle

On its square a flat coupon has the derivative of the rectangle that it is.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon}

/-- On its square a flat coupon has the derivative of the rectangle. -/
lemma differential_coupon_of_flat {c : Fin G.numCoupons} {q : Space} {r h : ℝ}
    (hq : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c p = flatCoupon q r h p) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (w : ℝ × ℝ) :
    (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G.coupon c) p w : Space) =
      (r * w.1) • EuclideanSpace.single 0 1 + (h * w.2) • EuclideanSpace.single 1 1 := by
  have hs : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) p := by
    rw [Icc_prod_eq]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) p
      (by rwa [Icc_prod_eq] at hp)
  have h1 : DifferentiableAt ℝ (G.coupon c) p :=
    ((contMDiff_iff_contDiff.1 (G.smooth_coupon c)).differentiable (by simp)) p
  have h2 : DifferentiableAt ℝ (flatCoupon q r h) p :=
    ((RibbonExamples.contDiff_flatCoupon q r h).differentiable (by simp)) p
  rw [← RibbonExamples.differential_flatCoupon q r h p w, differential, differential,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, ← h1.fderivWithin hs, ← h2.fderivWithin hs,
    fderivWithin_congr hq (hq p hp)]

end Canon.Skein.RibbonTangle

end
