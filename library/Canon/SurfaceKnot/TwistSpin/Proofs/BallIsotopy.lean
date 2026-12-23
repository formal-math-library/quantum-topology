/-
The knotted part of a twist-spun trefoil's arc.
-/
import Canon.SurfaceKnot.TwistSpin.Proofs.BallArc
import Canon.SurfaceKnot.TwistSpin.Proofs.TrefoilClosure

/-!
# The arc of a trefoil in the ball

The knotted part of an arc whose knot is a trefoil is carried onto one of the two arcs `ballArc`
by a family of diffeomorphisms supported in the ball.
-/

noncomputable section

open Real Set Metric
open Canon.Tie

namespace SurfaceKnot.TwistSpun

/-- An arc with a trefoil as its knot is one of the two model arcs up to diffeomorphisms
supported in the ball. -/
theorem exists_supportedFamily_ballArc (c : TwistSpinArc)
    (hc : c.knot.IsotopicB Knot.leftTrefoil ∨ c.knot.IsotopicB Knot.rightTrefoil) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Manifold.IsSupportedFamily (ball twistCentre 1) Θ ∧
        Θ 1 '' (c.knot 0 '' Icc (π / 3) (2 * π / 3)) = ballArc σ '' Icc (-1) 1 := by
  obtain ⟨ℓ, R, U, χ, t, N, hℓ, hR, hU, hN, hNc, himg⟩ := c.exists_longKnot
  obtain ⟨R', P, χ', t', M, M', hR', hP, hℓ₁, hM, hMl, hℓ₂, hM', hMr⟩ := exists_isTie_trefoils
  have key : ∀ σ M₀, IsLongKnot R' (signedArc σ) → IsTie P χ' t' (signedArc σ) M₀ →
      N.1.IsIsotopic M₀.1 → ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        Manifold.IsSupportedFamily (ball twistCentre 1) Θ ∧
          Θ 1 '' (c.knot 0 '' Icc (π / 3) (2 * π / 3)) = ballArc σ '' Icc (-1) 1 := by
    intro σ M₀ hσ hM₀ h
    rw [← himg]
    exact exists_supportedFamily_of_isLongIsotopic hℓ hσ hR hR'
      ((isLongIsotopic_iff_isIsotopic hU hP hN hM₀).2 h)
  rcases hc with hc | hc
  · exact ⟨1, one_pow 2, key 1 M hℓ₁ hM
      ((hNc.trans (Knot.Link.isIsotopic_toPeriodOne hc)).trans hMl.symm)⟩
  · exact ⟨-1, by norm_num, key (-1) M' hℓ₂ hM'
      ((hNc.trans (Knot.Link.isIsotopic_toPeriodOne hc)).trans hMr.symm)⟩

end SurfaceKnot.TwistSpun
