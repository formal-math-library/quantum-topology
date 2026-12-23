/-
The virtual Hopf link in the thickened torus.
-/
import Canon.Lemmas.Links2.VirtualLink.ProductCurve
import Canon.Published2.VirtualLink.SurfaceLink
import Canon.Surface.Torus

/-!
# The virtual Hopf link in the thickened torus

A meridian and a longitude of the torus meet in one point.  At different heights in the thickened
torus they form a link whose diagram on the torus has a single crossing, the virtual Hopf link.

## Main definitions

* `Published2.VirtualLink.hopf ha hb hab`: the virtual Hopf link, with the meridian at the height
  `a` and the longitude at the height `b`.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.VirtualLink

/-- The **virtual Hopf link** in the thickened torus `(S¹ × S¹) × [0, 1]`: its first component is
the meridian `t ↦ (exp (i t), 1)` at the height `a`, its second component the longitude
`t ↦ (1, exp (i t))` at another height `b`.  Over the torus the two components cross once.

See more: carter-kamada-saito-stable-equivalence p.7
See more: boden-karimi-classical-results-alternating p.5
Convention: the torus has its standard orientation, so the link is positive if the meridian is the upper component, `b < a`, and negative if `a < b`. -/
def hopf {a b : unitInterval} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hab : a ≠ b) :
    Virtual.SurfaceLink :=
  have hexp (t : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    Manifold.mdifferentiableAt_circleExp t
  have hinj {s t : ℝ} (h : Circle.exp s = Circle.exp t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    exact ⟨k, by rw [hk, add_sub_cancel_left]⟩
  ofConnected (by simp) Surface.torusOrientation (n := 2)
    { toFun := ![fun t => ((Circle.exp t, 1), a), fun t => ((1, Circle.exp t), b)]
      contMDiff' := Fin.forall_fin_two.2 ⟨(contMDiff_circleExp.prodMk contMDiff_const).prodMk
        contMDiff_const, (contMDiff_const.prodMk contMDiff_circleExp).prodMk contMDiff_const⟩
      periodic' := Fin.forall_fin_two.2 ⟨fun t => by simp, fun t => by simp⟩
      mfderiv_ne_zero' := Fin.forall_fin_two.2
        ⟨fun t => mfderiv_prodMk_ne_zero_left ((hexp t).prodMk mdifferentiableAt_const)
          mdifferentiableAt_const (mfderiv_prodMk_ne_zero_left (hexp t) mdifferentiableAt_const
            (Manifold.mfderiv_circleExp_ne_zero t)),
          fun t => mfderiv_prodMk_ne_zero_left (mdifferentiableAt_const.prodMk (hexp t))
          mdifferentiableAt_const (mfderiv_prodMk_ne_zero_right mdifferentiableAt_const (hexp t)
            (Manifold.mfderiv_circleExp_ne_zero t))⟩
      injective' := Fin.forall_fin_two.2
        ⟨Fin.forall_fin_two.2 ⟨fun s t h => ⟨rfl, hinj (congrArg (fun p => p.1.1) h)⟩,
            fun s t h => absurd (congrArg Prod.snd h) hab⟩,
          Fin.forall_fin_two.2 ⟨fun s t h => absurd (congrArg Prod.snd h) hab.symm,
            fun s t h => ⟨rfl, hinj (congrArg (fun p => p.1.2) h)⟩⟩⟩ }
    (Fin.forall_fin_two.2 ⟨fun _ => ha, fun _ => hb⟩)

end Published2.VirtualLink
