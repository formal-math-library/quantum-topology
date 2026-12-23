import Canon.Skein.FramedLink
import Canon.Skein.Torus.Basic
import Canon.Surface.PuncturedTorus

/-!
# Annuli in the once-punctured torus

A framed knot in the thickened torus that lies flat over the `(p, q)` curve is an annulus embedded
in the surface itself, with this curve as its core. Here the surface is the once-punctured torus.

## Main definitions

* `Published2.TorusRibbon.IsAnnulus τ p q`: the annulus `τ` in the once-punctured torus runs along a
  `(p, q)` curve.
-/

namespace Published2.TorusRibbon

open scoped Manifold

/-- The map `τ` parametrises an **annulus along a `(p, q)` curve** in the once-punctured torus. It
embeds the annulus of the points `(s, t)` with `|t| ≤ 1`, where `s` counts modulo `1`, and its core
`s ↦ τ (s, 0)`, run through in one of its two directions, is homotopic in the torus to the curve
`z ↦ (z ^ p, z ^ q)`.

See more: frohman-gelca-torus p.2
See more: frohman-gelca-torus p.5
See more: bullock-przytycki-multiplicative p.6
Convention: the torus is `Circle × Circle` and the curves are not directed, so that `(p, q)` and `(-p, -q)` mean the same; the annulus is embedded in the punctured torus, while its core is compared with the curve in the torus; the pair `(0, 0)` stands for the annuli whose core bounds a disc in the torus. -/
def IsAnnulus (τ : ℝ × ℝ → Surface.puncturedTorus) (p q : ℤ) : Prop :=
  Skein.IsBandFamily ((𝓡 1).prod (𝓡 1)) (fun _ : Fin 1 => τ) ∧
    ∃ γ : C(Circle, Circle × Circle), (∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) = τ (s, 0)) ∧
      (γ.Homotopic (torusCurve p q) ∨ γ.Homotopic (torusCurve (-p) (-q)))

end Published2.TorusRibbon
