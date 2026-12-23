/-
The simple closed curves of the torus as framed links of the thickened torus.
-/
import Canon.Lemmas.Export.Skein.FlatLift
import Canon.Lemmas.Links3.Skein.SlopeBand

/-!
# The framed links of the thickened torus given by the curves of the torus

A pair of coprime integers `(p, q)` gives a simple closed curve on the torus and, thickened inside
the torus, a framed link of the thickened torus.

## Main definitions

* `Published3.torusSlopeLink p q h`: the framed link `L_{p,q}`.
-/

open scoped Manifold

noncomputable section

namespace Published3

/-- The framed link `L_{p,q}` of the thickened torus `(S¹ × S¹) × ℝ`, for coprime integers `p` and
`q`: the curve `z ↦ (z ^ p, z ^ q)` of the torus, at the height `0` and with the blackboard
framing.  It is an annulus inside the torus of height `0`, so that it runs parallel to the
boundary of the thickened torus, and that curve is its core: through every point of the curve runs
a short segment of the annulus, at right angles to the curve, and the real number `θ` between `-1`
and `1` is the position on this segment.  A framed link has no direction, and `L_{-p,-q}` is
`L_{p,q}`.

See more: frohman-gelca-lofaro-a-polynomial p.7
See more: frohman-gelca-lofaro-a-polynomial p.8
Convention: `S¹ × S¹ × ℝ` stands for the thickened torus; `p` counts the turns along the first circle; of the annuli parallel to the boundary with this core, which are all isotopic, the one at the height `0` and of half-width `1 / √(p² + q²)` is taken. -/
def torusSlopeLink (p q : ℤ) (h : IsCoprime p q) :
    Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) where
  carrier := {x | ∃ z : Circle, ∃ θ ∈ Set.Icc (-1 : ℝ) 1,
    x = ((z ^ p * Circle.exp (-(q / (p ^ 2 + q ^ 2) * θ)),
      z ^ q * Circle.exp (p / (p ^ 2 + q ^ 2) * θ)), 0)}
  exists_bands := ⟨1, _, Export.isBandFamily_levelCopy (SlopeBand.isBandFamily_band h) 0,
    (SlopeBand.bandSet_level 0).symm⟩

end Published3
