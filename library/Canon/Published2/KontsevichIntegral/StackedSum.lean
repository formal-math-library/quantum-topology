import Canon.Knot.Morse

/-!
# Knots stacked one above the other

To compare the Kontsevich integral of a connected sum with those of the summands one draws the sum
with one summand above the other. A horizontal plane separates them and cuts the sum in two points.

## Main definitions

* `Published2.KontsevichIntegral.IsStackedSum h K₁ K₂ K`: the knot `K` is the connected sum of `K₁`
  and `K₂`, drawn with `K₂` above the height `h` and `K₁` below it.
-/

open scoped Manifold

namespace Published2.KontsevichIntegral

/-- The knot `K` in `ℝ³ = ℂ × ℝ` is the **connected sum of `K₁` and `K₂`, drawn with `K₂` above
`K₁`**. The horizontal plane at the height `h` divides the circle of parameters into two arcs.

* On the upper arc, `[a, b]`, the knots are above the plane. There `K` runs along `K₂`, and `K₁` is
  a cap: its height has one critical point.
* On the lower arc, `[b, a + 2π]`, the knots are below the plane. There `K` runs along `K₁`, and
  `K₂` is a cup: its height has one critical point.

So the sum arises from `K₁` and `K₂` when the cap and the cup are cut out and the loose ends joined.

See more: bar-natan-vassiliev-invariants p.34
Convention: the three knots are run through by a common parameter, hence their orientations match; the height is the third coordinate of `ℝ³`. -/
def IsStackedSum (h : ℝ)
    (K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ a b : ℝ, a < b ∧ b < a + 2 * Real.pi ∧
    (∀ t ∈ Set.Icc a b, K 0 t = K₂ 0 t) ∧
    (∀ t ∈ Set.Icc b (a + 2 * Real.pi), K 0 t = K₁ 0 t) ∧
    (∀ t ∈ Set.Ioo a b, h < K₁.height 0 t ∧ h < K₂.height 0 t) ∧
    (∀ t ∈ Set.Ioo b (a + 2 * Real.pi), K₁.height 0 t < h ∧ K₂.height 0 t < h) ∧
    (∃! t, t ∈ Set.Icc a b ∧ deriv (K₁.height 0) t = 0) ∧
    ∃! t, t ∈ Set.Icc b (a + 2 * Real.pi) ∧ deriv (K₂.height 0) t = 0

end Published2.KontsevichIntegral
