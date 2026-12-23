/-
Band sums of framed knots.
-/
import Canon.Kirby.BandSum
import Canon.Published2.FramedLinks.NormalFraming

/-!
# Band sums of framed knots

Two disjoint knots that are joined by a band have a band sum, `Kirby.IsBandSum`.  If the knots are
framed by normal vector fields, so is their band sum: turn the fields until they are normal to the
band where they meet it; then the fields of the two knots, away from the band, are continued by a
normal field of the band to a framing of the sum.  In the Kirby calculus a component of a framed
link slides over another one by its framed band sum with a parallel copy of the other.

## Main definition

* `Published2.BandSum.IsFramedBandSum b K₁ ν₁ K₂ ν₂ K ν`: the knot `K` framed by `ν` is the band sum
  along `b` of the knots `K₁` and `K₂` framed by `ν₁` and `ν₂`.
-/

open scoped Manifold ContDiff

namespace Published2.BandSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The knot `K` with the normal field `ν` is the **framed band sum** along the band `b` of the
framed knots `K₁`, with the field `ν₁`, and `K₂`, with the field `ν₂`.

See more: gompf-scharlemann-thompson-property-2r p.3
Convention: a framing is a normal vector field; its homotopy class is that of the source's cross section. The fields are taken normal to the band wherever they meet it, which a homotopy achieves. -/
structure IsFramedBandSum (b : ℝ × ℝ → M) (K₁ : Knot.Link I M 1) (ν₁ : ℝ → TangentBundle I M)
    (K₂ : Knot.Link I M 1) (ν₂ : ℝ → TangentBundle I M) (K : Knot.Link I M 1)
    (ν : ℝ → TangentBundle I M) : Prop where
  /-- The curve of the sum is a band sum of the two curves. -/
  isBandSum : Kirby.IsBandSum b K₁ K₂ K
  /-- The first knot is framed. -/
  isNormalFraming_left : FramedLinks.IsNormalFraming K₁ fun _ => ν₁
  /-- The second knot is framed. -/
  isNormalFraming_right : FramedLinks.IsNormalFraming K₂ fun _ => ν₂
  /-- The sum is framed. -/
  isNormalFraming : FramedLinks.IsNormalFraming K fun _ => ν
  /-- No vector of the three fields is tangent to the band. -/
  tangentMap_ne : ∀ x : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), x.proj ∈ Set.Icc (0 : ℝ × ℝ) 1 → ∀ t,
    tangentMap 𝓘(ℝ, ℝ × ℝ) I b x ≠ ν₁ t ∧ tangentMap 𝓘(ℝ, ℝ × ℝ) I b x ≠ ν₂ t ∧
      tangentMap 𝓘(ℝ, ℝ × ℝ) I b x ≠ ν t
  /-- Where the sum runs along the first knot it has the framing of the first knot. -/
  eq_left : ∀ s t, K 0 s = K₁ 0 t → ν s = ν₁ t
  /-- Where the sum runs along the second knot it has the framing of the second knot. -/
  eq_right : ∀ s t, K 0 s = K₂ 0 t → ν s = ν₂ t

end Published2.BandSum
