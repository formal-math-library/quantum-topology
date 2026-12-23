import Canon.Published2.QuantumTrace.Properties
import Canon.Surface.IdealTriangle

/-!
# The trace of tangles in good position

Bonahon and Wong compute the quantum trace of a tangle after an isotopy to good position. Over a
triangle the tangle then consists of arcs around the corners, at different heights. Its trace is the
product of the traces of these arcs, from the lowest arc to the highest.

## Main definitions

* `Published2.QuantumTrace.IsCornerTrace w hτ f K a`: the stated tangle `K` over an ideal triangle
  is in good position, and its trace is `a`.
-/

open scoped Manifold ContDiff

namespace Published2.QuantumTrace

open Skein

variable {R : Type*} [CommRing R] (w : Rˣ) {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Fintype F]
  {τ : Surface.IdealTriangulation D F E}

/-- The stated tangle `K` over the ideal triangle `D`, the one face `f` of `τ`, is in good position,
and `a` is its trace. That is, `K` consists of arcs `k₁`, ..., `kₙ` around corners of the triangle,
each one higher than the one before it, and `a` is the product `Tr k₁ * ... * Tr kₙ` of the values
that the quantum trace has on these arcs.

See more: bonahon-wong-quantum-traces p.27
Convention: an arc with vertical framing need not stay at one height; its band lies above the bands of the arcs before it. -/
inductive IsCornerTrace (hτ : Surface.IsIdealTriangle o τ) (f : F) :
    StatedSurfaceTangle (𝓡∂ 2) D → ChekhovFock R w τ.side → Prop
  /-- The trace of the empty tangle is `1`. -/
  | empty : IsCornerTrace hτ f (StatedTangle.empty _ _ _) 1
  /-- Let the tangle `K` have the trace `a`, and let an arc `k` lie above it that goes from a side
  of the triangle to the next side in the clockwise direction. Then their union has the trace
  `a * Tr k`. -/
  | union {K k T : StatedSurfaceTangle (𝓡∂ 2) D} {a : ChekhovFock R w τ.side} {p₁ p₂ : D × ℝ}
      {ε₁ ε₂ : ℤˣ} {i : Fin 3} (hK : IsCornerTrace hτ f K a) (hk : k.IsVerticalArc p₁ p₂ ε₁ ε₂)
      (hp₁ : p₁.1 ∈ τ.edgeSet (τ.side f (i + 1))) (hp₂ : p₂.1 ∈ τ.edgeSet (τ.side f i))
      (hlt : ∀ x ∈ K.1.1, ∀ y ∈ k.1.1, x.2 < y.2)
      (hT : T.1 = (K.1.1 ∪ k.1.1, fun ε => K.1.2 ε ∪ k.1.2 ε)) :
      IsCornerTrace hτ f T (a * IsQuantumTrace.cornerValue w τ.side f i ε₁ ε₂)

end Published2.QuantumTrace
