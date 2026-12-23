/-
The ends of a complete hyperbolic 3-manifold whose ends are cusps.
-/
import Canon.Hyperbolic.Cusp
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Cusp ends

A complete hyperbolic 3-manifold of finite volume is the union of a compact set and finitely many
ends, each the product of a torus and a half-line.

## Main definitions

* `Published2.Hyperbolic.IsCuspEnds S g a b e`: the maps `e i` parametrise the ends.
-/

namespace Published2.Hyperbolic

open _root_.Hyperbolic

/-- The complete hyperbolic 3-manifold `X`, with structure `S`, has a cusp end for each `i`, and no
other ends. The end `i` is isometric to the quotient of the region `{(z, t) | η i < t}` above a
horizontal plane of the upper half-space by the group that the translations by the complex numbers
`a i` and `b i` generate. It is the product of a torus and a half-line, and `e i` is the
parametrisation by this product: it maps the point with the coordinates `x` and `y` of the torus
`(ℝ / ℤ)²` and the height `t` to the image in `X` of the point `(x a i + y b i, t)` of the region,
which the Möbius transformation `g i` puts into its place in hyperbolic space.

See more: thurston-gt3m-notes p.114
Convention: the ends are open subsets, so the half-line is `(η i, ∞)`, on which the height is the coordinate; the manifold is the orbit space of hyperbolic space by the group of `S`, of which the two translations are then elements; a compact manifold has an empty family of ends. -/
structure IsCuspEnds {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {ι : Type*}
    (g : ι → Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b : ι → ℂ) {η : ι → ℝ}
    (e : ∀ i, (UnitAddCircle × UnitAddCircle) × Set.Ioi (η i) → X) : Prop where
  /-- The horizontal planes lie in the upper half-space. -/
  pos : ∀ i, 0 < η i
  /-- The parametrisation of an end comes from the region above the plane. -/
  apply_coe : ∀ i (x y : ℝ) (t : Set.Ioi (η i)), e i ((x, y), t) =
    S.proj (g i • UpperHalfSpace.mk (x * a i + y * b i) t ((pos i).trans t.2))
  /-- The ends are disjoint open subsets, each the product of a torus and a half-line. -/
  isOpenEmbedding : Topology.IsOpenEmbedding
    fun p : Σ i, (UnitAddCircle × UnitAddCircle) × Set.Ioi (η i) => e p.1 p.2
  /-- The rest of the manifold is compact. -/
  isCompact_compl : IsCompact (⋃ i, Set.range (e i))ᶜ

end Published2.Hyperbolic
