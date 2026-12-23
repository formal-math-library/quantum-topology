/-
Thickened genus-one Seifert surfaces of a knot.
-/
import Canon.Knot.Basic
import Canon.Manifold3.MappingTorus
import Canon.Surface.Torus

/-!
# Thick Seifert surfaces of genus one

A Seifert surface of a knot `K` in an oriented 3-manifold `M` is two-sided, so it has a product
neighbourhood.  For a surface of genus one this is an embedding of the product of a torus with one
hole and an interval, whose middle level is the surface and has the boundary `K`.

## Main definitions

* `Published5.holedTorus`: the torus `Circle × Circle` minus an open disc.
* `Published5.IsThickSurface o K e`: the map `e` is a thickened Seifert surface of genus one of the
  knot `K`.
-/

open scoped Manifold ContDiff

namespace Published5

/-- The **torus with one hole**: the torus `Circle × Circle` minus the open disc around `(1, 1)`
formed by the points `(exp (i x), exp (i y))` with `cos x + cos y > 1`.  It is a compact surface of
genus one with one boundary circle, formed by the points with `cos x + cos y = 1`.

See more: standard textbooks -/
def holedTorus : Set (Circle × Circle) :=
  {p | (p.1 : ℂ).re + (p.2 : ℂ).re ≤ 1}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `e` is a **thick surface** of the knot `K` in the 3-manifold `M`, oriented by `o`: it
embeds the product of the torus with one hole and the interval `[-1, 1]` smoothly in `M`, it
preserves orientation there, and the boundary of the middle level is `K`.  So the middle level is
a Seifert surface of genus one of `K`, and `e` is a bicollar of it.

See more: H. Seifert, Über das Geschlecht von Knoten, Mathematische Annalen 110
Convention: the genus is one; the bicollar, with heights from `-1` to `1`, is part of the data, and it preserves orientation for the order in which the torus comes first and the height last; the ambient space is any oriented smooth 3-manifold; neither the surface nor the knot carries an orientation here. -/
structure IsThickSurface (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1)
    (e : (Circle × Circle) × ℝ → M) : Prop where
  /-- The product of the torus with one hole and the interval is embedded. -/
  injOn : Set.InjOn e (holedTorus ×ˢ Set.Icc (-1) 1)
  /-- The map is an orientation-preserving local diffeomorphism at the points of the product. -/
  isLocalDiffeomorphAt : ∀ p ∈ holedTorus ×ˢ Set.Icc (-1 : ℝ) 1,
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p ∧
      (Surface.torusOrientation.prod Manifold3.realLine).PreservesAt o e p
  /-- The boundary of the middle level is the knot. -/
  image_frontier : e '' (frontier holedTorus ×ˢ {0}) = K.carrier

end Published5
