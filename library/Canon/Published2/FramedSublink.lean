/-
Sublinks of links whose components carry integer framings.
-/
import Canon.Knot.IntFramed

/-!
# Sublinks of framed links

* `Published2.IntFramedLink.sublink L f`: the framed link formed by some of the components of the
  framed link `L`, each of them with the framing that it has in `L`.
-/

open scoped Manifold

namespace Published2.IntFramedLink

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Fact (Knot.IsSphereOrSpace I M)]
  {m n : ℕ}

/-- The **sublink** of the framed link `L` formed by the components that the injection `f` of index
sets picks out.  Its `j`-th component is the `f j`-th component of `L`, as a parametrised curve and
with its framing.  So a framed link `K` is contained in `L` as a sublink, its components being
placed among those of `L` by `f`, exactly when `K = sublink L f`.  No component need be left: the
empty framed link is a sublink of every framed link.

See more: standard notion (a sublink of a framed link in the 3-sphere: some components with their framings)
See more: garoufalidis-ohtsuki-finite-type-3 p.4
Convention: the ambient manifold is the 3-sphere or `ℝ³`, as for all integer-framed links; components are numbered and oriented, the injection `f` also numbers those of the sublink, and isotopy forgets both. -/
noncomputable def sublink (L : Knot.IntFramedLink I M n) (f : Fin m ↪ Fin n) :
    Knot.IntFramedLink I M m where
  toLink := L.toLink.sublink f
  framing j := L.framing (f j)

end Published2.IntFramedLink
