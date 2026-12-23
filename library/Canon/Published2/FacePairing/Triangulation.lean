/-
The triangulation given by a face pairing and by maps of the tetrahedra.
-/
import Canon.Lemmas.SharedLemmasB.TetrahedralGluings

/-!
# Triangulations from face pairings

To triangulate a space by glued tetrahedra one gives a face pairing and maps of the tetrahedra into
the space.  When points that are glued have the same image, the maps induce a map of the glued
space; when this is a bijection onto a Hausdorff space, it is a homeomorphism.

## Main definitions

* `Published2.FacePairing.glueMaps`: the map of the glued space that maps of the tetrahedra induce.
* `Published2.FacePairing.triangulation`: the triangulation.
-/

noncomputable section

namespace Published2.FacePairing

open TuraevViro

variable {τ : Type} {M : Type*} [TopologicalSpace M]

/-- The map to `M` from the space of the gluing `g` that maps `φ t` of the tetrahedra induce when
points that are glued have the same image. -/
def glueMaps (g : TetrahedralGluing τ) (φ : τ → C(stdSimplex ℝ (Fin 4), M))
    (h : ∀ x y, g.Glued x y → φ x.1 x.2 = φ y.1 y.2) : C(g.space, M) where
  toFun := Quot.lift (fun x => φ x.1 x.2) h
  continuous_toFun := continuous_quot_lift h (continuous_sigma fun t => (φ t).continuous)

/-- The **triangulation given by a face pairing and maps of the tetrahedra**.  The face pairing `g`
glues finitely many tetrahedra, the map `φ t` sends the tetrahedron `t` to the space `M`, points
that are glued have the same image, and the map that the `φ t` induce on the space of the gluing is
a bijection onto `M`.  It is then a homeomorphism, and so the tetrahedra triangulate `M`.

See more: chen-yang-volume-conjectures-rt-tv p.3
See more: rst-traversing-three-manifold p.11
Convention: the homeomorphism with the glued space is given by its restrictions to the tetrahedra; any Hausdorff space `M`, a pseudo-manifold in the sources; no vertex is ideal; the two sides of each face are listed in an arbitrary order. -/
def triangulation [Fintype τ] [T2Space M] (g : TetrahedralGluing τ)
    (φ : τ → C(stdSimplex ℝ (Fin 4), M)) (h : ∀ x y, g.Glued x y → φ x.1 x.2 = φ y.1 y.2)
    (hb : Function.Bijective (glueMaps g φ h)) : GluedTetrahedra M :=
  SharedLemmasB.TetrahedralGluings.ofGluing g <|
    Continuous.homeoOfEquivCompactToT2 (f := .ofBijective _ hb) (glueMaps g φ h).continuous

end Published2.FacePairing

end
