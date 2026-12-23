/-
Tubular neighbourhoods and exteriors of framed links in bordisms of dimension three.
-/
import Canon.Bordism.Empty
import Canon.Bordism.Ends
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Published2.SolidTori.OpenFamily

/-!
# Exteriors of framed links

A framed oriented link in an oriented 3-manifold is given by disjoint open solid tori
`ν i : S¹ × ℂ → W` that preserve orientation: the components are the cores `ν i (S¹ × {0})`, and the
solid torus around a component frames its normal bundle.  Removing the open unit disc bundles leaves
a compact 3-manifold with one more boundary torus for each component, which the orientation and the
framing identify with the standard torus `S¹ × S¹`.  In a topological field theory these tori are
viewed as incoming, so that the exterior is a bordism that starts at them.

## Main definitions

* `Published2.TubeExterior.closedTubes ν`, `Published2.TubeExterior.openTubes ν`: the closed and the
  open tubular neighbourhood of the framed link.
* `Published2.TubeExterior.IsExterior ν θ ι`: the map `ι` identifies a bordism with the exterior of
  the framed link.
-/

open BordismB
open scoped Manifold ContDiff

namespace Published2.TubeExterior

variable {κ : Type*}

/-- The **closed tubular neighbourhood** of a framed link: the union of the solid tori
`ν i (S¹ × D²)` around its components, `D²` being the closed unit disc of the plane.

See more: purcell-hyperbolic-knot-theory p.14
Convention: the solid tori are parametrised by the circle times the whole plane; defined for every family of maps into a set, the source's being embeddings into the 3-sphere. -/
def closedTubes {Y : Type*} (ν : κ → Circle × ℂ → Y) : Set Y :=
  ⋃ i, ν i '' {p | ‖p.2‖ ≤ 1}

/-- The **open tubular neighbourhood** of a framed link, which is removed to get the exterior: the
union of the open solid tori, the images under the maps `ν i` of the points `(z, w)` with `‖w‖ < 1`.

See more: purcell-hyperbolic-knot-theory p.14
Convention: the solid tori are parametrised by the circle times the whole plane; defined for every family of maps into a set, the source's being embeddings into the 3-sphere. -/
def openTubes {Y : Type*} (ν : κ → Circle × ℂ → Y) : Set Y :=
  ⋃ i, ν i '' {p | ‖p.2‖ < 1}

/-- The map `ι` identifies the bordism `X`, from the surface `T` to `N`, with the **exterior** of a
framed oriented link in the oriented 3-manifold `W`, a bordism from the empty surface to `N`.  The
framed link is given by disjoint open solid tori `ν i : S¹ × ℂ → W` that preserve orientation, and
its exterior is `W` without the open tubular neighbourhood.  The new boundary tori are the incoming
end of `X`.  The orientation and the framing identify each of them with the standard torus
`S¹ × S¹`: its point `(w, z)` is the point `ν i (z, w)` of `W`.  The map `θ` is the resulting
identification of `T` with a standard torus for each component.  The outgoing end of `X` is that
of `W`.

See more: freed-remarks-chern-simons p.10
Convention: the manifold may have an outgoing boundary besides, the source's case being `N` empty; the first circle of the standard torus is the meridian and the second one the parallel, which is the order in which the incoming end has the product orientation. -/
structure IsExterior {T N : ClosedOrientedManifold 2}
    {W : BordismB (ClosedOrientedManifold.empty 2) N} {X : BordismB T N}
    (ν : κ → Circle × ℂ → W.carrier) (θ : T.carrier ≃ κ × Circle × Circle)
    (ι : X.carrier → W.carrier) : Prop where
  /-- The framed link is given by disjoint open solid tori, which are smoothly embedded. -/
  isFramed : SolidTori.IsOpenFamily ν ∧
    ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) ∞ (ν i)
  /-- The direction of a component, followed by the frame of its normal planes, is positive. -/
  preserves_tubes (i : κ) :
    (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves W.orientation (ν i)
  /-- The exterior is a subset of the manifold. -/
  injective : Function.Injective ι
  /-- It is what is left when the open tubular neighbourhood is removed. -/
  range_eq : Set.range ι = (openTubes ν)ᶜ
  /-- The inclusion of the exterior is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ ι
  /-- A map into the exterior is smooth as soon as it is smooth as a map into the manifold. -/
  contMDiffAt_of_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {Z : Type} [TopologicalSpace Z]
    [ChartedSpace H Z] (f : Z → X.carrier) (z : Z) (hf : ContMDiffAt J (𝓡∂ 3) ∞ (ι ∘ f) z) :
    ContMDiffAt J (𝓡∂ 3) ∞ f z
  /-- The exterior has the orientation of the manifold. -/
  preserves : X.orientation.Preserves W.orientation ι
  /-- The incoming end consists of the boundary tori, identified by the framing. -/
  inEnd (t : T.carrier) : ι (X.inEnd t) = ν (θ t).1 ((θ t).2.2, (θ t).2.1)
  /-- The outgoing end is that of the manifold. -/
  outEnd (y : N.carrier) : ι (X.outEnd y) = W.outEnd y

end Published2.TubeExterior
