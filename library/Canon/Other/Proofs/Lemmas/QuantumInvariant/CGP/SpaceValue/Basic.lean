import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LinkImage
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union
import Canon.Other.Proofs.QuantumInvariant.CGP.Invariant

/-!
# Values of closed ribbon graphs in space

The renormalised invariant of a closed graph in space is read from a drawing of an isotopic graph.
Loops coloured by formal combinations of modules are expanded linearly. A surgery on the sphere
that gives back the sphere has the surgery formula when the value of a graph with the Kirby
coloured link is that of the graph it becomes, times the normalisation.

## Main definitions

* `Canon.SpaceRibbonGraph.HasValue`, `Canon.SpaceRibbonGraph.value`
* `Canon.SpaceRibbonGraph.withLoops`, `Canon.SpaceRibbonGraph.valueWithLoops`
* `Canon.ColouredTriple.IsReadBy`
* `Canon.SphereSurgery`, `Canon.SphereSurgery.HasFormula`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule

/-- A closed ribbon graph in space coloured by weight modules. -/
abbrev SpaceRibbonGraph (r : ℕ) [r.AtLeastTwo] : Type _ :=
  ClosedEmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) (EuclideanSpace ℝ (Fin 3))

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- Some strand of the graph is coloured by a projective module. -/
def HasProjectiveStrand (G : SpaceRibbonGraph r) : Prop :=
  ∃ e : G.1.Strand, Projective (G.1.strandColour e)

/-- `x` is the value of the renormalised invariant on a drawing of a graph isotopic to `G`. -/
def HasValue (G : SpaceRibbonGraph r) (x : ℂ) : Prop :=
  ∃ (G' : SpaceRibbonGraph r) (d : ClosedRibbonGraphDiagram (UnrolledWeightModule r)),
    G.IsIsotopic G' ∧ Skein.IsDrawing (Skein.RibbonPicture.ofGraph G'.1) d ∧
      IsProjectiveRenormalizedValue r d x

open scoped Classical in
/-- The value of the graph, and zero if it has none. -/
def value (G : SpaceRibbonGraph r) : ℂ := if h : ∃ x, G.HasValue x then h.choose else 0

/-- The graph with a disjoint framed link, coloured by `c`, added to it. -/
def withLoops (G : SpaceRibbonGraph r) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin L.numComponents → UnrolledWeightModule r) (h : Disjoint L.image G.1.image) :
    SpaceRibbonGraph r :=
  ⟨(L.toRibbonGraph c).1.union G.1 (by rwa [FramedLink.image_toRibbonGraph]), by
    change (L.toRibbonGraph c).1.numEnds + G.1.numEnds = 0
    rw [(L.toRibbonGraph c).2, G.2]⟩

open scoped Classical in
/-- The value of the graph with a framed link coloured by formal combinations of modules,
expanded linearly, and zero if the link meets the graph. -/
def valueWithLoops (G : SpaceRibbonGraph r) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ) : ℂ :=
  if h : Disjoint L.image G.1.image then
    ∑ c ∈ Fintype.piFinset fun i => (Ω i).support, (∏ i, Ω i (c i)) * (G.withLoops L c h).value
  else 0

/-- The graph in the three-sphere, framed by the differential of the inverse projection. -/
def inSphere (G : SpaceRibbonGraph r) :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) (𝓡 3)
      SphereThree :=
  G.1.map contMDiff_toSphereThree toSphereThree_injective
    mfderiv_toSphereThree_injective

/-- The sphere with the graph and a class on the complement. -/
def sphereTriple (G : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥G.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ColouredTriple r where
  manifold := GreatCircle.sphereManifold
  graph := G.inSphere
  isClosed := G.2
  omega := θ

end SpaceRibbonGraph

/-- The map `ψ` of a surgery on `L` carries the graph `G` in space onto that of the triple, and
`g` lists the values of the class on the meridians of the link. -/
structure ColouredTriple.IsReadBy (X : ColouredTriple r) (L : SpatialFramedLink)
    (ψ : SphereThree → X.manifold.carrier) (G : SpaceRibbonGraph r)
    (g : Fin L.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop where
  disjoint : Disjoint L.toLink.image G.1.image
  carried : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1 X.graph
  degree : ∀ (i : Fin L.numComponents) (γ : C(Circle, ↥(L.toLink.image ∪ G.1.image)ᶜ))
    (γ' : C(Circle, ↥X.graph.imageᶜ)),
    IsMeridianLoop (standardOrientation 3) (L.toLink.image ∪ G.1.image) (L.curve i) univ γ →
    (∀ w, (γ' w : X.manifold.carrier) = ψ (toSphereThree (γ w))) →
    g i = X.omega (loopHomologyClass γ')

/-- Surgery on a framed link in space that gives back the sphere, with its gluing. -/
structure SphereSurgery where
  /-- The link. -/
  link : SpatialFramedLink
  /-- The tubes. -/
  tube : Fin link.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)
  /-- The map of the exterior. -/
  glue : SphereThree → SphereThree
  /-- The solid tori about the new cores. -/
  core : Fin link.numComponents → ℝ × ℂ → SphereThree
  tubes : link.toLink.HasTubeFramings tube link.framingNumber
  gluing : link.toLink.IsSurgeryGluing (ManifoldOrientation.sphere 3) tube glue core

/-- The surgery formula holds for the surgery: for a graph `G` off the link that becomes `G'`,
with a compatible class whose values on the meridians of the link are not integral, the value of
`G` with Kirby colours of these degrees is that of `G'` times the normalisation. -/
def SphereSurgery.HasFormula (P : SphereSurgery) (r : ℕ) [r.AtLeastTwo] : Prop :=
  ∀ (G G' : SpaceRibbonGraph r)
    (θ : singularHomology 1 ↥G'.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (g : Fin P.link.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Ω : Fin P.link.numComponents → UnrolledWeightModule r →₀ ℂ),
    (G'.sphereTriple θ).IsCompatible → (G'.sphereTriple θ).IsReadBy P.link P.glue G g →
    G'.HasProjectiveStrand → (∀ i (m : ℤ), g i ≠ QuotientAddGroup.mk (m : ℂ)) →
    (∀ i, IsKirbyColour r (g i) (Ω i)) →
    G.valueWithLoops P.link.toFramedLink Ω =
      deltaPlus r ^ P.link.sigmaPos * deltaMinus r ^ P.link.sigmaNeg * G'.value

end Canon

end
