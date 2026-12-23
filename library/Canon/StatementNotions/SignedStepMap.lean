/-
The isomorphisms over the integers that belong to the moves between Heegaard pairs.
-/
import Canon.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.StatementNotions.SignedPerturbation
import Canon.StatementNotions.SignedTriangleMap

/-!
# The maps of moves over the integers

Over the integers the Floer groups of a Heegaard pair are formed with a coherent system of
orientations.  A move between two pairs carries systems of orientations from the one to the other,
and for systems that correspond it has an isomorphism of the groups over the integers, which counts
with signs what its map modulo two counts.

## Main definitions

* `StatementNotions.IsSignedStepMap n n' o o' e`: the isomorphism `e` is that of one move from `n` to
  `n'`, for the systems of orientations `o` and `o'`.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- Between the generators in `G` the systems of orientations `o` and `o'` of the diagram `D`
*differ by the signs* `ε`: an operator over a class of discs from `x` to `y` has in `o'` the
orientation `ε x ε y` times that in `o`. -/
def DifferBySigns {D : AnalyticDiagram X.orientation} (o o' : D.Orientations)
    (G : Set D.Generator) (ε : D.Generator → ℤˣ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y) (J : D.StructurePath) (r : StripRep (D.genus + 1 - 1) D.SymProduct)
    (b : StripBorder (D.genus + 1 - 1)),
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J → r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
      (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1)) →
    CoherentOrientation.sign o' φ J r b =
      (ε x * ε y : ℤˣ) * CoherentOrientation.sign o φ J r b

/-- The isomorphism `e` of Floer groups of flavour `f` over the integers is *that of a step*, a
single move from the Heegaard pair at the vertex `n` to the one at `n'`, for the systems of
orientations `o` and `o'` that correspond under the move.  The moves and their isomorphisms are:

* with the pair fixed, a change from `o` to an equivalent system, which differs from it by signs
  `ε` at the generators, with `x ↦ ε x x`; so the negative of the identity is one;
* a diffeomorphism isotopic to the identity, with the matching of generators;
* with the embedded diagram fixed, another complex structure and another path of almost complex
  structures, with a map of this change;
* isotopies and handleslides of the upper or of the lower circles, with the signed count of
  triangles for one regular choice of the data;
* a stabilisation of a strongly admissible diagram with a long neck, with `x ↦ x × c` for the
  stretched path, followed by the change from this path to the given one.

A move made backwards, as a destabilisation, has the inverse isomorphism.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.66 ; ozsvath-szabo-holomorphic-disks p.92
Convention: every flavour; besides the moves of the passages, changes to equivalent systems of orientations, diffeomorphisms isotopic to the identity and inverses are steps; a stabilisation ends with the change from the stretched path to that at `n'`; that composites depend on their ends up to sign is a theorem. -/
inductive IsSignedStepMap : ∀ (n n' : FloerVertex X f s) (o : n.diagram.Orientations)
    (o' : n'.diagram.Orientations), (integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') → Prop
  /-- A change to an equivalent system of orientations. -/
  | signs {n : FloerVertex X f s} {o o' : n.diagram.Orientations} (ε : n.diagram.Generator → ℤˣ)
      (hε : DifferBySigns o o' (n.diagram.spinGenerators s) ε)
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o')
      (he : IsInducedBySignedRelation (fun x y => x = y) ε o o' f n.path n.path
        (n.diagram.spinGenerators s) (n.diagram.spinGenerators s) e.toLinearMap) :
      IsSignedStepMap n n o o' e
  /-- A diffeomorphism isotopic to the identity. -/
  | diffeomorphism {n n' : FloerVertex X f s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (hh : IsTransport d.toDiffeomorph n.diagram n.path n'.diagram n'.path h)
      (Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
        𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct)
      (hΦ : ∀ x, Carries h x (Φ x)) (ho : IsImageOrientation Φ n.path n'.path o o')
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o')
      (he : IsInducedBySignedRelation (Carries h) 1 o o' f n.path n'.path
        (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap) :
      IsSignedStepMap n n' o o' e
  /-- A change of the complex structure of the surface and of the path. -/
  | perturbation {n n' : FloerVertex X f s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o')
      (he : IsSignedPerturbation o o' e) : IsSignedStepMap n n' o o' e
  /-- Isotopies and handleslides of the upper circles. -/
  | upper {n n' : FloerVertex X f s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
      (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o')
      (he : IsSignedUpperMap σ o o' e.toLinearMap) : IsSignedStepMap n n' o o' e
  /-- Isotopies and handleslides of the lower circles. -/
  | lower {n n' : FloerVertex X f s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
      (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o')
      (he : IsSignedLowerMap σ o o' e.toLinearMap) : IsSignedStepMap n n' o o' e
  /-- A stabilisation with a long neck. -/
  | stabilisation {n n' : FloerVertex X f s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} (K : StabilisationDatum n.diagram n.path)
      (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s) (ε : ℝ)
      (J' : n'.diagram.StructurePath) (stretched : IsStretchedStabilisation K ε n'.diagram J')
      (long : IsLongNeck K ε s J')
      (m : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
        n'.diagram.integralHomology o' J' f (n'.diagram.spinGenerators s))
      (hm : IsSignedStabilisationMap K ε J' o o' m)
      (c : n'.diagram.integralHomology o' J' f (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
        n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s))
      (hc : IsSignedStripCount o' J' n'.path c)
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') (he : e.toLinearMap = c ∘ₗ m) :
      IsSignedStepMap n n' o o' e
  /-- A move made backwards. -/
  | symm {n n' : FloerVertex X f s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') (h : IsSignedStepMap n n' o o' e) :
      IsSignedStepMap n' n o' o e.symm

end StatementNotions

end
