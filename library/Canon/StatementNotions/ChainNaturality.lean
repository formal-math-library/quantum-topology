/-
The naturality maps of Floer complexes and the conjugation involution that they give.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.HeegaardFloer.Conjugation

/-!
# Naturality maps of Floer complexes

Any two Heegaard pairs of a based three-manifold, a diagram with its analytic data each, are
related by a sequence of moves, and the composite of the maps of these moves is the naturality map
`Φ(H, H')` of their Floer complexes.  The complex structure of the surface changes through regular
choices, under which the complex remains unchanged.  For the conjugate pair `H̄` the identity of
intersection points `η`, followed by `Φ(H̄, H)`, is the conjugation involution `ι`.

## Main definitions

* `StatementNotions.IsNaturalityMap n n' Φ`: `Φ` is the composite of the maps of a sequence of moves.
* `StatementNotions.IsConjugationInvolution n m ι`: `ι` is `Φ(H̄, H) ∘ η`, up to homotopy.
-/

open scoped Manifold ContDiff

open HeegaardFloer FloerAnalysis

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The map `Φ` of Floer complexes is a *naturality map* `Φ(H, H')` from the Heegaard pair `H` at
the vertex `n` to the pair `H'` at `n'`: it is the composite of the chain maps of a sequence of
moves from `H` to `H'`.  The moves are isotopies and handleslides of the lower or of the upper
circles, stabilisations, diffeomorphisms isotopic to the identity and, with the diagram fixed,
changes of the path of almost complex structures and changes of the complex structure of the surface
and the path through regular choices, which leave the complex unchanged.  A move made backwards, as
a destabilisation, has the homotopy inverses of its maps.  Along a diffeomorphism, be it the
identity, the marked points, the open set and the area form may change, on which the complex does
not depend.

See more: hendricks-manolescu-involutive-heegaard-floer p.11 ; hendricks-manolescu-involutive-heegaard-floer p.10 ; ozsvath-szabo-holomorphic-disks p.50
Convention: each move has its class of maps up to `F₂[U]`-linear homotopy; complex structures of the surface are changed through regular choices, as by the small steps on p.50 of Ozsváth and Szabó, not by a family; that any two vertices have naturality maps, all homotopic, is the theorem. -/
inductive IsNaturalityMap : ∀ n n' : FloerVertex X f s, (n.Chains →ₗ[ZMod 2] n'.Chains) → Prop
  /-- The empty sequence. -/
  | refl (n : FloerVertex X f s) : IsNaturalityMap n n LinearMap.id
  /-- An isotopy or handleslide of the lower circles. -/
  | lower {n n' : FloerVertex X f s} (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : IsLowerChainMap n n' σ φ) : IsNaturalityMap n n' φ
  /-- An isotopy or handleslide of the upper circles. -/
  | upper {n n' : FloerVertex X f s} (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : IsUpperChainMap n n' σ φ) : IsNaturalityMap n n' φ
  /-- A stabilisation with a long neck. -/
  | stabilisation {n n' : FloerVertex X f s} (K : StabilisationDatum n.diagram n.path)
      (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s) (ε : ℝ)
      (J' : n'.diagram.StructurePath) (stretched : IsStretchedStabilisation K ε n'.diagram J')
      (long : IsLongNeck K ε s J') (φ : n.Chains →ₗ[ZMod 2] n'.Chains)
      (hφ : IsStabilisationChainMap n n' K ε J' φ) : IsNaturalityMap n n' φ
  /-- A diffeomorphism isotopic to the identity. -/
  | diffeomorphism {n n' : FloerVertex X f s} (d : BasedDiffeomorphism X X)
      (hd : d.IsIsotopicToId) (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (hh : IsTransport d.toDiffeomorph n.diagram n.path n'.diagram n'.path h)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : n.AreHomotopic n' φ (sameGenerators f s h)) :
      IsNaturalityMap n n' φ
  /-- A change of the path of almost complex structures. -/
  | continuation {n : FloerVertex X f s} {J : n.diagram.StructurePath}
      {hJ : J ∈ GenericPaths n.diagram}
      (φ : n.Chains →ₗ[ZMod 2] FloerVertex.Chains { n with path := J, mem_generic := hJ })
      (hφ : IsContinuationChainMap n J hJ φ) :
      IsNaturalityMap n { n with path := J, mem_generic := hJ } φ
  /-- A change of the complex structure of the surface and of the path through regular choices. -/
  | perturbation {n n' : FloerVertex X f s}
      (hs : AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h)
      (φ : n.Chains →ₗ[ZMod 2] n'.Chains) (hφ : n.AreHomotopic n' φ (sameGenerators f s h)) :
      IsNaturalityMap n n' φ
  /-- A sequence backwards. -/
  | symm {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
      (h : IsNaturalityMap n n' φ) (ψ : n'.Chains →ₗ[ZMod 2] n.Chains)
      (hψ : n.IsHomotopyInverse n' φ ψ) : IsNaturalityMap n' n ψ
  /-- Two sequences, one after the other. -/
  | trans {n n' n'' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
      {φ' : n'.Chains →ₗ[ZMod 2] n''.Chains} (h : IsNaturalityMap n n' φ)
      (h' : IsNaturalityMap n' n'' φ') : IsNaturalityMap n n'' (φ' ∘ₗ φ)

/-- The map `ι` is a *conjugation involution* `ι = Φ(H̄, H) ∘ η` from `CF(H, s)` to `CF(H, s̄)`: the
vertices `n` and `m` are one Heegaard pair `H` read at `s` and at its conjugate, and `ι` is chain
homotopic to the map `η`, the identity of the intersection points, to the complex of a conjugate
pair `H̄`, followed by a naturality map back to `H`.

See more: hendricks-manolescu-involutive-heegaard-floer p.12 ; hendricks-manolescu-involutive-heegaard-floer p.11
Convention: a class up to homotopy, as `Φ(H̄, H)` is one; that all these maps are homotopic and of square homotopic to the identity is the theorem, not part of it. -/
def IsConjugationInvolution (n : FloerVertex X f s) (m : FloerVertex X f s')
    (ι : n.Chains →ₗ[ZMod 2] m.Chains) : Prop :=
  SmoothEulerStructure.conj s = s' ∧
    (⟨m.diagram, m.path⟩ : (D : AnalyticDiagram X.orientation) × D.StructurePath) =
      ⟨n.diagram, n.path⟩ ∧
    ∃ (n' : FloerVertex X f s') (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
      (Φ : n'.Chains →ₗ[ZMod 2] m.Chains),
      n.IsConjugate n' h ∧ IsNaturalityMap n' m Φ ∧
        n.AreHomotopic m ι (Φ ∘ₗ n.conjugationIso n' h)

end StatementNotions
