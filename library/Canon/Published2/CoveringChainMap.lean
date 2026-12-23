/-
The map of twisted cellular chains given by a map of coverings.
-/
import Canon.AlgebraicTopology.ReidemeisterTorsion
import Canon.Lemmas.Links2.CoveringChainMap.Cellular
import Canon.Lemmas.Links2.CoveringChainMap.ExtendScalars

/-!
# Maps of coverings on twisted chains

Let `p : E → X` and `p' : E' → X'` be regular coverings of CW complexes with the groups `G` and
`G'`. A map `f : E → E'` that is equivariant along a homomorphism `θ : G → G'` and takes skeleta
into skeleta induces a map of the cellular chains of `E` to those of `E'`, and of these chains with
coefficients in a field on which the two group rings act compatibly.

## Main definitions

* `Published2.CoveringChainMap.IsCellularLift`: equivariant maps of coverings over cellular maps.
* `Published2.CoveringChainMap.map`: the chain map of twisted cellular chain complexes.
-/

open Topology Topology.CWComplex Topology.RelCWComplex Set

universe u v w w'

namespace Published2.CoveringChainMap

variable {E X E' X' : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [TopologicalSpace E'] [TopologicalSpace X'] [T2Space X']
  [CWComplex (univ : Set X')] {p : E → X} {p' : E' → X'} {G : Type w} {G' : Type w'} [Group G]
  [Group G'] [MulAction G E] [MulAction G' E'] {θ : G →* G'} {f : C(E, E')} {F : Type v} [Field F]

variable (p p' θ f) in
/-- The continuous map `f : E → E'` between the total spaces of coverings `p : E → X` and
`p' : E' → X'` with the groups `G` and `G'` is a **cellular map of coverings** along the
homomorphism `θ : G → G'`: it is equivariant, `f(g e) = θ(g) f(e)`, and takes the part of `E` over
the `n`-skeleton of `X` into the part of `E'` over the `n`-skeleton of `X'`, for every `n`.

For the universal coverings these are the lifts of the cellular maps from `X` to `X'`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.358.
See more: Lück, A Basic Introduction to Surgery Theory, §2.2, before (2.12) -/
structure IsCellularLift : Prop where
  /-- The map is equivariant along `θ`. -/
  map_smul : ∀ (g : G) (e : E), f (g • e) = θ g • f e
  /-- The map takes skeleta into skeleta. -/
  mapsTo : ∀ n,
    MapsTo f (liftedSkeletonLT p (univ : Set X) n) (liftedSkeletonLT p' (univ : Set X') n)

/-- The **map of twisted chains** of a cellular map `f` of regular coverings along `θ`, for a
homomorphism `φ` from the group ring of `G'` to a field `F`: the `F`-linear chain map
`F ⊗ C_*(E) → F ⊗ C_*(E')` with `a ⊗ c ↦ a ⊗ f_*(c)`, where the group ring of `G'` acts on `F`
through `φ`, and that of `G` through `θ` and `φ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.358; Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.119.
See more: Seong, A Torres formula for twisted Reidemeister torsion, arXiv:2412.00080, Definition 2.1;
Friedl, Nagel, Orson, Powell, A survey of the foundations of four-manifold theory, arXiv:1910.07372,
Definition A.2 -/
noncomputable def map (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G')
    (hf : IsCellularLift p p' θ f) (φ : MonoidAlgebra ℤ G' →+* F) :
    twistedCellularChainComplex hp (φ.comp (MonoidAlgebra.mapDomainRingHom ℤ θ)) ⟶
      twistedCellularChainComplex hp' φ :=
  ExtendScalars.semilinearChainMap (MonoidAlgebra.mapDomainRingHom ℤ θ) φ
    (Links.cellularMap hp hp' hf.mapsTo) (Links.cellularMap_smul hp hp' hf.mapsTo hf.map_smul)
    (Links.cellularMap_d hp hp' hf.mapsTo)

end Published2.CoveringChainMap
