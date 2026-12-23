import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LinkBracket
import Canon.Other.Proofs.LinkHomology.BarNatan.Discs
import Canon.Other.Proofs.LinkHomology.BarNatan.TautologicalComplex
import Canon.Other.Proofs.LinkHomology.BarNatan.DottedKob
import Canon.Other.Proofs.LinkHomology.Khovanov.Resolution

/-!
# Complexes of discs

The tautological functor of the empty smoothing turns a formal complex over cobordisms without
boundary into a complex of modules. For the bracket of a link diagram these modules consist of
combinations of discs on the circles of the states, and labelled states name such discs.

## Main definitions

* `Canon.BarNatan.chainDiscs`: the discs of a Khovanov chain;
* `Canon.BarNatan.InducesUpToSign`: what a map of brackets gives on homology by discs.
-/

noncomputable section

open CategoryTheory

namespace Canon.BarNatan

open LinkHomology UnorientedVirtualTangleDiagram

universe u

variable (k : Type u) [CommRing k]

/-- The discs of a chain in degree `i`: at each state with `i + n₋` crossings smoothed to `1`, the
combination of discs on its circles whose coefficients are the values of the chain at the
labellings of that state, with the sign `-1` to the number of pairs of `1`-smoothed crossings.


-/
def chainDiscs {D : LinkDiagram} (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar) (i : ℤ) :
    (KhovanovGenerator D.toUnorientedDiagram → k) →ₗ[k]
      ∀ B : (VirtualTangleDiagram.ofLinkDiagram D).Layer i,
        (LocalCob.mk Smoothing.empty : DottedCob k 0) ⟶ ⟨stateSmoothing hD B.1⟩ :=
  LinearMap.pi fun B => ((-1 : k) ^ B.1.card.choose 2) •
    (discMap k ⟨stateSmoothing hD B.1⟩ ∘ₗ
      LinearMap.funLeft k k fun l => ⟨B.1, l ∘ closedCircleEquiv hD B.1⟩)

/-- Under `F_∅`, and with chains read as their discs, the chain map `φ` of brackets induces on
homology the map of the linear map `χ` of Khovanov chains, up to one sign: the discs of a cycle `z`
go to the discs of `± χ z` plus a boundary.


-/
def InducesUpToSign {D D' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
    {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket k hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket k hD')
    (χ : (KhovanovGenerator D.toUnorientedDiagram → k) →ₗ[k]
      (KhovanovGenerator D'.toUnorientedDiagram → k)) : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, khovanovDifferential k D z = 0 → ∃ u, ∀ i,
    ((tautologicalComplexFunctor k).map ((toDottedComplex k 0).map φ)).f i (chainDiscs k hD i z) =
      chainDiscs k hD' i ((ε : k) • χ z + khovanovDifferential k D' u)

end Canon.BarNatan

end
