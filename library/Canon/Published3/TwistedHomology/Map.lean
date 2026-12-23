/-
The functoriality of chains with twisted coefficients.
-/
import Canon.Lemmas.Links3.TwistedHomology.Chain
import Mathlib.RepresentationTheory.Rep.Res

/-!
# Functoriality of the chains with twisted coefficients

A homomorphism of groups, with compatible maps of the simplicial sets on which they act and of
their representations, induces a map of the complexes of chains with twisted coefficients.

## Main definition

* `Published3.twistedChainsMap e θ φ`: the map of complexes induced by `(e, θ, φ)`.
-/

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology

noncomputable section

namespace Published3

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {A : Rep.{u} k G} {B : Rep.{u} k H}
  {L : SimplicialObject (Action (Type u) G)} {M : SimplicialObject (Action (Type u) H)}

/-- The *map of chains with twisted coefficients* induced by a homomorphism of groups `e : G → H`,
a map `θ : L → M` of simplicial sets with `θ (g x) = e(g) θ(x)` and a linear map of
representations `φ : A → B` with `φ (g a) = e(g) φ(a)`.  It sends the class of `x ⊗ a`, for an
`n`-simplex `x` of `L` and `a` in `A`, to the class of `θ(x) ⊗ φ(a)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.119.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.3.7, Remark 1.3.8; Seong, A Torres
formula for twisted Reidemeister torsion, arXiv:2412.00080, Definition 2.1; May and Shulman,
Spectral sequences for local coefficients, Definition 1
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.120.
See more: Löh, Group Cohomology & Bounded Cohomology, Definition 1.3.7, Remark 1.3.8
Convention: L and M are any simplicial sets with actions of G and H; a standard treatment has a continuous map of two spaces, which acts on the singular simplices of their universal covers. -/
def twistedChainsMap (e : G →* H) (θ : L ⟶ M ⋙ Action.res (Type u) e) (φ : A ⟶ Rep.res e B) :
    twistedChains A L ⟶ twistedChains B M :=
  twistedChainsDesc
    (fun n x => twistedChain B M n ((θ.app (op ⦋n⦌)).hom x) ∘ₗ φ.hom.toLinearMap)
    (fun n g x a => (congrArg₂ (fun y b => twistedChain B M n y b)
      (ConcreteCategory.congr_hom ((θ.app (op ⦋n⦌)).comm g) x) (Rep.hom_comm_apply φ g a)).trans
      (twistedChain_smul (e g) _ _))
    fun n x a => (d_twistedChain n _ _).trans (Finset.sum_congr rfl fun i _ =>
      congrArg (fun y => (-1 : k) ^ (i : ℕ) • twistedChain B M n y (φ.hom a))
        (ConcreteCategory.congr_hom (congrArg Action.Hom.hom
          (θ.naturality (SimplexCategory.δ i).op)) x).symm)

end Published3

end
