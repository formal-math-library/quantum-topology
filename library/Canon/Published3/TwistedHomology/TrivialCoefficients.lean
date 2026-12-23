/-
Chains with trivial coefficients are the chains of the quotient.
-/
import Canon.Lemmas.Links3.TwistedHomology.Trivial

/-!
# Chains with trivial coefficients

If a group acts trivially on the coefficients, then the chains of a simplicial set with twisted
coefficients are the ordinary chains of its quotient by the group.

## Main definition

* `Published3.trivialTwistedChainsIso`: the isomorphism between the two complexes.
-/

universe u

open CategoryTheory Opposite Simplicial Published3.TwistedHomology

noncomputable section

namespace Published3

variable {k G : Type u} [CommRing k] [Group G] {L : SimplicialObject (Action (Type u) G)}
  {K : SSet.{u}}

/-- Let a group `G` act on a simplicial set `L` with quotient `p : L → K`: the map `p` of simplicial
sets is surjective in every degree and its fibres are the orbits of `G`.  For a representation `A`
on which `G` acts trivially this is the *isomorphism from the chains of `L` twisted by `A` to the
ordinary chain complex of `K` with coefficients in the module `A`*.  It sends the class of `x ⊗ a`
to the simplex `p x` with coefficient `a`.

For a path connected space `X` with universal cover `X̃` and the singular simplices `L` of `X̃` and
`K` of `X` this is the isomorphism `S_*(X̃) ⊗_{ℤ[π₁ X]} A ≅ S_*(X) ⊗ A`.  For the trivial group one
has `K = L`, and chains with twisted coefficients are ordinary chains.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.112.
See more: May, Shulman, Spectral sequences for local coefficients, Example 2
Convention: L is any simplicial set with an action of a group; the singular simplices of the universal cover are the case of the source. -/
def trivialTwistedChainsIso (A : Rep.{u} k G) [A.ρ.IsTrivial]
    (p : L ⋙ Action.forget (Type u) G ⟶ K) (hp : ∀ n, Function.Surjective (p.app n))
    (ho : ∀ (n : SimplexCategoryᵒᵖ) (x y : (L.obj n).V),
      p.app n x = p.app n y ↔ ∃ g : G, (L.obj n).ρ g x = y) :
    twistedChains A L ≅ K.chainComplex (ModuleCat.of k A.V) :=
  haveI := isIso_trivialTwistedChainsHom A (p := p) (fun n g x => ((ho n x _).2 ⟨g, rfl⟩).symm) hp
    fun n x y => (ho n x y).1
  asIso (trivialTwistedChainsHom A p fun n g x => ((ho n x _).2 ⟨g, rfl⟩).symm)

end Published3

end
