import Canon.Lemmas.Links3.CharacterStack.ConjugationCoaction

/-!
# Conjugation of representations

An affine group scheme `G` acts on the representation scheme `Hom(Γ, G)` of a group `Γ` by
conjugation. The quotient is the character stack, and the invariant functions form the coordinate
ring of the character variety.

## Main definition

* `Published3.CharacterStack.conjCoaction`: the action on the functions, as a coaction.
-/

noncomputable section

namespace Published3.CharacterStack

variable (k H Γ : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] [Group Γ]

/-- The **conjugation coaction** on the universal representation algebra `R(Γ, G)` of a group `Γ` in
the affine group scheme `G = Spec H`: the comodule for which a point `g` of `G` sends a function `f`
on the representations to the function `ρ ↦ f (g⁻¹ ρ g)`. The coaction is the map of algebras that
sends `f` to the function `(ρ, g) ↦ f (g⁻¹ ρ g)` in `R(Γ, G) ⊗ H`.

See more: sikora-character-varieties p.21
See more: sikora-character-varieties p.21
See more: sikora-character-varieties p.2
Convention: `H` is any commutative Hopf algebra over a commutative ring and `Γ` any group; the automorphism that the second source gives to `g`, by the homomorphism `g ρ g⁻¹`, is the action of `g⁻¹` here, so that a product of points acts as the composite. -/
def conjCoaction : RightComodule k H (RepAlgebra k H Γ) :=
  RightComodule.ofAlgHom (conjHom k H Γ) (congrArg AlgHom.toLinearMap (coassoc_conjHom k H Γ))
    (congrArg AlgHom.toLinearMap (counit_conjHom k H Γ))

/-- The representation algebra is a comodule algebra. -/
theorem isAlgebraCoaction_conjCoaction : (conjCoaction k H Γ).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

end Published3.CharacterStack
