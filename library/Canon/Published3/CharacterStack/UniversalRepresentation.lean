import Canon.Lemmas.Links3.CharacterStack.RepresentationAlgebra

/-!
# The universal representation of a group

The algebra of functions on the representation scheme of a group `Γ` in an affine group scheme `G`
comes with a homomorphism from `Γ` to the points of `G` in it, of which every other homomorphism is
the image under exactly one map of algebras.

## Main definition

* `Published3.CharacterStack.universalRep`: the universal representation.
-/

noncomputable section

namespace Published3.CharacterStack

open AffineGroup

/-- The **universal representation** of a group `Γ` in the affine group scheme `G = Spec H`: the
homomorphism `ρ_U` from `Γ` to the points of `G` in the universal representation algebra `R(Γ, G)`
for which the value of the function `h` at `ρ_U γ` is the coordinate `x_(γ, h)`. Every homomorphism
from `Γ` to the points of `G` in a commutative `k`-algebra is the image of `ρ_U` under exactly one
map of algebras.

See more: sikora-character-varieties p.10
See more: sikora-character-varieties p.10
See more: sikora-character-varieties p.11
See more: sikora-character-varieties p.9
Convention: `H` is any commutative Hopf algebra over a commutative ring and `Γ` any group; the source has the functions on a complex algebraic group and a finitely generated group. -/
def universalRep {k H Γ : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [Group Γ] :
    Γ →* Points k H (RepAlgebra k H Γ) :=
  MonoidHom.mk' (fun γ => Points.of (RepAlgebra.coordHom γ)) RepAlgebra.of_coordHom_mul

end Published3.CharacterStack
