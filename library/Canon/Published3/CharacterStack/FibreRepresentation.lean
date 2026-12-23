/-
The representation of an affine group scheme on the fibre of a sheaf at the trivial representation.
-/
import Canon.Lemmas.Links3.CharacterStack.TrivialPoints

/-!
# The fibre of a sheaf at the trivial representation

Let `G = Spec H` be an affine group scheme over a field `k` and let `Γ` be a group.  The elements of
`G` are automorphisms of the trivial representation of `Γ`, so they act on the fibre at this point
of a quasi-coherent sheaf on the quotient `[Hom(Γ, G) / G]`.

## Main definitions

* `Published3.fibreRepresentation Γ`: the functor from the quasi-coherent sheaves on
  `[Hom(Γ, G) / G]` to the representations of `G`.
-/

open CategoryTheory AffineGroup
open scoped TensorProduct

universe u w

noncomputable section

namespace Published3

open TrivialPoints

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The **fibre representation** of a quasi-coherent sheaf `F` on the quotient `[Hom(Γ, G) / G]`,
for an affine group scheme `G = Spec H` over a field `k` and a group `Γ`.  The representation is
carried by the module `M` of `F` at the trivial representation `Γ → G(k)`.  The identity of `H` is a
point of `G` with values in `H`, which gives an arrow from this trivial representation to the one
over `H`.  The module of `F` there is `H ⊗ M`, and the restriction along the arrow is the coaction.
A morphism of sheaves goes to its component at the trivial representation.

See more: gaitsgory-rozenblyum-vol1 p.8
Convention: the representations are right comodules over H; the source has trivial Γ, where the quotient is BG, and for any Γ this is the pullback of the sheaf to BG along the trivial representation. -/
def fibreRepresentation (Γ : Type w) [Group Γ] :
    (representationPrestack (points k H) Γ).QCoh ⥤ Comod.{u, u, u} k H where
  obj F :=
    { carrier := At F (triv k H Γ k)
      coact :=
        { toFun m := TensorProduct.comm k H _ ((frame H F).symm
            (F.map (arrow Γ (Algebra.ofId k H) (Points.of (AlgHom.id k H))) m))
          map_add' := (coact F).map_add'
          map_smul' := (coact F).map_smul' }
      coassoc := coact_coassoc F
      counit := coact_counit F }
  map α := Comod.ofHom (fibreMap α)
    (ComodulePoints.coact_comp_of_translate (translate_fibreMap α _))

end Published3

end
