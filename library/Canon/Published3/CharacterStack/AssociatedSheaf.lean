/-
Sheaves on the quotient of the representations of a group, from representations of the structure
group.
-/
import Canon.CharacterStack.QCoh
import Canon.Lemmas.Links3.CharacterStack.ComodulePoints
import Canon.Published3.CharacterStack.RepresentationPrestack

/-!
# The sheaf associated with a representation

Let `G = Spec H` be an affine group scheme over a field `k` and let `V` be a representation of `G`,
given as a comodule over `H`.  The group `G(R)` acts on `R ⊗ V` for every commutative `k`-algebra
`R`.  So `V` gives a quasi-coherent sheaf on every quotient by `G`: its module at a point with
values in `R` is `R ⊗ V`, and the arrows of the quotient act through their group elements.  It is
carried out here for the quotient `[Hom(Γ, G) / G]` of the representations of a group `Γ` in `G`.

## Main definitions

* `Published3.pointAction V R`: the action of `G(R)` on `R ⊗ V`.
* `Published3.associatedSheaf Γ`: the functor from the representations of `G` to the quasi-coherent
  sheaves on `[Hom(Γ, G) / G]`.
-/

open CategoryTheory AffineGroup
open scoped TensorProduct

universe u w

noncomputable section

namespace Published3

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The **action of the points of an affine group scheme** `G = Spec H` on a representation `V`:
the group `G(R)` acts on `R ⊗ V` by `R`-linear maps, and a point `g : H → R` takes `1 ⊗ v` to
`∑ g(hᵢ) ⊗ vᵢ`, where `∑ vᵢ ⊗ hᵢ` is the coaction of `v`.

See more: standard textbooks
Convention: a representation is a right comodule over the functions on the group, which gives a left action of the points. -/
def pointAction (V : Comod.{u, u, u} k H) (R : Type u) [CommRing R] [Algebra k R] :
    Points k H R →* Module.End R (R ⊗[k] V) where
  toFun g := ((TensorProduct.comm k V R).toLinearMap ∘ₗ
    g.hom.toLinearMap.lTensor V ∘ₗ V.coact).liftBaseChange R
  map_one' := map_one (ComodulePoints.action V R)
  map_mul' := map_mul (ComodulePoints.action V R)

/-- The **sheaf associated with a representation** `V` of the affine group scheme `G = Spec H`, on
the quotient `[Hom(Γ, G) / G]` of the representations of the group `Γ` in `G` by conjugation.  At a
point with values in `R` it is the module `R ⊗ V`, and an arrow `(f, g)`, with `f : R → S` and `g`
in `G(S)`, takes `r ⊗ v` to `f(r) • g (1 ⊗ v)`.  This is a functor from the representations of `G`
to the quasi-coherent sheaves.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: standard notion (Stacks Project, Section 39.12, Definition 39.12.1)
Convention: the quotient is a prestack, with the trivial torsors only; its quasi-coherent sheaves are those of the quotient stack. -/
def associatedSheaf (Γ : Type w) [Group Γ] :
    Comod.{u, u, u} k H ⥤ (representationPrestack (points k H) Γ).QCoh where
  obj V :=
    { module p := ModuleCat.of p.ring (p.ring ⊗[k] V)
      map {p q} φ := show p.ring ⊗[k] V →ₛₗ[φ.map.hom.toRingHom] q.ring ⊗[k] V from
        { toFun x := pointAction V q.ring φ.elt (φ.map.hom.toLinearMap.rTensor V x)
          map_add' := (ComodulePoints.transition V φ.map.hom φ.elt).map_add'
          map_smul' := (ComodulePoints.transition V φ.map.hom φ.elt).map_smul' }
      map_id _ := ComodulePoints.transition_id_one V
      map_comp φ ψ := ComodulePoints.transition_comp V φ.map.hom φ.elt ψ.map.hom ψ.elt
      cartesian φ := ComodulePoints.existsUnique_transition V φ.map.hom φ.elt }
  map f := ⟨fun p => (Comod.Hom.toLinearMap f).baseChange p.ring,
    fun φ => ComodulePoints.baseChange_transition f φ.map.hom φ.elt⟩
  map_id _ := Subtype.ext (funext fun _ => LinearMap.baseChange_id)
  map_comp _ _ := Subtype.ext (funext fun _ => LinearMap.baseChange_comp _ _)

end Published3

end
