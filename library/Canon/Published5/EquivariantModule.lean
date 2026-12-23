/-
Equivariant modules over the ring of functions on a representation variety.
-/
import Canon.Comodule.Basic
import Canon.Lemmas.Published5.DiagonalCoaction
import Canon.Lemmas.Published5.HomCoordinateRing

/-!
# Equivariant modules on a representation variety

Let `G = Spec H` be an affine group scheme over a field `k` and let `Γ` be a group.  The group
scheme acts on the representation variety `Hom(Γ, G)` by conjugation, so the ring of functions on it
is an algebra in the category of representations of `G`.  An equivariant module is a module over
this algebra in the category of representations.

## Main definitions

* `Published5.conjugation k H Γ`: the conjugation action, as a coaction on functions.
* `Published5.EquivariantModule k H Γ`: the category of equivariant modules.
-/

open AffineGroup CategoryTheory TensorProduct

universe u

noncomputable section

namespace Published5

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (Γ : Type u) [Group Γ]

/-- The **conjugation action** of `G = Spec H` on the functions on the representation variety
`Hom(Γ, G)`, as a coaction: the function `f` goes to the function `(ρ, g) ↦ f (g⁻¹ ρ g)` on
`Hom(Γ, G) × G`. -/
def conjugation : HomCoordinateRing k H Γ →ₐ[k] HomCoordinateRing k H Γ ⊗[k] H :=
  let g : Points k H (HomCoordinateRing k H Γ ⊗[k] H) :=
    Points.of Algebra.TensorProduct.includeRight
  HomCoordinateRing.eval ((MulAut.conj g⁻¹).toMonoidHom.comp
    ((Points.map Algebra.TensorProduct.includeLeft).comp HomCoordinateRing.universal))

/-- An **equivariant module** on the representation variety `Hom(Γ, G)` of a group `Γ` in the affine
group scheme `G = Spec H` over the field `k`: a module over the algebra of functions on `Hom(Γ, G)`
in the category of representations of `G`, where `G` acts on the functions by conjugation.  It is a
representation of `G`, of any dimension, with an action of the functions for which
`g • (f • m) = (g • f) • (g • m)` for every function `f`, every element `m` and every point `g` of
`G`, where `g • f` is the function `ρ ↦ f (g⁻¹ ρ g)`.  A representation is a right comodule over
`H`, and the condition is stated for the universal point `g`.

See more: bzbj-integrating-quantum-groups p.10; bzbj-integrating-quantum-groups p.49
Convention: Γ is any group, where the source has the fundamental group of a surface; the morphisms (`EquivariantModule.instCategory`) are the maps of representations that are linear over the functions. -/
structure EquivariantModule where
  /-- The underlying representation of the group scheme. -/
  rep : Comod.{u, u, u} k H
  /-- The action of the functions on the representation variety. -/
  [module : Module (HomCoordinateRing k H Γ) rep.carrier]
  [isScalarTower : IsScalarTower k (HomCoordinateRing k H Γ) rep.carrier]
  /-- The action is a map of representations. -/
  coact_smul : ∀ (f : HomCoordinateRing k H Γ) (m : rep.carrier),
    rep.coact (f • m) = tensorSMul (conjugation k H Γ f) (rep.coact m)

namespace EquivariantModule

variable {k H Γ}

instance instModule (M : EquivariantModule k H Γ) :
    Module (HomCoordinateRing k H Γ) M.rep.carrier :=
  M.module

instance instIsScalarTower (M : EquivariantModule k H Γ) :
    IsScalarTower k (HomCoordinateRing k H Γ) M.rep.carrier :=
  M.isScalarTower

/-- The morphisms of equivariant modules: the maps that are linear over the functions on the
representation variety and commute with the coactions. -/
def Hom (M N : EquivariantModule k H Γ) : Type u :=
  { f : M.rep.carrier →ₗ[HomCoordinateRing k H Γ] N.rep.carrier //
    ∀ m, N.rep.coact (f m) = (f.restrictScalars k).rTensor H (M.rep.coact m) }

instance instCategory : Category (EquivariantModule k H Γ) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun m => by
    rw [LinearMap.id_apply]
    exact (LinearMap.rTensor_id_apply H M.rep.carrier (M.rep.coact m)).symm⟩
  comp f g := ⟨g.1.comp f.1, fun m => by
    rw [LinearMap.comp_apply, g.2, f.2]
    exact (LinearMap.rTensor_comp_apply H (g.1.restrictScalars k) (f.1.restrictScalars k) _).symm⟩

end EquivariantModule

end Published5
