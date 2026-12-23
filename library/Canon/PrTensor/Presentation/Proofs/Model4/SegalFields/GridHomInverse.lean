import Canon.PrTensor.Presentation.Proofs.Model.LevelHomInverse
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHomInverse

/-!
# Inverting morphisms of grids

A morphism of grids all of whose functors are equivalences has an inverse up to icons: on every
row and on every column it is the inverse of a morphism of level diagrams.

## Main definitions

* `BraidedDualizability.BrTensModel.GridHom.inverse`: the inverse of a morphism all of whose
  functors are equivalences.
* `BraidedDualizability.BrTensModel.GridHom.compInverse`, `GridHom.inverseComp`: the icons with
  identities.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace GridHom

variable {L L' : GridData k m P Q}

variable (F : GridHom L L') [∀ S p q g i j h, (((F.hom S).row p q g).app i j h).IsEquivalence]

instance (p q : Q) (g : p ≤ q) (S : Fin m → Bool) (i j : P) (h : i ≤ j) :
    (((F.row p q g).hom S).app i j h).IsEquivalence :=
  inferInstanceAs (((F.hom S).row p q g).app i j h).IsEquivalence

instance (i j : P) (h : i ≤ j) (S : Fin m → Bool) (p q : Q) (g : p ≤ q) :
    (((F.col i j h).hom S).app p q g).IsEquivalence :=
  inferInstanceAs (((F.hom S).row p q g).app i j h).IsEquivalence

/-- The inverse morphism of grids. -/
def inverse : GridHom L' L where
  hom S := (F.hom S).inverse
  ν {_ _ _} s {p q} g {_ _} h := (F.row p q g).invν s h
  oneIso {_} hS {p q} g {_ _} h := (F.row p q g).invOne hS h
  ν_naturality {_ _ _} s {p q} g {_ _} h := (F.row p q g).inverse.ν_naturality s h
  ν_comp {_ _ _} s {p q} g := (F.row p q g).inverse.ν_comp s
  ν_unit {_ _ _} s {p q} g := (F.row p q g).inverse.ν_unit s
  ν_vcomp {_ _ _} s {_ _ _} g g' {i j} h := (F.col i j h).inverse.ν_comp s g g'
  ν_vunit {_ _ _} s p {i j} h := (F.col i j h).inverse.ν_unit s p
  oneIso_comp {_} hS {p q} g := (F.row p q g).inverse.oneIso_comp hS
  oneIso_unit {_} hS {p q} g := (F.row p q g).inverse.oneIso_unit hS
  oneIso_vcomp {_} hS {_ _ _} g g' {i j} h := (F.col i j h).inverse.oneIso_comp hS g g'
  oneIso_vunit {_} hS p {i j} h := (F.col i j h).inverse.oneIso_unit hS p
  ν_α {_ _ _ _ _ _} h₁ h₂ h₃ h₄ {p q} g := (F.row p q g).inverse.ν_α h₁ h₂ h₃ h₄
  ν_σ {_ _ _} h₁ h₂ {p q} g := (F.row p q g).inverse.ν_σ h₁ h₂
  ν_υ {_ _} hE h₁ {p q} g := (F.row p q g).inverse.ν_υ hE h₁

/-- The inverse composed after the morphism is isomorphic to the identity. -/
def compInverse : F.comp (inverse F) ≅ GridHom.id L :=
  isoMk
    { app := fun S ↦ (F.hom S).compInverse.hom
      ν_comm := fun {_ _ _} s {p q} g {_ _} h X Y ↦
        (F.row p q g).compInverse.hom.ν_comm s h X Y
      oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
        (F.row p q g).compInverse.hom.oneIso_comm hS h }
    fun S ↦ (F.hom S).compInverse.isIso_hom

/-- The inverse composed before the morphism is isomorphic to the identity. -/
def inverseComp : (inverse F).comp F ≅ GridHom.id L' :=
  isoMk
    { app := fun S ↦ (F.hom S).inverseComp.hom
      ν_comm := fun {_ _ _} s {p q} g {_ _} h X Y ↦
        (F.row p q g).inverseComp.hom.ν_comm s h X Y
      oneIso_comm := fun {_} hS {p q} g {_ _} h ↦
        (F.row p q g).inverseComp.hom.oneIso_comm hS h }
    fun S ↦ (F.hom S).inverseComp.isIso_hom

end GridHom

end BraidedDualizability.BrTensModel

end
