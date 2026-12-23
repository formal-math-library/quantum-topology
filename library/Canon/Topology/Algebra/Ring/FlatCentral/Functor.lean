import Canon.Topology.Algebra.Ring.FlatCentral
import Canon.CategoryTheory.Presentable.DGCategory.IndCompletion
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Monoidal.Action.Basic

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

universe w u v u₁ v₁ u₂ u₃ v₃

namespace CategoryTheory

variable {Z : Type u} [CommRing Z]

/-- `φ^! : C ⥤ C_{Z/I}` for a discrete quotient `φ : Z → Z/I`: the right adjoint of the inclusion
of the full subcategory of objects killed by `I`, `X ↦ Hom_Z(Z/I, X)`, the largest subobject of
`X` killed by `I`. The source asks `Z/I` reasonable, which makes the internal Hom exist; here its
existence is the hypothesis `IsLeftAdjoint`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.2, unnumbered (p. 150).
Catalogue: rt-con-functor-phi-c-c-z-reasonable-quotient-phi-z-z. -/
noncomputable def Linear.torsionByCoreflector (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear Z C] (I : Ideal Z) [(Linear.torsionBy (C := C) Z I).ι.IsLeftAdjoint] :
    C ⥤ Linear.TorsionBy C Z I :=
  (Linear.torsionBy (C := C) Z I).ι.rightAdjoint

namespace ModTensorCat

variable (Z) (A : Type v) [Ring A] [Algebra Z A]

section Forget

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- The forgetful functor `C_{Z'} = Z'–mod⊗C ⥤ C`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-right-adjoint-phi-forgetful-functor-c-z-c-derived-functor-r. -/
@[simps]
def forget : ModTensorCat Z A C ⥤ C where
  obj M := M.obj
  map f := f.hom

/-- Zero morphisms of `Z'–mod⊗C`: the zero morphism of `C` intertwines every action.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-right-adjoint-phi-forgetful-functor-c-z-c-derived-functor-r. -/
instance : HasZeroMorphisms (ModTensorCat Z A C) where
  zero _ _ := ⟨⟨0, fun _ => by rw [comp_zero, zero_comp]⟩⟩
  comp_zero _ _ := ModTensorCat.Hom.ext (comp_zero (f := _))
  zero_comp _ _ _ _ := ModTensorCat.Hom.ext (zero_comp (f := _))

/-- The forgetful functor preserves zero morphisms.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-right-adjoint-phi-forgetful-functor-c-z-c-derived-functor-r. -/
instance : (forget Z A C).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- `φ^! : C ⥤ C_{Z'}` for `φ : Z → Z'`: the right adjoint of the forgetful functor,
`X ↦ Hom_Z(Z', X)`; the source asks `Z'` finitely presented over `Z`, which makes it exist; here
its existence is the hypothesis `IsLeftAdjoint`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-right-adjoint-phi-forgetful-functor-c-z-c-derived-functor-r. -/
noncomputable abbrev coextend [(forget Z A C).IsLeftAdjoint] : C ⥤ ModTensorCat Z A C :=
  (forget Z A C).rightAdjoint

end Forget

section Derived

variable (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear Z C]

/-- The quasi-isomorphisms of complexes in `C_{Z'}`: the maps whose underlying map of complexes
in `C` is a quasi-isomorphism; `D(C_{Z'})` is the localisation at them.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-right-adjoint-phi-forgetful-functor-c-z-c-derived-functor-r. -/
def quasiIso : MorphismProperty (CochainComplex (ModTensorCat Z A C) ℤ) :=
  (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).inverseImage
    ((forget Z A C).mapHomologicalComplex (ComplexShape.up ℤ))

/-- `R(φ^!) : D(C) ⥤ D(C_{Z'})`, the total right derived functor of `φ^!` applied termwise to
complexes (the source restricts to `D^+`, where it exists by injective resolutions).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §23.1, unnumbered (p.149).
Catalogue: rt-con-right-adjoint-phi-forgetful-functor-c-z-c-derived-functor-r. -/
noncomputable def rightDerivedCoextend [HasDerivedCategory.{w} C] [(forget Z A C).IsLeftAdjoint]
    [((coextend Z A C).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ (quasiIso Z A C).Q)
      |>.HasRightDerivedFunctor (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))] :
    DerivedCategory C ⥤ (quasiIso Z A C).Localization :=
  ((coextend Z A C).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ (quasiIso Z A C).Q)
    |>.totalRightDerived DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))

end Derived

end ModTensorCat

/-- `Φperf : A ⥤ D`, `F ↦ F ⊙ Ξ̂`, for `A` acting on the monoidal `D`, with
`Ξ̂ = π^R(π(𝟙_D))` the unit of `D` projected by `π : D ⥤ D'` and sent back by its right adjoint
(`D' = D̂_IW`; `A = D_perf^{Ǧ}(Ŝt)`); `Φperf(𝟙) ≅ Ξ̂`.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §2.2.2,
unnumbered, p. 12.
Catalogue: rt-con-functor-perf. -/
noncomputable def MonoidalCategory.MonoidalLeftAction.actionRightMonadUnit {A : Type u₁}
    {D : Type u₂} {D' : Type u₃} [Category.{v₁} A] [Category.{v} D] [Category.{v₃} D']
    [MonoidalCategory A] [MonoidalCategory D] [MonoidalLeftAction A D] (π : D ⥤ D')
    [π.IsLeftAdjoint] : A ⥤ D :=
  MonoidalLeftAction.actionRight A (π.rightAdjoint.obj (π.obj (𝟙_ D)))

end CategoryTheory

namespace SSet

/-- `F : X ⟶ Y` is the *ind-extension* of `f : C ⟶ Y` along `ι : C ⟶ X`: `ι` exhibits `X` as
`Ind(C)`, `F` restricts to `f` along `ι`, and `F` preserves colimits of small filtered diagrams.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equation (A.3).
Catalogue: rt-con-functor-qc-qc-extending-perfect-complexes-ind-coherent-sheav. -/
def IsIndExtensionAlong.{w₁, u'} {C X Y : SSet.{u'}} (ι : C ⟶ X) (f : C ⟶ Y) (F : X ⟶ Y) : Prop :=
  IsIndCompletion.{w₁} ι ∧ ι ≫ F = f ∧
    ∀ (K : SSet.{u'}) (_ : ∀ n, Small.{w₁} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
      IsCardinalFiltered.{w₁} Cardinal.aleph0 K → IsColimitCocone c → MapsToColimit F c

/-- The ind-extension of `f : C ⟶ Y` along `ι : C ⟶ X = Ind(C)`; `Ξ : QC ⟶ QC^!` is the one of
`Perf ↪ Coh ↪ QC^!` along `Perf ↪ QC`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equation (A.3).
Catalogue: rt-con-functor-qc-qc-extending-perfect-complexes-ind-coherent-sheav. -/
structure IndExtension.{w₁, u'} {C X Y : SSet.{u'}} (ι : C ⟶ X) (f : C ⟶ Y) where
  /-- The extended functor `X ⟶ Y`. -/
  functor : X ⟶ Y
  isIndExtension : IsIndExtensionAlong.{w₁} ι f functor

/-- `Ψ : QC^! ⟶ QC`, right adjoint to `Ξ`: the ind-extension of `g : D ⟶ X` (`Coh ↪ QC`) along
`κ : D ⟶ Y` (`Coh ↪ QC^! = Ind(Coh)`) with an adjunction `Ξ ⊣ Ψ` of quasi-categories.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Remark A.1.6.
Catalogue: rt-con-functor-qc-qc-right-adjoint. -/
structure IndExtension.RightAdjoint.{w₁, u'} {C X Y D : SSet.{u'}} {ι : C ⟶ X} {f : C ⟶ Y}
    (Ξ : IndExtension.{w₁} ι f) (κ : D ⟶ Y) (g : D ⟶ X) where
  /-- `Ψ` as an ind-extension. -/
  psi : IndExtension.{w₁} κ g
  /-- `Ξ ⊣ Ψ`. -/
  adj : Bicategory.Adjunction (ObjectProperty.homMk Ξ.functor :
    (⟨X, Ξ.isIndExtension.1.2.1⟩ : QCat) ⟶ ⟨Y, psi.isIndExtension.1.2.1⟩)
    (ObjectProperty.homMk psi.functor)

end SSet
