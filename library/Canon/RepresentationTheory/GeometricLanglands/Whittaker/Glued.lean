import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Point
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.FreeField.Heisenberg
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.SingleObj
import Mathlib.RingTheory.PicardGroup

universe u v w w' w₁ w₁'

open scoped TensorProduct
open LieModule.Cohomology

namespace LieAlgebra

variable (k : Type u) [Field k] {K : Type w} [CommRing K] [Algebra k K]
  (φ : K ≃ₐ[k] LaurentSeries k)

/-- The power `m_x^N ⊂ K_x` of the maximal ideal of `O_x`, read in the formal coordinate `φ`: the
`f` such that `φ f` has no term `tⁿ` with `n < N`.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.2.6, unnumbered, prose.
Catalogue: rt-def-smooth-module-2. -/
noncomputable def maxIdealPowAt (N : ℕ) : Submodule k K :=
  ⨅ (n : ℤ) (_ : n < N),
    LinearMap.ker ((HahnSeries.coeff.linearMap n : LaurentSeries k →ₗ[k] k) ∘ₗ φ.toLinearMap)

variable (n h : Type v) [AddCommGroup n] [Module k n] [AddCommGroup h] [Module k h]

/-- The subspace `(𝔫 ⊗ m_x^N) ⊕ (𝔫* ⊗ m_x^N dφ)` of `ψ_x`, with no central part.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.2.6, unnumbered, prose.
Catalogue: rt-def-smooth-module-2. -/
noncomputable def NilHeisenbergAt.congruencePart (N : ℕ) : Submodule k (NilHeisenbergAt k φ n) :=
  (((LinearMap.range ((maxIdealPowAt k φ N).subtype.rTensor (n × Module.Dual k n))).comap
      (AbelianLie.equiv k _).toLinearMap).prod ⊥).comap
    ((ofProd _).symm.linearEquiv k).toLinearMap

variable [CharZero k]

/-- The Lie algebra `ĥ_{0,x}`: the extension of `𝔥 ⊗ K_x` by `k·1` along `κ·Res(f dg)` at `κ = 0`,
i.e. `CartanHeisenbergAt` at `κ = 0` (its cocycle vanishes, so it is abelian).
See more: Frenkel, *Langlands correspondence for loop groups*, §6.2.6, unnumbered, prose.
Catalogue: rt-def-smooth-module-2. -/
abbrev HeisenbergAtLevelZero : Type _ :=
  CartanHeisenbergAt k h φ 0 LinearMap.BilinForm.isSymm_zero

/-- The subspace `𝔥 ⊗ m_x^N` of `ĥ_{0,x}`, with no central part.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.2.6, unnumbered, prose.
Catalogue: rt-def-smooth-module-2. -/
noncomputable def HeisenbergAtLevelZero.congruencePart (N : ℕ) :
    Submodule k (HeisenbergAtLevelZero k φ h) :=
  ((LinearMap.range ((maxIdealPowAt k φ N).subtype.rTensor (AbelianLie h))).prod ⊥).comap
    ((ofProd _).symm.linearEquiv k).toLinearMap

variable (M : Type*) [AddCommGroup M]
  [LieRingModule (NilHeisenbergAt k φ n × HeisenbergAtLevelZero k φ h) M]

/-- A smooth module over `ψ_x ⊕ ĥ_{0,x}`: every vector is killed by the congruence subspace
`(𝔫 ⊗ m_x^N) ⊕ (𝔫* ⊗ m_x^N dφ) ⊕ (𝔥 ⊗ m_x^N)` for some `N`, which may depend on the vector.
See more: Frenkel, *Langlands correspondence for loop groups*, §6.2.6, unnumbered, prose.
Catalogue: rt-def-smooth-module-2. -/
def IsSmoothHeisenbergSumModule : Prop :=
  ∀ v : M, ∃ N : ℕ, ∀ x ∈ (NilHeisenbergAt.congruencePart k φ n N).prod
    (HeisenbergAtLevelZero.congruencePart k φ h N), ⁅x, v⁆ = 0

end LieAlgebra

namespace CategoryTheory

open Bicategory

/-- An equality of objects of `Core C` gives `eqToHom` on the underlying isomorphism.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
theorem Core.eqToHom_iso_hom {C : Type*} [Category C] {x y : Core C} (h : x = y) :
    (eqToHom h).iso.hom = eqToHom (congrArg Core.of h) := by
  subst h; rfl

namespace Pseudofunctor

variable {C : Type*} [Category C] (F : LocallyDiscrete C ⥤ᵖ Cat.{v, w})

/-- Over a locally discrete bicategory every `2`-morphism is an equality, so `F.map₂` of it is
`eqToHom` objectwise.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
theorem map₂_app_locallyDiscrete {X Y : LocallyDiscrete C} {f g : X ⟶ Y} (η : f ⟶ g)
    (x : F.obj X) :
    (F.map₂ η).toNatTrans.app x = eqToHom (by rw [LocallyDiscrete.eq_of_hom η]) := by
  obtain rfl := LocallyDiscrete.eq_of_hom η
  obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
  simp only [PrelaxFunctor.map₂_id, Cat.Hom.toNatTrans_id, NatTrans.id_app, eqToHom_refl]

/-- The left unitality of `F`, objectwise, in the form used by `Pseudofunctor.core`.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
theorem core_left_aux {X Y : C} (f : X ⟶ Y) (y : F.obj (.mk X)) :
    ((F.map₂ (λ_ f.toLoc).hom).toNatTrans.app y ≫
      (F.map f.toLoc).toFunctor.map ((F.mapId _).inv.toNatTrans.app y)) ≫ 𝟙 _ ≫
      (F.map f.toLoc).toFunctor.map ((F.mapId _).hom.toNatTrans.app y) ≫
      (F.map f.toLoc).toFunctor.map (𝟙 y) = eqToHom (by simp only [Category.id_comp]) := by
  simp only [Category.id_comp, Category.assoc, ← Functor.map_comp, map₂_app_locallyDiscrete]
  simp only [Cat.Hom.id_toFunctor, Functor.id_obj, Category.comp_id,
    Cat.Hom.inv_hom_id_toNatTrans_app, Functor.map_id]

/-- The right unitality of `F`, objectwise, in the form used by `Pseudofunctor.core`.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
theorem core_right_aux {X Y : C} (f : X ⟶ Y) (y : F.obj (.mk X)) :
    ((F.map₂ (ρ_ f.toLoc).hom).toNatTrans.app y ≫
      (F.mapId _).inv.toNatTrans.app ((F.map f.toLoc).toFunctor.obj y)) ≫ 𝟙 _ ≫
      (F.mapId _).hom.toNatTrans.app ((F.map f.toLoc).toFunctor.obj y) ≫ 𝟙 _ =
      eqToHom (by simp only [Category.comp_id, Cat.Hom.id_toFunctor, Functor.id_obj]) := by
  simp only [Category.id_comp, Category.comp_id, Category.assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app, map₂_app_locallyDiscrete]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- The core of a prestack: `X ↦ Core (F X)`, the groupoid of objects of `F X` and their
isomorphisms, with the transition functors and coherence isomorphisms of `F` restricted to it.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
def core : LocallyDiscrete C ⥤ᵖ Cat.{v, w} :=
  LocallyDiscrete.mkPseudofunctor (fun X => Cat.of (Core (F.obj (.mk X))))
    (fun f => (F.map f.toLoc).toFunctor.core.toCatHom)
    (fun X => Cat.Hom.isoMk ((Cat.Hom.toNatIso (F.mapId (.mk X))).core ≪≫ Functor.coreId _))
    (fun f g => Cat.Hom.isoMk
      ((Cat.Hom.toNatIso (F.mapComp f.toLoc g.toLoc)).core ≪≫ Functor.coreComp _ _))
    (fun f g h => by
      ext x
      apply Core.hom_ext
      simp only [Cat.of_α, Quiver.Hom.comp_toLoc, Functor.toCatHom_toFunctor,
        Cat.Hom.comp_toFunctor, Cat.Hom.isoMk_hom, Iso.trans_hom, NatTrans.toCatHom₂_comp,
        comp_whiskerRight, Cat.Hom.isoMk_inv, Iso.trans_inv, whiskerLeft_comp, Category.assoc,
        Cat.Hom.toNatTrans_comp, NatTrans.toCatHom₂_toNatTrans, Cat.whiskerRight_toNatTrans,
        Cat.associator_hom_toNatTrans, Cat.whiskerLeft_toNatTrans, NatTrans.comp_app,
        Functor.comp_obj, Functor.whiskerRight_app, Functor.associator_hom_app,
        Functor.whiskerLeft_app, Category.id_comp, coreCategory_comp_iso, Iso.core_hom_app_iso_hom,
        Cat.Hom.toNatIso_hom, Functor.coreComp_hom_app_iso_hom, Functor.core_map_iso_hom,
        Functor.coreComp_inv_app_iso_hom, Iso.core_inv_app_iso_hom, Cat.Hom.toNatIso_inv,
        Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, Core.eqToHom_iso_hom]
      repeat erw [Functor.map_id]
      repeat erw [Category.id_comp]
      erw [reassoc_of% (F.mapComp_assoc_left_hom_app f.toLoc g.toLoc h.toLoc x.of),
        Cat.Hom.hom_inv_id_toNatTrans_app_assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
        Category.comp_id, map₂_app_locallyDiscrete])
    (fun f => by
      ext x
      apply Core.hom_ext
      simp only [Cat.of_α, Quiver.Hom.comp_toLoc, Quiver.Hom.id_toLoc, Functor.toCatHom_toFunctor,
        Cat.Hom.comp_toFunctor, Cat.Hom.isoMk_hom, Iso.trans_hom, NatTrans.toCatHom₂_comp,
        Cat.Hom.id_toFunctor, comp_whiskerRight, Category.assoc, Cat.Hom.toNatTrans_comp,
        NatTrans.toCatHom₂_toNatTrans, Cat.whiskerRight_toNatTrans, Cat.leftUnitor_hom_toNatTrans,
        NatTrans.comp_app, Functor.comp_obj, Functor.whiskerRight_app, Functor.id_obj,
        Functor.leftUnitor_hom_app, Category.comp_id, coreCategory_comp_iso,
        Iso.core_hom_app_iso_hom, Cat.Hom.toNatIso_hom, Functor.coreComp_hom_app_iso_hom,
        Functor.core_map_iso_hom, Functor.coreId_hom_app_iso_hom, Cat.Hom₂.eqToHom_toNatTrans,
        eqToHom_app, Core.eqToHom_iso_hom]
      erw [mapComp_id_left_hom_app]
      exact core_left_aux F f x.of)
    (fun f => by
      ext x
      apply Core.hom_ext
      simp only [Cat.of_α, Quiver.Hom.comp_toLoc, Quiver.Hom.id_toLoc, Functor.toCatHom_toFunctor,
        Cat.Hom.comp_toFunctor, Cat.Hom.isoMk_hom, Iso.trans_hom, NatTrans.toCatHom₂_comp,
        Cat.Hom.id_toFunctor, whiskerLeft_comp, Category.assoc, Cat.Hom.toNatTrans_comp,
        NatTrans.toCatHom₂_toNatTrans, Cat.whiskerLeft_toNatTrans, Cat.rightUnitor_hom_toNatTrans,
        NatTrans.comp_app, Functor.comp_obj, Functor.whiskerLeft_app, Functor.id_obj,
        Functor.rightUnitor_hom_app, Category.comp_id, coreCategory_comp_iso,
        Iso.core_hom_app_iso_hom, Cat.Hom.toNatIso_hom, Functor.coreComp_hom_app_iso_hom,
        Functor.coreId_hom_app_iso_hom, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app,
        Core.eqToHom_iso_hom]
      erw [mapComp_id_right_hom_app]
      exact core_right_aux F f x.of)

end Pseudofunctor

/-- The invertible modules, as a property of the objects of `R ↦ ModuleCat R`.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
noncomputable def invertibleModules :
    CommRingCat.moduleCatExtendScalarsPseudofunctor.{u}.ObjectProperty where
  prop R := fun M : ModuleCat.{u} R.as => Module.Invertible R.as M

/-- Base change `S ⊗_R M` of an invertible `R`-module is invertible.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
instance : (invertibleModules.{u}).IsClosedUnderMapObj where
  map_obj {R S M} hM f := by
    let M' : ModuleCat.{u} R.as := M
    have : Module.Invertible R.as M' := hM
    let := f.as.hom.toAlgebra
    exact (inferInstance : Module.Invertible S.as (S.as ⊗[R.as] M'))

variable (k : Type u) [CommRing k]

/-- The prestack `pt/𝔾ₘ` of line bundles: `R ↦` the groupoid of invertible `R`-modules and their
isomorphisms, with base change `M ↦ S ⊗_R M` along `R → S`
(`CommRingCat.moduleCatExtendScalarsPseudofunctor`, restricted to `CommAlgCat k`).
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
noncomputable def lineBundlePrestack : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1} :=
  ((forget₂ (CommAlgCat.{u} k) CommRingCat.{u}).toPseudofunctor.comp
    invertibleModules.fullsubcategory).core

variable {k}

/-- The underlying `R`-module of an object of `pt/𝔾ₘ(R)`.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
noncomputable abbrev lineBundleInclusion (R : CommAlgCat.{u} k) :
    (lineBundlePrestack k).obj (.mk R) ⥤ ModuleCat.{u} R :=
  Core.inclusion _ ⋙ ObjectProperty.ι _

set_option linter.checkUnivs false in
variable (k) in
/-- A prestack `H : LocallyDiscrete (CommAlgCat k) ⥤ᵖ Cat` with a unit section `1_R ∈ H(R)` and
coherent isomorphisms `f^* 1_R ≅ 1_S` (the unit point of a commutative group-prestack). Objects
and morphisms of `H(R)` live in independent universes `w`, `w₁`, so prestacks of modules or line
bundles (`Cat.{u, u + 1}`, e.g. `pt/𝔾ₘ` itself) are allowed.
See more: GLC V (multiplicity one), §8.2.3, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
structure PointedPrestack where
  /-- The prestack. -/
  toPseudofunctor : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{w₁, w}
  /-- The unit `1_R ∈ H(R)`. -/
  one (R : CommAlgCat.{u} k) : toPseudofunctor.obj (.mk R)
  /-- Pull-back preserves the unit, up to the isomorphism `f^* 1_R ≅ 1_S`. -/
  mapOne {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (toPseudofunctor.map f.toLoc).toFunctor.obj (one R) ≅ one S
  /-- `mapOne` is compatible with `mapId`. -/
  mapOne_id (R : CommAlgCat.{u} k) :
    mapOne (𝟙 R) = (Cat.Hom.toNatIso (toPseudofunctor.mapId (.mk R))).app (one R)
  /-- `mapOne` is compatible with `mapComp`. -/
  mapOne_comp {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    mapOne (f ≫ g) = (Cat.Hom.toNatIso (toPseudofunctor.mapComp f.toLoc g.toLoc)).app (one R) ≪≫
      (toPseudofunctor.map g.toLoc).toFunctor.mapIso (mapOne f) ≪≫ mapOne g

namespace PointedPrestack

variable (H : PointedPrestack.{u, w, w₁} k)

/-- The pull-back `A(R) → A(S)` on the automorphism group `A = Aut_H(1_H)` of the unit.
See more: GLC V (multiplicity one), §8.2.3, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
def unitAutMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) : Aut (H.one R) →* Aut (H.one S) :=
  (Aut.autMulEquivOfIso (H.mapOne f)).toMonoidHom.comp
    ((H.toPseudofunctor.map f.toLoc).toFunctor.mapAut (H.one R))

/-- A point `a ∈ A` of `A = Aut_H(1_H)`: automorphisms `a_R` of `1_R`, compatible with pull-back.
See more: GLC V (multiplicity one), §8.2.3, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
structure UnitAutPoint where
  /-- The component `a_R ∈ Aut (1_R)`. -/
  aut : ∀ R, Aut (H.one R)
  /-- Compatibility with pull-back. -/
  map_aut : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S), H.unitAutMap f (aut R) = aut S

end PointedPrestack

/-- A line bundle on a prestack `H`, i.e. a map `H → pt/𝔾ₘ`: a pseudonatural transformation from `H`
to the prestack of line bundles.
See more: GLC V (multiplicity one), §8.1.1, unnumbered.
Catalogue: rt-con-looped-pairing-associated-line-bundles-la-h1. -/
abbrev PrestackLine (H : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}) :=
  Pseudofunctor.StrongTrans H (lineBundlePrestack k)

end CategoryTheory
