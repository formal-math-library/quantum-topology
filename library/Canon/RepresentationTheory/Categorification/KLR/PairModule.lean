import Canon.RepresentationTheory.Categorification.KLR.Module

noncomputable section

open CategoryTheory CategoryTheory.Limits QuiverHecke TensorProduct

universe v

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- `R(ν) ⊗ R(ν′)` on hulls.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
abbrev KlrPairHull (ν ν' : I →₀ ℕ) : Type _ := G.KlrHull k ν.degree ⊗[k] G.KlrHull k ν'.degree

/-- A graded `R(ν) ⊗ R(ν′)`-module: an internally `ℤ`-graded `k`-linear module over the hull tensor
product, `g ⊗ 1` and `1 ⊗ g` acting with the degree of `g`, `1_ν ⊗ 1_ν′` as the identity.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
structure GradedKlrPairModule (ν ν' : I →₀ ℕ) where
  /-- The underlying group. -/
  carrier : Type v
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module (G.KlrPairHull k ν ν') carrier]
  [instModuleK : Module k carrier]
  [instTower : IsScalarTower k (G.KlrPairHull k ν ν') carrier]
  /-- The part of degree `d`. -/
  grading : ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal grading
  genL_smul_mem (g : Gen I ν.degree) (d : ℤ) (x : carrier) : x ∈ grading d →
    ((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) • x ∈
      grading (d + G.klrDegree g)
  genR_smul_mem (g : Gen I ν'.degree) (d : ℤ) (x : carrier) : x ∈ grading d →
    ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] (Hull.gen _ _ ∅ g : G.KlrHull k ν'.degree)) • x ∈
      grading (d + G.klrDegree g)
  unit_smul (x : carrier) : (G.klrUnit k ν ⊗ₜ[k] G.klrUnit k ν') • x = x

attribute [instance] GradedKlrPairModule.instAddCommGroup GradedKlrPairModule.instModule
  GradedKlrPairModule.instModuleK GradedKlrPairModule.instTower

variable {G k}

/-- A morphism of graded `R(ν) ⊗ R(ν′)`-modules: a grading-preserving module map.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
@[ext] structure GradedKlrPairModule.Hom {ν ν' : I →₀ ℕ} (M N : G.GradedKlrPairModule.{v} k ν ν')
    where
  /-- The underlying module map. -/
  hom : M.carrier →ₗ[G.KlrPairHull k ν ν'] N.carrier
  map_mem (d : ℤ) (x : M.carrier) : x ∈ M.grading d → hom x ∈ N.grading d

/-- Graded `R(ν) ⊗ R(ν′)`-modules and grading-preserving maps.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
instance {ν ν' : I →₀ ℕ} : Category.{v} (G.GradedKlrPairModule.{v} k ν ν') where
  Hom := GradedKlrPairModule.Hom
  id _ := ⟨LinearMap.id, fun _ _ h => h⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun d x h => g.map_mem d _ (f.map_mem d x h)⟩

/-- The zero maps.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
instance {ν ν' : I →₀ ℕ} : HasZeroMorphisms (G.GradedKlrPairModule.{v} k ν ν') where
  zero _ N := ⟨⟨0, fun d _ _ => (N.grading d).zero_mem⟩⟩
  comp_zero f _ := GradedKlrPairModule.Hom.ext (LinearMap.zero_comp f.hom)
  zero_comp _ _ _ f := GradedKlrPairModule.Hom.ext (LinearMap.comp_zero f.hom)

/-- The shift `N{a}`, `N{a}_d = N_{d-a}`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
eq. (2.41), p. 25. -/
def GradedKlrPairModule.shift {ν ν' : I →₀ ℕ} (a : ℤ) (M : G.GradedKlrPairModule.{v} k ν ν') :
    G.GradedKlrPairModule.{v} k ν ν' where
  carrier := M.carrier
  grading d := M.grading (d - a)
  isInternal := by
    obtain ⟨h₁, h₂⟩ :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨h₁.comp (Equiv.subRight a).injective,
        ((Equiv.subRight a).surjective.iSup_comp M.grading).trans h₂⟩
  genL_smul_mem g d x hx := by rw [add_sub_right_comm]; exact M.genL_smul_mem g _ x hx
  genR_smul_mem g d x hx := by rw [add_sub_right_comm]; exact M.genR_smul_mem g _ x hx
  unit_smul := M.unit_smul

variable (G k)

/-- `R(ν)⊗R(ν′)-mod` (finitely generated), `-fmod` (finite over `k`), `-pmod` (projective).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose; §3.1, p. 35. -/
abbrev KlrPairMod (ν ν' : I →₀ ℕ) : Type _ := ObjectProperty.FullSubcategory
  fun M : G.GradedKlrPairModule.{v} k ν ν' => Module.Finite (G.KlrPairHull k ν ν') M.carrier

@[inherit_doc KlrPairMod] abbrev KlrPairFMod (ν ν' : I →₀ ℕ) : Type _ :=
  ObjectProperty.FullSubcategory
    fun M : G.GradedKlrPairModule.{v} k ν ν' => Module.Finite k M.carrier

@[inherit_doc KlrPairMod] abbrev KlrPairPMod (ν ν' : I →₀ ℕ) : Type _ :=
  ObjectProperty.FullSubcategory fun P : G.KlrPairMod.{v} k ν ν' => Projective P

/-- `R⊗R-mod = ⊕_{ν,ν′} R(ν)⊗R(ν′)-mod` (finite support over pairs), and its `fmod`, `pmod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
p. 35, unnumbered. -/
abbrev KlrPairModSum : Type _ := (ObjectProperty.piFiniteSupport
  fun p : (I →₀ ℕ) × (I →₀ ℕ) => G.KlrPairMod.{v} k p.1 p.2).FullSubcategory

@[inherit_doc KlrPairModSum] abbrev KlrPairFModSum : Type _ := (ObjectProperty.piFiniteSupport
  fun p : (I →₀ ℕ) × (I →₀ ℕ) => G.KlrPairFMod.{v} k p.1 p.2).FullSubcategory

@[inherit_doc KlrPairModSum] abbrev KlrPairPModSum : Type _ := (ObjectProperty.piFiniteSupport
  fun p : (I →₀ ℕ) × (I →₀ ℕ) => G.KlrPairPMod.{v} k p.1 p.2).FullSubcategory

/-- Forget the grading: pairs.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
def forgetPair (ν ν' : I →₀ ℕ) :
    G.GradedKlrPairModule.{v} k ν ν' ⥤ ModuleCat.{v} (G.KlrPairHull k ν ν') where
  obj M := ModuleCat.of _ M.carrier
  map f := ModuleCat.ofHom f.hom

/-- Forget the grading: one weight.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
def forgetOne (ν : I →₀ ℕ) : G.GradedKlrModule.{v} k ν ⥤ ModuleCat.{v} (G.KlrHull k ν.degree) where
  obj M := ModuleCat.of _ M.carrier
  map f := ModuleCat.ofHom f.hom

end SimpleGraph
