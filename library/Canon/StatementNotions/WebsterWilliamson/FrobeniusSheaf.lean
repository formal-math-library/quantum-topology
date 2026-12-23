import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedAdditive
import Canon.Lemmas.StatementNotions.WebsterWilliamson.EndofunctorCoalgebra
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LetterLocalisation
import Mathlib.Analysis.Complex.Norm
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Sheaves with a Frobenius map

Let `φ` be a continuous map from a space `X` to itself, such as the map that raises the coordinates
of a toric variety to a power. The sheaves `F` on `X` with a map `F ⟶ φ_* F` form an abelian
category with enough injectives. Their hypercohomology has an operator, whose eigenvalues are the
weights.

## Main definitions

* `WebsterWilliamson.FrobeniusSheaf φ`: the sheaves of complex vector spaces with a map
  `F ⟶ φ_* F`.
* `WebsterWilliamson.FrobeniusSheaf.hypercohomology φ r`: their hypercohomology in degree `r`, a
  vector space with an operator.
* `WebsterWilliamson.weightPart i`: the part of a vector space with an operator where the operator
  has generalised eigenvalues of absolute value `2 ^ (i / 2)`.
-/

open CategoryTheory Limits TopologicalSpace Opposite
open TopCat.Sheaf hiding pullback

noncomputable section

namespace WebsterWilliamson

section Coalgebra

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ C} {G : D ⥤ D} (H : C ⥤ D)
  (α : F ⋙ H ⟶ H ⋙ G)

/-- A functor `H` with a map from `F ⋙ H` to `H ⋙ G` takes coalgebras of `F` to coalgebras
of `G`. -/
def mapCoalgebra : Endofunctor.Coalgebra F ⥤ Endofunctor.Coalgebra G where
  obj V := ⟨H.obj V.V, H.map V.str ≫ α.app V.V⟩
  map {V W} f :=
    { f := H.map f.f
      h := by
        have h := α.naturality f.f
        dsimp at h
        rw [Category.assoc, ← h, ← H.map_comp_assoc, f.h, H.map_comp_assoc] }

instance [Preadditive C] [Preadditive D] [F.Additive] [G.Additive] [H.Additive] :
    (mapCoalgebra H α).Additive where
  map_add := by
    intros
    ext
    exact H.map_add

end Coalgebra

variable {X Y : TopCat.{0}}

/-- The inclusion of a subspace. -/
abbrev inclusion (S : Set X) : TopCat.of S ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The restriction of a sheaf to a subspace, extended again by direct image. -/
abbrev restrict (S : Set X) : X.Sheaf (ModuleCat.{0} ℂ) ⥤ X.Sheaf (ModuleCat.{0} ℂ) :=
  TopCat.Sheaf.pullback _ (inclusion S) ⋙ pushforward _ (inclusion S)

/-- The map from a sheaf to its restriction to a subspace. -/
abbrev restriction (S : Set X) : 𝟭 (X.Sheaf (ModuleCat.{0} ℂ)) ⟶ restrict S :=
  (pullbackPushforwardAdjunction _ _).unit

/-- The direct image under `φ` of a sheaf that comes from a subspace `S` with `φ⁻¹ S = S` comes from
this subspace. -/
theorem isIso_restriction_pushforward (φ : X ⟶ X) (S : {S : Set X // φ ⁻¹' S = S})
    (F : X.Sheaf (ModuleCat.{0} ℂ)) :
    IsIso ((restriction S.1).app ((pushforward _ φ).obj ((restrict S.1).obj F))) := by
  have : IsIso (pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) (inclusion S.1)).counit :=
    Microlocal.isIso_inducingCounit Topology.IsInducing.subtypeVal
  let ψ : TopCat.of S.1 ⟶ TopCat.of S.1 := TopCat.ofHom
    ⟨S.1.restrictPreimage φ ∘ fun x ↦ ⟨x.1, S.2.symm ▸ x.2⟩, by fun_prop⟩
  exact isIso_unit_app_obj (pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) (inclusion S.1))
    ((pushforward _ ψ).obj ((TopCat.Sheaf.pullback _ (inclusion S.1)).obj F))

/-- The sheaves `F` of complex vector spaces with a map `F ⟶ φ_* F`. -/
abbrev FrobeniusSheaf (φ : X ⟶ X) := Endofunctor.Coalgebra (pushforward (ModuleCat.{0} ℂ) φ)

namespace FrobeniusSheaf

variable {φ : X ⟶ X} {ψ : Y ⟶ Y}

attribute [local instance] isIso_restriction_pushforward

/-- The restriction to a subspace `S` with `φ⁻¹ S = S`, extended again by direct image. -/
def restrict (S : {S : Set X // φ ⁻¹' S = S}) : FrobeniusSheaf φ ⥤ FrobeniusSheaf φ :=
  mapCoalgebra (WebsterWilliamson.restrict S.1)
    { app F := (WebsterWilliamson.restrict S.1).map ((pushforward _ φ).map
        ((restriction S.1).app F)) ≫ inv ((restriction S.1).app _)
      naturality F G f := by
        rw [← cancel_mono ((restriction S.1).app _)]
        have h₁ := (restriction S.1).naturality
          ((pushforward _ φ).map ((WebsterWilliamson.restrict S.1).map f))
        have h₂ := (restriction S.1).naturality f
        dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h₁ h₂ ⊢
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, h₁,
          IsIso.inv_hom_id_assoc, ← Functor.map_comp, h₂] }

/-- The map to the restriction to a subspace. -/
def restriction (S : {S : Set X // φ ⁻¹' S = S}) : 𝟭 (FrobeniusSheaf φ) ⟶ restrict S where
  app V :=
    { f := (WebsterWilliamson.restriction S.1).app V.V
      h := by
        have h₁ := (WebsterWilliamson.restriction S.1).naturality V.str
        have h₂ := (WebsterWilliamson.restriction S.1).naturality
          ((pushforward _ φ).map ((WebsterWilliamson.restriction S.1).app V.V))
        dsimp [restrict, mapCoalgebra] at h₁ h₂ ⊢
        rw [← reassoc_of% h₁, ← reassoc_of% h₂, IsIso.hom_inv_id, Category.comp_id] }
  naturality V W f := by
    ext1
    exact (WebsterWilliamson.restriction S.1).naturality f.f

/-- The direct image under a map that commutes with `φ` and `ψ`. -/
def directImage (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) : FrobeniusSheaf φ ⥤ FrobeniusSheaf ψ :=
  mapCoalgebra (pushforward _ f) (eqToHom (congrArg (pushforward (ModuleCat.{0} ℂ)) h))

variable (φ)

/-- The global sections, with the operator that the map `F ⟶ φ_* F` gives. -/
def globalSections : FrobeniusSheaf φ ⥤ Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ)) :=
  mapCoalgebra (ClassicalLanglands.globalSections ℂ X) { app F := 𝟙 _ }

/-- The constant sheaf, with the map that takes the section `1` to the section `1`. -/
def constant : FrobeniusSheaf φ where
  V := (constantSheaf (Opens.grothendieckTopology X) (ModuleCat ℂ)).obj (ModuleCat.of ℂ ℂ)
  str :=
    let adj := constantSheafAdj (Opens.grothendieckTopology X) (ModuleCat ℂ) isTerminalTop
    (adj.homEquiv _ _).symm (adj.unit.app _)

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

instance (S : {S : Set X // φ ⁻¹' S = S}) : (restrict S).Additive :=
  inferInstanceAs (mapCoalgebra _ _).Additive

instance (f : X ⟶ Y) (h : φ ≫ f = f ≫ ψ) : (directImage f h).Additive :=
  inferInstanceAs (mapCoalgebra _ _).Additive

instance : (globalSections φ).Additive :=
  inferInstanceAs (mapCoalgebra _ _).Additive

/-- Hypercohomology in degree `r`, with its operator. -/
def hypercohomology (r : ℤ) :
    DerivedCategory.Plus (FrobeniusSheaf φ) ⥤ Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ)) :=
  (globalSections φ).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ r

instance (r : ℤ) : (hypercohomology φ r).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

end FrobeniusSheaf

section Weight

variable (i : ℤ) {V W : Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))}

/-- The operator of a coalgebra of the identity. -/
abbrev operator (V : Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))) : Module.End ℂ V.V := V.str.hom

variable (V) in
/-- The sum of the generalised eigenspaces for the eigenvalues of absolute value `2 ^ (i / 2)`. -/
def weightSpace : Submodule ℂ V.V :=
  ⨆ α : {α : ℂ // ‖α‖ ^ 2 = 2 ^ i}, (operator V).maxGenEigenspace α.1

theorem weightSpace_le_comap (f : V ⟶ W) : weightSpace i V ≤ (weightSpace i W).comap f.f.hom := by
  refine iSup_le fun α v hv ↦ ?_
  obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  have h : (operator W - α.1 • 1) ∘ₗ f.f.hom = f.f.hom ∘ₗ (operator V - α.1 • 1) := by
    ext v
    change operator W (f.f.hom v) - α.1 • f.f.hom v = f.f.hom (operator V v - α.1 • v)
    rw [map_sub, map_smul]
    exact congrArg (· - _) (ConcreteCategory.congr_hom f.h v).symm
  refine Submodule.mem_iSup_of_mem α ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩)
  exact (LinearMap.congr_fun (Module.End.commute_pow_left_of_commute h m) v).trans
    ((congrArg f.f.hom hm).trans (map_zero _))

/-- The functor that takes the part of weight `i`. -/
def weightPart : Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ)) ⥤ ModuleCat.{0} ℂ where
  obj V := ModuleCat.of ℂ (weightSpace i V)
  map f := ModuleCat.ofHom (f.f.hom.restrict (weightSpace_le_comap i f))

instance : (weightPart i).Additive where

end Weight

end WebsterWilliamson
