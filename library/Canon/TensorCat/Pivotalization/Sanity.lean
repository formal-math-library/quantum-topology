/-
Tests for the notion of `Canon.TensorCat.Pivotalization`.
-/
import Canon.TensorCat.Pivotalization
import Canon.TensorCat.PivotalCover
import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Canon.Lemmas.TensorCat.FourthDualMultifusion
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.TensorCat.Witnesses.PairCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Rigid.FunctorCategory

/-!
# Tests for the pivotalization

The first tests are on the construction `TensorCat.pivotalization.of g`, for any isomorphism
`g` of tensor functors from the identity to the fourth dual. Its morphisms are composed and
tensored as in the underlying category, an isomorphism of the underlying category that commutes
with the isomorphisms `ψ` is an isomorphism, and the isomorphism of a tensor product is the
tensor product of the isomorphisms. Every object `(X, ψ)` has the dual `(Xᘁ, (ψᘁ)⁻¹)`, with the
pairings of `X`, and `ψ` is a morphism from `(X, ψ)` to its double dual. A pivotal structure `j`
gives the isomorphism `j_{Xᘁᘁ} ∘ j_X` of tensor functors, and then every object `X` lifts to
`(X, j_X)` and every morphism to a morphism of the lifts; so, as on the page, the first
coordinate is a morphism from `(ℚ², ev)` to `(ℚ, ev)`. In the pointed category of a bicharacter,
with the isomorphism of a character `χ`, the pairs are the `(x, c)` with `c² = χ(x)`; for a
character that is not a square there are none, so the construction depends on `g`.

The pivotalization `TensorCat.pivotalization k C` of a multifusion category is formed with the
canonical isomorphism `g`. Its objects are the pairs `(V, ψ)` for which the two traces of `ψ`
have the same scalars; every object of `C` lifts, a simple object has exactly the two lifts
`(V, ψ)` and `(V, -ψ)`, not isomorphic when `2 ≠ 0`, and `(V, c ψ)` is not an object when
`c² ≠ 1`. For a fusion category the canonical isomorphism is that of Etingof, Nikshych and
Ostrik and the pivotalization is the pivotal cover `TensorCat.PivotalCover`. In a spherical
multifusion category it is `j_{Xᘁᘁ} ∘ j_X`. For vector spaces it is the composite of the
evaluation maps; over the complex numbers `(ℂ², ev)` is an object and `(ℂ, 2 ev)` is not. The
category of pairs of vector spaces is a multifusion category with a unit object that is not
simple.

The last tests compare the construction with the pairs of
`CategoryTheory.MonoidalCategory.Pivotalization`.
-/

namespace TensorCat.PivotalizationSanity

open CategoryTheory MonoidalCategory

universe w v u

attribute [local instance 2000] RightRigidCategory.rightDual

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {g : pivotalization.FourthDualIso C}

/-! ### The category -/

/-- Value. The morphisms of the pivotalization are composed as in `C`, and its identities are
the identities of `C`. -/
theorem comp_val {X Y Z : (pivotalization.of g).1} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G).1 = F.1 ≫ G.1 ∧ (𝟙 X : X ⟶ X).1 = 𝟙 X.obj :=
  ⟨rfl, rfl⟩

/-- Property. A morphism of the pivotalization is determined by its underlying morphism of
`C`. -/
theorem val_injective (X Y : (pivotalization.of g).1) :
    Function.Injective fun F : X ⟶ Y => F.1 :=
  fun _ _ h => Subtype.ext h

/-- Property. A morphism `h : X ⟶ Y` of `C` underlies a morphism `(X, ψ) ⟶ (Y, φ)` of the
pivotalization exactly when `φ ∘ h = hᘁᘁ ∘ ψ`. -/
theorem exists_val_eq_iff (X Y : (pivotalization.of g).1) (h : X.obj ⟶ Y.obj) :
    (∃ F : X ⟶ Y, F.1 = h) ↔ h ≫ Y.iso.hom = X.iso.hom ≫ (hᘁ)ᘁ :=
  ⟨fun ⟨F, hF⟩ => by subst hF; exact F.2, fun hh => ⟨⟨h, hh⟩, rfl⟩⟩

/-- Property. A morphism of the pivotalization whose underlying morphism is an isomorphism of
`C` is an isomorphism: its inverse in `C` commutes with the isomorphisms `ψ` as well. -/
theorem isIso_of_isIso_val {X Y : (pivotalization.of g).1} (F : X ⟶ Y) [IsIso F.1] : IsIso F :=
  (pivotalization.Obj.isoMk (asIso F.1) F.2).isIso_hom

/-- Property. The isomorphism `ψ` of an object `(X, ψ)` of the pivotalization formed with `g` is
a square root of the component of `g` at `X`. -/
theorem iso_hom_comp (X : (pivotalization.of g).1) :
    X.iso.hom ≫ (X.iso.homᘁ)ᘁ = (g.1 X.obj).hom :=
  X.comp_eq

/-- Property. The objects of the pivotalization formed with an isomorphism `g` of tensor
functors are the pairs `(V, ψ)` with `ψᘁᘁ ∘ ψ = g_V`. -/
theorem exists_obj_eq_iff_comp_eq {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    (∃ X : (pivotalization.of g).1,
        (⟨X.obj, X.iso⟩ : (V : C) × (V ≅ ((Vᘁ : C)ᘁ : C))) = ⟨V, ψ⟩) ↔
      ψ.hom ≫ (ψ.homᘁ)ᘁ = (g.1 V).hom := by
  constructor
  · rintro ⟨X, hX⟩
    cases hX
    exact X.comp_eq
  · intro h
    exact ⟨⟨V, ψ, h⟩, rfl⟩

/-! ### The tensor product -/

/-- Value. The tensor product of two objects of the pivotalization lies over the tensor product
of the underlying objects, and the unit object over the unit object. -/
theorem tensor_obj (X Y : (pivotalization.of g).1) :
    (X ⊗ Y).obj = X.obj ⊗ Y.obj ∧ (𝟙_ (pivotalization.of g).1).obj = 𝟙_ C :=
  ⟨rfl, rfl⟩

/-- Value. The isomorphism of a tensor product `(X, ψ) ⊗ (Y, φ)`, followed by the comparison
`(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` of double duals, is `ψ ⊗ φ`. -/
theorem tensor_iso_hom_comp (X Y : (pivotalization.of g).1) :
    (X ⊗ Y).iso.hom ≫ doubleDualTensorHom X.obj Y.obj = X.iso.hom ⊗ₘ Y.iso.hom := by
  change ((X.iso.hom ⊗ₘ Y.iso.hom) ≫ inv (doubleDualTensorHom X.obj Y.obj)) ≫ _ = _
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Value. The tensor products of morphisms of the pivotalization are those of `C`. -/
theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : (pivotalization.of g).1} (F : X₁ ⟶ Y₁) (G : X₂ ⟶ Y₂) :
    (F ⊗ₘ G).1 = F.1 ⊗ₘ G.1 ∧ (X₁ ◁ G).1 = X₁.obj ◁ G.1 ∧ (F ▷ X₂).1 = F.1 ▷ X₂.obj :=
  ⟨rfl, rfl, rfl⟩

/-- Value. The associators and the unitors of the pivotalization are those of `C`. -/
theorem associator_val (X Y Z : (pivotalization.of g).1) :
    (α_ X Y Z).hom.1 = (α_ X.obj Y.obj Z.obj).hom ∧ (λ_ X).hom.1 = (λ_ X.obj).hom ∧
      (ρ_ X).hom.1 = (ρ_ X.obj).hom :=
  ⟨rfl, rfl, rfl⟩

/-! ### Duals and the pivotal structure -/

/-- The dual of an object of the pivotalization: the dual of `(X, ψ)` is `(Xᘁ, (ψᘁ)⁻¹)`. -/
def dual (X : (pivotalization.of g).1) : (pivotalization.of g).1 :=
  ⟨(X.objᘁ : C),
    { hom := X.iso.invᘁ
      inv := X.iso.homᘁ
      hom_inv_id := by rw [← comp_rightAdjointMate, X.iso.hom_inv_id, rightAdjointMate_id]
      inv_hom_id := by rw [← comp_rightAdjointMate, X.iso.inv_hom_id, rightAdjointMate_id] },
    rightAdjointMate_inv_comp_eq g.2.1 g.2.2 X.iso X.comp_eq⟩

/-- Property. The pair `(Xᘁ, (ψᘁ)⁻¹)` is a dual of `(X, ψ)` in the pivotalization: the
coevaluation and the evaluation of `X` in `C` are morphisms of the pivotalization, from the unit
object to `(X, ψ) ⊗ (Xᘁ, (ψᘁ)⁻¹)` and from `(Xᘁ, (ψᘁ)⁻¹) ⊗ (X, ψ)` to the unit object. -/
theorem exists_coevaluation_evaluation (X : (pivotalization.of g).1) :
    (∃ F : 𝟙_ (pivotalization.of g).1 ⟶ X ⊗ dual X, F.1 = η_ X.obj (X.objᘁ : C)) ∧
      ∃ G : dual X ⊗ X ⟶ 𝟙_ (pivotalization.of g).1, G.1 = ε_ X.obj (X.objᘁ : C) :=
  ⟨⟨⟨η_ X.obj (X.objᘁ : C), coevaluation_comp_tensorHom_comp_inv_doubleDualTensorHom X.iso⟩, rfl⟩,
    ⟨⟨ε_ X.obj (X.objᘁ : C), evaluation_comp_doubleDualUnitIso_inv X.iso⟩, rfl⟩⟩

/-- Property. The canonical pivotal structure: the isomorphism `ψ` of an object `(X, ψ)` is a
morphism of the pivotalization from `(X, ψ)` to its double dual `(Xᘁᘁ, ψᘁᘁ)`. -/
theorem exists_val_eq_iso_hom (X : (pivotalization.of g).1) :
    (dual (dual X)).iso.hom = (X.iso.homᘁ)ᘁ ∧ ∃ F : X ⟶ dual (dual X), F.1 = X.iso.hom :=
  ⟨rfl, ⟨X.iso.hom, rfl⟩, rfl⟩

end Generic

/-! ### Pivotal categories -/

section Pivotal

open PivotalCategoryB

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Example. A pivotal structure `j` gives an isomorphism of tensor functors from the identity
functor to the fourth dual: its components are the composites `j_{Xᘁᘁ} ∘ j_X`. -/
def ofPivotal : pivotalization.FourthDualIso C :=
  ⟨fun X => pivotalIso X ≪≫ pivotalIso ((Xᘁ : C)ᘁ : C),
    fun f => by
      simp only [Iso.trans_hom, Category.assoc]
      rw [← Category.assoc, pivotalIso_naturality f, Category.assoc, pivotalIso_naturality],
    fun X Y => by
      simp only [Iso.trans_hom, Category.assoc]
      rw [← Category.assoc (pivotalIso (((X ⊗ Y)ᘁ : C)ᘁ : C)).hom,
        ← pivotalIso_naturality (doubleDualTensorHom X Y), Category.assoc, pivotalIso_tensor,
        ← Category.assoc, pivotalIso_tensor, MonoidalCategory.tensorHom_comp_tensorHom]⟩

variable {C}

/-- Example. In a pivotal category the pair `(X, j_X)` of an object and its pivotal isomorphism
is an object of the pivotalization formed with `j_{Xᘁᘁ} ∘ j_X`. -/
def lift (X : C) : (pivotalization.of (ofPivotal C)).1 :=
  ⟨X, pivotalIso X, (pivotalIso_naturality (pivotalIso X).hom).symm⟩

/-- Property. Every morphism of a pivotal category is a morphism of the pivotalization between
the pairs `(X, j_X)`. -/
theorem exists_val_eq_lift {X Y : C} (f : X ⟶ Y) : ∃ F : lift X ⟶ lift Y, F.1 = f :=
  ⟨⟨f, pivotalIso_naturality f⟩, rfl⟩

/-- Value. The tensor product of the pairs `(X, j_X)` and `(Y, j_Y)` in the pivotalization is
the pair of `X ⊗ Y`. -/
theorem lift_tensor (X Y : C) : lift (X ⊗ Y) = lift X ⊗ lift Y := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Iso.ext ?_)))
  change (pivotalIso (X ⊗ Y)).hom =
    ((pivotalIso X).hom ⊗ₘ (pivotalIso Y).hom) ≫ inv (doubleDualTensorHom X Y)
  rw [← pivotalIso_tensor, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Pivotal

/-! ### Vector spaces -/

section Vec

open Module

variable (K : Type u) [Field K]

/-- The pivotal structure of finite-dimensional vector spaces: the evaluation maps from the
spaces to their double duals. -/
@[reducible] noncomputable def vecPivotal : PivotalCategoryB (FGModuleCat.{u} K) where
  pivotalIso V := fgModuleCatDoubleDualIso K V
  pivotalIso_naturality f := fgModuleCatDoubleDualIso_naturality K f
  pivotalIso_tensor X Y := fgModuleCatDoubleDualIso_tensor K X Y

/-- Example. For finite-dimensional vector spaces over any field, the composites
`V → Vᘁᘁ → Vᘁᘁᘁᘁ` of the evaluation maps form an isomorphism of tensor functors from the identity
to the fourth dual. -/
noncomputable def vecIso : pivotalization.FourthDualIso (FGModuleCat.{u} K) :=
  @ofPivotal (FGModuleCat.{u} K) _ _ _ (vecPivotal K)

/-- Example. The pair `(V, ev_V)` of a finite-dimensional vector space and its evaluation map is
an object of the pivotalization of vector spaces. -/
noncomputable def vecLift (V : FGModuleCat.{u} K) : (pivotalization.of (vecIso K)).1 :=
  @lift (FGModuleCat.{u} K) _ _ _ (vecPivotal K) V

/-- Value. The components of the isomorphism of tensor functors of vector spaces are the
composites of the evaluation maps, and the isomorphism of the object `(V, ev_V)` is the
evaluation map of `V`. -/
theorem vecLift_iso_hom (V : FGModuleCat.{u} K) :
    ((vecIso K).1 V).hom.hom.hom = Dual.eval K (Dual K (Dual K V)) ∘ₗ Dual.eval K V ∧
      (vecLift K V).obj = V ∧ (vecLift K V).iso.hom.hom.hom = Dual.eval K V :=
  ⟨rfl, rfl, rfl⟩

/-- Value. The double dual of the evaluation map of `V`, which enters the condition on the pair
`(V, ev_V)`, is the evaluation map of `Vᘁᘁ`. -/
theorem doubleDual_vecLift_iso_hom (V : FGModuleCat.{u} K) :
    (((vecLift K V).iso.homᘁ)ᘁ).hom.hom = Dual.eval K (Dual K (Dual K V)) := by
  have h := fgModuleCatDoubleDualIso_naturality K (fgModuleCatDoubleDualIso K V).hom
  rw [cancel_epi] at h
  exact congrArg (fun f => f.hom.hom) h.symm

/-- Property. Every linear map is a morphism of the pivotalization between the pairs
`(V, ev_V)`. -/
theorem exists_val_eq_vecLift {V W : FGModuleCat.{u} K} (f : V ⟶ W) :
    ∃ F : vecLift K V ⟶ vecLift K W, F.1 = f :=
  @exists_val_eq_lift (FGModuleCat.{u} K) _ _ _ (vecPivotal K) V W f

/-- Example. Over the rational numbers, the first coordinate `ℚ² → ℚ` is a morphism of the
pivotalization from `(ℚ², ev)` to `(ℚ, ev)`. -/
theorem exists_val_eq_proj :
    ∃ F : vecLift ℚ (FGModuleCat.of ℚ (Fin 2 → ℚ)) ⟶ vecLift ℚ (FGModuleCat.of ℚ ℚ),
      F.1.hom.hom = (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) := by
  obtain ⟨F, hF⟩ := exists_val_eq_vecLift ℚ
    (FGModuleCat.ofHom (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ))
  exact ⟨F, by rw [hF]; rfl⟩

end Vec

/-! ### Linear categories -/

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {g : pivotalization.FourthDualIso C}

/-- Non-example. If `(X, ψ)` and `(Y, φ)` are objects of the pivotalization over isomorphic
objects and `φ` is `c` times the transport of `ψ`, then `c² = 1` on `Y`: a pair `(X, c ψ)` with
`c² ≠ 1` is not an object. -/
theorem mul_self_smul_id (X Y : (pivotalization.of g).1) (e : X.obj ≅ Y.obj) (c : k)
    (h : e.hom ≫ Y.iso.hom = c • (X.iso.hom ≫ (e.homᘁ)ᘁ)) : (c * c) • 𝟙 Y.obj = 𝟙 Y.obj := by
  have hY : Y.iso.hom = c • (e.inv ≫ X.iso.hom ≫ (e.homᘁ)ᘁ) := by
    rw [← Linear.comp_smul, ← h, Iso.inv_hom_id_assoc]
  have h1 : (e.homᘁ)ᘁ ≫ (e.invᘁ)ᘁ = 𝟙 _ := by rw [← doubleDual_comp, e.hom_inv_id, doubleDual_id]
  have h2 : (e.inv ≫ X.iso.hom ≫ (e.homᘁ)ᘁ) ≫ ((e.inv ≫ X.iso.hom ≫ (e.homᘁ)ᘁ)ᘁ)ᘁ =
      (g.1 Y.obj).hom := by
    rw [doubleDual_comp, doubleDual_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h1, ← Category.assoc X.iso.hom, X.comp_eq, ← g.2.1 e.hom,
      Iso.inv_hom_id_assoc]
  have key := Y.comp_eq
  rw [hY, CategoryTheory.rightAdjointMate_smul, CategoryTheory.rightAdjointMate_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, h2] at key
  rw [← (g.1 Y.obj).hom_inv_id, ← Linear.smul_comp, key]

/-- The object `(X, -ψ)` of the pivotalization over the underlying object of `(X, ψ)`. -/
@[reducible] def neg (X : (pivotalization.of g).1) : (pivotalization.of g).1 :=
  ⟨X.obj,
    { hom := (-1 : k) • X.iso.hom
      inv := (-1 : k) • X.iso.inv
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, X.iso.hom_inv_id]
        norm_num
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, X.iso.inv_hom_id]
        norm_num },
    by
      change ((-1 : k) • X.iso.hom) ≫ ((((-1 : k) • X.iso.hom)ᘁ)ᘁ) = _
      rw [CategoryTheory.rightAdjointMate_smul, CategoryTheory.rightAdjointMate_smul,
        Linear.smul_comp, Linear.comp_smul, smul_smul, X.comp_eq]
      norm_num⟩

/-- Example. With `(X, ψ)` the pair `(X, -ψ)` is an object of the pivotalization. -/
theorem neg_iso_hom (X : (pivotalization.of g).1) :
    (neg (k := k) X).obj = X.obj ∧ (neg (k := k) X).iso.hom = -X.iso.hom :=
  ⟨rfl, neg_one_smul k X.iso.hom⟩

/-- Non-example. The identity of `X` is not a morphism of the pivotalization from `(X, ψ)` to
`(X, -ψ)`, unless `2 = 0` on `X`. -/
theorem two_smul_id_eq_zero (X : (pivotalization.of g).1) (F : X ⟶ neg (k := k) X)
    (hF : F.1 = 𝟙 X.obj) : (2 : k) • 𝟙 X.obj = 0 := by
  have h : F.1 ≫ (neg (k := k) X).iso.hom = X.iso.hom ≫ (F.1ᘁ)ᘁ := F.2
  rw [hF, doubleDual_id, Category.id_comp, Category.comp_id] at h
  have h' : (-1 : k) • X.iso.hom = X.iso.hom := h
  have h2 : (2 : k) • X.iso.hom = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h']
    rw [neg_one_smul, neg_add_cancel]
  rw [← X.iso.hom_inv_id, ← Linear.smul_comp, h2, Limits.zero_comp]

end Linear

/-! ### The pointed category of a bicharacter -/

section Pointed

open Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- Example. A character `χ` of the group of degrees gives an isomorphism of tensor functors
from the identity to the fourth dual of the pointed category: the isomorphisms of scalars
`χ (deg x)`. It is the canonical one only for the trivial character. -/
def ofCharacter (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    pivotalization.FourthDualIso (Pointed b) :=
  ⟨fun x => isoOfUnit (χ x.deg) (by simp),
    fun {x y} f => by
      by_cases h : x.deg = y.deg
      · exact hom_ext (by simp [h, mul_comm])
      · exact hom_ext (by simp [scalar_eq_zero f h]),
    fun x y => hom_ext (by simp [scalar_doubleDualTensorHom, hχ])⟩

/-- Value. In a pointed category the scalars of an isomorphism of tensor functors from the
identity to the fourth dual, with which the pivotalization is formed, are multiplicative in the
object: they are the values of a character of the group of degrees. -/
theorem scalar_fourthDualIso_tensor (g : pivotalization.FourthDualIso (Pointed b))
    (x y : Pointed b) :
    scalar (g.1 (x ⊗ y)).hom = scalar (g.1 x).hom * scalar (g.1 y).hom := by
  have h := congrArg scalar (g.2.2 x y)
  simpa [scalar_doubleDualTensorHom] using h

/-- Value. In the pivotalization of a pointed category formed with `g`, the isomorphism of an
object over `x` has a scalar whose square is the scalar of `g_x`. -/
theorem scalar_iso_hom_mul_self {g : pivotalization.FourthDualIso (Pointed b)}
    (Y : (pivotalization.of g).1) :
    scalar Y.iso.hom * scalar Y.iso.hom = scalar (g.1 Y.obj).hom := by
  have h := congrArg scalar (Y.comp_eq)
  rwa [scalar_comp, scalar_rightAdjointMate, scalar_rightAdjointMate] at h

/-- Example and non-example. The pivotalization of a pointed category formed with `g` has an
object over `x` with isomorphism of scalar `c` exactly when `c²` is the scalar of `g_x`. -/
theorem exists_obj_iff {g : pivotalization.FourthDualIso (Pointed b)} (x : Pointed b) (c : R) :
    (∃ Y : (pivotalization.of g).1, Y.obj = x ∧ scalar Y.iso.hom = c) ↔
      c * c = scalar (g.1 x).hom := by
  constructor
  · rintro ⟨Y, rfl, rfl⟩
    exact scalar_iso_hom_mul_self Y
  · intro h
    have h1 : scalar (g.1 x).hom * scalar (g.1 x).inv = 1 := by
      rw [← scalar_comp, Iso.hom_inv_id, scalar_id]
    have hu : IsUnit c :=
      IsUnit.of_mul_eq_one (c * scalar (g.1 x).inv) (by rw [← mul_assoc, h, h1])
    obtain ⟨u, rfl⟩ := hu
    refine ⟨⟨x, isoOfUnit u (by simp), ?_⟩, rfl, rfl⟩
    refine hom_ext ?_
    rw [scalar_comp, scalar_rightAdjointMate, scalar_rightAdjointMate, scalar_isoOfUnit_hom]
    exact h

/-- Example. For a character `χ` of the group of degrees, the pivotalization of the pointed
category formed with the isomorphism of scalars `χ (deg x)` has an object over `x` with
isomorphism of scalar `c` exactly when `c² = χ (deg x)`. -/
theorem exists_obj_ofCharacter_iff (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (x : Pointed b) (c : R) :
    (∃ Y : (pivotalization.of (ofCharacter (b := b) χ hχ)).1,
        Y.obj = x ∧ scalar Y.iso.hom = c) ↔
      c * c = χ x.deg :=
  exists_obj_iff x c

/-- Value. In the pivotalization of a pointed category, the isomorphism of a tensor product has
the product of the scalars of the two isomorphisms, and the isomorphism of the unit object has
scalar `1`. -/
theorem scalar_tensor_iso_hom {g : pivotalization.FourthDualIso (Pointed b)}
    (Y Z : (pivotalization.of g).1) :
    scalar (Y ⊗ Z).iso.hom = scalar Y.iso.hom * scalar Z.iso.hom ∧
      scalar (𝟙_ (pivotalization.of g).1).iso.hom = 1 := by
  have key : ∀ Y Z : (pivotalization.of g).1,
      scalar (Y ⊗ Z).iso.hom = scalar Y.iso.hom * scalar Z.iso.hom := fun Y Z => by
    have h : scalar (Y ⊗ Z).iso.hom * scalar (doubleDualTensorHom Y.obj Z.obj) =
        scalar Y.iso.hom * scalar Z.iso.hom := congrArg scalar (tensor_iso_hom_comp Y Z)
    rwa [scalar_doubleDualTensorHom, mul_one] at h
  refine ⟨key Y Z, ?_⟩
  have h0 : (λ_ (𝟙_ (pivotalization.of g).1)).hom.1 ≫ (𝟙_ (pivotalization.of g).1).iso.hom =
      (𝟙_ (pivotalization.of g).1 ⊗ 𝟙_ (pivotalization.of g).1).iso.hom ≫
        ((λ_ (𝟙_ (pivotalization.of g).1)).hom.1ᘁ)ᘁ := (λ_ (𝟙_ (pivotalization.of g).1)).hom.2
  have h1 := congrArg scalar h0
  have h2 : scalar (𝟙_ (pivotalization.of g).1).iso.hom * scalar (𝟙_ (pivotalization.of g).1).iso.inv
      = 1 := by rw [← scalar_comp, Iso.hom_inv_id, scalar_id]
  rw [scalar_comp, scalar_comp, scalar_rightAdjointMate, scalar_rightAdjointMate, key] at h1
  have h3 : scalar (λ_ (𝟙_ (pivotalization.of g).1)).hom.1 = 1 := by
    change scalar (λ_ (𝟙_ (Pointed b))).hom = 1
    simp
  rw [h3, one_mul, mul_one] at h1
  calc scalar (𝟙_ (pivotalization.of g).1).iso.hom
      = scalar (𝟙_ (pivotalization.of g).1).iso.hom *
          (scalar (𝟙_ (pivotalization.of g).1).iso.hom *
            scalar (𝟙_ (pivotalization.of g).1).iso.inv) := by rw [h2, mul_one]
    _ = 1 := by rw [← mul_assoc, ← h1, h2]

/-- Property. Isomorphic objects of the pivotalization of a pointed category have isomorphisms
of the same scalar: the objects `(x, c)` and `(x, -c)` are not isomorphic when `c ≠ -c`. -/
theorem scalar_iso_hom_eq_of_iso {g : pivotalization.FourthDualIso (Pointed b)}
    {Y Z : (pivotalization.of g).1} (E : Y ≅ Z) : scalar Y.iso.hom = scalar Z.iso.hom := by
  have h0 : E.hom.1 ≫ Z.iso.hom = Y.iso.hom ≫ (E.hom.1ᘁ)ᘁ := E.hom.2
  have h1 := congrArg scalar h0
  rw [scalar_comp, scalar_comp, scalar_rightAdjointMate, scalar_rightAdjointMate] at h1
  have h2 : scalar E.hom.1 * scalar E.inv.1 = 1 :=
    congrArg (fun F : Y ⟶ Y => scalar F.1) E.hom_inv_id
  calc scalar Y.iso.hom
      = scalar Y.iso.hom * (scalar E.hom.1 * scalar E.inv.1) := by rw [h2, mul_one]
    _ = (scalar E.hom.1 * scalar Z.iso.hom) * scalar E.inv.1 := by rw [h1]; ring
    _ = scalar Z.iso.hom := by rw [mul_comm (scalar E.hom.1), mul_assoc, h2, mul_one]

/-- Non-example. Over a field, a morphism of the pivotalization of a pointed category between
objects whose isomorphisms have different scalars is zero: the objects `(x, c)` and `(x, -c)`
are not isomorphic when `c ≠ -c`. -/
theorem scalar_val_eq_zero {k : Type v} [Field k] {b : Bicharacter G k}
    {g : pivotalization.FourthDualIso (Pointed b)} {Y Z : (pivotalization.of g).1}
    (F : Y ⟶ Z)
    (h : scalar Y.iso.hom ≠ scalar Z.iso.hom) : scalar F.1 = 0 := by
  have h0 : F.1 ≫ Z.iso.hom = Y.iso.hom ≫ (F.1ᘁ)ᘁ := F.2
  have h1 := congrArg scalar h0
  rw [scalar_comp, scalar_comp, scalar_rightAdjointMate, scalar_rightAdjointMate] at h1
  by_contra hF
  exact h (mul_left_cancel₀ hF (by rw [h1, mul_comm])).symm

/-- Non-example. The pivotalization depends on the isomorphism of tensor functors: over the
rational numbers, for the group with two elements, there is one with scalar `-1` at the object
of degree `1`, the isomorphism of the sign character, and the pivotalization formed with it has
no object over the object of degree `1`, since `-1` is not a square. -/
theorem not_exists_obj_sign :
    ∃ g : pivotalization.FourthDualIso (Pointed (trivialBicharacter ℚ (ZMod 2))),
      scalar (g.1 ⟨1⟩).hom = -1 ∧ ¬ ∃ Y : (pivotalization.of g).1, Y.obj = ⟨1⟩ := by
  have h1 : ((Units.map (Int.castRingHom ℚ : ℤ →* ℚ) (paritySign 1 1) : ℚˣ) : ℚ) = -1 := by
    simp [paritySign]
  refine ⟨ofCharacter (fun u => Units.map (Int.castRingHom ℚ : ℤ →* ℚ) (paritySign u 1))
    fun u v => by simp only [paritySign_add_left, map_mul], h1, ?_⟩
  rintro ⟨⟨y, ψ⟩, hY⟩
  change y = ⟨1⟩ at hY
  subst hY
  have h2 : scalar ψ.1.hom * scalar ψ.1.hom = -1 :=
    (scalar_iso_hom_mul_self ⟨_, ψ⟩).trans h1
  nlinarith [mul_self_nonneg (scalar ψ.1.hom)]

end Pointed

/-! ### The pivotalization of a multifusion category -/

section Multifusion

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]

variable {C}

/-- Value. The isomorphism `ψ` of an object `(X, ψ)` of the pivotalization of a multifusion
category over an algebraically closed field is a square root of the canonical isomorphism at
`X`. -/
theorem iso_hom_comp_canonicalIso (X : (pivotalization k C).1) :
    X.iso.hom ≫ (X.iso.homᘁ)ᘁ = ((pivotalization.canonicalIso k C).1 X.obj).hom :=
  X.comp_eq

/-- The object `(V, ψ)` of the pivotalization of a multifusion category over an algebraically
closed field, for a square root `ψ` of the canonical isomorphism at `V`. -/
def mkObj {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C))
    (h : ψ.hom ≫ (ψ.homᘁ)ᘁ = ((pivotalization.canonicalIso k C).1 V).hom) : (pivotalization k C).1 :=
  ⟨V, ψ, h⟩

/-- Property. Over an algebraically closed field the pivotalization is the category of the
source: its objects are the pairs `(V, ψ)` with `ψᘁᘁ ∘ ψ = g_V` for the canonical isomorphism
`g`, the only one. -/
theorem exists_obj_eq_iff_comp_canonicalIso {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    (∃ X : (pivotalization k C).1,
        (⟨X.obj, X.iso⟩ : (V : C) × (V ≅ ((Vᘁ : C)ᘁ : C))) = ⟨V, ψ⟩) ↔
      ψ.hom ≫ (ψ.homᘁ)ᘁ = ((pivotalization.canonicalIso k C).1 V).hom := by
  constructor
  · rintro ⟨X, hX⟩
    cases hX
    exact X.comp_eq
  · intro h
    exact ⟨mkObj k ψ h, rfl⟩

/-- Property. The pairs of the pivotalization of a multifusion category, without the canonical
isomorphism: `(V, ψ)` is an object exactly when the two traces that `ψ` defines on the
endomorphisms of `V` have the same scalars, that is, when the quantum trace of `f ≫ ψ` and the
quantum trace of the dual of `ψ⁻¹ ≫ f` have the same trace of composition on the endomorphisms
of the unit object, for every endomorphism `f` of `V`. With `f` the identity: the two
dimensions of an object of the pivotalization agree, which is its sphericity. -/
theorem exists_obj_eq_iff {V : C} (ψ : V ≅ ((Vᘁ : C)ᘁ : C)) :
    (∃ X : (pivotalization k C).1,
        (⟨X.obj, X.iso⟩ : (V : C) × (V ≅ ((Vᘁ : C)ᘁ : C))) = ⟨V, ψ⟩) ↔
      ∀ f : V ⟶ V,
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
            (Linear.rightComp k (𝟙_ C) (quantumTraceB (f ≫ ψ.hom))) =
          LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
            (Linear.rightComp k (𝟙_ C) (quantumTraceB ((ψ.inv ≫ f)ᘁ))) := by
  have key := isTraceBalancedIso_iff_comp_doubleMate_eq k
    (g := (pivotalization.canonicalIso k C).1) (pivotalization.canonicalIso k C).2.1
    (fun X _ a ha => pivotalization.isCanonical_canonicalIso k C X a ha) ψ
  constructor
  · rintro ⟨X, hX⟩
    have h : ψ.hom ≫ (ψ.homᘁ)ᘁ = ((pivotalization.canonicalIso k C).1 V).hom := by
      cases hX
      exact X.comp_eq
    exact key.2 h
  · intro h
    exact ⟨mkObj k ψ (key.1 h), rfl⟩

/-- Example. Every object of a multifusion category over an algebraically closed field is the
underlying object of an object of the pivotalization. -/
theorem exists_obj_eq (V : C) : ∃ X : (pivotalization k C).1, X.obj = V := by
  obtain ⟨ψ, hψ⟩ := exists_iso_comp_doubleMate_eq_of_isMultifusion k
    (g := (pivotalization.canonicalIso k C).1) (pivotalization.canonicalIso k C).2.1
    (fun X _ a ha => pivotalization.isCanonical_canonicalIso k C X a ha) V
  exact ⟨mkObj k ψ hψ, rfl⟩

/-- Value. Over a simple object the pivotalization has at most two objects: the isomorphisms
of two objects `(V, ψ)` and `(V, ψ')` over a simple object `V` differ at most by a sign. -/
theorem iso_hom_eq_or_eq_neg {V : C} [Simple V] (ψ ψ' : V ≅ ((Vᘁ : C)ᘁ : C))
    (X Y : (pivotalization k C).1)
    (hX : (⟨X.obj, X.iso⟩ : (V : C) × (V ≅ ((Vᘁ : C)ᘁ : C))) = ⟨V, ψ⟩)
    (hY : (⟨Y.obj, Y.iso⟩ : (V : C) × (V ≅ ((Vᘁ : C)ᘁ : C))) = ⟨V, ψ'⟩) :
    ψ'.hom = ψ.hom ∨ ψ'.hom = -ψ.hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hψ : ψ.hom ≫ (ψ.homᘁ)ᘁ = ((pivotalization.canonicalIso k C).1 V).hom := by
    cases hX
    exact X.comp_eq
  have hψ' : ψ'.hom ≫ (ψ'.homᘁ)ᘁ = ((pivotalization.canonicalIso k C).1 V).hom := by
    cases hY
    exact Y.comp_eq
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k V)
    (ψ'.hom ≫ ψ.inv)
  have hf : ψ'.hom = c • ψ.hom := by
    rw [← Category.comp_id ψ'.hom, ← ψ.inv_hom_id, ← Category.assoc, ← hc, Linear.smul_comp,
      Category.id_comp]
  have h1 : (c * c) • ((pivotalization.canonicalIso k C).1 V).hom =
      ((pivotalization.canonicalIso k C).1 V).hom := by
    conv_rhs => rw [← hψ', hf]
    rw [CategoryTheory.rightAdjointMate_smul, CategoryTheory.rightAdjointMate_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, hψ]
  have h2 : (c * c) • 𝟙 V = (1 : k) • 𝟙 V := by
    rw [one_smul, ← ((pivotalization.canonicalIso k C).1 V).hom_inv_id, ← Linear.smul_comp, h1]
  have h3 : c * c = 1 := smul_id_injective k (id_nonzero V) h2
  rcases mul_self_eq_one_iff.mp h3 with rfl | rfl
  · left
    rw [hf, one_smul]
  · right
    rw [hf, neg_smul, one_smul]

/-- Example. With `(V, ψ)` the pair `(V, -ψ)` is an object of the pivotalization of a
multifusion category. -/
theorem exists_obj_eq_neg (X : (pivotalization k C).1) :
    ∃ Y : (pivotalization k C).1,
      (⟨Y.obj, Y.iso.hom⟩ : (V : C) × (V ⟶ ((Vᘁ : C)ᘁ : C))) = ⟨X.obj, -X.iso.hom⟩ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  refine ⟨neg (k := k) X, ?_⟩
  change (⟨X.obj, (-1 : k) • X.iso.hom⟩ : (V : C) × (V ⟶ ((Vᘁ : C)ᘁ : C))) = _
  rw [neg_one_smul]

/-- Non-example. Over a simple object `V`, when `2 ≠ 0` in `k`, the two objects `(V, ψ)` and
`(V, -ψ)` of the pivotalization are not isomorphic. -/
theorem isEmpty_iso_neg (h2 : (2 : k) ≠ 0) (X Y : (pivotalization k C).1) [Simple X.obj]
    (hY : (⟨Y.obj, Y.iso.hom⟩ : (V : C) × (V ⟶ ((Vᘁ : C)ᘁ : C))) = ⟨X.obj, -X.iso.hom⟩) :
    IsEmpty (X ≅ Y) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨V, ψ, hψ⟩ := Y
  obtain ⟨rfl, hh⟩ : V = X.obj ∧ HEq ψ.hom (-X.iso.hom) := by
    simpa using hY
  have hψX : ψ.hom = -X.iso.hom := eq_of_heq hh
  refine ⟨fun E => ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X.obj) E.hom.1
  have h0 : E.hom.1 ≫ ψ.hom = X.iso.hom ≫ (E.hom.1ᘁ)ᘁ := E.hom.2
  rw [← hc, hψX, CategoryTheory.rightAdjointMate_smul, CategoryTheory.rightAdjointMate_smul,
    doubleDual_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
    smul_neg, ← sub_eq_zero, neg_sub_left, neg_eq_zero, ← two_smul k (c • X.iso.hom),
    smul_smul] at h0
  have h1 : (2 * c) • 𝟙 X.obj = 0 := by
    rw [← X.iso.hom_inv_id, ← Linear.smul_comp, h0, Limits.zero_comp]
  have hc0 : c = 0 := by
    by_contra hne
    have h3 : (2 * c) • 𝟙 X.obj = (0 : k) • 𝟙 X.obj := by rw [h1, zero_smul]
    exact mul_ne_zero h2 hne (smul_id_injective k (id_nonzero X.obj) h3)
  have h4 : E.hom.1 ≫ E.inv.1 = 𝟙 X.obj := congrArg Subtype.val E.hom_inv_id
  rw [← hc, hc0, zero_smul, Limits.zero_comp] at h4
  exact id_nonzero X.obj h4.symm

/-- Non-example. For an object `(V, ψ)` of the pivotalization of a multifusion category with `V`
not zero and a scalar `c` with `c² ≠ 1`, the pair `(V, c ψ)` is not an object of the
pivotalization. -/
theorem not_exists_obj_eq_smul (X : (pivotalization k C).1) (hX : 𝟙 X.obj ≠ 0)
    (c : k) (hc : c * c ≠ 1) :
    ¬ ∃ Y : (pivotalization k C).1,
      (⟨Y.obj, Y.iso.hom⟩ : (V : C) × (V ⟶ ((Vᘁ : C)ᘁ : C))) = ⟨X.obj, c • X.iso.hom⟩ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rintro ⟨⟨V, ψ, hψ⟩, hY⟩
  obtain ⟨rfl, hh⟩ : V = X.obj ∧ HEq ψ.hom (c • X.iso.hom) := by
    simpa using hY
  have hψX : ψ.hom = c • X.iso.hom := eq_of_heq hh
  have key := mul_self_smul_id (k := k) X
    (⟨X.obj, ψ, hψ⟩ : (pivotalization k C).1) (Iso.refl X.obj) c (by
      change 𝟙 X.obj ≫ ψ.hom = c • (X.iso.hom ≫ ((𝟙 X.obj)ᘁ)ᘁ)
      rw [Category.id_comp, doubleDual_id, Category.comp_id, hψX])
  have h1 : (c * c) • 𝟙 X.obj = (1 : k) • 𝟙 X.obj := by rw [one_smul]; exact key
  exact hc (smul_id_injective k hX h1)

end Multifusion

/-! ### The pivotal cover of a fusion category -/

section PivotalCover

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The isomorphism of tensor functors under a family of isomorphisms with the properties of
the canonical isomorphism of a fusion category with the fourth dual: the normalisation on
simple objects is forgotten. -/
def ofFamily (g : canonicalFourthDual.Family C) : pivotalization.FourthDualIso C :=
  ⟨g.1, g.2.1, g.2.2.1⟩

variable (k : Type w) [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C]

omit [IsAlgClosed k] in
include k in
/-- Property. In a fusion category, where the endomorphisms of the unit object are the scalars,
two endomorphisms of the unit object with the same trace of composition are equal: the
condition on the scalars of the two quantum traces is the equality of the quantum traces. -/
theorem quantumTrace_eq_of_trace_eq {X : C} (a : X ≅ ((Xᘁ : C)ᘁ : C))
    (ha : LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB a.hom)) =
      LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB (a.invᘁ)))) :
    quantumTraceB a.hom = quantumTraceB (a.invᘁ) := by
  have hunit := IsTensor.unit_end (k := k) (C := C)
  rw [trace_rightComp_of_bijective_algebraMap k hunit,
    trace_rightComp_of_bijective_algebraMap k hunit] at ha
  rw [← endScalar_smul_id_eq hunit (quantumTraceB a.hom), ha, endScalar_smul_id_eq hunit]

/-- Link. In a fusion category over an algebraically closed field, the canonical isomorphism
of the pivotalization is the canonical isomorphism `TensorCat.canonicalFourthDual` of Etingof,
Nikshych and Ostrik. -/
theorem canonicalIso_eq_canonicalFourthDual (X : C) :
    (pivotalization.canonicalIso k C).1 X = canonicalFourthDual k C X := by
  have h : pivotalization.IsCanonical k (ofFamily (canonicalFourthDual.family k C)) :=
    fun X _ a ha => (canonicalFourthDual.family k C).simple X a (quantumTrace_eq_of_trace_eq k a ha)
  rw [← pivotalization.eq_canonicalIso k C h]
  rfl

/-- The comparison of the pivotalization of a fusion category over an algebraically closed
field and the pivotal cover `TensorCat.PivotalCover`: the pairs and the morphisms are the
same. -/
noncomputable def toCover : (pivotalization k C).1 ⥤ (PivotalCover k C).1 where
  obj X := PivotalCover.Obj.mk X.obj X.iso
    ((X.comp_eq).trans
      (congrArg Iso.hom (canonicalIso_eq_canonicalFourthDual k X.obj)))
  map F := ⟨F.1, F.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Link. For a fusion category over an algebraically closed field the pivotalization is the
pivotal cover `TensorCat.PivotalCover`: the comparison functor is bijective on objects and on
morphisms, keeps the underlying objects, isomorphisms and morphisms, and sends tensor products
to tensor products and the unit object to the unit object. -/
theorem toCover_bijective :
    Function.Bijective (toCover (C := C) k).obj ∧
      (∀ X Y : (pivotalization k C).1, Function.Bijective ((toCover k).map : (X ⟶ Y) → _)) ∧
      (∀ X : (pivotalization k C).1,
        ((toCover k).obj X).obj = X.obj ∧ ((toCover k).obj X).iso = X.iso) ∧
      (∀ (X Y : (pivotalization k C).1) (F : X ⟶ Y), ((toCover k).map F).1 = F.1) ∧
      (∀ X Y : (pivotalization k C).1,
        (toCover k).obj (X ⊗ Y) = (toCover k).obj X ⊗ (toCover k).obj Y) ∧
      (toCover k).obj (𝟙_ (pivotalization k C).1) = 𝟙_ (PivotalCover k C).1 :=
  ⟨⟨fun X Y h => by
      obtain ⟨X1, X2, X3⟩ := X
      obtain ⟨Y1, Y2, Y3⟩ := Y
      have h' : (⟨X1, X2, _⟩ : PivotalCover.Obj (canonicalFourthDual.family k C)) =
        ⟨Y1, Y2, _⟩ := h
      cases h'
      rfl,
    fun Y => ⟨mkObj k Y.2.1
      (Y.2.2.trans (congrArg Iso.hom (canonicalIso_eq_canonicalFourthDual k Y.1)).symm), rfl⟩⟩,
    fun _ _ => ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩

end PivotalCover

/-! ### Spherical multifusion categories and vector spaces -/

section Spherical

open PivotalCategoryB

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsMultifusion k C]
  [PivotalCategoryB C] [IsSpherical C]

omit [Preadditive C] [Linear k C] [IsMultifusion k C] in
/-- Property. In a spherical category the pivotal isomorphism `j_X : X ≅ Xᘁᘁ` has the same
quantum trace as the dual of its inverse: the two are the right and the left trace of the
identity of `X`. -/
theorem quantumTrace_pivotalIso_eq (X : C) :
    quantumTraceB (pivotalIso X).hom = quantumTraceB ((pivotalIso X).invᘁ) := by
  rw [quantumTrace_mate_eq_loop]
  have h := IsSpherical.leftTrace_eq_rightTrace (𝟙 X)
  unfold leftTrace rightTrace at h
  rw [Category.comp_id, Category.id_comp] at h
  exact h.symm

/-- Property. In a spherical multifusion category over any field, with pivotal isomorphisms
`j_X : X ≅ Xᘁᘁ`, a canonical isomorphism of tensor functors from the identity to the fourth dual
has the components `j_{Xᘁᘁ} ∘ j_X`: there is at most one. -/
theorem eq_ofPivotal_of_isCanonical {g : pivotalization.FourthDualIso C}
    (hg : pivotalization.IsCanonical k g) : g = ofPivotal C := by
  have hsimple : ∀ (X : C) [Simple X], (g.1 X).hom = ((ofPivotal C).1 X).hom := by
    intro X _
    rw [hg X (pivotalIso X) (by rw [quantumTrace_pivotalIso_eq X])]
    exact (pivotalIso_naturality (pivotalIso X).hom).symm
  have : IsSemisimple C := IsMultifusion.toIsSemisimple (k := k)
  refine Subtype.ext (funext fun V => Iso.ext ?_)
  obtain ⟨D⟩ := nonempty_decomposition_out k V
  rw [← D.total_comp (g.1 V).hom, ← D.total_comp ((ofPivotal C).1 V).hom]
  exact Finset.sum_congr rfl fun j _ => by rw [g.2.1, (ofPivotal C).2.1, hsimple]

variable [IsAlgClosed k]

/-- Value. In a spherical multifusion category over an algebraically closed field, with
pivotal isomorphisms `j_X : X ≅ Xᘁᘁ`, the canonical isomorphism of the pivotalization has the
components `j_{Xᘁᘁ} ∘ j_X`. -/
theorem canonicalIso_eq_ofPivotal : pivotalization.canonicalIso k C = ofPivotal C :=
  eq_ofPivotal_of_isCanonical k (pivotalization.isCanonical_canonicalIso k C)

/-- Example. In a spherical multifusion category over an algebraically closed field the pair
`(X, j_X)` of an object and its pivotal isomorphism is an object of the pivotalization. -/
noncomputable def sphericalLift (X : C) : (pivotalization k C).1 :=
  ⟨X, pivotalIso X, by
    rw [canonicalIso_eq_ofPivotal]
    exact (pivotalIso_naturality (pivotalIso X).hom).symm⟩

/-- Property. Every morphism of a spherical multifusion category is a morphism of the
pivotalization between the pairs `(X, j_X)`. -/
theorem exists_val_eq_sphericalLift {X Y : C} (f : X ⟶ Y) :
    ∃ F : sphericalLift k X ⟶ sphericalLift k Y, F.1 = f :=
  ⟨⟨f, pivotalIso_naturality f⟩, rfl⟩

end Spherical

section Split

open PivotalCategoryB

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]
  [PivotalCategoryB C] [IsSpherical C]

/-- Property. In a spherical fusion category over any field in which the endomorphisms of the
simple objects are the scalars and the right trace of the identity of a simple object is not
zero, the isomorphism of tensor functors with the components `j_{Xᘁᘁ} ∘ j_X` is canonical; by
`eq_ofPivotal_of_isCanonical` it is the only one. -/
theorem isCanonical_ofPivotal
    (hend : ∀ (X : C) [Simple X], Function.Bijective (algebraMap k (End X)))
    (hdim : ∀ (X : C) [Simple X], rightTrace (𝟙 X) ≠ 0) :
    pivotalization.IsCanonical k (ofPivotal C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  intro X _ a ha
  have ha' := quantumTrace_eq_of_trace_eq k a ha
  have hsph := quantumTrace_pivotalIso_eq X
  have hj : quantumTraceB (pivotalIso X).hom ≠ 0 := by
    have h := hdim X
    unfold rightTrace at h
    rwa [Category.id_comp] at h
  obtain ⟨c, hc⟩ := exists_smul_id_eq (hend X) (a.hom ≫ (pivotalIso X).inv)
  have hf : a.hom = c • (pivotalIso X).hom := by
    rw [← Category.comp_id a.hom, ← (pivotalIso X).inv_hom_id, ← Category.assoc, ← hc,
      Linear.smul_comp, Category.id_comp]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hf
    exact id_nonzero X (by rw [← a.hom_inv_id, hf, Limits.zero_comp])
  have hinv : a.inv = c⁻¹ • (pivotalIso X).inv := by
    rw [← cancel_epi a.hom, a.hom_inv_id, hf, Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ hc0, one_smul, (pivotalIso X).hom_inv_id]
  have h1 : c • quantumTraceB (pivotalIso X).hom = c⁻¹ • quantumTraceB (pivotalIso X).hom := by
    have h := ha'
    rw [hf, hinv, CategoryTheory.rightAdjointMate_smul, quantumTrace_const_smul,
      quantumTrace_const_smul, ← hsph] at h
    exact h
  have h2 : c * c = 1 := by
    have h3 : (c - c⁻¹) • quantumTraceB (pivotalIso X).hom = 0 := by rw [sub_smul, h1, sub_self]
    have h4 : c - c⁻¹ = 0 := (smul_eq_zero.mp h3).resolve_right hj
    field_simp at h4
    linear_combination h4
  rw [hf, CategoryTheory.rightAdjointMate_smul, CategoryTheory.rightAdjointMate_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, h2, one_smul]
  exact pivotalIso_naturality (pivotalIso X).hom

end Split

section VecField

open Module

variable (K : Type u) [Field K]

attribute [local instance] fgModuleCat_isFusion

/-- Value. For finite-dimensional vector spaces over an algebraically closed field, the
canonical isomorphism of the pivotalization is the composite `V → Vᘁᘁ → Vᘁᘁᘁᘁ` of the evaluation
maps, as on the page. -/
theorem canonicalIso_fgModuleCat [IsAlgClosed K] (V : FGModuleCat.{u} K) :
    ((pivotalization.canonicalIso K (FGModuleCat.{u} K)).1 V).hom.hom.hom =
      Dual.eval K (Dual K (Dual K V)) ∘ₗ Dual.eval K V := by
  rw [@canonicalIso_eq_ofPivotal K _ (FGModuleCat.{u} K) _ _ _ _ _ _ (vecPivotal K)
    (@fgModuleCat_isSpherical K _ (vecPivotal K))]
  rfl

/-- Example. The pair `(V, ev_V)` of a finite-dimensional vector space over an algebraically
closed field and its evaluation map is an object of the pivotalization of the category of
finite-dimensional vector spaces. -/
noncomputable def vecObj [IsAlgClosed K] (V : FGModuleCat.{u} K) :
    (pivotalization K (FGModuleCat.{u} K)).1 :=
  @sphericalLift K _ (FGModuleCat.{u} K) _ _ _ _ _ _ (vecPivotal K)
    (@fgModuleCat_isSpherical K _ (vecPivotal K)) _ V

/-- Value. The object `(V, ev_V)` of the pivotalization of vector spaces lies over `V`, and its
isomorphism is the evaluation map of `V`. -/
theorem vecObj_iso_hom [IsAlgClosed K] (V : FGModuleCat.{u} K) :
    (vecObj K V).obj = V ∧ (vecObj K V).iso.hom.hom.hom = Dual.eval K V :=
  ⟨rfl, rfl⟩

/-- Property. Every linear map is a morphism of the pivotalization of vector spaces between the
pairs `(V, ev_V)`. -/
theorem exists_val_eq_vecObj [IsAlgClosed K] {V W : FGModuleCat.{u} K} (f : V ⟶ W) :
    ∃ F : vecObj K V ⟶ vecObj K W, F.1 = f :=
  @exists_val_eq_sphericalLift K _ (FGModuleCat.{u} K) _ _ _ _ _ _ (vecPivotal K)
    (@fgModuleCat_isSpherical K _ (vecPivotal K)) _ V W f

/-- Example. Over the complex numbers, the first coordinate `ℂ² → ℂ` is a morphism of the
pivotalization of the category of finite-dimensional vector spaces from `(ℂ², ev)` to
`(ℂ, ev)`. -/
theorem exists_val_eq_proj_complex :
    ∃ F : vecObj ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) ⟶ vecObj ℂ (FGModuleCat.of ℂ ℂ),
      F.1.hom.hom = (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
  obtain ⟨F, hF⟩ := exists_val_eq_vecObj ℂ
    (FGModuleCat.ofHom (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))
  exact ⟨F, by rw [hF]; rfl⟩

/-- Property. The endomorphisms of a simple finite-dimensional vector space over any field are
the scalars. -/
theorem bijective_algebraMap_end_fgModuleCat (X : FGModuleCat.{u} K) [Simple X] :
    Function.Bijective (algebraMap K (End X)) := by
  have h1 : finrank K X = 1 := fgModuleCat_finrank_eq_one_of_simple X
  constructor
  · intro a b hab
    rw [algebraMap_end_apply, algebraMap_end_apply] at hab
    exact smul_id_injective K (id_nonzero X) hab
  · intro f
    obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1 f.hom.hom
    refine ⟨c, ?_⟩
    rw [algebraMap_end_apply]
    apply FGModuleCat.hom_ext
    rw [hc]
    rfl

/-- Property. For finite-dimensional vector spaces over any field, algebraically closed or
not, the composite `V → Vᘁᘁ → Vᘁᘁᘁᘁ` of the evaluation maps is canonical. -/
theorem isCanonical_vecIso : pivotalization.IsCanonical K (vecIso K) := by
  let _ := vecPivotal K
  have := fgModuleCat_isSpherical (K := K)
  refine isCanonical_ofPivotal K (fun X _ => bijective_algebraMap_end_fgModuleCat K X)
    fun X _ h => ?_
  rw [fgModuleCat_pivotal_rightTrace] at h
  have h1 : finrank K X = 1 := fgModuleCat_finrank_eq_one_of_simple X
  have h2 : LinearMap.trace K X (𝟙 X : X ⟶ X).hom.hom = 1 := by
    change LinearMap.trace K X LinearMap.id = 1
    rw [LinearMap.trace_id, h1, Nat.cast_one]
  rw [h2, one_smul] at h
  have h3 : (1 : K) = 0 :=
    congrArg (fun f : 𝟙_ (FGModuleCat.{u} K) ⟶ 𝟙_ (FGModuleCat.{u} K) => f.hom.hom (1 : K)) h
  exact one_ne_zero h3

/-- Property. The category of finite-dimensional vector spaces over any field has exactly one
canonical isomorphism of tensor functors from the identity to the fourth dual: the composite
of the evaluation maps, as on the page. -/
theorem existsUnique_isCanonical_fgModuleCat :
    ∃! g : pivotalization.FourthDualIso (FGModuleCat.{u} K), pivotalization.IsCanonical K g :=
  ⟨vecIso K, isCanonical_vecIso K, fun _ hg =>
    @eq_ofPivotal_of_isCanonical K _ (FGModuleCat.{u} K) _ _ _ _ _ _ (vecPivotal K)
      (@fgModuleCat_isSpherical K _ (vecPivotal K)) _ hg⟩

/-- Non-example. Over the complex numbers the pair `(ℂ, 2 ev)` is not an object of the
pivotalization of the category of finite-dimensional vector spaces: twice the evaluation map is
not a square root of the canonical isomorphism. -/
theorem not_exists_obj_eq_two_smul :
    ¬ ∃ Y : (pivotalization ℂ (FGModuleCat.{0} ℂ)).1,
      (⟨Y.obj, Y.iso.hom⟩ :
          (V : FGModuleCat.{0} ℂ) × (V ⟶ ((Vᘁ : FGModuleCat.{0} ℂ)ᘁ : FGModuleCat.{0} ℂ))) =
        ⟨FGModuleCat.of ℂ ℂ, (2 : ℂ) • (vecObj ℂ (FGModuleCat.of ℂ ℂ)).iso.hom⟩ := by
  refine not_exists_obj_eq_smul ℂ (vecObj ℂ (FGModuleCat.of ℂ ℂ))
    (fun h => ?_) 2 (by norm_num)
  have h1 : (1 : ℂ) = 0 :=
    congrArg (fun f : FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ => f.hom.hom (1 : ℂ)) h
  exact one_ne_zero h1

end VecField

/-! ### Pairs of vector spaces: a multifusion category whose unit object is not simple -/

section Pairs

open Limits

variable (K : Type u) [Field K] [IsAlgClosed K]

attribute [local instance] pairFGModuleCat_isMultifusion

/-- Example. The category of pairs of finite-dimensional vector spaces over an algebraically
closed field is a multifusion category and not a fusion category, its unit object `(K, K)`
being the direct sum of `(K, 0)` and `(0, K)`; every pair is the underlying object of an object
of its pivotalization. -/
theorem exists_obj_eq_pair (F : Discrete WalkingPair ⥤ FGModuleCat.{u} K) :
    ¬ IsFusion K (Discrete WalkingPair ⥤ FGModuleCat.{u} K) ∧
      ∃ X : (pivotalization K (Discrete WalkingPair ⥤ FGModuleCat.{u} K)).1, X.obj = F :=
  ⟨pairFGModuleCat_not_isFusion K, exists_obj_eq K F⟩

end Pairs

/-! ### The pairs of `CategoryTheory.MonoidalCategory.Pivotalization` -/

section Pairs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Link. The isomorphisms of tensor functors with which the pivotalization is formed are the
families of components of the structures `CategoryTheory.MonoidalCategory.FourthDualTensorIso`:
the naturality and the compatibility with the tensor product are the same two laws. -/
theorem exists_fourthDualIso_iff
    (i : (X : C) → (X ≅ ((((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ : C))) :
    (∃ g : pivotalization.FourthDualIso C, g.1 = i) ↔
      ∃ g' : MonoidalCategory.FourthDualTensorIso C, g'.iso = i :=
  ⟨fun ⟨g, hg⟩ => ⟨⟨g.1, g.2.1, g.2.2⟩, hg⟩,
    fun ⟨g', hg'⟩ => ⟨⟨g'.iso, g'.naturality, g'.tensor⟩, hg'⟩⟩

/-- The comparison of the pivotalization formed with `g` and the category of pairs
`CategoryTheory.MonoidalCategory.Pivotalization C g`: the pairs and the morphisms are the
same. -/
def toPairs (g : pivotalization.FourthDualIso C) :
    (pivotalization.of g).1 ⥤ MonoidalCategory.Pivotalization C g.1 where
  obj X := ⟨X.obj, X.iso, X.comp_eq⟩
  map F := ⟨F.1, F.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Link. The comparison functor from the pivotalization to the category of pairs
`CategoryTheory.MonoidalCategory.Pivotalization` is bijective on objects and on morphisms and
keeps the underlying objects, isomorphisms and morphisms. -/
theorem toPairs_bijective (g : pivotalization.FourthDualIso C) :
    Function.Bijective (toPairs g).obj ∧
      (∀ X Y : (pivotalization.of g).1,
        Function.Bijective ((toPairs g).map : (X ⟶ Y) → _)) ∧
      (∀ X : (pivotalization.of g).1,
        ((toPairs g).obj X).obj = X.obj ∧ ((toPairs g).obj X).pivot = X.iso) ∧
      ∀ (X Y : (pivotalization.of g).1) (F : X ⟶ Y), ((toPairs g).map F).1 = F.1 :=
  ⟨⟨fun X Y h => by
      obtain ⟨X1, X2, X3⟩ := X
      obtain ⟨Y1, Y2, Y3⟩ := Y
      have h' : (⟨X1, X2, X3⟩ : MonoidalCategory.Pivotalization C g.1) =
        ⟨Y1, Y2, Y3⟩ := h
      cases h'
      rfl,
    fun P => ⟨⟨P.obj, P.pivot, P.pivot_sq⟩, rfl⟩⟩,
    fun _ _ => ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun f => ⟨⟨f.1, f.2⟩, rfl⟩⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩

end Pairs

end TensorCat.PivotalizationSanity
