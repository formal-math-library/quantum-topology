/-
The dual category of a module category: module endofunctors, module natural
transformations, composition as tensor product.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.TransferInstance
import Canon.Lemmas.TensorCat.ModuleCategory

/-!
# The dual category of a module category

For a monoidal category `C` acting on a `k`-linear category `M`, the category
`TensorCat.ModuleEnd k C M` has as objects the right exact `k`-linear `C`-module functors
`M ⥤ M` and as morphisms the natural transformations of module functors. Composition of
functors makes it a monoidal category, the dual category `C*_M` of `C` with respect to `M`.

A module structure on a functor `F` is Mathlib's `F.LeftLinear C`: the isomorphisms
`μₗ F c m : c ⊙ₗ F.obj m ⟶ F.obj (c ⊙ₗ m)` with inverses `δₗ F c m`, natural in both variables
and compatible with the associativity and unit constraints of the action.

## Main definitions

* `TensorCat.ModuleEnd k C M`: the objects, with the instances `Category` and
  `MonoidalCategory`, where `F ⊗ G` is the composite `F ∘ G` (first `G`, then `F`).
* Under `ActionLinear k C M`: the instances `Preadditive`, `Linear k`, `MonoidalPreadditive`,
  `MonoidalLinear k` on `ModuleEnd k C M`, and `Preadditive`, `Linear k` on its monoidal
  opposite `(ModuleEnd k C M)ᴹᵒᵖ`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- A module endofunctor of a `k`-linear category `M` acted on by a monoidal category `C`: a
functor `M ⥤ M` that is additive, `k`-linear and right exact (preserves finite colimits),
with a `C`-module structure, that is natural isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` compatible
with the associativity and unit constraints of the action. These are the objects of the
category of right exact module functors from `M` to itself, which for an exact module
category `M` is the dual category `C*_M`.

Convention: this is the type of objects of the dual category, with morphisms and composition in `TensorCat.ModuleEnd.category`; only endofunctors are bundled; additivity and `k`-linearity are automatic for the right exact module functors of the source; the module structure is Mathlib's `Functor.LeftLinear`.

See more: egno-tensor-categories p.151
See more: egno-tensor-categories p.171 -/
structure ModuleEnd (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] where
  /-- The underlying functor. -/
  toFunctor : M ⥤ M
  additive : toFunctor.Additive
  linear : toFunctor.Linear k
  preservesFiniteColimits : PreservesFiniteColimits toFunctor
  /-- The module structure. -/
  leftLinear : toFunctor.LeftLinear C

namespace ModuleEnd

section Monoidal

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

instance (F : ModuleEnd k C M) : F.toFunctor.Additive := F.additive

instance (F : ModuleEnd k C M) : F.toFunctor.Linear k := F.linear

instance (F : ModuleEnd k C M) : PreservesFiniteColimits F.toFunctor := F.preservesFiniteColimits

instance (F : ModuleEnd k C M) : F.toFunctor.LeftLinear C := F.leftLinear

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- The category of module endofunctors: a morphism of module functors from `F` to `G` is a
natural transformation `ν` between the underlying functors that commutes with the module
structures, `δₗ F c m ≫ c ⊴ₗ ν.app m = ν.app (c ⊙ₗ m) ≫ δₗ G c m` for all `c` and `m`; identities
and composites are those of natural transformations.

See more: egno-tensor-categories p.151 -/
instance category : Category (ModuleEnd k C M) where
  Hom F G := {ν : F.toFunctor ⟶ G.toFunctor // ∀ (c : C) (m : M),
    δₗ F.toFunctor c m ≫ c ⊴ₗ ν.app m = ν.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m}
  id F := ⟨𝟙 F.toFunctor, fun c m => by simp⟩
  comp f g := ⟨f.1 ≫ g.1, fun c m => by
    simp only [NatTrans.comp_app, actionHomRight_comp, Category.assoc]
    rw [reassoc_of% f.2 c m, g.2 c m]⟩

/-- The natural transformation under a morphism of module endofunctors. -/
def natTrans {F G : ModuleEnd k C M} (f : F ⟶ G) : F.toFunctor ⟶ G.toFunctor := f.1

@[ext]
theorem hom_ext {F G : ModuleEnd k C M} {f g : F ⟶ G}
    (h : ∀ m : M, (natTrans f).app m = (natTrans g).app m) : f = g :=
  Subtype.ext (NatTrans.ext (funext h))

theorem natTrans_injective (F G : ModuleEnd k C M) :
    Function.Injective (natTrans : (F ⟶ G) → (F.toFunctor ⟶ G.toFunctor)) :=
  fun _ _ h => Subtype.ext h

@[simp]
theorem natTrans_id (F : ModuleEnd k C M) : natTrans (𝟙 F) = 𝟙 F.toFunctor := rfl

@[simp]
theorem natTrans_comp {F G H : ModuleEnd k C M} (f : F ⟶ G) (g : G ⟶ H) :
    natTrans (f ≫ g) = natTrans f ≫ natTrans g := rfl

@[simp]
theorem natTrans_mk {F G : ModuleEnd k C M} (ν : F.toFunctor ⟶ G.toFunctor)
    (h : ∀ (c : C) (m : M), δₗ F.toFunctor c m ≫ c ⊴ₗ ν.app m =
      ν.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m) :
    natTrans (⟨ν, h⟩ : F ⟶ G) = ν := rfl

/-- A morphism of module endofunctors commutes with the module structures `δₗ`. -/
@[reassoc]
theorem δₗ_natTrans {F G : ModuleEnd k C M} (f : F ⟶ G) (c : C) (m : M) :
    δₗ F.toFunctor c m ≫ c ⊴ₗ (natTrans f).app m =
      (natTrans f).app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m := f.2 c m

/-- A morphism of module endofunctors commutes with the inverse module structures `μₗ`. -/
@[reassoc]
theorem natTrans_μₗ {F G : ModuleEnd k C M} (f : F ⟶ G) (c : C) (m : M) :
    c ⊴ₗ (natTrans f).app m ≫ μₗ G.toFunctor c m =
      μₗ F.toFunctor c m ≫ (natTrans f).app (c ⊙ₗ m) := by
  have h := δₗ_natTrans f c m
  rw [← cancel_epi (δₗ F.toFunctor c m), reassoc_of% h]
  simp

/-- A natural isomorphism that commutes with the module structures is a morphism of module
endofunctors. -/
theorem isoMk_hom_aux {F G : ModuleEnd k C M} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (c : C) (m : M), δₗ F.toFunctor c m ≫ c ⊴ₗ e.hom.app m =
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m) :
    ∀ (c : C) (m : M), δₗ F.toFunctor c m ≫ c ⊴ₗ e.hom.app m =
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m := h

/-- The inverse of a natural isomorphism that commutes with the module structures commutes
with them. -/
theorem isoMk_inv_aux {F G : ModuleEnd k C M} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (c : C) (m : M), δₗ F.toFunctor c m ≫ c ⊴ₗ e.hom.app m =
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m) :
    ∀ (c : C) (m : M), δₗ G.toFunctor c m ≫ c ⊴ₗ e.inv.app m =
      e.inv.app (c ⊙ₗ m) ≫ δₗ F.toFunctor c m := by
  intro c m
  have h' := h c m
  rw [← cancel_epi (e.hom.app (c ⊙ₗ m)), ← reassoc_of% h', ← actionHomRight_comp]
  simp

/-- An isomorphism of module endofunctors from a natural isomorphism that commutes with the
module structures. -/
def isoMk {F G : ModuleEnd k C M} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (c : C) (m : M), δₗ F.toFunctor c m ≫ c ⊴ₗ e.hom.app m =
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m) : F ≅ G where
  hom := ⟨e.hom, isoMk_hom_aux e h⟩
  inv := ⟨e.inv, isoMk_inv_aux e h⟩
  hom_inv_id := hom_ext fun m => e.hom_inv_id_app m
  inv_hom_id := hom_ext fun m => e.inv_hom_id_app m

@[simp]
theorem natTrans_isoMk_hom {F G : ModuleEnd k C M} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (c : C) (m : M), δₗ F.toFunctor c m ≫ c ⊴ₗ e.hom.app m =
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m) :
    natTrans (isoMk e h).hom = e.hom := rfl

@[simp]
theorem natTrans_isoMk_inv {F G : ModuleEnd k C M} (e : F.toFunctor ≅ G.toFunctor)
    (h : ∀ (c : C) (m : M), δₗ F.toFunctor c m ≫ c ⊴ₗ e.hom.app m =
      e.hom.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m) :
    natTrans (isoMk e h).inv = e.inv := rfl

/-- The identity functor with the identity module structure. -/
@[instance_reducible]
def idLeftLinear : (𝟭 M).LeftLinear C where
  μₗ c m := 𝟙 (c ⊙ₗ m)
  δₗ c m := 𝟙 (c ⊙ₗ m)
  μₗ_naturality_left := by intros; simp
  μₗ_naturality_right := by intros; simp
  μₗ_associativity := by intros; simp
  μₗ_unitality := by intros; simp
  δₗ_naturality_left := by intros; simp
  δₗ_naturality_right := by intros; simp
  δₗ_associativity := by intros; simp
  δₗ_unitality_inv := by intros; simp
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

/-- The composite of two module functors, with the composite module structure:
`c ⊙ₗ G (F m) ⟶ G (c ⊙ₗ F m) ⟶ G (F (c ⊙ₗ m))`. -/
@[instance_reducible]
def compLeftLinear (F G : M ⥤ M) [F.LeftLinear C] [G.LeftLinear C] : (F ⋙ G).LeftLinear C where
  μₗ c m := μₗ G c (F.obj m) ≫ G.map (μₗ F c m)
  δₗ c m := G.map (δₗ F c m) ≫ δₗ G c (F.obj m)
  μₗ_naturality_left := by
    intro c c' f m
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [μₗ_naturality_left_assoc, ← G.map_comp, ← G.map_comp, μₗ_naturality_left]
  μₗ_naturality_right := by
    intro c m m' f
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [μₗ_naturality_right_assoc, ← G.map_comp, ← G.map_comp, μₗ_naturality_right]
  μₗ_associativity := by
    intro c c' m
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [← G.map_comp, μₗ_associativity F, G.map_comp, G.map_comp, μₗ_associativity_assoc G,
      actionHomRight_comp, Category.assoc, μₗ_naturality_right_assoc]
  μₗ_unitality := by
    intro m
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [← G.map_comp, ← μₗ_unitality F, ← μₗ_unitality G]
  δₗ_naturality_left := by
    intro c c' f m
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [← δₗ_naturality_left, ← G.map_comp_assoc, ← G.map_comp_assoc, δₗ_naturality_left]
  δₗ_naturality_right := by
    intro c m m' f
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [← δₗ_naturality_right, ← G.map_comp_assoc, ← G.map_comp_assoc, δₗ_naturality_right]
  δₗ_associativity := by
    intro c c' m
    simp only [Functor.comp_obj, Functor.comp_map, Category.assoc]
    rw [δₗ_associativity G, ← G.map_comp_assoc, δₗ_associativity F, G.map_comp_assoc,
      G.map_comp_assoc, actionHomRight_comp, δₗ_naturality_right_assoc]
  δₗ_unitality_inv := by
    intro m
    simp only [Functor.comp_obj, Functor.comp_map]
    rw [← G.map_comp_assoc, ← δₗ_unitality_inv F, ← δₗ_unitality_inv G]
  μₗ_comp_δₗ := by
    intro c m
    simp only [Functor.comp_obj, Category.assoc]
    rw [← G.map_comp_assoc, μₗ_comp_δₗ, G.map_id, Category.id_comp, μₗ_comp_δₗ]
  δₗ_comp_μₗ := by
    intro c m
    simp only [Functor.comp_obj, Category.assoc]
    rw [δₗ_comp_μₗ_assoc, ← G.map_comp, δₗ_comp_μₗ, G.map_id]

/-- The composite of two module endofunctors is right exact. -/
theorem comp_aux (F G : ModuleEnd k C M) :
    PreservesFiniteColimits (G.toFunctor ⋙ F.toFunctor) :=
  comp_preservesFiniteColimits G.toFunctor F.toFunctor

/-- The composite `F ∘ G` of two module endofunctors: first `G`, then `F`. -/
def comp (F G : ModuleEnd k C M) : ModuleEnd k C M where
  toFunctor := G.toFunctor ⋙ F.toFunctor
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := comp_aux F G
  leftLinear := compLeftLinear G.toFunctor F.toFunctor

/-- The identity functor as a module endofunctor. -/
def one : ModuleEnd k C M where
  toFunctor := 𝟭 M
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := inferInstance
  leftLinear := idLeftLinear

theorem comp_toFunctor (F G : ModuleEnd k C M) :
    (comp F G).toFunctor = G.toFunctor ⋙ F.toFunctor := rfl

theorem one_toFunctor : (one : ModuleEnd k C M).toFunctor = 𝟭 M := rfl

@[simp]
theorem comp_toFunctor_obj (F G : ModuleEnd k C M) (m : M) :
    (comp F G).toFunctor.obj m = F.toFunctor.obj (G.toFunctor.obj m) := rfl

@[simp]
theorem comp_toFunctor_map (F G : ModuleEnd k C M) {m m' : M} (f : m ⟶ m') :
    (comp F G).toFunctor.map f = F.toFunctor.map (G.toFunctor.map f) := rfl

@[simp]
theorem one_toFunctor_obj (m : M) : (one : ModuleEnd k C M).toFunctor.obj m = m := rfl

@[simp]
theorem one_toFunctor_map {m m' : M} (f : m ⟶ m') :
    (one : ModuleEnd k C M).toFunctor.map f = f := rfl

theorem δₗ_comp (F G : ModuleEnd k C M) (c : C) (m : M) :
    δₗ (comp F G).toFunctor c m =
      F.toFunctor.map (δₗ G.toFunctor c m) ≫ δₗ F.toFunctor c (G.toFunctor.obj m) := rfl

theorem μₗ_comp (F G : ModuleEnd k C M) (c : C) (m : M) :
    μₗ (comp F G).toFunctor c m =
      μₗ F.toFunctor c (G.toFunctor.obj m) ≫ F.toFunctor.map (μₗ G.toFunctor c m) := rfl

theorem δₗ_one (c : C) (m : M) : δₗ (one : ModuleEnd k C M).toFunctor c m = 𝟙 (c ⊙ₗ m) := rfl

theorem μₗ_one (c : C) (m : M) : μₗ (one : ModuleEnd k C M).toFunctor c m = 𝟙 (c ⊙ₗ m) := rfl

/-- Applying a module endofunctor to a morphism of module endofunctors gives a natural
transformation that commutes with the composite module structures. -/
theorem whiskerLeft_aux (F : ModuleEnd k C M) {G G' : ModuleEnd k C M} (ν : G ⟶ G') :
    ∀ (c : C) (m : M), δₗ (comp F G).toFunctor c m ≫
        c ⊴ₗ (Functor.whiskerRight (natTrans ν) F.toFunctor).app m =
      (Functor.whiskerRight (natTrans ν) F.toFunctor).app (c ⊙ₗ m) ≫
        δₗ (comp F G').toFunctor c m := by
  intro c m
  rw [δₗ_comp, δₗ_comp]
  simp only [comp_toFunctor, Functor.comp_obj, Functor.whiskerRight_app, Category.assoc]
  rw [← δₗ_naturality_right, ← F.toFunctor.map_comp_assoc, δₗ_natTrans,
    F.toFunctor.map_comp_assoc]

/-- Evaluating a morphism of module endofunctors on the values of a module endofunctor gives
a natural transformation that commutes with the composite module structures. -/
theorem whiskerRight_aux {F F' : ModuleEnd k C M} (ν : F ⟶ F') (G : ModuleEnd k C M) :
    ∀ (c : C) (m : M), δₗ (comp F G).toFunctor c m ≫
        c ⊴ₗ (Functor.whiskerLeft G.toFunctor (natTrans ν)).app m =
      (Functor.whiskerLeft G.toFunctor (natTrans ν)).app (c ⊙ₗ m) ≫
        δₗ (comp F' G).toFunctor c m := by
  intro c m
  rw [δₗ_comp, δₗ_comp]
  simp only [comp_toFunctor, Functor.comp_obj, Functor.whiskerLeft_app, Category.assoc]
  rw [δₗ_natTrans, ← NatTrans.naturality_assoc]

/-- Composition with a fixed module endofunctor on the left, on morphisms. -/
def whiskerLeft (F : ModuleEnd k C M) {G G' : ModuleEnd k C M} (ν : G ⟶ G') :
    comp F G ⟶ comp F G' :=
  ⟨Functor.whiskerRight (natTrans ν) F.toFunctor, whiskerLeft_aux F ν⟩

/-- Composition with a fixed module endofunctor on the right, on morphisms. -/
def whiskerRight {F F' : ModuleEnd k C M} (ν : F ⟶ F') (G : ModuleEnd k C M) :
    comp F G ⟶ comp F' G :=
  ⟨Functor.whiskerLeft G.toFunctor (natTrans ν), whiskerRight_aux ν G⟩

@[simp]
theorem natTrans_whiskerLeft_app (F : ModuleEnd k C M) {G G' : ModuleEnd k C M} (ν : G ⟶ G')
    (m : M) : (natTrans (whiskerLeft F ν)).app m = F.toFunctor.map ((natTrans ν).app m) := rfl

@[simp]
theorem natTrans_whiskerRight_app {F F' : ModuleEnd k C M} (ν : F ⟶ F') (G : ModuleEnd k C M)
    (m : M) : (natTrans (whiskerRight ν G)).app m = (natTrans ν).app (G.toFunctor.obj m) := rfl

/-- The associativity isomorphism of composition of module endofunctors. -/
def associator (F G H : ModuleEnd k C M) : comp (comp F G) H ≅ comp F (comp G H) :=
  isoMk (NatIso.ofComponents (fun m => Iso.refl (F.toFunctor.obj (G.toFunctor.obj
    (H.toFunctor.obj m)))) (by intros; simp)) (fun c m => by
      change δₗ (comp (comp F G) H).toFunctor c m ≫ c ⊴ₗ 𝟙 _ =
        𝟙 _ ≫ δₗ (comp F (comp G H)).toFunctor c m
      simp [δₗ_comp])

/-- The left unit isomorphism of composition of module endofunctors. -/
def leftUnitor (F : ModuleEnd k C M) : comp one F ≅ F :=
  isoMk (NatIso.ofComponents (fun m => Iso.refl (F.toFunctor.obj m)) (by intros; simp))
    (fun c m => by
      change δₗ (comp one F).toFunctor c m ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ δₗ F.toFunctor c m
      simp [δₗ_comp, δₗ_one])

/-- The right unit isomorphism of composition of module endofunctors. -/
def rightUnitor (F : ModuleEnd k C M) : comp F one ≅ F :=
  isoMk (NatIso.ofComponents (fun m => Iso.refl (F.toFunctor.obj m)) (by intros; simp))
    (fun c m => by
      change δₗ (comp F one).toFunctor c m ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ δₗ F.toFunctor c m
      simp [δₗ_comp, δₗ_one])

@[simp]
theorem natTrans_associator_hom_app (F G H : ModuleEnd k C M) (m : M) :
    (natTrans (associator F G H).hom).app m =
      𝟙 (F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m))) := rfl

@[simp]
theorem natTrans_associator_inv_app (F G H : ModuleEnd k C M) (m : M) :
    (natTrans (associator F G H).inv).app m =
      𝟙 (F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m))) := rfl

@[simp]
theorem natTrans_leftUnitor_hom_app (F : ModuleEnd k C M) (m : M) :
    (natTrans (leftUnitor F).hom).app m = 𝟙 (F.toFunctor.obj m) := rfl

@[simp]
theorem natTrans_leftUnitor_inv_app (F : ModuleEnd k C M) (m : M) :
    (natTrans (leftUnitor F).inv).app m = 𝟙 (F.toFunctor.obj m) := rfl

@[simp]
theorem natTrans_rightUnitor_hom_app (F : ModuleEnd k C M) (m : M) :
    (natTrans (rightUnitor F).hom).app m = 𝟙 (F.toFunctor.obj m) := rfl

@[simp]
theorem natTrans_rightUnitor_inv_app (F : ModuleEnd k C M) (m : M) :
    (natTrans (rightUnitor F).inv).app m = 𝟙 (F.toFunctor.obj m) := rfl

/-- The monoidal structure of the category of module endofunctors, which makes it the dual
category `C*_M`: the tensor product is composition of functors, `F ⊗ G = F ∘ G` (first `G`, then
`F`) with the composite module structure, on morphisms the horizontal composition of natural
transformations; the unit object is the identity functor; the associativity and unit
constraints have identity components.

Convention: the order `F ⊗ G = F ∘ G` is the one for which `X ↦ - ⊗ X` is a tensor equivalence from `C` with the opposite tensor product to the dual category of `C` acting on itself.

See more: egno-tensor-categories p.171
See more: egno-tensor-categories p.172 -/
instance monoidalCategory : MonoidalCategory (ModuleEnd k C M) where
  tensorObj F G := comp F G
  tensorUnit := one
  whiskerLeft F _ _ ν := whiskerLeft F ν
  whiskerRight ν G := whiskerRight ν G
  associator F G H := associator F G H
  leftUnitor F := leftUnitor F
  rightUnitor F := rightUnitor F
  tensorHom_def := by intros; rfl
  id_tensorHom_id := by intros; ext m; simp
  tensorHom_comp_tensorHom := by intros; ext m; simp
  whiskerLeft_id := by intros; ext m; simp
  id_whiskerRight := by intros; ext m; simp
  associator_naturality := by intros; ext m; simp
  leftUnitor_naturality := by intros; ext m; simp
  rightUnitor_naturality := by intros; ext m; simp
  pentagon := by intros; ext m; simp
  triangle := by intros; ext m; simp

theorem tensorObj_toFunctor (F G : ModuleEnd k C M) :
    (F ⊗ G).toFunctor = G.toFunctor ⋙ F.toFunctor := rfl

theorem tensorUnit_toFunctor : (𝟙_ (ModuleEnd k C M)).toFunctor = 𝟭 M := rfl

@[simp]
theorem tensorObj_toFunctor_obj (F G : ModuleEnd k C M) (m : M) :
    (F ⊗ G).toFunctor.obj m = F.toFunctor.obj (G.toFunctor.obj m) := rfl

@[simp]
theorem tensorObj_toFunctor_map (F G : ModuleEnd k C M) {m m' : M} (f : m ⟶ m') :
    (F ⊗ G).toFunctor.map f = F.toFunctor.map (G.toFunctor.map f) := rfl

@[simp]
theorem tensorUnit_toFunctor_obj (m : M) : (𝟙_ (ModuleEnd k C M)).toFunctor.obj m = m := rfl

@[simp]
theorem tensorUnit_toFunctor_map {m m' : M} (f : m ⟶ m') :
    (𝟙_ (ModuleEnd k C M)).toFunctor.map f = f := rfl

theorem δₗ_tensorObj (F G : ModuleEnd k C M) (c : C) (m : M) :
    δₗ (F ⊗ G).toFunctor c m =
      F.toFunctor.map (δₗ G.toFunctor c m) ≫ δₗ F.toFunctor c (G.toFunctor.obj m) := rfl

theorem μₗ_tensorObj (F G : ModuleEnd k C M) (c : C) (m : M) :
    μₗ (F ⊗ G).toFunctor c m =
      μₗ F.toFunctor c (G.toFunctor.obj m) ≫ F.toFunctor.map (μₗ G.toFunctor c m) := rfl

theorem δₗ_tensorUnit (c : C) (m : M) :
    δₗ (𝟙_ (ModuleEnd k C M)).toFunctor c m = 𝟙 (c ⊙ₗ m) := rfl

theorem μₗ_tensorUnit (c : C) (m : M) :
    μₗ (𝟙_ (ModuleEnd k C M)).toFunctor c m = 𝟙 (c ⊙ₗ m) := rfl

@[simp]
theorem natTrans_whiskerLeft (F : ModuleEnd k C M) {G G' : ModuleEnd k C M} (ν : G ⟶ G')
    (m : M) : (natTrans (F ◁ ν)).app m = F.toFunctor.map ((natTrans ν).app m) := rfl

@[simp]
theorem natTrans_whiskerRight {F F' : ModuleEnd k C M} (ν : F ⟶ F') (G : ModuleEnd k C M)
    (m : M) : (natTrans (ν ▷ G)).app m = (natTrans ν).app (G.toFunctor.obj m) := rfl

@[simp]
theorem natTrans_tensorHom {F F' G G' : ModuleEnd k C M} (ν : F ⟶ F') (ξ : G ⟶ G') (m : M) :
    (natTrans (ν ⊗ₘ ξ)).app m =
      (natTrans ν).app (G.toFunctor.obj m) ≫ F'.toFunctor.map ((natTrans ξ).app m) := rfl

@[simp]
theorem natTrans_associator_hom (F G H : ModuleEnd k C M) (m : M) :
    (natTrans (α_ F G H).hom).app m =
      𝟙 (F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m))) := rfl

@[simp]
theorem natTrans_associator_inv (F G H : ModuleEnd k C M) (m : M) :
    (natTrans (α_ F G H).inv).app m =
      𝟙 (F.toFunctor.obj (G.toFunctor.obj (H.toFunctor.obj m))) := rfl

@[simp]
theorem natTrans_leftUnitor_hom (F : ModuleEnd k C M) (m : M) :
    (natTrans (λ_ F).hom).app m = 𝟙 (F.toFunctor.obj m) := rfl

@[simp]
theorem natTrans_leftUnitor_inv (F : ModuleEnd k C M) (m : M) :
    (natTrans (λ_ F).inv).app m = 𝟙 (F.toFunctor.obj m) := rfl

@[simp]
theorem natTrans_rightUnitor_hom (F : ModuleEnd k C M) (m : M) :
    (natTrans (ρ_ F).hom).app m = 𝟙 (F.toFunctor.obj m) := rfl

@[simp]
theorem natTrans_rightUnitor_inv (F : ModuleEnd k C M) (m : M) :
    (natTrans (ρ_ F).inv).app m = 𝟙 (F.toFunctor.obj m) := rfl

end Monoidal

section Linear

variable {k : Type w} [Ring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [ActionLinear k C M]

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

/-- The morphisms of module endofunctors, as a submodule of all natural transformations. -/
def homSubmodule (F G : ModuleEnd k C M) : Submodule k (F.toFunctor ⟶ G.toFunctor) where
  carrier := {ν | ∀ (c : C) (m : M),
    δₗ F.toFunctor c m ≫ c ⊴ₗ ν.app m = ν.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m}
  add_mem' := by
    intro ν ξ hν hξ c m
    rw [NatTrans.app_add, NatTrans.app_add, ActionLinear.actionHomRight_add (k := k),
      Preadditive.comp_add, Preadditive.add_comp, hν c m, hξ c m]
  zero_mem' := by
    intro c m
    rw [NatTrans.app_zero, NatTrans.app_zero, ActionLinear.actionHomRight_zero k,
      Limits.comp_zero, Limits.zero_comp]
  smul_mem' := by
    intro r ν hν c m
    rw [NatTrans.app_smul, NatTrans.app_smul, ActionLinear.actionHomRight_smul,
      Linear.comp_smul, Linear.smul_comp, hν c m]

/-- The natural transformation under a morphism of module endofunctors lies in
`homSubmodule`. -/
theorem natTrans_mem_homSubmodule {F G : ModuleEnd k C M} (f : F ⟶ G) :
    natTrans f ∈ homSubmodule F G := f.2

/-- The elements of `homSubmodule` commute with the module structures. -/
theorem δₗ_of_mem_homSubmodule {F G : ModuleEnd k C M} {ν : F.toFunctor ⟶ G.toFunctor}
    (hν : ν ∈ homSubmodule F G) : ∀ (c : C) (m : M),
    δₗ F.toFunctor c m ≫ c ⊴ₗ ν.app m = ν.app (c ⊙ₗ m) ≫ δₗ G.toFunctor c m := hν

/-- The morphisms of module endofunctors are the elements of the submodule `homSubmodule`. -/
def homEquiv (F G : ModuleEnd k C M) : (F ⟶ G) ≃ homSubmodule F G where
  toFun f := ⟨natTrans f, natTrans_mem_homSubmodule f⟩
  invFun ν := ⟨ν.1, δₗ_of_mem_homSubmodule ν.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For a bilinear action the dual category is preadditive: sums of morphisms of module
endofunctors are sums of natural transformations, formed objectwise. -/
instance preadditive : Preadditive (ModuleEnd k C M) where
  homGroup F G := (homEquiv F G).addCommGroup
  add_comp _ _ _ f f' g := hom_ext fun m =>
    Preadditive.add_comp _ _ _ ((natTrans f).app m) ((natTrans f').app m) ((natTrans g).app m)
  comp_add _ _ _ f g g' := hom_ext fun m =>
    Preadditive.comp_add _ _ _ ((natTrans f).app m) ((natTrans g).app m) ((natTrans g').app m)

@[simp]
theorem natTrans_add {F G : ModuleEnd k C M} (f g : F ⟶ G) :
    natTrans (f + g) = natTrans f + natTrans g := rfl

@[simp]
theorem natTrans_zero (F G : ModuleEnd k C M) : natTrans (0 : F ⟶ G) = 0 := rfl

@[simp]
theorem natTrans_neg {F G : ModuleEnd k C M} (f : F ⟶ G) : natTrans (-f) = -natTrans f := rfl

@[simp]
theorem natTrans_sub {F G : ModuleEnd k C M} (f g : F ⟶ G) :
    natTrans (f - g) = natTrans f - natTrans g := rfl

/-- For a bilinear action the dual category is `k`-linear: scalar multiples of morphisms of
module endofunctors are scalar multiples of natural transformations, formed objectwise. -/
instance linearCategory : Linear k (ModuleEnd k C M) where
  homModule F G := (homEquiv F G).module k
  smul_comp _ _ _ r f g := hom_ext fun m =>
    Linear.smul_comp _ _ _ r ((natTrans f).app m) ((natTrans g).app m)
  comp_smul _ _ _ f r g := hom_ext fun m =>
    Linear.comp_smul _ _ _ ((natTrans f).app m) r ((natTrans g).app m)

@[simp]
theorem natTrans_smul {F G : ModuleEnd k C M} (r : k) (f : F ⟶ G) :
    natTrans (r • f) = r • natTrans f := rfl

theorem whiskerLeft_zero (F G G' : ModuleEnd k C M) : F ◁ (0 : G ⟶ G') = 0 := by
  ext m
  simp only [natTrans_whiskerLeft, natTrans_zero, Limits.zero_app, Functor.map_zero]
  rfl

theorem zero_whiskerRight (F F' G : ModuleEnd k C M) : (0 : F ⟶ F') ▷ G = 0 := by
  ext m
  simp only [natTrans_whiskerRight, natTrans_zero, Limits.zero_app]
  rfl

theorem whiskerLeft_add (F : ModuleEnd k C M) {G G' : ModuleEnd k C M} (f g : G ⟶ G') :
    F ◁ (f + g) = F ◁ f + F ◁ g := by
  ext m
  simp only [natTrans_whiskerLeft, natTrans_add, NatTrans.app_add, Functor.map_add]
  rfl

theorem add_whiskerRight {F F' : ModuleEnd k C M} (f g : F ⟶ F') (G : ModuleEnd k C M) :
    (f + g) ▷ G = f ▷ G + g ▷ G := by
  ext m
  simp only [natTrans_whiskerRight, natTrans_add, NatTrans.app_add]
  rfl

theorem whiskerLeft_smul (F : ModuleEnd k C M) {G G' : ModuleEnd k C M} (r : k) (f : G ⟶ G') :
    F ◁ (r • f) = r • F ◁ f := by
  ext m
  simp only [natTrans_whiskerLeft, natTrans_smul, NatTrans.app_smul, Functor.map_smul]
  rfl

theorem smul_whiskerRight {F F' : ModuleEnd k C M} (r : k) (f : F ⟶ F') (G : ModuleEnd k C M) :
    (r • f) ▷ G = r • f ▷ G := by
  ext m
  simp only [natTrans_whiskerRight, natTrans_smul, NatTrans.app_smul]
  rfl

instance : MonoidalPreadditive (ModuleEnd k C M) where
  whiskerLeft_zero := by intros; exact whiskerLeft_zero _ _ _
  zero_whiskerRight := by intros; exact zero_whiskerRight _ _ _
  whiskerLeft_add := by intros; exact whiskerLeft_add _ _ _
  add_whiskerRight := by intros; exact add_whiskerRight _ _ _

instance : MonoidalLinear k (ModuleEnd k C M) where
  whiskerLeft_smul := by intros; exact whiskerLeft_smul _ _ _
  smul_whiskerRight := by intros; exact smul_whiskerRight _ _ _

/-- Morphisms of the monoidal opposite of the dual category correspond to morphisms of module
endofunctors. -/
def mopHomEquiv (F G : (ModuleEnd k C M)ᴹᵒᵖ) : (F ⟶ G) ≃ (F.unmop ⟶ G.unmop) where
  toFun f := f.unmop
  invFun f := f.mop
  left_inv _ := rfl
  right_inv _ := rfl

/-- The monoidal opposite of the dual category is preadditive, with the sums of the dual
category. -/
instance mopPreadditive : Preadditive (ModuleEnd k C M)ᴹᵒᵖ where
  homGroup F G := (mopHomEquiv F G).addCommGroup
  add_comp _ _ _ f f' g := Quiver.Hom.unmop_inj
    (Preadditive.add_comp _ _ _ f.unmop f'.unmop g.unmop)
  comp_add _ _ _ f g g' := Quiver.Hom.unmop_inj
    (Preadditive.comp_add _ _ _ f.unmop g.unmop g'.unmop)

@[simp]
theorem unmop_add {F G : (ModuleEnd k C M)ᴹᵒᵖ} (f g : F ⟶ G) :
    (f + g).unmop = f.unmop + g.unmop := rfl

@[simp]
theorem unmop_zero (F G : (ModuleEnd k C M)ᴹᵒᵖ) : (0 : F ⟶ G).unmop = 0 := rfl

/-- The monoidal opposite of the dual category is `k`-linear, with the scalar multiples of the
dual category. -/
instance mopLinear : Linear k (ModuleEnd k C M)ᴹᵒᵖ where
  homModule F G := (mopHomEquiv F G).module k
  smul_comp _ _ _ r f g := Quiver.Hom.unmop_inj
    (Linear.smul_comp _ _ _ r f.unmop g.unmop)
  comp_smul _ _ _ f r g := Quiver.Hom.unmop_inj
    (Linear.comp_smul _ _ _ f.unmop r g.unmop)

@[simp]
theorem unmop_smul {F G : (ModuleEnd k C M)ᴹᵒᵖ} (r : k) (f : F ⟶ G) :
    (r • f).unmop = r • f.unmop := rfl

end Linear

end ModuleEnd

end TensorCat
