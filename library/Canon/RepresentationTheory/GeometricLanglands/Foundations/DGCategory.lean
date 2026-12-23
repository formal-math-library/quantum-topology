/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean
  Copyright (c) 2021 Joël Riou. Authors: Joël Riou, Adam Topaz, Johan Commelin
-/
import Canon.RepresentationTheory.GeometricLanglands.Foundations.Conventions
import Mathlib.Algebra.Homology.CochainComplexOpposite
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Category.Factorisation
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.RingTheory.Idempotents

universe v u v₂ u₂

open CategoryTheory Limits Simplicial

namespace CategoryTheory.Grothendieck

variable {C : Type u} [Category.{v} C] (F : C ⥤ Cat.{v₂, u₂})

/-- The category `sec⁺(M·)` of lax sections of the family `M· = F` cofibered over `C`: an object
is a section `σ` of the projection `∫ F → C` (so a family `Mₙ ∈ F(n)` with structure maps
`α* : α·Mₙ → Mₘ`, not required to be invertible, such that `(αβ)* = α* ∘ α·(β*)` and
`id* = id`); a morphism is a natural transformation lying over the identity of `C`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.2.
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
abbrev LaxSection : Type _ :=
  ((Functor.whiskeringRight C (Grothendieck F) C).obj (Grothendieck.forget F)).Fiber (𝟭 C)

/-- The category `sec⁻(M·) := (sec⁺(M°·))°` of colax sections: objects are families `Nₙ ∈ F(n)`
with structure maps `α* : Nₘ → α·Nₙ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.2.
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
abbrev ColaxSection : Type _ := (LaxSection (F ⋙ Cat.opFunctor))ᵒᵖ

/-- A lax section is cocartesian when every structure map `α* : α·Mₙ → Mₘ` is an isomorphism.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.1.
Catalogue: rt-def-category-cocartesian-sections-mtot-cofibered-family-abelian-. -/
def isCocartesianSection : ObjectProperty (LaxSection F) :=
  fun s => ∀ ⦃a b : C⦄ (f : a ⟶ b), IsIso (s.1.map f).fiber

/-- The category `Mtot` of cocartesian sections of the family `M· = F`, a full subcategory of
`sec⁺(M·)`; for `F` indexed by `SemiSimplexCategory` with abelian fibres and exact transition
functors this is BD's `Mtot`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.1.
Catalogue: rt-def-category-cocartesian-sections-mtot-cofibered-family-abelian-. -/
abbrev CocartesianSection : Type _ := (isCocartesianSection F).FullSubcategory

section Preadditive

variable {F}

/-- Two morphisms of `∫ F` with equal bases are equal exactly when their fibre components agree
after transport along the equality of bases.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma hom_eq_iff_fiber {X Y : Grothendieck F} (u v : X ⟶ Y) (h : u.base = v.base) :
    u = v ↔ eqToHom (by rw [h]) ≫ u.fiber = v.fiber :=
  ⟨fun e => by subst e; simp only [eqToHom_refl, Category.id_comp], fun e => ext u v h e⟩

/-- The fibre component of a composite in `∫ F`, with the bases of the factors rewritten to `b₁`
and `b₂`.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma eqToHom_comp_fiber {X Y Z : Grothendieck F} (u : X ⟶ Y) (v : Y ⟶ Z)
    {b₁ : X.base ⟶ Y.base} {b₂ : Y.base ⟶ Z.base} {b₃ : X.base ⟶ Z.base} (h₁ : u.base = b₁)
    (h₂ : v.base = b₂) (h₃ : b₁ ≫ b₂ = b₃) :
    eqToHom (by subst h₁ h₂ h₃; rfl :
        (F.map b₃).toFunctor.obj X.fiber = (F.map (u ≫ v).base).toFunctor.obj X.fiber) ≫
      (u ≫ v).fiber =
    eqToHom (by subst h₃; simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj] :
        (F.map b₃).toFunctor.obj X.fiber =
          (F.map b₂).toFunctor.obj ((F.map b₁).toFunctor.obj X.fiber)) ≫
      (F.map b₂).toFunctor.map (eqToHom (by rw [h₁]) ≫ u.fiber) ≫
      eqToHom (by rw [h₂]) ≫ v.fiber := by
  subst h₁ h₂ h₃
  simp only [comp_base, eqToHom_refl, comp_fiber, Functor.map_comp, Cat.Hom.comp_toFunctor,
    Functor.comp_obj, eqToHom_naturality_assoc, Category.id_comp]

namespace LaxSection

/-- The value of a lax section at `c` lies over `c`.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma obj_base (s : LaxSection F) (c : C) : (s.1.obj c).base = c :=
  Functor.congr_obj s.2 c

/-- The structure map of a lax section over `f` lies over `f`.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma map_base (s : LaxSection F) {a b : C} (f : a ⟶ b) :
    (s.1.map f).base = eqToHom (obj_base s a) ≫ f ≫ eqToHom (obj_base s b).symm := by
  have h := Functor.congr_hom s.2 f
  simp only [Functor.whiskeringRight_obj_obj, Functor.comp_obj, Functor.comp_map, forget_map,
    Functor.id_obj, Functor.id_map] at h
  exact h

/-- The base, over `𝟙 c`, of the component at `c` of a morphism of lax sections `s ⟶ t`.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
abbrev baseHom (s t : LaxSection F) (c : C) : (s.1.obj c).base ⟶ (t.1.obj c).base :=
  eqToHom ((obj_base s c).trans (obj_base t c).symm)

/-- Morphisms of lax sections lie over identities.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma hom_base {s t : LaxSection F} (φ : s ⟶ t) (c : C) :
    (φ.1.app c).base = baseHom s t c := by
  have := φ.2
  have h := congrArg (fun τ => NatTrans.app τ c)
    (IsHomLift.fac' ((Functor.whiskeringRight C _ C).obj (Grothendieck.forget F)) (𝟙 (𝟭 C)) φ.1)
  simp only [Functor.whiskeringRight_obj_obj, Functor.comp_obj, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app, forget_map, Category.id_comp, eqToHom_trans, eqToHom_app] at h
  exact h

/-- The families of fibre maps `Mₙ → M'ₙ` between two lax sections.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
abbrev FiberFamily (s t : LaxSection F) : Type _ :=
  ∀ c, (F.map (baseHom s t c)).toFunctor.obj (s.1.obj c).fiber ⟶ (t.1.obj c).fiber

/-- The morphism of `∫ F` at `c` given by a family of fibre maps.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
abbrev homOfFiberFamily {s t : LaxSection F} (g : FiberFamily s t) (c : C) :
    s.1.obj c ⟶ t.1.obj c :=
  ⟨baseHom s t c, g c⟩

/-- The bases of the two sides of the naturality square of a morphism of lax sections agree.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma map_base_comp_baseHom (s t : LaxSection F) {a b : C} (f : a ⟶ b) :
    (s.1.map f).base ≫ baseHom s t b = baseHom s t a ≫ (t.1.map f).base := by
  simp only [map_base, baseHom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

variable {s t u : LaxSection F}

/-- The family of fibre maps of a morphism of lax sections.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
def fiberFamily (φ : s ⟶ t) : FiberFamily s t :=
  fun c => eqToHom (by rw [hom_base]) ≫ (φ.1.app c).fiber

/-- A morphism of lax sections is recovered from its family of fibre maps.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma homOfFiberFamily_fiberFamily (φ : s ⟶ t) (c : C) :
    homOfFiberFamily (fiberFamily φ) c = φ.1.app c :=
  ext _ _ (hom_base φ c).symm (by
    simp only [Functor.whiskeringRight_obj_obj, homOfFiberFamily, fiberFamily,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

/-- Transport of a fibre of `s` along `baseHom s t c` and then `baseHom t u c`.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma fiber_obj_comp (s t u : LaxSection F) (c : C) :
    (F.map (baseHom s u c)).toFunctor.obj (s.1.obj c).fiber =
      (F.map (baseHom t u c)).toFunctor.obj
        ((F.map (baseHom s t c)).toFunctor.obj (s.1.obj c).fiber) := by
  have h : baseHom s u c = baseHom s t c ≫ baseHom t u c := by
    simp only [Functor.whiskeringRight_obj_obj, baseHom, eqToHom_trans]
  rw [h, F.map_comp]
  rfl

/-- The fibre maps of a composite of morphisms of lax sections.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma fiberFamily_comp (φ : s ⟶ t) (ψ : t ⟶ u) (c : C) :
    fiberFamily (φ ≫ ψ) c = eqToHom (fiber_obj_comp s t u c) ≫
      (F.map (baseHom t u c)).toFunctor.map (fiberFamily φ c) ≫ fiberFamily ψ c :=
  eqToHom_comp_fiber (φ.1.app c) (ψ.1.app c) (hom_base φ c) (hom_base ψ c) (by
    simp only [Functor.whiskeringRight_obj_obj, eqToHom_trans])

variable [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]

/-- The additive subgroup of the families of fibre maps compatible with the structure maps of
two lax sections.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
def naturalFiberFamilies (s t : LaxSection F) : AddSubgroup (FiberFamily s t) where
  carrier := {g | ∀ ⦃a b : C⦄ (f : a ⟶ b),
    s.1.map f ≫ homOfFiberFamily g b = homOfFiberFamily g a ≫ t.1.map f}
  add_mem' {g g'} hg hg' a b f := by
    have h1 := (hom_eq_iff_fiber _ _ (map_base_comp_baseHom s t f)).1 (hg f)
    have h2 := (hom_eq_iff_fiber _ _ (map_base_comp_baseHom s t f)).1 (hg' f)
    refine (hom_eq_iff_fiber _ _ (map_base_comp_baseHom s t f)).2 ?_
    simp only [comp_fiber, Pi.add_apply, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add] at h1 h2 ⊢
    exact congrArg₂ (· + ·) h1 h2
  zero_mem' a b f := by
    refine (hom_eq_iff_fiber _ _ (map_base_comp_baseHom s t f)).2 ?_
    simp only [comp_fiber, Pi.zero_apply, Functor.map_zero, zero_comp, comp_zero]
  neg_mem' {g} hg a b f := by
    have h1 := (hom_eq_iff_fiber _ _ (map_base_comp_baseHom s t f)).1 (hg f)
    refine (hom_eq_iff_fiber _ _ (map_base_comp_baseHom s t f)).2 ?_
    simp only [comp_fiber, Pi.neg_apply, Functor.map_neg, Preadditive.neg_comp,
      Preadditive.comp_neg] at h1 ⊢
    exact congrArg Neg.neg h1

/-- The morphism of lax sections given by a compatible family of fibre maps.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
def ofFiberFamily (g : naturalFiberFamilies s t) : s ⟶ t :=
  ⟨{ app := homOfFiberFamily g.1, naturality := fun _ _ f => g.2 f },
    IsHomLift.of_fac' _ _ _ s.2 t.2 (NatTrans.ext (funext fun c => by
      simp only [Functor.whiskeringRight_obj_obj, Functor.comp_obj,
        Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, forget_map, Category.id_comp,
        eqToHom_trans, eqToHom_app]
      rfl))⟩

/-- The family of fibre maps of `ofFiberFamily g` is `g`.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
private lemma fiberFamily_ofFiberFamily (g : naturalFiberFamilies s t) :
    fiberFamily (ofFiberFamily g) = g.1 :=
  funext fun c => by
    simp only [fiberFamily, ofFiberFamily]
    erw [eqToHom_refl, Category.id_comp]

/-- Morphisms of lax sections are the compatible families of fibre maps.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
def homEquiv (s t : LaxSection F) : (s ⟶ t) ≃ naturalFiberFamilies s t where
  toFun φ := ⟨fiberFamily φ, fun a b f => by
    simp only [homOfFiberFamily_fiberFamily]
    exact φ.1.naturality f⟩
  invFun := ofFiberFamily
  left_inv φ := Functor.Fiber.hom_ext
    (NatTrans.ext (funext fun c => homOfFiberFamily_fiberFamily φ c))
  right_inv g := Subtype.ext (fiberFamily_ofFiberFamily g)

/-- Under the hom-groups transported along `homEquiv`, the fibre maps of a sum are the sums of
the fibre maps.
See more: none (definition obligation of `Grothendieck.LaxSection.preadditive`).
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
lemma fiberFamily_add (φ φ' : s ⟶ t) :
    letI := (homEquiv s t).addCommGroup
    fiberFamily (φ + φ') = fiberFamily φ + fiberFamily φ' :=
  fiberFamily_ofFiberFamily _

end LaxSection

variable [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]

open LaxSection in
/-- For preadditive fibres and additive transition functors, `sec⁺(M·)` is preadditive, with
morphisms added fibrewise; so `C sec⁺ = CochainComplex (LaxSection F) ℤ` and
`K sec⁺ = HomotopyCategory (LaxSection F) (.up ℤ)` are defined.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.2.
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
instance LaxSection.preadditive : Preadditive (LaxSection F) where
  homGroup s t := (homEquiv s t).addCommGroup
  add_comp s t u φ φ' ψ := (homEquiv s u).injective <| Subtype.ext <| funext fun c => by
    let _ := fun s t : LaxSection F => (homEquiv s t).addCommGroup
    change fiberFamily ((φ + φ') ≫ ψ) c = fiberFamily (φ ≫ ψ + φ' ≫ ψ) c
    rw [fiberFamily_add, fiberFamily_comp, fiberFamily_add]
    simp only [Pi.add_apply, fiberFamily_comp, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add]
  comp_add s t u φ ψ ψ' := (homEquiv s u).injective <| Subtype.ext <| funext fun c => by
    let _ := fun s t : LaxSection F => (homEquiv s t).addCommGroup
    change fiberFamily (φ ≫ (ψ + ψ')) c = fiberFamily (φ ≫ ψ + φ ≫ ψ') c
    rw [fiberFamily_add, fiberFamily_comp, fiberFamily_add]
    simp only [Pi.add_apply, fiberFamily_comp, Preadditive.comp_add]

/-- For preadditive fibres and additive transition functors, `sec⁻(M·) = (sec⁺(M°·))°` is
preadditive; so `C sec⁻` and `K sec⁻` are defined.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.2.
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
instance ColaxSection.preadditive : Preadditive (ColaxSection F) := by
  letI (c : C) : Preadditive ((F ⋙ Cat.opFunctor).obj c) :=
    inferInstanceAs (Preadditive (F.obj c)ᵒᵖ)
  haveI ⦃a b : C⦄ (f : a ⟶ b) : ((F ⋙ Cat.opFunctor).map f).toFunctor.Additive :=
    inferInstanceAs (F.map f).toFunctor.op.Additive
  dsimp only [ColaxSection]
  infer_instance

end Preadditive

/-- Serves `SemiSimplexCategory.fintypeFactorisation`: every morphism of `SemiSimplexCategory`
has finitely many factorisations, the middle object having length at most that of the target.
See more: none (definition obligation of `SemiSimplexCategory.fintypeFactorisation`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
instance _root_.SemiSimplexCategory.finite_factorisation {n m : SemiSimplexCategory}
    (α : n ⟶ m) : Finite (Factorisation α) := by
  have : ∀ a b : ℕ, Finite (Fin (a + 1) ↪o Fin (b + 1)) := fun a b =>
    Finite.of_injective _ DFunLike.coe_injective
  have : ∀ a b : SemiSimplexCategory, Finite (a ⟶ b) := fun a b =>
    Finite.of_equiv _ SemiSimplexCategory.homEquiv.symm
  refine Finite.of_surjective
    (fun x : Σ k : Fin (m.len + 1), {pq : (n ⟶ ⦋k⦌ₛ) × (⦋k⦌ₛ ⟶ m) // pq.1 ≫ pq.2 = α} =>
      (⟨⦋x.1⦌ₛ, x.2.1.1, x.2.1.2, x.2.2⟩ : Factorisation α)) fun p => ?_
  exact ⟨⟨⟨p.mid.len, by
    simpa only [Order.lt_add_one_iff, Fintype.card_fin, add_le_add_iff_right] using
      Fintype.card_le_of_embedding (SemiSimplexCategory.homEquiv p.π).toEmbedding⟩,
    ⟨(p.ι, p.π), p.ι_π⟩⟩, rfl⟩

/-- The finite set of factorisations of a morphism of `SemiSimplexCategory`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10 (the sum defining the composition in `hot⁺` is finite).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable instance _root_.SemiSimplexCategory.fintypeFactorisation
    {n m : SemiSimplexCategory} (α : n ⟶ m) : Fintype (Factorisation α) :=
  Fintype.ofFinite _

/-- The category `hot⁺(M·)` of the family `M· = F`: an object is a family `A = (Aₙ)` with
`Aₙ ∈ F(n)`; its morphisms are `HotPlus.Hom`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
structure HotPlus where
  /-- The component `Aₙ ∈ F(n)`. -/
  obj : ∀ n, F.obj n

namespace HotPlus

variable {F}

/-- A morphism `f : A ⟶ B` of `hot⁺(M·)` is a family `(f_α)`, one map `f_α : α·Aₙ ⟶ Bₘ` for each
arrow `α : n ⟶ m` of the index category (all arrows, not only the identities).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev Hom (A B : HotPlus F) : Type _ :=
  ∀ (n m : C) (α : n ⟶ m), (F.map α).toFunctor.obj (A.obj n) ⟶ B.obj m

/-- The object `(n, Aₙ)` of `∫ F`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev gr (A : HotPlus F) (n : C) : Grothendieck F := ⟨n, A.obj n⟩

/-- The component `f_α` of a morphism of `hot⁺(M·)`, as the morphism `(α, f_α)` of `∫ F`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev homMk {A B : HotPlus F} (f : Hom A B) {n m : C} (α : n ⟶ m) : A.gr n ⟶ B.gr m :=
  ⟨α, f n m α⟩

/-- The fibre `α·X ⟶ Y` of a morphism `u : X ⟶ Y` of `∫ F` lying over `α`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def fiberOver {X Y : Grothendieck F} (u : X ⟶ Y) {α : X.base ⟶ Y.base} (h : u.base = α) :
    (F.map α).toFunctor.obj X.fiber ⟶ Y.fiber :=
  eqToHom (by rw [h]) ≫ u.fiber

variable [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)]

/-- The composite in `hot⁺(M·)` of `f : A ⟶ B` and `g : B ⟶ D`:
`(g ∘ f)_α = Σ_{α = ι ≫ π} g_π ∘ π·(f_ι)`, the sum over the factorisations of `α`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def comp {A B D : HotPlus F} (f : Hom A B) (g : Hom B D) : Hom A D := fun _ _ α =>
  ∑ p : Factorisation α, fiberOver (homMk f p.ι ≫ homMk g p.π) p.ι_π

open scoped Classical in
/-- The identity of `A` in `hot⁺(M·)`: its component at an identity arrow is the identity, and its
component at every other arrow is zero.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def id (A : HotPlus F) : Hom A A := fun n m α =>
  if h : ∃ e : n = m, α = eqToHom e then
    fiberOver (eqToHom (by obtain ⟨e, -⟩ := h; subst e; rfl) : A.gr n ⟶ A.gr m)
      (by obtain ⟨e, he⟩ := h; subst e; simp only [eqToHom_refl, id_base, he])
  else 0

omit [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: `fiberOver` depends only on the morphism.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_congr {X Y : Grothendieck F} {u v : X ⟶ Y} (e : u = v)
    {α : X.base ⟶ Y.base} (h : u.base = α) (h' : v.base = α) :
    fiberOver u h = fiberOver v h' := by
  subst e; rfl

omit [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: a morphism of `∫ F` is recovered from its fibre.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma mk_fiberOver {X Y : Grothendieck F} (u : X ⟶ Y) {α : X.base ⟶ Y.base}
    (h : u.base = α) : (⟨α, fiberOver u h⟩ : X ⟶ Y) = u :=
  Grothendieck.ext _ _ h.symm (by
    simp only [fiberOver, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

omit [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: the fibre of `(α, f)` is `f`.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_mk {X Y : Grothendieck F} (α : X.base ⟶ Y.base)
    (f : (F.map α).toFunctor.obj X.fiber ⟶ Y.fiber) :
    fiberOver (⟨α, f⟩ : X ⟶ Y) rfl = f := by
  simp only [fiberOver, eqToHom_refl, Category.id_comp]

omit [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: the fibre of a composite is additive in the fibre
of the second factor.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_comp_sum {ι : Type*} (s : Finset ι) {X Y Z : Grothendieck F}
    (u : X ⟶ Y) (β : Y.base ⟶ Z.base) (x : ι → ((F.map β).toFunctor.obj Y.fiber ⟶ Z.fiber))
    {α : X.base ⟶ Z.base} (h : u.base ≫ β = α) :
    fiberOver (u ≫ (⟨β, ∑ i ∈ s, x i⟩ : Y ⟶ Z)) h =
      ∑ i ∈ s, fiberOver (u ≫ (⟨β, x i⟩ : Y ⟶ Z)) h := by
  simp only [fiberOver, comp_base, comp_fiber, Preadditive.comp_sum]

omit [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: the fibre of a composite is additive in the fibre
of the first factor.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_sum_comp {ι : Type*} (s : Finset ι) {X Y Z : Grothendieck F}
    (β : X.base ⟶ Y.base) (x : ι → ((F.map β).toFunctor.obj X.fiber ⟶ Y.fiber)) (w : Y ⟶ Z)
    {α : X.base ⟶ Z.base} (h : β ≫ w.base = α) :
    fiberOver ((⟨β, ∑ i ∈ s, x i⟩ : X ⟶ Y) ≫ w) h =
      ∑ i ∈ s, fiberOver ((⟨β, x i⟩ : X ⟶ Y) ≫ w) h := by
  simp only [fiberOver, comp_base, comp_fiber, Functor.map_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]

omit [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: a composite whose first fibre is zero has zero
fibre.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_comp_of_eq_zero {X Y Z : Grothendieck F} (β : X.base ⟶ Y.base)
    (x : (F.map β).toFunctor.obj X.fiber ⟶ Y.fiber) (hx : x = 0) (w : Y ⟶ Z)
    {α : X.base ⟶ Z.base} (h : β ≫ w.base = α) :
    fiberOver ((⟨β, x⟩ : X ⟶ Y) ≫ w) h = 0 := by
  subst hx; simp only [fiberOver, comp_base, comp_fiber, Functor.map_zero, zero_comp, comp_zero]

omit [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: a composite whose second fibre is zero has zero
fibre.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_comp_eq_zero {X Y Z : Grothendieck F} (u : X ⟶ Y)
    (β : Y.base ⟶ Z.base) (x : (F.map β).toFunctor.obj Y.fiber ⟶ Z.fiber) (hx : x = 0)
    {α : X.base ⟶ Z.base} (h : u.base ≫ β = α) :
    fiberOver (u ≫ (⟨β, x⟩ : Y ⟶ Z)) h = 0 := by
  subst hx; simp only [fiberOver, comp_base, comp_fiber, comp_zero]

omit [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: the identity component at an identity arrow is
the identity of `∫ F`.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma homMk_id_self (A : HotPlus F) (n : C) : homMk (id A) (𝟙 n) = 𝟙 (A.gr n) := by
  have h : ∃ e : n = n, 𝟙 n = eqToHom e := ⟨rfl, rfl⟩
  simp only [homMk, id, dif_pos h]
  exact (mk_fiberOver _ _).trans (by simp only [eqToHom_refl])

omit [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.category`: the identity component at a non-identity arrow is
zero.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma id_eq_zero (A : HotPlus F) {n m : C} (α : n ⟶ m)
    (h : ¬ ∃ e : n = m, α = eqToHom e) : id A n m α = 0 := by
  simp only [id, dif_neg h]

/-- Serves `Grothendieck.HotPlus.category`: the left unit law.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma id_comp' {A B : HotPlus F} (f : Hom A B) : comp (id A) f = f := by
  funext n m α
  rw [comp, Finset.sum_eq_single ⟨n, 𝟙 n, α, by simp only [Category.id_comp]⟩]
  · refine (fiberOver_congr ?_ _ (rfl : (homMk f α).base = α)).trans (fiberOver_mk _ _)
    change homMk (id A) (𝟙 n) ≫ homMk f α = homMk f α
    rw [homMk_id_self, Category.id_comp]
  · rintro ⟨k, ι, π, hp⟩ - hne
    refine fiberOver_comp_of_eq_zero _ _ (id_eq_zero _ _ ?_) _ _
    rintro ⟨e, he⟩
    dsimp only at e he
    subst e he
    simp only [eqToHom_refl, Category.id_comp] at hp
    subst hp
    exact hne rfl
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

omit [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive] in
/-- Serves `Grothendieck.HotPlus.category`: the right unit law.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma comp_id' {A B : HotPlus F} (f : Hom A B) : comp f (id B) = f := by
  funext n m α
  rw [comp, Finset.sum_eq_single ⟨m, α, 𝟙 m, by simp only [Category.comp_id]⟩]
  · refine (fiberOver_congr ?_ _ (rfl : (homMk f α).base = α)).trans (fiberOver_mk _ _)
    change homMk f α ≫ homMk (id B) (𝟙 m) = homMk f α
    rw [homMk_id_self, Category.comp_id]
  · rintro ⟨k, ι, π, hp⟩ - hne
    refine fiberOver_comp_eq_zero _ _ _ (id_eq_zero _ _ ?_) _
    rintro ⟨e, he⟩
    dsimp only at e he
    subst e he
    simp only [eqToHom_refl, Category.comp_id] at hp
    subst hp
    exact hne rfl
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

/-- Serves `Grothendieck.HotPlus.category`: the double factorisations `α = (a ≫ b) ≫ c` and
`α = a ≫ (b ≫ c)` correspond.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def factorisationAssoc {n m : C} (α : n ⟶ m) :
    (Σ p : Factorisation α, Factorisation p.ι) ≃ Σ q : Factorisation α, Factorisation q.π where
  toFun x := ⟨⟨x.2.mid, x.2.ι, x.2.π ≫ x.1.π, by rw [← Category.assoc, x.2.ι_π, x.1.ι_π]⟩,
    ⟨x.1.mid, x.2.π, x.1.π, rfl⟩⟩
  invFun y := ⟨⟨y.2.mid, y.1.ι ≫ y.2.ι, y.2.π, by rw [Category.assoc, y.2.ι_π, y.1.ι_π]⟩,
    ⟨y.1.mid, y.1.ι, y.2.ι, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨pm, pι, pπ, hp⟩, ⟨rm, rι, rπ, hr⟩⟩
    change rm ⟶ pm at rπ
    change rι ≫ rπ = pι at hr
    subst hr
    rfl
  right_inv := by
    rintro ⟨⟨qm, qι, qπ, hq⟩, ⟨sm, sι, sπ, hs⟩⟩
    change qm ⟶ sm at sι
    change sι ≫ sπ = qπ at hs
    subst hs
    rfl

/-- Serves `Grothendieck.HotPlus.category`: associativity, both sides being the sum over the
double factorisations of `α`.
See more: none (definition obligation of `Grothendieck.HotPlus.category`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma assoc' {A B D E : HotPlus F} (f : Hom A B) (g : Hom B D) (h : Hom D E) :
    comp (comp f g) h = comp f (comp g h) := by
  funext n m α
  have e1 : ∀ p : Factorisation α, fiberOver (homMk (comp f g) p.ι ≫ homMk h p.π) p.ι_π =
      ∑ r : Factorisation p.ι, fiberOver ((homMk f r.ι ≫ homMk g r.π) ≫ homMk h p.π)
        (by simp only [Category.assoc, comp_base, Factorisation.ι_π_assoc, p.ι_π]) := fun p =>
    (fiberOver_sum_comp (X := A.gr n) (Y := D.gr p.mid) Finset.univ p.ι _ (homMk h p.π)
      p.ι_π).trans (Finset.sum_congr rfl fun r _ => fiberOver_congr
        (congrArg (· ≫ homMk h p.π) (mk_fiberOver (homMk f r.ι ≫ homMk g r.π) r.ι_π)) _ _)
  have e2 : ∀ q : Factorisation α, fiberOver (homMk f q.ι ≫ homMk (comp g h) q.π) q.ι_π =
      ∑ s : Factorisation q.π, fiberOver (homMk f q.ι ≫ homMk g s.ι ≫ homMk h s.π)
        (by simp only [comp_base, Factorisation.ι_π, q.ι_π]) := fun q =>
    (fiberOver_comp_sum (Z := E.gr m) Finset.univ (homMk f q.ι) q.π _ q.ι_π).trans
      (Finset.sum_congr rfl fun s _ => fiberOver_congr
        (congrArg (homMk f q.ι ≫ ·) (mk_fiberOver (homMk g s.ι ≫ homMk h s.π) s.ι_π)) _ _)
  change ∑ p : Factorisation α, fiberOver (homMk (comp f g) p.ι ≫ homMk h p.π) p.ι_π =
    ∑ q : Factorisation α, fiberOver (homMk f q.ι ≫ homMk (comp g h) q.π) q.ι_π
  simp only [e1, e2]
  exact (Fintype.sum_sigma (fun x : Σ p : Factorisation α, Factorisation p.ι =>
      fiberOver ((homMk f x.2.ι ≫ homMk g x.2.π) ≫ homMk h x.1.π)
        (by simp only [Category.assoc, comp_base, Factorisation.ι_π_assoc, x.1.ι_π]))).symm.trans
    ((Fintype.sum_equiv (factorisationAssoc α) _
      (fun y : Σ q : Factorisation α, Factorisation q.π =>
        fiberOver (homMk f y.1.ι ≫ homMk g y.2.ι ≫ homMk h y.2.π)
          (by simp only [comp_base, Factorisation.ι_π, y.1.ι_π]))
      fun _ => fiberOver_congr (Category.assoc _ _ _) _ _).trans (Fintype.sum_sigma _))

omit [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.preadditive`: the fibre of a composite is additive in the fibre
of the first factor.
See more: none (definition obligation of `Grothendieck.HotPlus.preadditive`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_add_comp {X Y Z : Grothendieck F} (β : X.base ⟶ Y.base)
    (x y : (F.map β).toFunctor.obj X.fiber ⟶ Y.fiber) (w : Y ⟶ Z)
    {α : X.base ⟶ Z.base} (h : β ≫ w.base = α) :
    fiberOver ((⟨β, x + y⟩ : X ⟶ Y) ≫ w) h =
      fiberOver ((⟨β, x⟩ : X ⟶ Y) ≫ w) h + fiberOver ((⟨β, y⟩ : X ⟶ Y) ≫ w) h := by
  simp only [fiberOver, comp_base, comp_fiber, Functor.map_add, Preadditive.add_comp,
    Preadditive.comp_add]

omit [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] in
/-- Serves `Grothendieck.HotPlus.preadditive`: the fibre of a composite is additive in the fibre
of the second factor.
See more: none (definition obligation of `Grothendieck.HotPlus.preadditive`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_comp_add {X Y Z : Grothendieck F} (u : X ⟶ Y) (β : Y.base ⟶ Z.base)
    (x y : (F.map β).toFunctor.obj Y.fiber ⟶ Z.fiber)
    {α : X.base ⟶ Z.base} (h : u.base ≫ β = α) :
    fiberOver (u ≫ (⟨β, x + y⟩ : Y ⟶ Z)) h =
      fiberOver (u ≫ (⟨β, x⟩ : Y ⟶ Z)) h + fiberOver (u ≫ (⟨β, y⟩ : Y ⟶ Z)) h := by
  simp only [fiberOver, comp_base, comp_fiber, Preadditive.comp_add]

/-- `hot⁺(M·)` is a category, with composition `HotPlus.comp` and identities `HotPlus.id`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable instance category : Category (HotPlus F) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := id_comp'
  comp_id := comp_id'
  assoc := assoc'

/-- `hot⁺(M·)` is a preadditive category: morphisms are added componentwise. (BD call it additive;
the finite biproducts this also needs are not provided as an instance here.)
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable instance preadditive : Preadditive (HotPlus F) where
  homGroup A B := inferInstanceAs (AddCommGroup (Hom A B))
  add_comp A B D f f' g := by
    funext n m α
    exact (Finset.sum_congr rfl fun p _ => fiberOver_add_comp (X := A.gr n) (Y := B.gr p.mid)
      p.ι _ _ (homMk g p.π) p.ι_π).trans Finset.sum_add_distrib
  comp_add A B D f g g' := by
    funext n m α
    exact (Finset.sum_congr rfl fun p _ => fiberOver_comp_add (Z := D.gr m)
      (homMk f p.ι) p.π _ _ p.ι_π).trans Finset.sum_add_distrib

end HotPlus

end CategoryTheory.Grothendieck

namespace CategoryTheory.Cat

variable {C : Type u} [Category.{v} C] (F : C ⥤ Cat.{v₂, u₂})

/-- Serves `Grothendieck.HotMinus`: the fibres `F(c)ᵒᵖ` of the pointwise-opposite family
`M°· = F ⋙ Cat.opFunctor` are preadditive when those of `F` are.
See more: none (definition obligation of `Grothendieck.HotMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
instance opFunctor_obj_preadditive (c : C) [Preadditive (F.obj c)] :
    Preadditive ((F ⋙ Cat.opFunctor).obj c) :=
  inferInstanceAs (Preadditive (F.obj c)ᵒᵖ)

/-- Serves `Grothendieck.HotMinus`: the transition functors of `M°· = F ⋙ Cat.opFunctor` are
additive when those of `F` are.
See more: none (definition obligation of `Grothendieck.HotMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
instance opFunctor_map_additive [∀ c, Preadditive (F.obj c)] {a b : C} (f : a ⟶ b)
    [(F.map f).toFunctor.Additive] : ((F ⋙ Cat.opFunctor).map f).toFunctor.Additive :=
  inferInstanceAs (F.map f).toFunctor.op.Additive

end CategoryTheory.Cat

namespace CategoryTheory.Grothendieck

variable {C : Type u} [Category.{v} C] (F : C ⥤ Cat.{v₂, u₂})

/-- The category `hot⁻(M·) := (hot⁺(M°·))°`, with `M°· = F ⋙ Cat.opFunctor` the family of
opposite fibres.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev HotMinus : Type _ := (HotPlus (F ⋙ Cat.opFunctor))ᵒᵖ

namespace LaxSection

variable {F}

/-- Serves `Grothendieck.tPlus`: the value of a lax section at `c`, moved to lie over `c`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev ev (s : LaxSection F) (c : C) : Grothendieck F :=
  ⟨c, (F.map (eqToHom (obj_base s c))).toFunctor.obj (s.1.obj c).fiber⟩

/-- Serves `Grothendieck.tPlus`: `ev s c` is isomorphic to the value of `s` at `c`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def evIso (s : LaxSection F) (c : C) : ev s c ≅ s.1.obj c :=
  transportIso (s.1.obj c) (eqToIso (obj_base s c))

/-- Serves `Grothendieck.tPlus`: the structure map `f* : f·M_a → M_b` of a lax section, as a
morphism of `∫ F` lying over `f`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def str (s : LaxSection F) {a b : C} (f : a ⟶ b) : ev s a ⟶ ev s b :=
  (evIso s a).hom ≫ s.1.map f ≫ (evIso s b).inv

/-- Serves `Grothendieck.tPlus`: the component at `c` of a morphism of lax sections, as a
morphism of `∫ F` lying over `𝟙 c`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def evHom {s t : LaxSection F} (φ : s ⟶ t) (c : C) : ev s c ⟶ ev t c :=
  (evIso s c).hom ≫ homOfFiberFamily (fiberFamily φ) c ≫ (evIso t c).inv

/-- Serves `Grothendieck.tPlus`: a conjugate of `f` by `eqToHom`s is `f`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma eqToHom_conj {a b X Y : C} (f : a ⟶ b) (p : a = X) (q : X = a) (r : b = Y)
    (s : Y = b) : eqToHom p ≫ (eqToHom q ≫ f ≫ eqToHom r) ≫ eqToHom s = f := by
  subst p r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Serves `Grothendieck.tPlus`: a composite of `eqToHom`s from `c` to `c` is the identity.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma eqToHom_three {c X Y : C} (p : c = X) (q : X = Y) (r : Y = c) :
    eqToHom p ≫ eqToHom q ≫ eqToHom r = 𝟙 c := by
  subst p q
  simp only [eqToHom_refl, Category.id_comp]

/-- Serves `Grothendieck.tPlus`: `str s f` lies over `f`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma str_base (s : LaxSection F) {a b : C} (f : a ⟶ b) : (str s f).base = f := by
  simp only [str, evIso, comp_base, map_base, transportIso_hom_base, transportIso_inv_base,
    eqToIso.inv, eqToIso.hom]
  exact eqToHom_conj f _ _ _ _

/-- Serves `Grothendieck.tPlus`: `evHom φ c` lies over `𝟙 c`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma evHom_base {s t : LaxSection F} (φ : s ⟶ t) (c : C) : (evHom φ c).base = 𝟙 c := by
  simp only [evHom, evIso, comp_base, baseHom, transportIso_hom_base, transportIso_inv_base,
    eqToIso.inv, eqToIso.hom]
  exact eqToHom_three _ _ _

/-- Serves `Grothendieck.tPlus`: `evHom` in terms of the components of `φ`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma evHom_eq {s t : LaxSection F} (φ : s ⟶ t) (c : C) :
    evHom φ c = (evIso s c).hom ≫ φ.1.app c ≫ (evIso t c).inv := by
  rw [evHom, homOfFiberFamily_fiberFamily]

/-- Serves `Grothendieck.tPlus`: `str` preserves identities.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma str_id (s : LaxSection F) (c : C) : str s (𝟙 c) = 𝟙 _ := by
  simp only [str, Functor.whiskeringRight_obj_obj, Functor.map_id, Category.id_comp, Iso.hom_inv_id]

/-- Serves `Grothendieck.tPlus`: `str` preserves composition.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma str_comp (s : LaxSection F) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    str s (f ≫ g) = str s f ≫ str s g := by
  simp only [str, Functor.whiskeringRight_obj_obj, Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_assoc]

/-- Serves `Grothendieck.tPlus`: naturality of `evHom` with respect to the structure maps.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma str_comp_evHom {s t : LaxSection F} (φ : s ⟶ t) {a b : C} (f : a ⟶ b) :
    str s f ≫ evHom φ b = evHom φ a ≫ str t f := by
  simp only [str, evHom_eq, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (s.1.map f), φ.1.naturality f]
  simp only [Category.assoc]

/-- Serves `Grothendieck.tPlus`: `evHom` preserves composition.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma evHom_comp {s t u : LaxSection F} (φ : s ⟶ t) (ψ : t ⟶ u) (c : C) :
    evHom (φ ≫ ψ) c = evHom φ c ≫ evHom ψ c := by
  simp only [evHom_eq]
  show _ ≫ (φ.1.app c ≫ ψ.1.app c) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Serves `Grothendieck.tPlus`: `evHom` preserves identities.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma evHom_id (s : LaxSection F) (c : C) : evHom (𝟙 s) c = 𝟙 _ := by
  simp only [evHom_eq]
  show _ ≫ 𝟙 _ ≫ _ = _
  simp only [Category.id_comp, Iso.hom_inv_id]

variable [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]

/-- Serves `Grothendieck.tPlus`: the fibre of `u ≫ evHom φ c` is additive in `φ`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma fiberOver_comp_evHom_add {X : Grothendieck F} {s t : LaxSection F} {c : C}
    (u : X ⟶ ev s c) (φ ψ : s ⟶ t) {α : X.base ⟶ c} (h : u.base = α) :
    HotPlus.fiberOver (α := α) (u ≫ evHom (φ + ψ) c) (by simp only [comp_base, h, evHom_base,
        Category.comp_id]) =
      HotPlus.fiberOver (α := α) (u ≫ evHom φ c) (by simp only [comp_base, h, evHom_base,
          Category.comp_id]) +
        HotPlus.fiberOver (α := α) (u ≫ evHom ψ c) (by simp only [comp_base, h, evHom_base,
            Category.comp_id]) := by
  have hadd : fiberFamily (φ + ψ) c = fiberFamily φ c + fiberFamily ψ c :=
    congrFun (fiberFamily_add φ ψ) c
  simp only [HotPlus.fiberOver, evHom, comp_fiber, comp_base, hadd, Functor.map_add,
    Preadditive.add_comp, Preadditive.comp_add]

/-- Serves `Grothendieck.tPlus`: `φ ↦ fibre of u ≫ evHom φ c`, as an additive map.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def fiberOverEvHom {X : Grothendieck F} {s t : LaxSection F} {c : C} (u : X ⟶ ev s c)
    {α : X.base ⟶ c} (h : u.base = α) :
    (s ⟶ t) →+ ((F.map α).toFunctor.obj X.fiber ⟶ (ev t c).fiber) :=
  AddMonoidHom.mk' (fun φ => HotPlus.fiberOver (α := α) (u ≫ evHom φ c) (by simp only [comp_base,
      h, evHom_base, Category.comp_id]))
    (fun φ ψ => fiberOver_comp_evHom_add u φ ψ h)

/-- Serves `Grothendieck.tPlus`: the value of `fiberOverEvHom`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma fiberOverEvHom_apply {X : Grothendieck F} {s t : LaxSection F} {c : C}
    (u : X ⟶ ev s c) {α : X.base ⟶ c} (h : u.base = α) (φ : s ⟶ t) :
    fiberOverEvHom u h φ =
      HotPlus.fiberOver (α := α) (u ≫ evHom φ c) (by simp only [comp_base, h, evHom_base,
          Category.comp_id]) := rfl

end LaxSection

namespace HotPlus

variable {F}
variable [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)]

/-- Serves `Grothendieck.tPlus`: the object `(S x)(x)` of `hot⁺` given by a family of lax
sections `S x`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev ofSections (S : C → LaxSection F) : HotPlus F := ⟨fun x => (LaxSection.ev (S x) x).fiber⟩

/-- Serves `Grothendieck.tPlus`: the morphism of `hot⁺` whose `α`-component is
`Φ α ∘ α* : α·(S x)(x) → (T y)(y)`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def homOfSections {S T : C → LaxSection F} (Φ : ∀ ⦃x y : C⦄ (_ : x ⟶ y), S x ⟶ T y) :
    ofSections S ⟶ ofSections T := fun x _ α =>
  LaxSection.fiberOverEvHom (LaxSection.str (S x) α) (LaxSection.str_base _ α) (Φ α)

/-- Serves `Grothendieck.tPlus`: composition of morphisms given by families of lax sections.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma homOfSections_comp {S T U : C → LaxSection F}
    (Φ : ∀ ⦃x y : C⦄ (_ : x ⟶ y), S x ⟶ T y) (Ψ : ∀ ⦃x y : C⦄ (_ : x ⟶ y), T x ⟶ U y) :
    homOfSections Φ ≫ homOfSections Ψ =
      homOfSections (fun _ _ α => ∑ p : Factorisation α, Φ p.ι ≫ Ψ p.π) := by
  funext x y α
  change ∑ p : Factorisation α, fiberOver (homMk (homOfSections Φ) p.ι ≫
    homMk (homOfSections Ψ) p.π) p.ι_π = LaxSection.fiberOverEvHom (LaxSection.str (S x) α)
      (LaxSection.str_base _ α) (∑ p : Factorisation α, Φ p.ι ≫ Ψ p.π)
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : homMk (homOfSections Φ) p.ι ≫ homMk (homOfSections Ψ) p.π =
      LaxSection.str (S x) α ≫ LaxSection.evHom (Φ p.ι ≫ Ψ p.π) y := by
    have h1 : homMk (homOfSections Φ) p.ι =
        LaxSection.str (S x) p.ι ≫ LaxSection.evHom (Φ p.ι) p.mid :=
      mk_fiberOver _ (by simp only [comp_base, LaxSection.str_base, LaxSection.evHom_base,
          Category.comp_id])
    have h2 : homMk (homOfSections Ψ) p.π =
        LaxSection.str (T p.mid) p.π ≫ LaxSection.evHom (Ψ p.π) y :=
      mk_fiberOver _ (by simp only [comp_base, LaxSection.str_base, LaxSection.evHom_base,
          Category.comp_id])
    rw [h1, h2]
    have e : LaxSection.str (S x) α = LaxSection.str (S x) p.ι ≫ LaxSection.str (S x) p.π := by
      rw [← LaxSection.str_comp, p.ι_π]
    have n := LaxSection.str_comp_evHom (Φ p.ι) p.π
    rw [e, LaxSection.evHom_comp]
    simp only [Category.assoc, reassoc_of% n]
  rw [LaxSection.fiberOverEvHom_apply]
  exact fiberOver_congr e _ _

/-- Serves `Grothendieck.tPlus`: the zero family gives the zero morphism.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma homOfSections_zero {S T : C → LaxSection F} :
    homOfSections (fun x y (_ : x ⟶ y) => (0 : S x ⟶ T y)) = 0 := by
  funext x y α
  exact map_zero _

end HotPlus

/-- Serves `Grothendieck.tPlus`: the face maps of `SimplexCategory` are monomorphisms.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma mono_δ {n : ℕ} (i : Fin (n + 2)) : Mono (SimplexCategory.δ i) :=
  SimplexCategory.mono_iff_injective.2 (Fin.succAbove_right_injective (p := i))

/-- Serves `Grothendieck.tPlus`: the `i`-th face `⦋n⦌ₛ ⟶ ⦋n+1⦌ₛ`, the embedding missing `i`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def _root_.SemiSimplexCategory.face {n : ℕ} (i : Fin (n + 2)) : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i) (mono_δ i)

/-- Serves `Grothendieck.tPlus`: the sign `(-1)^(Σ of the points missed by β)`; for the `i`-th
face this is `(-1)^i`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def _root_.SemiSimplexCategory.homFaceSign {x y : SemiSimplexCategory} (β : x ⟶ y) : ℤ :=
  (-1) ^ (∑ i : Fin (y.len + 1), (i : ℕ) -
    ∑ j : Fin (x.len + 1), (SemiSimplexCategory.homEquiv β j : ℕ))

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: the sign of the `i`-th face is `(-1)^i`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma faceSign_face {n : ℕ} (i : Fin (n + 2)) : homFaceSign (face i) = (-1) ^ (i : ℕ) := by
  have h : ∀ j, (homEquiv (face i) j : ℕ) = (i.succAbove j : ℕ) := fun j => by
    simp only [face, homOfMono, toSimplexCategory_obj, SimplexCategory.δ, SimplexCategory.mkHom,
        SimplexCategory.Hom.toOrderHom_mk, Equiv.apply_symm_apply, OrderEmbedding.coe_ofStrictMono]
    rfl
  simp only [homFaceSign, h]
  rw [Fin.sum_univ_succAbove (fun k : Fin (n + 2) => (k : ℕ)) i]
  simp only [Int.reduceNeg, add_tsub_cancel_right]

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: the image of the `i`-th face in `SimplexCategory` is `δ i`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma toSimplexCategory_map_face {n : ℕ} (i : Fin (n + 2)) :
    toSimplexCategory.map (face i) = SimplexCategory.δ i :=
  @toSimplexCategory_map_homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i) (mono_δ i)

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: an endomorphism of `SemiSimplexCategory` is the identity.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma semiSimplex_endo_eq_id {x : SemiSimplexCategory} (f : x ⟶ x) : f = 𝟙 x :=
  toSimplexCategory.map_injective (by
    rw [SimplexCategory.eq_id_of_mono (toSimplexCategory.map f), Functor.map_id])

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: every morphism `⦋n⦌ₛ ⟶ ⦋n+1⦌ₛ` is a face.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma exists_eq_face {n : ℕ} (f : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ) : ∃ i, f = face i := by
  have : Mono (toSimplexCategory.map f) := inferInstance
  obtain ⟨i, hi⟩ := @SimplexCategory.eq_δ_of_mono n (toSimplexCategory.map f) this
  exact ⟨i, toSimplexCategory.map_injective (hi.trans (toSimplexCategory_map_face i).symm)⟩

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: the faces are pairwise distinct.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma face_injective {n : ℕ} : Function.Injective (face (n := n)) := fun i j h =>
  SimplexCategory.δ_injective (by
    have := congrArg toSimplexCategory.map h
    rwa [toSimplexCategory_map_face, toSimplexCategory_map_face] at this)

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: the first simplicial identity for faces.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma face_comp_face {n : ℕ} {i j : Fin (n + 2)} (H : i ≤ j) :
    face i ≫ face j.succ = face j ≫ face i.castSucc :=
  toSimplexCategory.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, toSimplexCategory_map_face,
      toSimplexCategory_map_face, toSimplexCategory_map_face, toSimplexCategory_map_face]
    exact SimplexCategory.δ_comp_δ H)

open SemiSimplexCategory Classical in
/-- Serves `Grothendieck.tPlus`: the signed count of the factorisations of `α : ⦋n⦌ₛ ⟶ ⦋n+2⦌ₛ`
into two faces vanishes.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma sum_pairs_face {n : ℕ} (α : ⦋n⦌ₛ ⟶ ⦋n + 2⦌ₛ) :
    ∑ ij : Fin (n + 2) × Fin (n + 3),
      (if face ij.1 ≫ face ij.2 = α then (-1 : ℤ) ^ ((ij.1 : ℕ) + ij.2) else 0) = 0 := by
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa only [Fin.succ_inj, φ] using congr_arg _root_.Prod.snd h,
      by simpa only [Fin.castSucc_castLT, φ] using
        congr_arg Fin.castSucc (congr_arg _root_.Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa only [S, Finset.mem_filter, Finset.mem_univ, Fin.val_castSucc, Fin.val_pred,
        true_and] using Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    have hji : Fin.castLT j (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt i)) ≤ i :=
      by simpa only [S, Fin.le_iff_val_le_val, Fin.val_castLT, Finset.mem_filter, Finset.mem_univ,
        true_and] using hij
    simp only [φ]
    rw [face_comp_face hji, Fin.castSucc_castLT]
    split_ifs
    · simp only [Fin.val_succ, Fin.val_castLT, pow_add, pow_one]
      ring
    · simp only [neg_zero]

open SemiSimplexCategory Classical in
/-- Serves `Grothendieck.tPlus`: the signed count of the factorisations of an arrow `α` of length
two through an object of the middle length vanishes.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma sum_factorisation_face_face {x y : SemiSimplexCategory} (α : x ⟶ y)
    (h : y.len = x.len + 2) :
    ∑ p : Factorisation α,
      (if p.mid.len = x.len + 1 then homFaceSign p.ι * homFaceSign p.π else 0) = 0 := by
  obtain ⟨n⟩ := x
  obtain ⟨m⟩ := y
  dsimp only at h
  subst h
  refine Eq.trans ?_ (sum_pairs_face α)
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ h₂ => ⟨⦋n + 1⦌ₛ, face ij.1, face ij.2, by
      by_contra hc
      exact h₂ (if_neg hc)⟩) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ij _ _ ij' _ _ hij
    obtain ⟨-, h1, h2⟩ := Factorisation.mk.inj hij
    exact Prod.ext (face_injective (eq_of_heq h1)) (face_injective (eq_of_heq h2))
  · rintro ⟨⟨k⟩, ι, π, hp⟩ - hne
    have hk : k = n + 1 := by
      by_contra hk
      exact hne (if_neg hk)
    subst hk
    obtain ⟨i, rfl⟩ := exists_eq_face ι
    obtain ⟨j, rfl⟩ := exists_eq_face π
    refine ⟨(i, j), Finset.mem_univ _, ?_, rfl⟩
    simp only [hp, ↓reduceIte, Int.reduceNeg, ne_eq, pow_eq_zero_iff', neg_eq_zero, one_ne_zero,
        Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, not_and, false_and, not_false_eq_true]
  · rintro ⟨i, j⟩ - h₂
    have hc : face i ≫ face j = α := by
      by_contra hc
      exact h₂ (if_neg hc)
    simp only [hc, if_true, faceSign_face, pow_add]

/-- Serves `Grothendieck.tPlus`: among the factorisations of `α : x ⟶ y`, only `(𝟙 x, α)` has its
middle object of the length of `x`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma sum_factorisation_mid_src {x y : SemiSimplexCategory} (α : x ⟶ y)
    (G : ∀ k : SemiSimplexCategory, (k ⟶ y) → ℤ) :
    ∑ p : Factorisation α, (if p.mid.len = x.len then G p.mid p.π else 0) = G x α := by
  rw [Finset.sum_eq_single ⟨x, 𝟙 x, α, Category.id_comp α⟩]
  · simp only [↓reduceIte]
  · rintro ⟨k, ι, π, hp⟩ - hne
    split_ifs with hk
    · exfalso
      obtain rfl : k = x := SemiSimplexCategory.ext hk
      obtain rfl := semiSimplex_endo_eq_id ι
      rw [Category.id_comp] at hp
      subst hp
      exact hne rfl
    · rfl
  · simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, IsEmpty.forall_iff]

/-- Serves `Grothendieck.tPlus`: among the factorisations of `α : x ⟶ y`, only `(α, 𝟙 y)` has its
middle object of the length of `y`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma sum_factorisation_mid_tgt {x y : SemiSimplexCategory} (α : x ⟶ y)
    (H : ∀ k : SemiSimplexCategory, (x ⟶ k) → ℤ) :
    ∑ p : Factorisation α, (if p.mid.len = y.len then H p.mid p.ι else 0) = H y α := by
  rw [Finset.sum_eq_single ⟨y, α, 𝟙 y, Category.comp_id α⟩]
  · simp only [↓reduceIte]
  · rintro ⟨k, ι, π, hp⟩ - hne
    split_ifs with hk
    · exfalso
      obtain rfl : k = y := SemiSimplexCategory.ext hk
      obtain rfl := semiSimplex_endo_eq_id π
      rw [Category.comp_id] at hp
      subst hp
      exact hne rfl
    · rfl
  · simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, IsEmpty.forall_iff]

section Complexes

variable {V : Type*} [Category V] [Preadditive V]

/-- Serves `Grothendieck.tPlus`: the identification `K^p = K^q` when `p = q`, and zero otherwise.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def xOfEq (K : CochainComplex V ℤ) (p q : ℤ) : K.X p ⟶ K.X q :=
  if h : p = q then (K.XIsoOfEq h).hom else 0

/-- Serves `Grothendieck.tPlus`: `xOfEq` after a differential.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma d_comp_xOfEq (K : CochainComplex V ℤ) (p q r : ℤ) :
    K.d p q ≫ xOfEq K q r = (if q = r then (1 : ℤ) else 0) • K.d p r := by
  by_cases h : q = r
  · subst h; simp only [xOfEq, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      Category.comp_id, ↓reduceIte, one_smul]
  · simp only [xOfEq, h, ↓reduceDIte, comp_zero, ↓reduceIte, zero_smul]

/-- Serves `Grothendieck.tPlus`: `xOfEq` before a differential.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma xOfEq_comp_d (K : CochainComplex V ℤ) (p q r : ℤ) :
    xOfEq K p q ≫ K.d q r = (if p = q then (1 : ℤ) else 0) • K.d p r := by
  by_cases h : p = q
  · subst h; simp only [xOfEq, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      Category.id_comp, ↓reduceIte, one_smul]
  · simp only [xOfEq, h, ↓reduceDIte, zero_comp, ↓reduceIte, zero_smul]

/-- Serves `Grothendieck.tPlus`: composition of two `xOfEq`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma xOfEq_comp_xOfEq (K : CochainComplex V ℤ) (p q r : ℤ) :
    xOfEq K p q ≫ xOfEq K q r = (if p = q then (1 : ℤ) else 0) • xOfEq K p r := by
  by_cases h : p = q
  · subst h; by_cases h' : p = r
    · subst h'; simp only [xOfEq, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
        Category.comp_id, ↓reduceIte, one_smul]
    · simp only [xOfEq, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, h', comp_zero,
        ↓reduceIte, smul_zero]
  · simp only [xOfEq, h, ↓reduceDIte, zero_comp, ↓reduceIte, smul_dite, zero_smul, smul_zero,
      dite_eq_ite, ite_self]

/-- Serves `Grothendieck.tPlus`: `xOfEq` commutes with morphisms of complexes.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma xOfEq_comp_f {K L : CochainComplex V ℤ} (l : K ⟶ L) (p q : ℤ) :
    xOfEq K p q ≫ l.f q = l.f p ≫ xOfEq L p q := by
  by_cases h : p = q
  · subst h; simp only [xOfEq, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      Category.id_comp, Category.comp_id]
  · simp only [xOfEq, h, ↓reduceDIte, zero_comp, comp_zero]

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: the `α`-component `(-1)^x d + sign(α) · id` (the second term
non-zero only at faces) of the differential of `t⁺K` in degree `a`, as a map `K^{a-x} → K^{a+1-y}`.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def tPlusDiff (K : CochainComplex V ℤ) (a : ℤ) {x y : SemiSimplexCategory} (α : x ⟶ y) :
    K.X (a - x.len) ⟶ K.X (a + 1 - y.len) :=
  ((-1 : ℤ) ^ x.len) • K.d _ _ + homFaceSign α • xOfEq K _ _

/-- Serves `Grothendieck.tPlus`: the `α`-component of `t⁺(l)` in degree `a`, `l` at identity
arrows and zero elsewhere.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def tPlusMap {K L : CochainComplex V ℤ} (l : K ⟶ L) (a : ℤ) {x y : SemiSimplexCategory}
    (_ : x ⟶ y) : K.X (a - x.len) ⟶ L.X (a - y.len) :=
  l.f _ ≫ xOfEq L _ _

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: `d ∘ d = 0` for `t⁺K`, componentwise.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma sum_tPlusDiff_comp (K : CochainComplex V ℤ) (a : ℤ) {x y : SemiSimplexCategory}
    (α : x ⟶ y) :
    ∑ p : Factorisation α, tPlusDiff K a p.ι ≫ tPlusDiff K (a + 1) p.π = 0 := by
  have hp : ∀ p : Factorisation α, tPlusDiff K a p.ι ≫ tPlusDiff K (a + 1) p.π =
      ((-1 : ℤ) ^ x.len * homFaceSign p.π *
          (if a + 1 - (p.mid.len : ℤ) = a + 1 + 1 - y.len then 1 else 0) +
        homFaceSign p.ι * (-1) ^ p.mid.len *
          (if a - (x.len : ℤ) = a + 1 - p.mid.len then 1 else 0)) •
        K.d (a - x.len) (a + 1 + 1 - y.len) +
      (homFaceSign p.ι * homFaceSign p.π * (if a - (x.len : ℤ) = a + 1 - p.mid.len then 1 else 0)) •
        xOfEq K (a - x.len) (a + 1 + 1 - y.len) := fun p => by
    simp only [tPlusDiff, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, HomologicalComplex.d_comp_d, smul_zero, d_comp_xOfEq, xOfEq_comp_d,
      xOfEq_comp_xOfEq, smul_smul, zero_add, add_smul]
    module
  rw [Finset.sum_congr rfl fun p _ => hp p, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← Finset.sum_smul]
  have A := sum_factorisation_mid_src α (fun _ π => homFaceSign π)
  have B := sum_factorisation_mid_tgt α (fun k ι => homFaceSign ι * (-1) ^ k.len)
  have C := sum_factorisation_mid_src α (fun _ _ => 1)
  by_cases h1 : y.len = x.len + 1
  · have hX : xOfEq K (a - x.len) (a + 1 + 1 - y.len) = 0 := dif_neg (by omega)
    have hc : ∑ p : Factorisation α, ((-1 : ℤ) ^ x.len * homFaceSign p.π *
          (if a + 1 - (p.mid.len : ℤ) = a + 1 + 1 - y.len then 1 else 0) +
        homFaceSign p.ι * (-1) ^ p.mid.len *
          (if a - (x.len : ℤ) = a + 1 - p.mid.len then 1 else 0)) =
        (-1) ^ x.len * ∑ p : Factorisation α,
          (if p.mid.len = x.len then homFaceSign p.π else 0) +
        ∑ p : Factorisation α, (if p.mid.len = y.len then homFaceSign p.ι * (-1) ^ p.mid.len
          else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> omega
    have h0 : (-1 : ℤ) ^ x.len * homFaceSign α + homFaceSign α * (-1) ^ (x.len + 1) = 0 := by ring
    rw [hX, smul_zero, add_zero, hc, A, B, h1, h0, zero_smul]
  · have hD : K.d (a - x.len) (a + 1 + 1 - y.len) = 0 :=
      K.shape _ _ (by simp only [ComplexShape.up_Rel]; omega)
    rw [hD, smul_zero, zero_add]
    by_cases h2 : y.len = x.len + 2
    · have hc : ∑ p : Factorisation α, homFaceSign p.ι * homFaceSign p.π *
          (if a - (x.len : ℤ) = a + 1 - p.mid.len then 1 else 0) =
          ∑ p : Factorisation α,
            (if p.mid.len = x.len + 1 then homFaceSign p.ι * homFaceSign p.π else 0) :=
        Finset.sum_congr rfl fun p _ => by split_ifs <;> omega
      rw [hc, sum_factorisation_face_face α h2, zero_smul]
    · have hX : xOfEq K (a - x.len) (a + 1 + 1 - y.len) = 0 := dif_neg (by omega)
      rw [hX, smul_zero]

open SemiSimplexCategory in
/-- Serves `Grothendieck.tPlus`: `t⁺(l)` commutes with the differentials, componentwise.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma sum_tPlusMap_comp {K L : CochainComplex V ℤ} (l : K ⟶ L) (a : ℤ)
    {x y : SemiSimplexCategory} (α : x ⟶ y) :
    ∑ p : Factorisation α, tPlusMap l a p.ι ≫ tPlusDiff L a p.π =
      ∑ p : Factorisation α, tPlusDiff K a p.ι ≫ tPlusMap l (a + 1) p.π := by
  have hl : ∀ p : Factorisation α, tPlusMap l a p.ι ≫ tPlusDiff L a p.π =
      ((if a - (x.len : ℤ) = a - p.mid.len then (-1 : ℤ) ^ p.mid.len else 0)) •
        (l.f (a - x.len) ≫ L.d (a - x.len) (a + 1 - y.len)) +
      ((if a - (x.len : ℤ) = a - p.mid.len then homFaceSign p.π else 0)) •
        (l.f (a - x.len) ≫ xOfEq L (a - x.len) (a + 1 - y.len)) := fun p => by
    simp only [tPlusMap, tPlusDiff, Preadditive.comp_add, Linear.comp_smul, Category.assoc]
    rw [xOfEq_comp_d, xOfEq_comp_xOfEq]
    split_ifs <;> simp only [Int.reduceNeg, one_smul, zero_smul, comp_zero, smul_zero, add_zero,
        HomologicalComplex.Hom.comm]
  have hr : ∀ p : Factorisation α, tPlusDiff K a p.ι ≫ tPlusMap l (a + 1) p.π =
      ((if a + 1 - (p.mid.len : ℤ) = a + 1 - y.len then (-1 : ℤ) ^ x.len else 0)) •
        (l.f (a - x.len) ≫ L.d (a - x.len) (a + 1 - y.len)) +
      ((if a - (x.len : ℤ) = a + 1 - p.mid.len then homFaceSign p.ι else 0)) •
        (l.f (a - x.len) ≫ xOfEq L (a - x.len) (a + 1 - y.len)) := fun p => by
    simp only [tPlusMap, tPlusDiff, Preadditive.add_comp, Linear.smul_comp]
    rw [← Category.assoc (K.d _ _), ← l.comm, ← Category.assoc (xOfEq K _ _), xOfEq_comp_f,
      Category.assoc, Category.assoc, d_comp_xOfEq, xOfEq_comp_xOfEq]
    split_ifs <;> simp only [Int.reduceNeg, one_smul, zero_smul, comp_zero, smul_zero, add_zero,
        zero_add, HomologicalComplex.Hom.comm]
  rw [Finset.sum_congr rfl fun p _ => hl p, Finset.sum_congr rfl fun p _ => hr p,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    ← Finset.sum_smul, ← Finset.sum_smul]
  have A := sum_factorisation_mid_src α (fun _ π => homFaceSign π)
  have A' := sum_factorisation_mid_src α (fun k _ => (-1 : ℤ) ^ k.len)
  have B := sum_factorisation_mid_tgt α (fun _ ι => homFaceSign ι)
  have B' := sum_factorisation_mid_tgt α (fun _ _ => (-1 : ℤ) ^ x.len)
  have s1 : ∑ p : Factorisation α,
      (if a - (x.len : ℤ) = a - p.mid.len then (-1 : ℤ) ^ p.mid.len else 0) = (-1) ^ x.len := by
    refine Eq.trans ?_ A'
    exact Finset.sum_congr rfl fun p _ => if_congr (by omega) rfl rfl
  have s2 : ∑ p : Factorisation α,
      (if a + 1 - (p.mid.len : ℤ) = a + 1 - y.len then (-1 : ℤ) ^ x.len else 0) =
        (-1) ^ x.len := by
    refine Eq.trans ?_ B'
    exact Finset.sum_congr rfl fun p _ => if_congr (by omega) rfl rfl
  rw [s1, s2]
  congr 1
  by_cases h1 : y.len = x.len + 1
  · have s3 : ∑ p : Factorisation α,
        (if a - (x.len : ℤ) = a - p.mid.len then homFaceSign p.π else 0) = homFaceSign α := by
      refine Eq.trans ?_ A
      exact Finset.sum_congr rfl fun p _ => if_congr (by omega) rfl rfl
    have s4 : ∑ p : Factorisation α,
        (if a - (x.len : ℤ) = a + 1 - p.mid.len then homFaceSign p.ι else 0) = homFaceSign α := by
      refine Eq.trans ?_ B
      exact Finset.sum_congr rfl fun p _ => if_congr (by omega) rfl rfl
    rw [s3, s4]
  · have hX : xOfEq L (a - x.len) (a + 1 - y.len) = 0 := dif_neg (by omega)
    rw [hX, comp_zero, smul_zero, smul_zero]

/-- Serves `Grothendieck.tPlus`: `t⁺` preserves composition, componentwise.
See more: none (definition obligation of `Grothendieck.tPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
private lemma sum_tPlusMap_comp_tPlusMap {K L P : CochainComplex V ℤ} (l : K ⟶ L) (l' : L ⟶ P)
    (a : ℤ) {x y : SemiSimplexCategory} (α : x ⟶ y) :
    ∑ p : Factorisation α, tPlusMap l a p.ι ≫ tPlusMap l' a p.π = tPlusMap (l ≫ l') a α := by
  have h : ∀ p : Factorisation α, tPlusMap l a p.ι ≫ tPlusMap l' a p.π =
      (if p.mid.len = x.len then (1 : ℤ) else 0) • tPlusMap (l ≫ l') a α := fun p => by
    simp only [tPlusMap, Category.assoc, HomologicalComplex.comp_f]
    rw [← Category.assoc (xOfEq L _ _), xOfEq_comp_f, Category.assoc, xOfEq_comp_xOfEq]
    rw [if_congr (by omega : a - (x.len : ℤ) = a - p.mid.len ↔ p.mid.len = x.len) rfl rfl]
    split_ifs <;> simp only [one_smul, zero_smul, comp_zero]
  rw [Finset.sum_congr rfl fun p _ => h p, ← Finset.sum_smul]
  have C := sum_factorisation_mid_src α (fun _ _ => (1 : ℤ))
  rw [C, one_smul]

end Complexes

variable [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
  [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)]

/-- The DG category `Chot⁺(M·)` of complexes in `hot⁺(M·)`: cochain complexes indexed by `ℤ`,
whose Hom complexes are `CochainComplex.HomComplex`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev ChotPlus : Type _ := CochainComplex (HotPlus F) ℤ

/-- The DG category `Chot⁻(M·)` of complexes in `hot⁻(M·)`, with Hom complexes
`CochainComplex.HomComplex`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev ChotMinus : Type _ := CochainComplex (HotMinus F) ℤ

section TPlus

variable (G : SemiSimplexCategory ⥤ Cat.{v₂, u₂}) [∀ c, Preadditive (G.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (G.map f).toFunctor.Additive]

/-- The complex `t⁺M` in `hot⁺(M·)` of a complex `M` of lax sections: `(t⁺M)^a_m = M_m^{a-m}`,
and the `α`-component of the differential is `(-1)^m d_{M_m}` at `α = id_{Δm}`, `(-1)^i α_i^*` at
the `i`-th face `α_i : Δm ↪ Δ(m+1)` and zero at every other arrow.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def tPlusObj (M : CochainComplex (LaxSection G) ℤ) : ChotPlus G :=
  CochainComplex.of (fun a => HotPlus.ofSections fun x => M.X (a - x.len))
    (fun a => HotPlus.homOfSections fun _ _ α => tPlusDiff M a α) (fun a => by
      rw [HotPlus.homOfSections_comp]
      simp only [sum_tPlusDiff_comp]
      exact HotPlus.homOfSections_zero)

/-- BD's functor `t⁺ : C sec⁺ → Chot⁺` on complexes: `M ↦ t⁺M` (`Grothendieck.tPlusObj`), and a
morphism `l` goes to `t⁺(l)`, whose `id_{Δm}`-component is `l_m` and whose other components are
zero. (The action on Hom complexes, making it a DG functor, is not given here.)
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def tPlus : CochainComplex (LaxSection G) ℤ ⥤ ChotPlus G where
  obj := tPlusObj G
  map {M M'} l := CochainComplex.ofHom
    (fun a => HotPlus.homOfSections fun _ _ α => tPlusMap l a α) (fun a => by
      simp only [tPlusObj, CochainComplex.of_d, HotPlus.homOfSections_comp]
      congr 1
      funext x y α
      exact sum_tPlusMap_comp l a α)
  map_id M := by
    ext a : 1
    funext x y α
    change HotPlus.homOfSections (fun _ _ α => tPlusMap (𝟙 M) a α) x y α =
      HotPlus.id ((tPlusObj G M).X a) x y α
    by_cases h : x = y
    · rw [HotPlus.homOfSections, LaxSection.fiberOverEvHom_apply]
      subst h
      obtain rfl := semiSimplex_endo_eq_id α
      have h1 : tPlusMap (𝟙 M) a (𝟙 x) = 𝟙 _ := by simp only [tPlusMap, HomologicalComplex.id_f,
          xOfEq, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
      rw [h1, HotPlus.id, dif_pos ⟨rfl, rfl⟩]
      exact HotPlus.fiberOver_congr (by
        rw [LaxSection.str_id, LaxSection.evHom_id, Category.comp_id, eqToHom_refl]; rfl) _ _
    · have h1 : tPlusMap (𝟙 M) a α = 0 := by
        have : (a - x.len : ℤ) ≠ a - y.len := fun e =>
          h (SemiSimplexCategory.ext (by omega))
        simp only [tPlusMap, HomologicalComplex.id_f, xOfEq, this, ↓reduceDIte, comp_zero]
      change LaxSection.fiberOverEvHom (LaxSection.str _ α) (LaxSection.str_base _ α)
        (tPlusMap (𝟙 M) a α) = _
      rw [h1]
      exact (map_zero _).trans (HotPlus.id_eq_zero ((tPlusObj G M).X a) α fun he => h he.1).symm
  map_comp {M M' M''} l l' := by
    ext a : 1
    change _ = HotPlus.homOfSections _ ≫ HotPlus.homOfSections _
    rw [HotPlus.homOfSections_comp]
    show HotPlus.homOfSections (fun _ _ α => tPlusMap (l ≫ l') a α) = HotPlus.homOfSections _
    simp only [sum_tPlusMap_comp_tPlusMap]

end TPlus

/-- Serves `Grothendieck.sMinus`: the fibres `F(c)ᵒᵖ` of `M°· = F ⋙ Cat.opFunctor` have finite
biproducts when those of `F` do.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
instance _root_.CategoryTheory.Cat.opFunctor_obj_hasFiniteBiproducts {C : Type u} [Category.{v} C]
    (F : C ⥤ Cat.{v₂, u₂}) (c : C) [Preadditive (F.obj c)] [HasFiniteBiproducts (F.obj c)] :
    HasFiniteBiproducts ((F ⋙ Cat.opFunctor).obj c) :=
  haveI : HasFiniteProducts (F.obj c)ᵒᵖ := inferInstance
  HasFiniteBiproducts.of_hasFiniteProducts (C := (F.obj c)ᵒᵖ)

section SFunctors

section Data

variable {C : Type u} [Category.{v} C] {F : C ⥤ Cat.{v₂, u₂}}

/-- Serves `Grothendieck.sMinus`: a transition functor of an identity arrow, on a morphism.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma map_id_map {a : C} {X Y : F.obj a} (x : X ⟶ Y) :
    (F.map (𝟙 a)).toFunctor.map x =
      eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) ≫ x ≫
        eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) :=
  Functor.congr_hom congr($(F.map_id a).toFunctor) x

/-- Serves `Grothendieck.sMinus`: a transition functor of a composite arrow, on a morphism.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma map_comp_map {a b c : C} (f : a ⟶ b) (g : b ⟶ c) {X Y : F.obj a} (x : X ⟶ Y) :
    (F.map (f ≫ g)).toFunctor.map x =
      eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
        (F.map g).toFunctor.map ((F.map f).toFunctor.map x) ≫
          eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) :=
  Functor.congr_hom congr($(F.map_comp f g).toFunctor) x

/-- Serves `Grothendieck.sMinus`: `α·(γ·X) = (γ ≫ α)·X`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma map_map_obj {a b c : C} (f : a ⟶ b) (g : b ⟶ c) (X : F.obj a) :
    (F.map g).toFunctor.obj ((F.map f).toFunctor.obj X) = (F.map (f ≫ g)).toFunctor.obj X := by
  simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]

variable (F) in
/-- Serves `Grothendieck.sMinus`: a lax section given by its values `Mₙ` and its structure maps
`α* : α·Mₙ ⟶ Mₘ`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
structure LaxSectionData where
  /-- The value `Mₙ ∈ F(n)`. -/
  obj : ∀ c, F.obj c
  /-- The structure map `α* : α·Mₙ ⟶ Mₘ`. -/
  str : ∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.obj (obj a) ⟶ obj b
  /-- The structure map of an identity arrow. -/
  str_id : ∀ a, str (𝟙 a) =
    eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj])
  /-- The structure maps compose. -/
  str_comp : ∀ ⦃a b c : C⦄ (f : a ⟶ b) (g : b ⟶ c), str (f ≫ g) =
    eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
      (F.map g).toFunctor.map (str f) ≫ str g

namespace LaxSectionData

/-- Serves `Grothendieck.sMinus`: the lax section `c ↦ (c, M_c)` of `LaxSectionData`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def toSection (D : LaxSectionData F) : LaxSection F :=
  ⟨{ obj := fun c => ⟨c, D.obj c⟩
     map := fun f => ⟨f, D.str f⟩
     map_id := fun a => Grothendieck.ext _ _ rfl (by
       simp only [id_fiber, D.str_id, eqToHom_trans])
     map_comp := fun f g => Grothendieck.ext _ _ rfl (by
       simp only [comp_fiber, D.str_comp, eqToHom_trans_assoc]) }, rfl⟩

/-- Serves `Grothendieck.sMinus`: three `eqToHom`s and two `eqToHom`s with the same ends agree.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma eqToHom_comp_eqToHom_comp_eqToHom {V : Type*} [Category V] {X Y Z W Y' T : V}
    (p₁ : X = Y) (p₂ : Y = Z) (p₃ : Z = W) (q₁ : X = Y') (q₂ : Y' = W) (r : W ⟶ T) :
    eqToHom p₁ ≫ eqToHom p₂ ≫ eqToHom p₃ ≫ r = eqToHom q₁ ≫ eqToHom q₂ ≫ r := by
  subst p₁ p₂ p₃ q₁; simp only [eqToHom_refl, Category.id_comp]

/-- Serves `Grothendieck.sMinus`: a square of `∫ F` with horizontal sides over `f` and vertical
sides over identities commutes when the square of fibres does.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma mk_comp_ι_map {a b : C} (f : a ⟶ b) {X X' : F.obj a} {Y Y' : F.obj b}
    (s : (F.map f).toFunctor.obj X ⟶ Y) (s' : (F.map f).toFunctor.obj X' ⟶ Y') (x : X ⟶ X')
    (y : Y ⟶ Y') (h : s ≫ y = (F.map f).toFunctor.map x ≫ s') :
    (⟨f, s⟩ : (⟨a, X⟩ : Grothendieck F) ⟶ ⟨b, Y⟩) ≫ (Grothendieck.ι F b).map y =
      (Grothendieck.ι F a).map x ≫ (⟨f, s'⟩ : (⟨a, X'⟩ : Grothendieck F) ⟶ ⟨b, Y'⟩) := by
  show @CategoryStruct.comp (Grothendieck F) _ ⟨a, X⟩ ⟨b, Y⟩ ⟨b, Y'⟩ (Hom.mk f s) (Hom.mk (𝟙 b)
      (eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) ≫ y)) =
    @CategoryStruct.comp (Grothendieck F) _ ⟨a, X⟩ ⟨a, X'⟩ ⟨b, Y'⟩ (Hom.mk (𝟙 a)
      (eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) ≫ x))
      (Hom.mk f s')
  apply Grothendieck.ext _ _ (by
    change f ≫ 𝟙 b = 𝟙 a ≫ f
    rw [Category.comp_id, Category.id_comp])
  simp only [comp_fiber, comp_base, map_id_map, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h]
  exact eqToHom_comp_eqToHom_comp_eqToHom _ _ _ _ _ _

/-- Serves `Grothendieck.sMinus`: the morphism of lax sections given by fibre maps `M_c ⟶ M'_c`
compatible with the structure maps.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def homMk {D D' : LaxSectionData F} (φ : ∀ c, D.obj c ⟶ D'.obj c)
    (hφ : ∀ ⦃a b : C⦄ (f : a ⟶ b), D.str f ≫ φ b = (F.map f).toFunctor.map (φ a) ≫ D'.str f) :
    D.toSection ⟶ D'.toSection :=
  ⟨{ app := fun c => (Grothendieck.ι F c).map (φ c)
     naturality := fun a b f => mk_comp_ι_map f _ _ _ _ (hφ f) },
    IsHomLift.of_fac' _ _ _ D.toSection.2 D'.toSection.2 (NatTrans.ext (funext fun c => by
      simp only [Functor.whiskeringRight_obj_obj, Functor.comp_obj,
        Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, forget_map, Category.id_comp,
        eqToHom_trans, eqToHom_app]
      rfl))⟩

/-- Serves `Grothendieck.sMinus`: `homMk` depends only on the fibre maps.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma homMk_congr {D D' : LaxSectionData F} {φ φ' : ∀ c, D.obj c ⟶ D'.obj c} (e : φ = φ')
    (hφ : ∀ ⦃a b : C⦄ (f : a ⟶ b), D.str f ≫ φ b = (F.map f).toFunctor.map (φ a) ≫ D'.str f)
    (hφ' : ∀ ⦃a b : C⦄ (f : a ⟶ b), D.str f ≫ φ' b = (F.map f).toFunctor.map (φ' a) ≫ D'.str f) :
    homMk φ hφ = homMk φ' hφ' := by
  subst e; rfl

/-- Serves `Grothendieck.sMinus`: `homMk` preserves composition.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma homMk_comp {D D' D'' : LaxSectionData F} (φ : ∀ c, D.obj c ⟶ D'.obj c)
    (hφ : ∀ ⦃a b : C⦄ (f : a ⟶ b), D.str f ≫ φ b = (F.map f).toFunctor.map (φ a) ≫ D'.str f)
    (ψ : ∀ c, D'.obj c ⟶ D''.obj c)
    (hψ : ∀ ⦃a b : C⦄ (f : a ⟶ b), D'.str f ≫ ψ b = (F.map f).toFunctor.map (ψ a) ≫ D''.str f) :
    homMk φ hφ ≫ homMk ψ hψ = homMk (fun c => φ c ≫ ψ c) (fun a b f => by
      rw [reassoc_of% (hφ f), hψ f, Functor.map_comp, Category.assoc]) :=
  Functor.Fiber.hom_ext (NatTrans.ext (funext fun c => ((Grothendieck.ι F c).map_comp _ _).symm))

/-- Serves `Grothendieck.sMinus`: `homMk` of the identities is the identity.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma homMk_id (D : LaxSectionData F) :
    homMk (fun c => 𝟙 (D.obj c)) (fun a b f => by
      rw [Category.comp_id, Functor.map_id, Category.id_comp]) = 𝟙 D.toSection :=
  Functor.Fiber.hom_ext (NatTrans.ext (funext fun c => (Grothendieck.ι F c).map_id _))

variable [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]

/-- Serves `Grothendieck.sMinus`: `homMk` is additive.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma homMk_add {D D' : LaxSectionData F} (φ ψ : ∀ c, D.obj c ⟶ D'.obj c)
    (hφ : ∀ ⦃a b : C⦄ (f : a ⟶ b), D.str f ≫ φ b = (F.map f).toFunctor.map (φ a) ≫ D'.str f)
    (hψ : ∀ ⦃a b : C⦄ (f : a ⟶ b), D.str f ≫ ψ b = (F.map f).toFunctor.map (ψ a) ≫ D'.str f) :
    homMk (fun c => φ c + ψ c) (fun a b f => by
      rw [Preadditive.comp_add, hφ f, hψ f, Functor.map_add, Preadditive.add_comp]) =
      homMk φ hφ + homMk ψ hψ := by
  apply (LaxSection.homEquiv _ _).injective
  apply Subtype.ext
  funext c
  refine Eq.trans ?_ (congrFun (LaxSection.fiberFamily_add (homMk φ hφ) (homMk ψ hψ)) c).symm
  simp only [LaxSection.homEquiv, Equiv.coe_fn_mk, LaxSection.fiberFamily, homMk, ι_map,
    Pi.add_apply, Preadditive.comp_add]
  exact Preadditive.comp_add _ _ _ _ _ _

end LaxSectionData

end Data

/-- Serves `Grothendieck.sMinus`: two maps out of `Φ(⊕ f)`, `Φ` additive, agree when they agree on
every `Φ(ι_j)`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma map_biproduct_hom_ext {V W : Type*} [Category V] [Category W] [Preadditive V]
    [Preadditive W] (Φ : V ⥤ W) [Φ.Additive] {J : Type} [Fintype J] (f : J → V)
    [HasBiproduct f] {Y : W} {u v : Φ.obj (⨁ f) ⟶ Y}
    (h : ∀ j, Φ.map (biproduct.ι f j) ≫ u = Φ.map (biproduct.ι f j) ≫ v) : u = v := by
  have e : ∀ w : Φ.obj (⨁ f) ⟶ Y,
      w = ∑ j, Φ.map (biproduct.π f j) ≫ Φ.map (biproduct.ι f j) ≫ w := fun w =>
    calc w = Φ.map (∑ j, biproduct.π f j ≫ biproduct.ι f j) ≫ w := by
          rw [biproduct.total, Φ.map_id, Category.id_comp]
      _ = _ := by
          rw [Φ.map_sum, Preadditive.sum_comp]
          simp only [Functor.map_comp, Category.assoc]
  rw [e u, e v]
  simp only [h]

/-- Serves `Grothendieck.sMinus`: an inclusion of a summand, transported along an equality of
indices.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma eqToHom_comp_ι_congr {V : Type*} [Category V] [HasZeroMorphisms V] {J : Type*}
    (f : J → V) [HasBiproduct f] {X : V} {j j' : J} (h : j = j') (p : X = f j) (q : X = f j') :
    eqToHom p ≫ biproduct.ι f j = eqToHom q ≫ biproduct.ι f j' := by
  subst h; rfl

/-- Serves `Grothendieck.sMinus`: an inclusion followed by the projection onto the same summand,
up to an equality of indices.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma ι_π_of_eq {V : Type*} [Category V] [HasZeroMorphisms V] {J : Type*}
    (f : J → V) [HasBiproduct f] {j j' : J} (h : j = j') :
    biproduct.ι f j ≫ biproduct.π f j' = eqToHom (congrArg f h) := by
  subst h; rw [biproduct.ι_π_self, eqToHom_refl]

/-- Serves `Grothendieck.sMinus`: the arrows into `⦋m⦌ₛ` are finitely many.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
instance _root_.SemiSimplexCategory.finite_sigma_hom (m : SemiSimplexCategory) :
    Finite (Σ k : SemiSimplexCategory, k ⟶ m) := by
  have : ∀ a b : ℕ, Finite (Fin (a + 1) ↪o Fin (b + 1)) := fun a b =>
    Finite.of_injective _ DFunLike.coe_injective
  have : ∀ a b : SemiSimplexCategory, Finite (a ⟶ b) := fun a b =>
    Finite.of_equiv _ SemiSimplexCategory.homEquiv.symm
  refine Finite.of_surjective (fun x : Σ k : Fin (m.len + 1), (⦋k⦌ₛ ⟶ m) =>
    (⟨⦋x.1⦌ₛ, x.2⟩ : Σ k : SemiSimplexCategory, k ⟶ m)) fun p => ?_
  exact ⟨⟨⟨p.1.len, by
    simpa only [Order.lt_add_one_iff, Fintype.card_fin, add_le_add_iff_right] using
      Fintype.card_le_of_embedding (SemiSimplexCategory.homEquiv p.2).toEmbedding⟩, p.2⟩, rfl⟩

/-- Serves `Grothendieck.sMinus`: the finite set of arrows into `⦋m⦌ₛ`, indexing the summands of
`(s⁻A)_m`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable instance _root_.SemiSimplexCategory.fintype_sigma_hom (m : SemiSimplexCategory) :
    Fintype (Σ k : SemiSimplexCategory, k ⟶ m) :=
  Fintype.ofFinite _

/-- Serves `Grothendieck.sMinus`: a double sum over `γ : k ⟶ m` and `ε : l ⟶ k` is the sum over
the arrows `δ : l ⟶ m` and their factorisations `δ = ε ≫ γ`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma sum_sigma_hom_sigma_hom {M : Type*} [AddCommMonoid M] (m : SemiSimplexCategory)
    (T : ∀ i : Σ k : SemiSimplexCategory, k ⟶ m, (Σ l : SemiSimplexCategory, l ⟶ i.1) → M) :
    ∑ i, ∑ l, T i l =
      ∑ j : Σ l : SemiSimplexCategory, l ⟶ m, ∑ p : Factorisation j.2,
        T ⟨p.mid, p.π⟩ ⟨j.1, p.ι⟩ := by
  let e : (Σ i : Σ k : SemiSimplexCategory, k ⟶ m, Σ l : SemiSimplexCategory, l ⟶ i.1) ≃
      Σ j : Σ l : SemiSimplexCategory, l ⟶ m, Factorisation j.2 :=
    { toFun := fun x => ⟨⟨x.2.1, x.2.2 ≫ x.1.2⟩, ⟨x.1.1, x.2.2, x.1.2, rfl⟩⟩
      invFun := fun y => ⟨⟨y.2.mid, y.2.π⟩, ⟨y.1.1, y.2.ι⟩⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨l, δ⟩, ⟨k, ι, π, h⟩⟩
        change l ⟶ k at ι
        change ι ≫ π = δ at h
        subst h
        rfl }
  calc ∑ i, ∑ l, T i l = ∑ x, T x.1 x.2 := (Fintype.sum_sigma (fun x : Σ i : (Σ k :
        SemiSimplexCategory, k ⟶ m), Σ l : SemiSimplexCategory, l ⟶ i.1 => T x.1 x.2)).symm
    _ = ∑ y, T ⟨y.2.mid, y.2.π⟩ ⟨y.1.1, y.2.ι⟩ := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_sigma _

section Free

variable {H : SemiSimplexCategory ⥤ Cat.{v₂, u₂}} [∀ c, Preadditive (H.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (H.map f).toFunctor.Additive]
  [∀ c, HasFiniteBiproducts (H.obj c)]

/-- Serves `Grothendieck.sMinus`: the summand `β·A_k` of `(⊕_β β·A)_m` at `β : k ⟶ m`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
abbrev freeSummand (A : ∀ k, H.obj k) (m : SemiSimplexCategory)
    (j : Σ k : SemiSimplexCategory, k ⟶ m) : H.obj m :=
  (H.map j.2).toFunctor.obj (A j.1)

/-- Serves `Grothendieck.sMinus`: the value `⊕_{β : Δk → Δm} β·A_k` at `m`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable abbrev freeObj (A : ∀ k, H.obj k) (m : SemiSimplexCategory) : H.obj m :=
  ⨁ freeSummand A m

/-- Serves `Grothendieck.sMinus`: the structure map `α·(⊕_γ γ·A) ⟶ ⊕_β β·A` over `α`, sending the
summand at `γ` to the summand at `γ ≫ α`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def freeStr (A : ∀ k, H.obj k) {n m : SemiSimplexCategory} (α : n ⟶ m) :
    (H.map α).toFunctor.obj (freeObj A n) ⟶ freeObj A m :=
  ∑ j, (H.map α).toFunctor.map (biproduct.π (freeSummand A n) j) ≫
    eqToHom (map_map_obj j.2 α (A j.1)) ≫ biproduct.ι (freeSummand A m) ⟨j.1, j.2 ≫ α⟩

/-- Serves `Grothendieck.sMinus`: the structure map on the summand at `γ` is the inclusion of the
summand at `γ ≫ α`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma map_ι_freeStr (A : ∀ k, H.obj k) {n m : SemiSimplexCategory} (α : n ⟶ m)
    (j : Σ k : SemiSimplexCategory, k ⟶ n) :
    (H.map α).toFunctor.map (biproduct.ι (freeSummand A n) j) ≫ freeStr A α =
      eqToHom (map_map_obj j.2 α (A j.1)) ≫ biproduct.ι (freeSummand A m) ⟨j.1, j.2 ≫ α⟩ := by
  rw [freeStr, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Functor.map_comp_assoc, biproduct.ι_π_self, Functor.map_id, Category.id_comp]
  · intro j' _ hj
    rw [← Functor.map_comp_assoc, biproduct.ι_π_ne _ (Ne.symm hj), Functor.map_zero, zero_comp]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Serves `Grothendieck.sMinus`: `map_ι_freeStr`, followed by a morphism.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma map_ι_freeStr_assoc (A : ∀ k, H.obj k) {n m : SemiSimplexCategory} (α : n ⟶ m)
    (j : Σ k : SemiSimplexCategory, k ⟶ n) {Z : H.obj m} (z : freeObj A m ⟶ Z) :
    (H.map α).toFunctor.map (biproduct.ι (freeSummand A n) j) ≫ freeStr A α ≫ z =
      eqToHom (map_map_obj j.2 α (A j.1)) ≫ biproduct.ι (freeSummand A m) ⟨j.1, j.2 ≫ α⟩ ≫ z := by
  rw [← Category.assoc, map_ι_freeStr, Category.assoc]

/-- Serves `Grothendieck.sMinus`: the structure map of an identity arrow.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeStr_id (A : ∀ k, H.obj k) (n : SemiSimplexCategory) :
    freeStr A (𝟙 n) = eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor,
      Functor.id_obj]) := by
  refine map_biproduct_hom_ext (H.map (𝟙 n)).toFunctor _ fun j => ?_
  rw [map_ι_freeStr, map_id_map]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl]
  conv_rhs => rw [Category.comp_id]
  exact eqToHom_comp_ι_congr (freeSummand A n) (by rw [Category.comp_id] :
    (⟨j.1, j.2 ≫ 𝟙 n⟩ : Σ k : SemiSimplexCategory, k ⟶ n) = j) _ _

/-- Serves `Grothendieck.sMinus`: the structure maps compose.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeStr_comp (A : ∀ k, H.obj k) {a b c : SemiSimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    freeStr A (f ≫ g) =
      eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
        (H.map g).toFunctor.map (freeStr A f) ≫ freeStr A g := by
  refine map_biproduct_hom_ext (H.map (f ≫ g)).toFunctor _ fun j => ?_
  rw [map_ι_freeStr, map_comp_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, map_ι_freeStr, Functor.map_comp_assoc, eqToHom_map, map_ι_freeStr]
  simp only [eqToHom_trans_assoc]
  exact eqToHom_comp_ι_congr (freeSummand A c) (by rw [Category.assoc] :
    (⟨j.1, j.2 ≫ f ≫ g⟩ : Σ k : SemiSimplexCategory, k ⟶ c) = ⟨j.1, (j.2 ≫ f) ≫ g⟩) _ _

/-- Serves `Grothendieck.sMinus`: the lax section `(⊕_{β : Δk → Δm} β·A_k)_m` of a family `A`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable abbrev freeData (A : ∀ k, H.obj k) : LaxSectionData H where
  obj := freeObj A
  str _ _ α := freeStr A α
  str_id := freeStr_id A
  str_comp _ _ _ := freeStr_comp A

variable {A B D : ∀ k, H.obj k}

/-- Serves `Grothendieck.sMinus`: the map `(⊕_β β·A_k)_m ⟶ N_m` given on the summand at
`β : k ⟶ m` by `β·φ_k` followed by the structure map of `N`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def freeLift (N : LaxSectionData H) (φ : ∀ k, A k ⟶ N.obj k)
    (m : SemiSimplexCategory) : freeObj A m ⟶ N.obj m :=
  biproduct.desc fun j => (H.map j.2).toFunctor.map (φ j.1) ≫ N.str j.2

/-- Serves `Grothendieck.sMinus`: `freeLift` on the summand at `j`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma ι_freeLift (N : LaxSectionData H) (φ : ∀ k, A k ⟶ N.obj k) {m : SemiSimplexCategory}
    (j : Σ k : SemiSimplexCategory, k ⟶ m) :
    biproduct.ι (freeSummand A m) j ≫ freeLift N φ m =
      (H.map j.2).toFunctor.map (φ j.1) ≫ N.str j.2 :=
  biproduct.ι_desc _ _

/-- Serves `Grothendieck.sMinus`: `freeLift` is compatible with the structure maps.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeLift_nat (N : LaxSectionData H) (φ : ∀ k, A k ⟶ N.obj k) {n m : SemiSimplexCategory}
    (α : n ⟶ m) :
    freeStr A α ≫ freeLift N φ m = (H.map α).toFunctor.map (freeLift N φ n) ≫ N.str α := by
  refine map_biproduct_hom_ext (H.map α).toFunctor _ fun j => ?_
  rw [map_ι_freeStr_assoc, ι_freeLift, ← Functor.map_comp_assoc, ι_freeLift, N.str_comp]
  simp only [map_comp_map, Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Serves `Grothendieck.sMinus`: `freeLift` followed by a morphism of lax sections.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeLift_comp (N N' : LaxSectionData H) (φ : ∀ k, A k ⟶ N.obj k)
    (ψ : ∀ k, N.obj k ⟶ N'.obj k)
    (hψ : ∀ ⦃a b⦄ (f : a ⟶ b), N.str f ≫ ψ b = (H.map f).toFunctor.map (ψ a) ≫ N'.str f)
    (m : SemiSimplexCategory) :
    freeLift N φ m ≫ ψ m = freeLift N' (fun k => φ k ≫ ψ k) m := by
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [← Category.assoc, ι_freeLift, ι_freeLift, Category.assoc, hψ, Functor.map_comp,
    Category.assoc]

/-- Serves `Grothendieck.sMinus`: `freeLift` is additive.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeLift_add (N : LaxSectionData H) (φ ψ : ∀ k, A k ⟶ N.obj k) (m : SemiSimplexCategory) :
    freeLift N (fun k => φ k + ψ k) m = freeLift N φ m + freeLift N ψ m := by
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [ι_freeLift, Preadditive.comp_add, ι_freeLift, ι_freeLift, Functor.map_add,
    Preadditive.add_comp]

/-- Serves `Grothendieck.sMinus`: the column `A_k ⟶ ⊕_{δ : l ⟶ k} δ·B_l` of a matrix `h`, whose
entries are `h_δ : A_k ⟶ δ·B_l`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def freeCol (h : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'),
    A k' ⟶ (H.map δ).toFunctor.obj (B k)) (k' : SemiSimplexCategory) : A k' ⟶ freeObj B k' :=
  biproduct.lift fun j => h j.2

/-- Serves `Grothendieck.sMinus`: the morphism of lax sections `(⊕ β·A) ⟶ (⊕ β·B)` of a matrix.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def freeHom (h : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'),
    A k' ⟶ (H.map δ).toFunctor.obj (B k)) : (freeData A).toSection ⟶ (freeData B).toSection :=
  LaxSectionData.homMk (freeLift (freeData B) (freeCol h)) (fun _ _ α => freeLift_nat _ _ α)

/-- Serves `Grothendieck.sMinus`: the product of two matrices, a sum over factorisations as in
the composition of `hot⁺`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def matrixComp
    (h : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), A k' ⟶ (H.map δ).toFunctor.obj (B k))
    (h' : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), B k' ⟶ (H.map δ).toFunctor.obj (D k)) :
    ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), A k' ⟶ (H.map δ).toFunctor.obj (D k) :=
  fun _ _ δ => ∑ p : Factorisation δ, h p.π ≫ (H.map p.π).toFunctor.map (h' p.ι) ≫
    eqToHom (by rw [map_map_obj, p.ι_π])

/-- Serves `Grothendieck.sMinus`: the column of a product of matrices.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeCol_matrixComp
    (h : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), A k' ⟶ (H.map δ).toFunctor.obj (B k))
    (h' : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), B k' ⟶ (H.map δ).toFunctor.obj (D k))
    (k' : SemiSimplexCategory) :
    freeCol (matrixComp h h') k' = freeCol h k' ≫ freeLift (freeData D) (freeCol h') k' := by
  refine biproduct.hom_ext _ _ fun j => ?_
  rw [freeCol, biproduct.lift_π, freeLift, freeCol, biproduct.lift_desc, Preadditive.sum_comp]
  simp only [freeCol, biproduct.lift_eq, Functor.map_sum, Functor.map_comp, Preadditive.sum_comp,
    Category.assoc, freeData, map_ι_freeStr_assoc, Preadditive.comp_sum]
  rw [sum_sigma_hom_sigma_hom, Fintype.sum_eq_single j]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [ι_π_of_eq _ (by rw [p.ι_π] :
      (⟨j.1, p.ι ≫ p.π⟩ : Σ k : SemiSimplexCategory, k ⟶ k') = j), eqToHom_trans]
  · intro j₀ hj
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [biproduct.ι_π_ne _ (fun e => hj ((by rw [p.ι_π] :
      (⟨j₀.1, p.ι ≫ p.π⟩ : Σ k : SemiSimplexCategory, k ⟶ k') = j₀).symm.trans e)),
      comp_zero, comp_zero, comp_zero]

/-- Serves `Grothendieck.sMinus`: `freeHom` of a product of matrices is the composite.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeHom_matrixComp
    (h : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), A k' ⟶ (H.map δ).toFunctor.obj (B k))
    (h' : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), B k' ⟶ (H.map δ).toFunctor.obj (D k)) :
    freeHom (matrixComp h h') = freeHom h ≫ freeHom h' := by
  rw [freeHom, freeHom, freeHom, LaxSectionData.homMk_comp]
  refine LaxSectionData.homMk_congr (funext fun m => ?_) _ _
  rw [freeLift_comp _ _ _ _ (fun _ _ α => freeLift_nat _ _ α)]
  congr 1
  funext k'
  exact freeCol_matrixComp h h' k'

/-- Serves `Grothendieck.sMinus`: `freeHom` of a sum of matrices is the sum.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeHom_add
    (h h' h'' : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), A k' ⟶ (H.map δ).toFunctor.obj (B k))
    (e : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), h'' δ = h δ + h' δ) :
    freeHom h'' = freeHom h + freeHom h' := by
  rw [freeHom, freeHom, freeHom, ← LaxSectionData.homMk_add]
  refine LaxSectionData.homMk_congr (funext fun m => ?_) _ _
  rw [← freeLift_add]
  congr 1
  funext k'
  refine biproduct.hom_ext _ _ fun j => ?_
  rw [Preadditive.add_comp, freeCol, freeCol, freeCol, biproduct.lift_π, biproduct.lift_π,
    biproduct.lift_π, e]

/-- Serves `Grothendieck.sMinus`: `freeHom` of the identity matrix (identities at identity arrows,
zero between distinct objects) is the identity.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma freeHom_id
    (h : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), A k' ⟶ (H.map δ).toFunctor.obj (A k))
    (hid : ∀ k, h (𝟙 k) = eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor,
      Functor.id_obj]))
    (hzero : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), k ≠ k' → h δ = 0) :
    freeHom h = 𝟙 _ := by
  have hcol : ∀ k', freeCol h k' = eqToHom (by simp only [freeSummand, Functor.map_id,
      Cat.Hom.id_toFunctor, Functor.id_obj]) ≫ biproduct.ι (freeSummand A k') ⟨k', 𝟙 k'⟩ :=
      fun k' => by
    refine biproduct.hom_ext _ _ fun j => ?_
    obtain ⟨k, δ⟩ := j
    rw [freeCol, biproduct.lift_π]
    by_cases hk : k = k'
    · subst hk
      obtain rfl := semiSimplex_endo_eq_id δ
      rw [hid, Category.assoc, biproduct.ι_π_self, Category.comp_id]
    · rw [hzero δ hk, Category.assoc, biproduct.ι_π_ne _ (fun e => hk (congrArg Sigma.fst e).symm),
        comp_zero]
  rw [freeHom, ← LaxSectionData.homMk_id]
  refine LaxSectionData.homMk_congr (funext fun m => ?_) _ _
  refine biproduct.hom_ext' _ _ fun j => ?_
  rw [ι_freeLift, hcol, Category.comp_id, Functor.map_comp, eqToHom_map]
  simp only [freeData, Category.assoc, map_ι_freeStr, eqToHom_trans_assoc]
  exact biproduct.eqToHom_comp_ι (freeSummand A m) (by rw [Category.id_comp] :
    j = (⟨j.1, 𝟙 j.1 ≫ j.2⟩ : Σ k : SemiSimplexCategory, k ⟶ m))

end Free

/-- Serves `Grothendieck.sMinus`: the components of a composite in `hot⁺`, without `∫ F`.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma HotPlus.comp_app {C : Type u} [Category.{v} C] {F : C ⥤ Cat.{v₂, u₂}}
    [∀ c, Preadditive (F.obj c)] [∀ ⦃a b : C⦄ (f : a ⟶ b), (F.map f).toFunctor.Additive]
    [∀ ⦃n m : C⦄ (α : n ⟶ m), Fintype (Factorisation α)] {A B D : HotPlus F} (f : A ⟶ B)
    (g : B ⟶ D) {n m : C} (α : n ⟶ m) :
    (f ≫ g) n m α = ∑ p : Factorisation α,
      eqToHom (by rw [map_map_obj, p.ι_π]) ≫
        (F.map p.π).toFunctor.map (f _ _ p.ι) ≫ g _ _ p.π :=
  Finset.sum_congr rfl fun p _ => by
    simp only [HotPlus.fiberOver, comp_fiber, eqToHom_trans_assoc]

/-- Serves `Grothendieck.sMinus`: the identity of `hot⁺` at an identity arrow.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma HotPlus.id_app_id {C : Type u} [Category.{v} C] {F : C ⥤ Cat.{v₂, u₂}}
    [∀ c, Preadditive (F.obj c)] (A : HotPlus F) (n : C) :
    HotPlus.id A n n (𝟙 n) =
      eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) := by
  rw [HotPlus.id, dif_pos ⟨rfl, rfl⟩, HotPlus.fiberOver, fiber_eqToHom, eqToHom_trans]

/-- Serves `Grothendieck.sMinus`: the identity of `hot⁺` between distinct objects.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma HotPlus.id_app_of_ne {C : Type u} [Category.{v} C] {F : C ⥤ Cat.{v₂, u₂}}
    [∀ c, Preadditive (F.obj c)] (A : HotPlus F) {n m : C} (α : n ⟶ m) (h : n ≠ m) :
    HotPlus.id A n m α = 0 := by
  rw [HotPlus.id, dif_neg fun ⟨e, _⟩ => h e]

section SMinus

variable (G : SemiSimplexCategory ⥤ Cat.{v₂, u₂}) [∀ c, Preadditive (G.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (G.map f).toFunctor.Additive]
  [∀ c, HasFiniteBiproducts (G.obj c)]

/-- Serves `Grothendieck.sMinus`: the entries of `s⁻` of a composite of `hot⁺` are the product of
the matrices.
See more: none (definition obligation of `Grothendieck.sMinus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma sMinusTerm_map_comp_aux {A B D : HotPlus G} (f : A ⟶ B) (g : B ⟶ D)
    {k k' : SemiSimplexCategory} (δ : k ⟶ k') :
    ((f ≫ g) k k' δ).op = matrixComp (H := G ⋙ Cat.opFunctor) (A := fun k => Opposite.op (D.obj k))
      (B := fun k => Opposite.op (B.obj k)) (D := fun k => Opposite.op (A.obj k))
      (fun _ _ δ => (g _ _ δ).op) (fun _ _ δ => (f _ _ δ).op) δ := by
  rw [HotPlus.comp_app, op_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [op_comp, eqToHom_op, Category.assoc]
  rfl

/-- Serves `Grothendieck.sPlus`: the entries of `s⁺` of a composite of `hot⁻` are the product of
the matrices.
See more: none (definition obligation of `Grothendieck.sPlus`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
lemma sPlusTerm_map_comp_aux {A B D : HotMinus G} (g : A ⟶ B) (g' : B ⟶ D)
    {k k' : SemiSimplexCategory} (δ : k ⟶ k') :
    ((g ≫ g').unop k k' δ).unop = matrixComp (H := G) (A := fun k => (A.unop.obj k).unop)
      (B := fun k => (B.unop.obj k).unop) (D := fun k => (D.unop.obj k).unop)
      (fun _ _ δ => (g.unop _ _ δ).unop) (fun _ _ δ => (g'.unop _ _ δ).unop) δ := by
  change ((g'.unop ≫ g.unop) k k' δ).unop = _
  rw [HotPlus.comp_app]
  refine (unop_sum _ _ _ _).trans (Finset.sum_congr rfl fun p _ => ?_)
  erw [unop_comp, unop_comp, eqToHom_unop]
  simp only [Category.assoc]
  rfl

/-- BD's `s⁻` on the terms of a complex, `hot⁺(M·) ⥤ sec⁻(M·)`: an object `A` goes to the colax
section with `(s⁻A)_m = ⊕_{β : Δn → Δm} β·A_n`, whose structure map `(s⁻A)_m ⟶ α·(s⁻A)_n` over
`α : Δn → Δm` is the projection onto the summands `γ ≫ α` that factor through `α` (in
`sec⁻ = (sec⁺(M°·))°`, the lax section of `M°·` whose structure maps include the summand at `γ` in
the summand at `γ ≫ α`); a morphism `f` goes to the map whose entry from the summand at `β` to
the summand at `β'` is `Σ_{δ ≫ β' = β} β'·f_δ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def sMinusTerm : HotPlus G ⥤ ColaxSection G where
  obj A := Opposite.op (freeData (H := G ⋙ Cat.opFunctor) fun k => Opposite.op (A.obj k)).toSection
  map {A B} f := (freeHom (H := G ⋙ Cat.opFunctor) (A := fun k => Opposite.op (B.obj k))
    (B := fun k => Opposite.op (A.obj k)) fun _ _ δ => (f _ _ δ).op).op
  map_id A := by
    apply Quiver.Hom.unop_inj
    refine freeHom_id _ (fun k => ?_) fun _ _ δ hk => ?_
    · change (HotPlus.id A k k (𝟙 k)).op = _
      rw [HotPlus.id_app_id, eqToHom_op]
      rfl
    · change (HotPlus.id A _ _ δ).op = 0
      rw [HotPlus.id_app_of_ne A δ hk, op_zero]
  map_comp {A B D} f g := by
    have e : (fun k k' (δ : k ⟶ k') => ((f ≫ g) k k' δ).op) =
        matrixComp (H := G ⋙ Cat.opFunctor) (A := fun k => Opposite.op (D.obj k))
          (B := fun k => Opposite.op (B.obj k)) (D := fun k => Opposite.op (A.obj k))
          (fun _ _ δ => (g _ _ δ).op) fun _ _ δ => (f _ _ δ).op := by
      funext k k' δ
      exact sMinusTerm_map_comp_aux G f g δ
    exact congrArg Quiver.Hom.op ((congrArg freeHom e).trans (freeHom_matrixComp _ _))

/-- `sMinusTerm` is additive, so that it extends to complexes.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
instance sMinusTerm_additive : (sMinusTerm G).Additive where
  map_add {A B f g} := Quiver.Hom.unop_inj (freeHom_add _ _ _ fun _ _ _ => op_add ..)

/-- BD's functor `s⁻ : Chot⁺ → C sec⁻` on complexes: `(s⁻A)^a_m = ⊕_{β : Δn → Δm} β·A_n^a`, with
the colax structure maps of `Grothendieck.sMinusTerm` (projections onto the summands that factor
through `α`) and the differential `s⁻(d_A)`, whose entry from the summand at `β` to the summand at
`β'` is the sum `Σ_{δ ≫ β' = β} β'·(d_A)_δ` over factorisations. (The action on Hom complexes,
making it a DG functor, is not given here.)
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def sMinus : ChotPlus G ⥤ CochainComplex (ColaxSection G) ℤ :=
  letI : (sMinusTerm G).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
  (sMinusTerm G).mapHomologicalComplex _

/-- BD's `s⁺` on the terms of a complex, `hot⁻(M·) ⥤ sec⁺(M·)`, dual to `sMinusTerm`: an object
`A` goes to the lax section with `(s⁺A)_m = ⊕_{β : Δn → Δm} β·A_n`, whose structure map
`α·(s⁺A)_n ⟶ (s⁺A)_m` includes the summand at `γ` in the summand at `γ ≫ α`; a morphism `g`
(components `g_δ : A_m ⟶ δ·B_n` in `M·`) goes to the map whose entry from the summand at `β'` to
the summand at `β` is `Σ_{δ ≫ β' = β} β'·g_δ`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def sPlusTerm : HotMinus G ⥤ LaxSection G where
  obj A := (freeData (H := G) fun k => (A.unop.obj k).unop).toSection
  map {A B} g := freeHom (H := G) (A := fun k => (A.unop.obj k).unop)
    (B := fun k => (B.unop.obj k).unop) fun _ _ δ => (g.unop _ _ δ).unop
  map_id A := freeHom_id _ (fun k => by
      change (HotPlus.id A.unop k k (𝟙 k)).unop = _
      rw [HotPlus.id_app_id]
      exact eqToHom_unop _)
    fun _ _ δ hk => by
      change (HotPlus.id A.unop _ _ δ).unop = 0
      rw [HotPlus.id_app_of_ne A.unop δ hk]
      rfl
  map_comp {A B D} g g' := by
    have e : (fun k k' (δ : k ⟶ k') => ((g ≫ g').unop k k' δ).unop) =
        matrixComp (H := G) (A := fun k => (A.unop.obj k).unop)
          (B := fun k => (B.unop.obj k).unop) (D := fun k => (D.unop.obj k).unop)
          (fun _ _ δ => (g.unop _ _ δ).unop) (fun _ _ δ => (g'.unop _ _ δ).unop) := by
      funext k k' δ
      exact sPlusTerm_map_comp_aux G g g' δ
    exact (congrArg freeHom e).trans (freeHom_matrixComp _ _)

/-- `sPlusTerm` is additive, so that it extends to complexes.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
instance sPlusTerm_additive : (sPlusTerm G).Additive where
  map_add {A B f g} := freeHom_add _ _ _ fun _ _ _ => unop_add ..

/-- BD's functor `s⁺ : Chot⁻ → C sec⁺` on complexes, dual to `s⁻`: `(s⁺A)^a_m = ⊕_β β·A_n^a`, with
the lax structure maps of `Grothendieck.sPlusTerm` (inclusions of summands) and the differential
`s⁺(d_A)`, a sum over factorisations. (The action on Hom complexes is not given here.)
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def sPlus : ChotMinus G ⥤ CochainComplex (LaxSection G) ℤ :=
  (sPlusTerm G).mapHomologicalComplex _

end SMinus

section TMinus

variable (G : SemiSimplexCategory ⥤ Cat.{v₂, u₂}) [∀ c, Preadditive (G.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (G.map f).toFunctor.Additive]

/-- BD's functor `t⁻ : C sec⁻ → Chot⁻` on complexes, by duality: `t⁺` of the family
`M°· = G ⋙ Cat.opFunctor` (whose lax sections are the colax sections of `M·` and whose `hot⁺` is
`(hot⁻ M·)°`), conjugated by the equivalences `(C(V))ᵒᵖ ≌ C(Vᵒᵖ)` of cochain complexes indexed by
`ℤ`, which negate degrees; so `(t⁻N)^a_m = N_m^{a+m}`, and `t⁻(l)` has `l_m` as its
`id_{Δm}`-component and zero elsewhere. (The action on Hom complexes is not given here.)
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def tMinus : CochainComplex (ColaxSection G) ℤ ⥤ ChotMinus G :=
  (CochainComplex.opEquivalence (LaxSection (G ⋙ Cat.opFunctor))).inverse ⋙
    (tPlus (G ⋙ Cat.opFunctor)).op ⋙
      (CochainComplex.opEquivalence (HotPlus (G ⋙ Cat.opFunctor))).functor

end TMinus

end SFunctors

end CategoryTheory.Grothendieck

namespace HomotopyCategory

variable (R : Type u) [Ring R]

/-- The complexes of finitely generated projective `R`-modules which are bounded on the right
(zero in all large degrees) and exact in all but finitely many degrees, as a property of objects
of the homotopy category of cochain complexes of `R`-modules.
See more: Broué, Isométries parfaites, types de blocs, catégories dérivées, §3, unnumbered (opening
of section).
Catalogue: rt-def-bounded-derived-category-block. -/
def boundedDerivedProjective : ObjectProperty (HomotopyCategory (ModuleCat.{u} R) (.up ℤ)) :=
  fun K => (∀ i, Module.Finite R (K.as.X i) ∧ Module.Projective R (K.as.X i)) ∧
    (∃ n, CochainComplex.IsStrictlyLE K.as n) ∧ {i | ¬ K.as.ExactAt i}.Finite

/-- The category `_R D^b` of bounded-above, almost everywhere exact complexes of finitely generated
projective `R`-modules, with morphisms the maps of complexes modulo homotopy.
See more: Broué, Isométries parfaites, types de blocs, catégories dérivées, §3, unnumbered (opening
of section).
Catalogue: rt-def-bounded-derived-category-block. -/
abbrev BoundedDerivedProjective : Type _ := (boundedDerivedProjective R).FullSubcategory

end HomotopyCategory

/-- The category `_{OGe} D^b` of a block: `HomotopyCategory.BoundedDerivedProjective` for the ring
`OGe = e·OG·e` of a central idempotent `e` of the group algebra `OG`.
See more: Broué, Isométries parfaites, types de blocs, catégories dérivées, §3, unnumbered (opening
of section).
Catalogue: rt-def-bounded-derived-category-block. -/
abbrev MonoidAlgebra.BlockBoundedDerived {O G : Type u} [CommRing O] [Group G]
    {e : MonoidAlgebra O G} (he : IsIdempotentElem e) (_hc : IsMulCentral e) : Type _ :=
  HomotopyCategory.BoundedDerivedProjective he.Corner

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A] (P : ObjectProperty A)

/-- The objects of `D(A)` whose cohomology objects all lie in `P` and almost all vanish (bounded
for the canonical t-structure). With `A` the `O_X`-modules on a formal scheme `X` and `P` the
coherent ones this is `D^b_c(O_X)`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, proof of Theorem 5.4.1, p. 27, unnumbered.
Catalogue: rt-def-bounded-coherent-derived-category-formal-scheme. -/
def tBoundedCohomologyIn : ObjectProperty (DerivedCategory A) :=
  fun X => TStructure.t.bounded X ∧ ∀ i, P ((homologyFunctor A i).obj X)

/-- The full subcategory `D^b_P(A)` of `D(A)` on `DerivedCategory.tBoundedCohomologyIn P`.
See more: Bezrukavnikov–Mirković–Rumynin, Localization of modules for a semisimple Lie algebra in
prime characteristic, proof of Theorem 5.4.1, p. 27, unnumbered.
Catalogue: rt-def-bounded-coherent-derived-category-formal-scheme. -/
abbrev BoundedCohomologyIn : Type _ := (tBoundedCohomologyIn P).FullSubcategory

end DerivedCategory
