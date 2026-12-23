/-
Tests for the idempotent completion as a linear monoidal category.
-/
import Canon.TensorCat.IdempotentCompletion.Basic
import Canon.TensorCat.LinearMonoidalCat.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.NormNum

/-!
# Tests: the completed linear monoidal category

* The identity of `(X, p)` is `p`, composites, sums and multiples are those of `C`, and the
  tensor product is `(X ⊗ Y, p ⊗ q)`: for the projection of `ℚ²` it cuts down the first factor.
* The inclusion of `C` is fully faithful and linear, keeps tensor products, the associator and
  the unitors, and is an equivalence when the idempotents of `C` split; the completion itself is
  idempotent complete.
* Over the spaces whose dimension is a power of three the completion has new objects: a plane
  cut out of `ℚ³`.
* Every idempotent splits, and over vector spaces over `ℚ` the zero idempotent of the line gives
  an object that is not isomorphic to the line.
-/

noncomputable section

namespace TensorCat.IdempotentCompletionBasicTest

open CategoryTheory MonoidalCategory Idempotents

universe w v u

variable {k : Type w} [Field k] (C : LinearMonoidalCat.{w, v, u} k)

/-- The underlying morphism. -/
abbrev und {P Q : idempotentCompletion C} (f : P ⟶ Q) :
    (P : Karoubi C).X ⟶ (Q : Karoubi C).X :=
  Karoubi.Hom.f (f : (P : Karoubi C) ⟶ Q)

variable {C}

/-- The identity of `(X, p)` is `p`, and scalar multiples are taken in `C`. -/
theorem id_and_smul (X : C) (p : X ⟶ X) (hp : p ≫ p = p) (r : k) :
    und C (𝟙 (idempotentCompletion.mk X p hp)) = p ∧
      und C (r • 𝟙 (idempotentCompletion.mk X p hp)) = r • p :=
  ⟨rfl, rfl⟩

/-- Composition is that of `C`. -/
theorem comp_und {P Q R : idempotentCompletion C} (f : P ⟶ Q) (g : Q ⟶ R) :
    und C (f ≫ g) = und C f ≫ und C g :=
  rfl

/-- The tensor product is `(X ⊗ Y, p ⊗ q)` with the tensor product of `C` on morphisms. -/
theorem tensor_mk (X Y : C) (p : X ⟶ X) (q : Y ⟶ Y) (hp : p ≫ p = p) (hq : q ≫ q = q) :
    idempotentCompletion.mk X p hp ⊗ idempotentCompletion.mk Y q hq =
        idempotentCompletion.mk (X ⊗ Y) (p ⊗ₘ q)
          (by rw [tensorHom_comp_tensorHom, hp, hq]) ∧
      und C (𝟙 (idempotentCompletion.mk X p hp) ⊗ₘ 𝟙 (idempotentCompletion.mk Y q hq)) =
        p ⊗ₘ q :=
  ⟨rfl, rfl⟩

/-- The unit is the unit of `C` with its identity. -/
theorem unit_eq :
    𝟙_ (idempotentCompletion C) = idempotentCompletion.mk (𝟙_ C) (𝟙 _) (Category.id_comp _) :=
  rfl

/-- The object `(X, 1)` of the completion given by an object `X` of `C`. -/
abbrev included (X : C) : idempotentCompletion C :=
  idempotentCompletion.mk X (𝟙 X) (Category.id_comp _)

/-- The morphisms between included objects are the morphisms of `C`. -/
theorem inclusion_fullyFaithful (X Y : C) :
    Function.Bijective (fun f : included X ⟶ included Y => und C f) :=
  ⟨fun _ _ h => Karoubi.Hom.ext h,
    fun g => ⟨(toKaroubi (C : Type u)).map g, rfl⟩⟩

/-- The inclusion is linear. -/
theorem inclusion_linear {X Y : C} (f g : included X ⟶ included Y) (r : k) :
    und C (r • f + g) = r • und C f + und C g :=
  rfl

/-- On included objects the tensor product of morphisms, the associator and the unitors are
those of `C`. -/
theorem inclusion_monoidal {X Y Z W : C} (f : included X ⟶ included Y)
    (g : included Z ⟶ included W) :
    und C (f ⊗ₘ g) = und C f ⊗ₘ und C g ∧
      und C (α_ (included X) (included Y) (included Z)).hom = (α_ X Y Z).hom ∧
      und C (λ_ (included X)).hom = (λ_ X).hom ∧
      und C (ρ_ (included X)).hom = (ρ_ X).hom := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change ((𝟙 X ⊗ₘ 𝟙 Y) ⊗ₘ 𝟙 Z) ≫ (α_ X Y Z).hom = (α_ X Y Z).hom
    simp
  · change (𝟙_ C ◁ 𝟙 X) ≫ (λ_ X).hom = (λ_ X).hom
    simp
  · change (𝟙 X ▷ 𝟙_ C) ≫ (ρ_ X).hom = (ρ_ X).hom
    simp

/-- Every idempotent of the completion splits. -/
theorem isIdempotentComplete : IsIdempotentComplete (idempotentCompletion C) :=
  inferInstanceAs (IsIdempotentComplete (Karoubi C))

/-- When the idempotents of `C` split, the inclusion of `C` is an equivalence. -/
theorem inclusion_isEquivalence [IsIdempotentComplete C] :
    (toKaroubi (C : Type u)).IsEquivalence ∧
      ∀ P : idempotentCompletion C, ∃ X : C, Nonempty (included X ≅ P) := by
  refine ⟨inferInstance, fun P => ⟨(toKaroubi (C : Type u)).objPreimage P,
    ⟨(toKaroubi (C : Type u)).objObjPreimageIso P⟩⟩⟩

/-- Finite-dimensional vector spaces over `ℚ`. -/
abbrev fgVect : LinearMonoidalCat.{0, 0, 1} ℚ where
  carrier := FGModuleCat.{0} ℚ

/-- The projection of `ℚ²` to its first line. -/
def projection : (FGModuleCat.of ℚ (ℚ × ℚ) : fgVect) ⟶ FGModuleCat.of ℚ (ℚ × ℚ) :=
  FGModuleCat.ofHom ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))

/-- In the tensor product of the image of the projection with the plane, the idempotent cuts
down the first factor: `(1, 1) ⊗ (1, 1)` goes to `(1, 0) ⊗ (1, 1)`. -/
theorem fgVect_tensor_projection :
    let P : idempotentCompletion fgVect :=
      idempotentCompletion.mk (FGModuleCat.of ℚ (ℚ × ℚ)) projection rfl
    Karoubi.p (((P ⊗ included (C := fgVect) (FGModuleCat.of ℚ (ℚ × ℚ))) :
        idempotentCompletion fgVect) : Karoubi fgVect) =
      projection ▷ (FGModuleCat.of ℚ (ℚ × ℚ) : fgVect) := by
  intro P
  exact tensorHom_id _ _

/-- An idempotent of `C` splits in the completion. -/
theorem idempotent_splits (X : C) (p : X ⟶ X) (hp : p ≫ p = p) :
    ∃ (i : idempotentCompletion.mk X p hp ⟶
        idempotentCompletion.mk X (𝟙 X) (Category.id_comp _))
      (r : idempotentCompletion.mk X (𝟙 X) (Category.id_comp _) ⟶
        idempotentCompletion.mk X p hp),
      i ≫ r = 𝟙 _ ∧ und C (r ≫ i) = p := by
  refine ⟨(⟨p, show p ≫ p ≫ 𝟙 X = p by rw [Category.comp_id, hp]⟩ : Karoubi.Hom _ _),
    (⟨p, show 𝟙 X ≫ p ≫ p = p by rw [Category.id_comp, hp]⟩ : Karoubi.Hom _ _),
    Karoubi.Hom.ext ?_, ?_⟩
  · exact hp
  · exact hp

/-- Over vector spaces over `ℚ` the zero idempotent of the line is another object. -/
theorem vect_zero_not_iso_unit :
    IsEmpty (idempotentCompletion.mk (C := LinearMonoidalCatSanity.vect ℚ)
        (𝟙_ (LinearMonoidalCatSanity.vect ℚ)) 0 Limits.zero_comp ≅
      𝟙_ (idempotentCompletion (LinearMonoidalCatSanity.vect ℚ))) := by
  refine ⟨fun e => ?_⟩
  have h : und _ (e.inv ≫ e.hom) = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) :=
    congrArg (und _) e.inv_hom_id
  have h0 : und _ e.hom = 0 := by
    have := (show Karoubi.Hom _ _ from e.hom).comm
    exact this.symm.trans Limits.zero_comp
  rw [comp_und, h0, Limits.comp_zero] at h
  exact one_ne_zero (α := ℚ)
    (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _ => f.hom (1 : ℚ)) h.symm)


/-- The vector spaces over `ℚ` whose dimension is a power of three. -/
def isPowThree : ObjectProperty (FGModuleCat.{0} ℚ) :=
  fun V => ∃ n : ℕ, Module.finrank ℚ V = 3 ^ n

instance : isPowThree.IsMonoidal where
  prop_unit := ⟨0, Module.finrank_self ℚ⟩
  prop_tensor := by
    rintro X Y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, (Module.finrank_tensorProduct (R := ℚ) (S := ℚ)).trans (by
      rw [pow_add]; exact congrArg₂ (· * ·) ha hb)⟩

/-- The linear monoidal category of these spaces, in which not every idempotent splits. -/
abbrev powThree : LinearMonoidalCat.{0, 0, 1} ℚ where
  carrier := isPowThree.FullSubcategory

/-- The space `ℚ³`. -/
abbrev space : powThree :=
  ⟨FGModuleCat.of ℚ (ℚ × ℚ × ℚ), 1, by simp⟩

/-- The projection of `ℚ³` to the plane of the first two coordinates. -/
def planeProjection : space ⟶ space :=
  ObjectProperty.homMk (FGModuleCat.ofHom
    ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).prodMap ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).prodMap 0)))

/-- The completion has objects that the category lacks: the plane cut out of `ℚ³` is isomorphic to
no space whose dimension is a power of three. -/
theorem powThree_plane_new :
    ∀ Y : powThree, IsEmpty (idempotentCompletion.mk space planeProjection rfl ≅ included Y) := by
  refine fun Y => ⟨fun e => ?_⟩
  let a : space ⟶ Y := und powThree e.hom
  let b : Y ⟶ space := und powThree e.inv
  have hab : a ≫ b = planeProjection := congrArg (und powThree) e.hom_inv_id
  have hba : b ≫ a = 𝟙 Y := congrArg (und powThree) e.inv_hom_id
  let f : (ℚ × ℚ × ℚ) →ₗ[ℚ] Y.obj := a.hom.hom.hom
  let g : Y.obj →ₗ[ℚ] (ℚ × ℚ × ℚ) := b.hom.hom.hom
  have h1 : g ∘ₗ f = (LinearMap.id : ℚ →ₗ[ℚ] ℚ).prodMap
      ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).prodMap (0 : ℚ →ₗ[ℚ] ℚ)) :=
    congrArg (fun h : space ⟶ space => h.hom.hom.hom) hab
  have h2 : f ∘ₗ g = LinearMap.id := congrArg (fun h : Y ⟶ Y => h.hom.hom.hom) hba
  have ht := LinearMap.trace_comp_comm' f g
  rw [h1, h2, LinearMap.trace_prodMap', LinearMap.trace_prodMap', LinearMap.trace_id,
    LinearMap.trace_id, Module.finrank_self, map_zero] at ht
  obtain ⟨n, hn⟩ := Y.property
  rw [hn] at ht
  norm_num at ht
  have h3 : 3 ^ n = 2 := by exact_mod_cast ht.symm
  rcases n with _ | n
  · simp at h3
  · exact absurd (h3 ▸ dvd_pow_self 3 n.succ_ne_zero) (by decide)

end TensorCat.IdempotentCompletionBasicTest

end
