import Canon.TensorCat.TensorIdeal
import Canon.Lemmas.TensorCat.TensorIdeal
import Canon.Lemmas.TensorCat.HomSystemPivotal
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Order.Monoid.OrderDual

/-!
# Tests for tensor ideals

General properties are proved for every linear monoidal category: the zero morphisms, all
morphisms, the morphisms killed by a linear monoidal functor and the intersection of two tensor
ideals are tensor ideals; composition and the tensor product of morphisms are well defined
modulo a tensor ideal; every family of morphisms lies in a smallest tensor ideal.

The examples live in the linear categories of three ordered monoids
(`TensorCat.HomSystem.ofLE`): there is one object for each element, a one-dimensional space of
morphisms from `a` to `b` when `a ≤ b` and no non-zero morphism otherwise; objects are tensored
by adding their labels.

* Over the integers the tensor ideals are classified: besides the zero ideal there is one for
  each natural number `d`, made of the morphisms from `a` to `b` with `a + d ≤ b`. The ideal
  with `d = 1` is the ideal of negligible morphisms.
* Over the natural numbers, the morphisms that factor through the unit object are stable under
  composition but not under tensor products with arbitrary morphisms, and the morphisms with
  source different from the unit object are stable under tensor products and under composition
  after them, but not before them.
* Over the ordinals, whose addition is not commutative, the morphisms from `a` to `b` with
  `a + 1 ≤ b` are stable under composition and under tensoring on the left, but not on the
  right.
* Over the natural numbers in the reversed order, the morphisms with target different from the
  unit object are stable under composition before them, but not after them.
* In the discrete category of the free monoid on two letters, the morphisms of the words that
  begin with the first letter are stable under tensoring on the right, but not on the left.
-/

namespace CategoryTheory

namespace TensorIdealSanity

open MonoidalCategory TensorCat

universe w v u

/-! ### General properties -/

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The zero morphisms form a tensor ideal. -/
theorem exists_tensorIdeal_bot : ∃ I : TensorIdeal k C, ∀ X Y : C, I.hom X Y = ⊥ :=
  ⟨{ hom := fun _ _ => ⊥
     comp_mem := fun {X Y Z α} hα β γ => by
       rw [Submodule.mem_bot] at hα
       subst hα
       simp
     tensor_mem := fun {X Y Z T α} hα β => by
       rw [Submodule.mem_bot] at hα
       subst hα
       simp }, fun _ _ => rfl⟩

/-- All morphisms form a tensor ideal. -/
theorem exists_tensorIdeal_top : ∃ I : TensorIdeal k C, ∀ X Y : C, I.hom X Y = ⊤ :=
  ⟨{ hom := fun _ _ => ⊤
     comp_mem := fun _ _ _ => ⟨Submodule.mem_top, Submodule.mem_top⟩
     tensor_mem := fun _ _ => ⟨Submodule.mem_top, Submodule.mem_top⟩ }, fun _ _ => rfl⟩

/-- The morphisms killed by a linear monoidal functor form a tensor ideal. -/
theorem exists_tensorIdeal_ker {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Monoidal] [F.Additive]
    [F.Linear k] :
    ∃ I : TensorIdeal k C, ∀ (X Y : C) (f : X ⟶ Y), f ∈ I.hom X Y ↔ F.map f = 0 :=
  ⟨{ hom := fun X Y => LinearMap.ker (F.mapLinearMap k : (X ⟶ Y) →ₗ[k] (F.obj X ⟶ F.obj Y))
     comp_mem := fun {X Y Z α} hα β γ => by
       have h : F.map α = 0 := hα
       refine ⟨?_, ?_⟩
       · change F.map (γ ≫ α) = 0
         rw [F.map_comp, h, Limits.comp_zero]
       · change F.map (α ≫ β) = 0
         rw [F.map_comp, h, Limits.zero_comp]
     tensor_mem := fun {X Y Z T α} hα β => by
       have h : F.map α = 0 := hα
       refine ⟨?_, ?_⟩
       · change F.map (α ⊗ₘ β) = 0
         rw [Functor.Monoidal.map_tensor, h, MonoidalPreadditive.zero_tensor,
           Limits.zero_comp, Limits.comp_zero]
       · change F.map (β ⊗ₘ α) = 0
         rw [Functor.Monoidal.map_tensor, h, MonoidalPreadditive.tensor_zero,
           Limits.zero_comp, Limits.comp_zero] }, fun _ _ _ => Iff.rfl⟩

/-- The intersection of two tensor ideals is a tensor ideal. -/
theorem exists_tensorIdeal_inf (I J : TensorIdeal k C) :
    ∃ K : TensorIdeal k C, ∀ X Y : C, K.hom X Y = I.hom X Y ⊓ J.hom X Y :=
  ⟨{ hom := fun X Y => I.hom X Y ⊓ J.hom X Y
     comp_mem := fun hα β γ =>
       ⟨⟨(I.comp_mem hα.1 β γ).1, (J.comp_mem hα.2 β γ).1⟩,
         ⟨(I.comp_mem hα.1 β γ).2, (J.comp_mem hα.2 β γ).2⟩⟩
     tensor_mem := fun hα β =>
       ⟨⟨(I.tensor_mem hα.1 β).1, (J.tensor_mem hα.2 β).1⟩,
         ⟨(I.tensor_mem hα.1 β).2, (J.tensor_mem hα.2 β).2⟩⟩ }, fun _ _ => rfl⟩

/-- A tensor ideal is determined by its members. -/
theorem eq_of_hom_eq (I J : TensorIdeal k C) (h : ∀ X Y : C, I.hom X Y = J.hom X Y) : I = J :=
  TensorIdeal.ext' h

/-- A composite of three morphisms whose middle one is a member of a tensor ideal is a
member. -/
theorem comp_comp_mem (I : TensorIdeal k C) {W X Y Z : C} (γ : W ⟶ X) {α : X ⟶ Y}
    (hα : α ∈ I.hom X Y) (β : Y ⟶ Z) : γ ≫ α ≫ β ∈ I.hom W Z :=
  I.comp_mem_left γ (I.comp_mem_right hα β)

/-- Whiskering a member of a tensor ideal with an object, on either side, gives a member. -/
theorem whisker_mem (I : TensorIdeal k C) {X Y : C} {α : X ⟶ Y} (hα : α ∈ I.hom X Y) (Z : C) :
    Z ◁ α ∈ I.hom (Z ⊗ X) (Z ⊗ Y) ∧ α ▷ Z ∈ I.hom (X ⊗ Z) (Y ⊗ Z) :=
  ⟨I.whiskerLeft_mem Z hα, I.whiskerRight_mem hα Z⟩

/-- A tensor ideal that contains the identity of an object contains every morphism into that
object and every morphism out of it. -/
theorem mem_of_id_mem (I : TensorIdeal k C) {X : C} (h : 𝟙 X ∈ I.hom X X) {Y : C} :
    (∀ f : X ⟶ Y, f ∈ I.hom X Y) ∧ ∀ g : Y ⟶ X, g ∈ I.hom Y X :=
  ⟨fun f => by simpa using I.comp_mem_right h f, fun g => by simpa using I.comp_mem_left g h⟩

/-- A tensor ideal that contains the identity of the unit object contains every morphism. -/
theorem mem_of_id_tensorUnit_mem (I : TensorIdeal k C) (h : 𝟙 (𝟙_ C) ∈ I.hom (𝟙_ C) (𝟙_ C))
    {X Y : C} (f : X ⟶ Y) : f ∈ I.hom X Y := by
  have h₁ : 𝟙 (𝟙_ C) ⊗ₘ f ∈ I.hom (𝟙_ C ⊗ X) (𝟙_ C ⊗ Y) := I.tensorHom_mem_left h f
  have h₂ := I.comp_mem_left (λ_ X).inv (I.comp_mem_right h₁ (λ_ Y).hom)
  have e : (λ_ X).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ Y).hom = f := by
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rwa [e] at h₂

/-- Composition is well defined modulo a tensor ideal: if `f` and `f'` differ by a member and
`g` and `g'` differ by a member, then so do `f ≫ g` and `f' ≫ g'`. -/
theorem comp_sub_comp_mem (I : TensorIdeal k C) {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : f - f' ∈ I.hom X Y) (hg : g - g' ∈ I.hom Y Z) : f ≫ g - f' ≫ g' ∈ I.hom X Z := by
  have e : f ≫ g - f' ≫ g' = (f - f') ≫ g + f' ≫ (g - g') := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub]
    abel
  rw [e]
  exact (I.hom X Z).add_mem (I.comp_mem_right hf g) (I.comp_mem_left f' hg)

/-- The tensor product of morphisms is well defined modulo a tensor ideal: if `f` and `f'`
differ by a member and `g` and `g'` differ by a member, then so do `f ⊗ g` and `f' ⊗ g'`. -/
theorem tensor_sub_tensor_mem (I : TensorIdeal k C) {X Y Z T : C} {f f' : X ⟶ Y}
    {g g' : Z ⟶ T} (hf : f - f' ∈ I.hom X Y) (hg : g - g' ∈ I.hom Z T) :
    f ⊗ₘ g - f' ⊗ₘ g' ∈ I.hom (X ⊗ Z) (Y ⊗ T) := by
  have h₁ : f ⊗ₘ g = (f - f') ⊗ₘ g + f' ⊗ₘ g := by
    rw [← MonoidalPreadditive.add_tensor, sub_add_cancel]
  have h₂ : f' ⊗ₘ g = f' ⊗ₘ (g - g') + f' ⊗ₘ g' := by
    rw [← MonoidalPreadditive.tensor_add, sub_add_cancel]
  have e : f ⊗ₘ g - f' ⊗ₘ g' = (f - f') ⊗ₘ g + f' ⊗ₘ (g - g') := by
    rw [h₁, h₂]
    abel
  rw [e]
  exact (I.hom (X ⊗ Z) (Y ⊗ T)).add_mem (I.tensorHom_mem_left hf g)
    (I.tensorHom_mem_right f' hg)

/-- Every family of sets of morphisms is contained in a smallest tensor ideal: the
intersection of all the tensor ideals that contain it. -/
theorem exists_tensorIdeal_smallest (S : ∀ X Y : C, Set (X ⟶ Y)) :
    ∃ I : TensorIdeal k C, (∀ X Y : C, S X Y ⊆ I.hom X Y) ∧
      ∀ J : TensorIdeal k C, (∀ X Y : C, S X Y ⊆ J.hom X Y) →
        ∀ X Y : C, I.hom X Y ≤ J.hom X Y := by
  refine ⟨{ hom := fun X Y =>
              ⨅ J : {J : TensorIdeal k C // ∀ X Y : C, S X Y ⊆ J.hom X Y}, J.1.hom X Y
            comp_mem := fun {X Y Z α} hα β γ => ?_
            tensor_mem := fun {X Y Z T α} hα β => ?_ }, ?_, ?_⟩
  · rw [Submodule.mem_iInf] at hα
    exact ⟨(Submodule.mem_iInf _).2 fun J => (J.1.comp_mem (hα J) β γ).1,
      (Submodule.mem_iInf _).2 fun J => (J.1.comp_mem (hα J) β γ).2⟩
  · rw [Submodule.mem_iInf] at hα
    exact ⟨(Submodule.mem_iInf _).2 fun J => (J.1.tensor_mem (hα J) β).1,
      (Submodule.mem_iInf _).2 fun J => (J.1.tensor_mem (hα J) β).2⟩
  · exact fun X Y f hf => (Submodule.mem_iInf _).2 fun J => J.2 X Y hf
  · exact fun J hJ X Y =>
      iInf_le (fun J : {J : TensorIdeal k C // ∀ X Y : C, S X Y ⊆ J.hom X Y} => J.1.hom X Y)
        ⟨J, hJ⟩

end General

/-! ### The linear category of the integers -/

section Integers

variable (k : Type) [Field k]

/-- The linear category of the ordered group of integers: a one-dimensional space of morphisms
from `a` to `b` when `a ≤ b`, and only zero otherwise. -/
abbrev LinInt : Type :=
  (HomSystem.ofLE k k ℤ).Cat

variable {k}

/-- The morphism with a given value between two objects `a ≤ b`. -/
def LinInt.homOfLE {X Y : LinInt k} (h : X.as ≤ Y.as) (c : k) : X ⟶ Y :=
  HomSystem.homMk c (HomSystem.mem_ofLE_of_le h c)

variable (k)

/-- The tensor ideal of the linear category of the integers made of the morphisms from `a` to
`b` with `a + d ≤ b`. -/
def thresholdIdeal (d : ℕ) : TensorIdeal k (LinInt k) where
  hom X Y :=
    { carrier := {f | ¬ X.as + d ≤ Y.as → f = 0}
      add_mem' := fun ha hb h => by rw [ha h, hb h, add_zero]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c _ hx h => by rw [hx h, smul_zero] }
  comp_mem := fun {X Y Z α} hα β γ => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hXY : X.as + d ≤ Y.as
      · rw [HomSystem.eq_zero_of_not_le γ (by omega), Limits.zero_comp]
      · rw [hα hXY, Limits.comp_zero]
    · by_cases hXY : X.as + d ≤ Y.as
      · rw [HomSystem.eq_zero_of_not_le β (by omega), Limits.comp_zero]
      · rw [hα hXY, Limits.zero_comp]
  tensor_mem := fun {X Y Z T α} hα β => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hXY : X.as + d ≤ Y.as
      · have hZT : ¬ Z.as ≤ T.as := fun hZT => h (by
          simp only [HomSystem.tensorObj_as]
          omega)
        rw [HomSystem.eq_zero_of_not_le β hZT, MonoidalPreadditive.tensor_zero]
      · rw [hα hXY, MonoidalPreadditive.zero_tensor]
    · by_cases hXY : X.as + d ≤ Y.as
      · have hZT : ¬ Z.as ≤ T.as := fun hZT => h (by
          simp only [HomSystem.tensorObj_as]
          omega)
        rw [HomSystem.eq_zero_of_not_le β hZT, MonoidalPreadditive.zero_tensor]
      · rw [hα hXY, MonoidalPreadditive.tensor_zero]

/-- The members of the ideal of threshold `d`: the morphisms from `a` to `b` with `a + d ≤ b`,
and zero. -/
theorem mem_thresholdIdeal_iff (d : ℕ) {X Y : LinInt k} (f : X ⟶ Y) :
    f ∈ (thresholdIdeal k d).hom X Y ↔ (X.as + d ≤ Y.as ∨ f = 0) := by
  constructor
  · intro h
    by_cases hXY : X.as + d ≤ Y.as
    · exact Or.inl hXY
    · exact Or.inr (h hXY)
  · rintro (h | h)
    · exact fun hn => absurd h hn
    · rw [h]
      exact Submodule.zero_mem _

/-- The ideals of different thresholds are different: they form a strictly decreasing chain. -/
theorem thresholdIdeal_injective : Function.Injective (thresholdIdeal k) := by
  intro d e h
  have key : ∀ d e : ℕ, thresholdIdeal k d = thresholdIdeal k e → e ≤ d := by
    intro d e h
    let X : LinInt k := ⟨0⟩
    let Y : LinInt k := ⟨d⟩
    have hXY : X.as + d ≤ Y.as := by simp [X, Y]
    have hf : LinInt.homOfLE (by simp [X, Y]) 1 ∈ (thresholdIdeal k d).hom X Y :=
      (mem_thresholdIdeal_iff k d _).2 (Or.inl hXY)
    rw [h, mem_thresholdIdeal_iff] at hf
    rcases hf with hf | hf
    · simpa [X, Y] using hf
    · exact absurd (congrArg Subtype.val hf) (by simp [LinInt.homOfLE])
  exact le_antisymm (key e d h.symm) (key d e h)

/-- Classification of the tensor ideals of the linear category of the integers: a tensor
ideal is zero, or it is made of the morphisms from `a` to `b` with `a + d ≤ b` for one natural
number `d`. -/
theorem tensorIdeal_linInt_classification (I : TensorIdeal k (LinInt k)) :
    (∀ (X Y : LinInt k) (f : X ⟶ Y), f ∈ I.hom X Y → f = 0) ∨
      ∃ d : ℕ, ∀ (X Y : LinInt k) (f : X ⟶ Y), f ∈ I.hom X Y ↔ (X.as + d ≤ Y.as ∨ f = 0) := by
  by_cases h0 : ∀ (X Y : LinInt k) (f : X ⟶ Y), f ∈ I.hom X Y → f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  have hex : ∃ d : ℕ, ∃ (X Y : LinInt k) (f : X ⟶ Y),
      f ∈ I.hom X Y ∧ f ≠ 0 ∧ Y.as = X.as + d := by
    push Not at h0
    obtain ⟨X, Y, f, hf, hne⟩ := h0
    have hle : X.as ≤ Y.as := by
      by_contra hle
      exact hne (HomSystem.eq_zero_of_not_le f hle)
    exact ⟨(Y.as - X.as).toNat, X, Y, f, hf, hne, by omega⟩
  classical
  refine ⟨Nat.find hex, fun X Y f => ⟨fun hf => ?_, ?_⟩⟩
  · by_cases hne : f = 0
    · exact Or.inr hne
    · refine Or.inl ?_
      have hle : X.as ≤ Y.as := by
        by_contra hle
        exact hne (HomSystem.eq_zero_of_not_le f hle)
      have hmin : Nat.find hex ≤ (Y.as - X.as).toNat :=
        Nat.find_min' hex ⟨X, Y, f, hf, hne, by omega⟩
      omega
  · rintro (hXY | rfl)
    · obtain ⟨X₁, Y₁, f₁, hf₁, hne₁, hY₁⟩ := Nat.find_spec hex
      have hc : f₁.1 ≠ 0 := fun hc => hne₁ (HomSystem.hom_ext hc)
      let W : LinInt k := ⟨X.as - X₁.as⟩
      have hW : (W ⊗ X₁).as = X.as := by simp [W]
      have hW' : (W ⊗ Y₁).as ≤ Y.as := by
        simp only [HomSystem.tensorObj_as, W]
        omega
      have hmem := comp_comp_mem I (LinInt.homOfLE (le_of_eq hW.symm) 1)
        (I.whiskerLeft_mem W hf₁) (LinInt.homOfLE hW' (f₁.1⁻¹ * f.1))
      have e : LinInt.homOfLE (le_of_eq hW.symm) 1 ≫ W ◁ f₁ ≫
          LinInt.homOfLE hW' (f₁.1⁻¹ * f.1) = f :=
        HomSystem.hom_ext (by
          simp only [HomSystem.comp_val, HomSystem.whiskerLeft_val, LinInt.homOfLE,
            HomSystem.homMk_val, one_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul])
      rwa [e] at hmem
    · exact Submodule.zero_mem _

/-- In the linear category of the integers, the morphisms whose trace against every morphism
in the opposite direction vanishes are the members of the ideal of threshold `1`: the
morphisms between different objects. -/
theorem forall_leftTrace_comp_eq_zero_iff {X Y : LinInt k} (f : X ⟶ Y) :
    (∀ g : Y ⟶ X, PivotalCategoryB.leftTrace (f ≫ g) = 0) ↔ f ∈ (thresholdIdeal k 1).hom X Y := by
  rw [mem_thresholdIdeal_iff]
  constructor
  · intro h
    by_cases hYX : Y.as ≤ X.as
    · refine Or.inr (HomSystem.hom_ext ?_)
      have := congrArg Subtype.val (h (LinInt.homOfLE hYX 1))
      simpa [LinInt.homOfLE] using this
    · exact Or.inl (by
        simp only [Nat.cast_one]
        omega)
  · rintro (h | rfl) g
    · rw [HomSystem.eq_zero_of_not_le g (by
        simp only [Nat.cast_one] at h
        omega), Limits.comp_zero]
      exact HomSystem.hom_ext (by simp)
    · rw [Limits.zero_comp]
      exact HomSystem.hom_ext (by simp)

end Integers

/-! ### The linear category of the natural numbers -/

section Naturals

/-- The linear category of the ordered monoid of natural numbers. -/
abbrev LinNat (k : Type) [Field k] : Type :=
  (HomSystem.ofLE k k ℕ).Cat

/-- The morphisms of the linear category of the natural numbers that factor through the unit
object are stable under composition with arbitrary morphisms and under tensor products with
each other, but they are not the members of a tensor ideal: the identity of the unit object is
such a morphism, and its tensor product with the identity of the object `1` is not. -/
theorem not_exists_tensorIdeal_unit_source (k : Type) [Field k] :
    ¬ ∃ I : TensorIdeal k (LinNat k),
        ∀ (X Y : LinNat k) (f : X ⟶ Y), f ∈ I.hom X Y ↔ (X.as = 0 ∨ f = 0) := by
  rintro ⟨I, hI⟩
  let U : LinNat k := ⟨0⟩
  let V : LinNat k := ⟨1⟩
  have h₁ : 𝟙 U ∈ I.hom U U := (hI U U (𝟙 U)).2 (Or.inl rfl)
  have h₂ : 𝟙 U ⊗ₘ 𝟙 V ∈ I.hom (U ⊗ V) (U ⊗ V) := (I.tensor_mem h₁ (𝟙 V)).1
  rcases (hI _ _ _).1 h₂ with h | h
  · simp [U, V] at h
  · have := congrArg Subtype.val h
    simp at this

/-- The morphisms of the linear category of the natural numbers whose source is not the unit
object are stable under tensor products with arbitrary morphisms and under composition with a
morphism after them, but they are not the members of a tensor ideal: composing the identity of
the object `1` with the generator from `0` to `1` before it leaves them. -/
theorem not_exists_tensorIdeal_positive_source (k : Type) [Field k] :
    ¬ ∃ I : TensorIdeal k (LinNat k),
        ∀ (X Y : LinNat k) (f : X ⟶ Y), f ∈ I.hom X Y ↔ (1 ≤ X.as ∨ f = 0) := by
  rintro ⟨I, hI⟩
  let U : LinNat k := ⟨0⟩
  let V : LinNat k := ⟨1⟩
  let γ : U ⟶ V := HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le (Nat.zero_le 1) 1)
  have h₁ : 𝟙 V ∈ I.hom V V := (hI V V (𝟙 V)).2 (Or.inl le_rfl)
  have h₂ : γ ≫ 𝟙 V ∈ I.hom U V := I.comp_mem_left γ h₁
  rcases (hI _ _ _).1 h₂ with h | h
  · simp [U] at h
  · have := congrArg Subtype.val h
    simp [γ] at this

end Naturals

/-! ### The linear category of the ordinals -/

section Ordinals

open Ordinal

/-- The linear category of the ordered monoid of ordinals, whose tensor product is not
symmetric: `1 + ω = ω` and `ω + 1` are different objects. -/
abbrev LinOrd (k : Type) [Field k] : Type 1 :=
  (HomSystem.ofLE k k Ordinal.{0}).Cat

/-- The morphisms from `a` to `b` with `a + 1 ≤ b` of the linear category of the ordinals are
stable under composition and under tensor products with arbitrary morphisms on the left, but
they are not the members of a tensor ideal: the generator from `0` to `1` is such a morphism,
and its tensor product with the identity of `ω` on the right is a non-zero morphism from `ω`
to `1 + ω = ω`. -/
theorem not_exists_tensorIdeal_succ_le (k : Type) [Field k] :
    ¬ ∃ I : TensorIdeal k (LinOrd k),
        ∀ (X Y : LinOrd k) (f : X ⟶ Y), f ∈ I.hom X Y ↔ (X.as + 1 ≤ Y.as ∨ f = 0) := by
  rintro ⟨I, hI⟩
  let U : LinOrd k := ⟨0⟩
  let V : LinOrd k := ⟨1⟩
  let W : LinOrd k := ⟨ω⟩
  let γ : U ⟶ V := HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le zero_le 1)
  have h₁ : γ ∈ I.hom U V := (hI U V γ).2 (Or.inl (by simp [U, V]))
  have h₂ : γ ⊗ₘ 𝟙 W ∈ I.hom (U ⊗ W) (V ⊗ W) := (I.tensor_mem h₁ (𝟙 W)).1
  rcases (hI _ _ _).1 h₂ with h | h
  · simp only [HomSystem.tensorObj_as, U, V, W, zero_add, one_add_omega0] at h
    exact (lt_add_one ω).not_ge h
  · have := congrArg Subtype.val h
    simp [γ] at this

end Ordinals

/-! ### The reversed natural numbers and the free monoid -/

section OneSided

/-- The linear category of the natural numbers in the reversed order: a non-zero morphism from
`a` to `b` exists exactly when `b ≤ a`. -/
abbrev LinNatDual (k : Type) [Field k] : Type :=
  (HomSystem.ofLE k k ℕᵒᵈ).Cat

/-- The morphisms whose target is not the unit object are stable under tensor products and under
composition with a morphism before them, but they are not the members of a tensor ideal:
composing the identity of the object `1` with the generator from `1` to `0` leaves them. -/
theorem not_exists_tensorIdeal_positive_target (k : Type) [Field k] :
    ¬ ∃ I : TensorIdeal k (LinNatDual k),
        ∀ (X Y : LinNatDual k) (f : X ⟶ Y),
          f ∈ I.hom X Y ↔ (1 ≤ OrderDual.ofDual Y.as ∨ f = 0) := by
  rintro ⟨I, hI⟩
  let U : LinNatDual k := ⟨OrderDual.toDual 0⟩
  let V : LinNatDual k := ⟨OrderDual.toDual 1⟩
  let β : V ⟶ U := HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le
    (OrderDual.toDual_le_toDual.2 (Nat.zero_le 1)) 1)
  have h₁ : 𝟙 V ∈ I.hom V V := (hI V V (𝟙 V)).2 (Or.inl le_rfl)
  have h₂ : 𝟙 V ≫ β ∈ I.hom V U := I.comp_mem_right h₁ β
  rcases (hI _ _ _).1 h₂ with h | h
  · simp [U] at h
  · rw [Category.id_comp] at h
    exact one_ne_zero (congrArg Subtype.val h : (1 : k) = 0)

/-- The linear category of the free monoid on two letters, written additively: one object for
each word, no non-zero morphism between different words, and concatenation as tensor product. -/
abbrev LinWord (k : Type) [Field k] : Type :=
  (HomSystem.discrete k k (FreeAddMonoid Bool)).Cat

/-- The morphisms of the words that begin with the first letter are stable under composition and
under tensor products on the right, but they are not the members of a tensor ideal: tensoring
with the second letter on the left gives a word that begins with the second letter. -/
theorem not_exists_tensorIdeal_first_letter (k : Type) [Field k] :
    ¬ ∃ I : TensorIdeal k (LinWord k),
        ∀ (X Y : LinWord k) (f : X ⟶ Y),
          f ∈ I.hom X Y ↔ (X.as.toList.head? = some true ∨ f = 0) := by
  rintro ⟨I, hI⟩
  let U : LinWord k := ⟨FreeAddMonoid.of true⟩
  let V : LinWord k := ⟨FreeAddMonoid.of false⟩
  have h₁ : 𝟙 U ∈ I.hom U U := (hI U U (𝟙 U)).2 (Or.inl (by simp [U]))
  have h₂ : 𝟙 V ⊗ₘ 𝟙 U ∈ I.hom (V ⊗ U) (V ⊗ U) := (I.tensor_mem h₁ (𝟙 V)).2
  rcases (hI _ _ _).1 h₂ with h | h
  · simp [U, V] at h
  · have := congrArg Subtype.val h
    simp at this

end OneSided

end TensorIdealSanity

end CategoryTheory
