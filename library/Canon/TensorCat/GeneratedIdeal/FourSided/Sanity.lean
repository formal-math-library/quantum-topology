/-
Tests for four-sided ideals.
-/
import Canon.TensorCat.GeneratedIdeal.FourSided
import Canon.Lemmas.TensorCat.HomSystem
import Canon.TensorCat.TensorIdeal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Order.Monoid.OrderDual
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Tests: four-sided ideals

* In every preadditive monoidal category the multiples of an integer form a four-sided ideal, and
  so do the morphisms that an additive monoidal functor sends to zero.
* For abelian groups and the integer `2` this is neither zero nor everything, and no field acts.
* A four-sided ideal is stable under whiskering, the tensor product is well defined modulo it, and
  it has every morphism as a member when it has the identity of the unit.
* In a linear category over a field the four-sided ideals are the tensor ideals.
* Five families that are stable under all but one of the four operations, or under tensor products
  of members only, are no four-sided ideals.  They live in categories that have one object for each
  element of an ordered monoid and the integers as morphisms.
-/

namespace FurtherNotions.FourSidedIdealTest

open CategoryTheory MonoidalCategory TensorCat

universe w v u v' u'

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The multiples of an integer form a four-sided ideal. -/
theorem exists_multiples (n : ℤ) :
    ∃ I : FourSidedIdeal C, ∀ (X Y : C) (f : X ⟶ Y), f ∈ I.hom X Y ↔ ∃ g, n • g = f :=
  ⟨{ hom := fun X Y => (zsmulAddGroupHom n : (X ⟶ Y) →+ (X ⟶ Y)).range
     comp_mem_right := by
       rintro X Y Z _ ⟨f, rfl⟩ g
       exact ⟨f ≫ g, by simp⟩
     comp_mem_left := by
       rintro X Y Z _ ⟨f, rfl⟩ g
       exact ⟨g ≫ f, by simp⟩
     tensor_mem_right := by
       rintro X Y X' Y' _ ⟨f, rfl⟩ g
       exact ⟨f ⊗ₘ g, (map_zsmul (AddMonoidHom.mk' (· ⊗ₘ g) fun a b =>
         MonoidalPreadditive.add_tensor a b g) n f).symm⟩
     tensor_mem_left := by
       rintro X Y X' Y' _ ⟨f, rfl⟩ g
       exact ⟨g ⊗ₘ f, (map_zsmul (AddMonoidHom.mk' (g ⊗ₘ ·) fun a b =>
         MonoidalPreadditive.tensor_add g a b) n f).symm⟩ }, fun _ _ _ => Iff.rfl⟩

/-- The morphisms that an additive monoidal functor sends to zero form a four-sided ideal. -/
theorem exists_kernel {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
    [MonoidalPreadditive D] (F : C ⥤ D) [F.Additive] [F.Monoidal] :
    ∃ I : FourSidedIdeal C, ∀ (X Y : C) (f : X ⟶ Y), f ∈ I.hom X Y ↔ F.map f = 0 :=
  ⟨{ hom := fun X Y => (F.mapAddHom : (X ⟶ Y) →+ (F.obj X ⟶ F.obj Y)).ker
     comp_mem_right := fun {X Y Z f} (hf : F.map f = 0) g =>
       (F.map_comp f g).trans (by rw [hf, Limits.zero_comp])
     comp_mem_left := fun {X Y Z f} (hf : F.map f = 0) g =>
       (F.map_comp g f).trans (by rw [hf, Limits.comp_zero])
     tensor_mem_right := fun {X Y X' Y' f} (hf : F.map f = 0) g =>
       (Functor.Monoidal.map_tensor F f g).trans (by simp [hf])
     tensor_mem_left := fun {X Y X' Y' f} (hf : F.map f = 0) g =>
       (Functor.Monoidal.map_tensor F g f).trans (by simp [hf]) }, fun _ _ _ => Iff.rfl⟩

/-- A member stays a member when it is whiskered with an object, on either side. -/
theorem whisker_mem (I : FourSidedIdeal C) {X Y : C} {f : X ⟶ Y} (hf : f ∈ I.hom X Y) (Z : C) :
    Z ◁ f ∈ I.hom (Z ⊗ X) (Z ⊗ Y) ∧ f ▷ Z ∈ I.hom (X ⊗ Z) (Y ⊗ Z) := by
  rw [← id_tensorHom, ← tensorHom_id]
  exact ⟨I.tensor_mem_left hf _, I.tensor_mem_right hf _⟩

/-- Morphisms that are congruent modulo a four-sided ideal have congruent tensor products and
congruent composites, so there is a quotient category. -/
theorem sub_mem (I : FourSidedIdeal C) {X Y X' Y' Z : C} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    {h h' : Y ⟶ Z} (hf : f - f' ∈ I.hom X Y) (hg : g - g' ∈ I.hom X' Y')
    (hh : h - h' ∈ I.hom Y Z) :
    f ⊗ₘ g - f' ⊗ₘ g' ∈ I.hom (X ⊗ X') (Y ⊗ Y') ∧ f ≫ h - f' ≫ h' ∈ I.hom X Z := by
  constructor
  · have e : f ⊗ₘ g - f' ⊗ₘ g' = (f - f') ⊗ₘ g + f' ⊗ₘ (g - g') := by
      rw [sub_eq_add_neg f, sub_eq_add_neg g, MonoidalPreadditive.add_tensor,
        MonoidalPreadditive.tensor_add]
      have h1 : (-f') ⊗ₘ g = -(f' ⊗ₘ g) :=
        map_neg (AddMonoidHom.mk' (· ⊗ₘ g) fun a b => MonoidalPreadditive.add_tensor a b g) f'
      have h2 : f' ⊗ₘ (-g') = -(f' ⊗ₘ g') :=
        map_neg (AddMonoidHom.mk' (f' ⊗ₘ ·) fun a b => MonoidalPreadditive.tensor_add f' a b) g'
      rw [h1, h2]
      abel
    rw [e]
    exact add_mem (I.tensor_mem_right hf g) (I.tensor_mem_left hg f')
  · have e : f ≫ h - f' ≫ h' = (f - f') ≫ h + f' ≫ (h - h') := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub]
      abel
    rw [e]
    exact add_mem (I.comp_mem_right hf h) (I.comp_mem_left hh f')

/-- A four-sided ideal with the identity of the unit as a member has all morphisms as members. -/
theorem mem_of_id_unit_mem (I : FourSidedIdeal C) (h : 𝟙 (𝟙_ C) ∈ I.hom (𝟙_ C) (𝟙_ C)) {X Y : C}
    (f : X ⟶ Y) : f ∈ I.hom X Y := by
  have h1 := I.comp_mem_left (I.comp_mem_right (I.tensor_mem_right h f) (λ_ Y).hom) (λ_ X).inv
  rwa [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc] at h1

end General

/-- The even multiples of morphisms of abelian groups: an ideal that has neither only the zero
morphisms nor all morphisms as members. -/
theorem exists_even :
    ∃ I : FourSidedIdeal (ModuleCat.{0} ℤ),
      (2 : ℤ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ∈ I.hom _ _ ∧ (2 : ℤ) • 𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ≠ 0 ∧
        𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ∉ I.hom _ _ := by
  obtain ⟨I, hI⟩ := exists_multiples (C := ModuleCat.{0} ℤ) 2
  have key (f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ _) : ∃ c : ℤ, f.hom (1 : ℤ) = c := ⟨_, rfl⟩
  refine ⟨I, (hI _ _ _).2 ⟨_, rfl⟩, fun h => ?_, fun h => ?_⟩
  · exact two_ne_zero (α := ℤ)
      (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ _ => f.hom (1 : ℤ)) h)
  · obtain ⟨g, hg⟩ := (hI _ _ _).1 h
    obtain ⟨c, hc⟩ := key g
    have h1 : (2 : ℤ) • g.hom (1 : ℤ) = (1 : ℤ) :=
      congrArg (fun f : 𝟙_ (ModuleCat.{0} ℤ) ⟶ 𝟙_ _ => f.hom (1 : ℤ)) hg
    rw [hc] at h1
    have h2 : 2 * c = 1 := h1
    omega

/-- In a linear category over a field the four-sided ideals are the tensor ideals: they have the
same members. -/
theorem exists_equiv_tensorIdeal (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] :
    ∃ e : FourSidedIdeal C ≃ TensorIdeal k C, ∀ (I : FourSidedIdeal C) (X Y : C) (f : X ⟶ Y),
      f ∈ (e I).hom X Y ↔ f ∈ I.hom X Y :=
  ⟨{ toFun := fun I =>
      { hom := fun X Y =>
          { I.hom X Y with
            smul_mem' := fun c f hf => by
              have h := I.comp_mem_right hf (c • 𝟙 Y)
              rwa [Linear.comp_smul, Category.comp_id] at h }
        comp_mem := fun hf g h => ⟨I.comp_mem_left hf h, I.comp_mem_right hf g⟩
        tensor_mem := fun hf g => ⟨I.tensor_mem_right hf g, I.tensor_mem_left hf g⟩ }
     invFun := fun I =>
      { hom := fun X Y => (I.hom X Y).toAddSubgroup
        comp_mem_right := fun hf g => (I.comp_mem hf g 0).2
        comp_mem_left := fun hf g => (I.comp_mem hf 0 g).1
        tensor_mem_right := fun hf g => (I.tensor_mem hf g).1
        tensor_mem_left := fun hf g => (I.tensor_mem hf g).2 }
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ _ _ => Iff.rfl⟩

/-! ### One operation left out -/

/-- The natural numbers as objects, the integers as morphisms from `a` to `b` when `a ≤ b`, and
only zero otherwise; the tensor product of objects is their sum. -/
abbrev IntNat : Type := (HomSystem.ofLE ℤ ℤ ℕ).Cat

/-- The morphisms out of the unit are stable under composition and under tensor products with each
other, but not under tensor products with arbitrary morphisms. -/
theorem not_exists_source_zero :
    ¬ ∃ I : FourSidedIdeal IntNat, ∀ (X Y : IntNat) (f : X ⟶ Y),
      f ∈ I.hom X Y ↔ (X.as = 0 ∨ f = 0) := by
  rintro ⟨I, hI⟩
  rcases (hI _ _ _).1 (I.tensor_mem_right ((hI ⟨0⟩ ⟨0⟩ (𝟙 _)).2 (Or.inl rfl)) (𝟙 ⟨1⟩)) with h | h
  · simp at h
  · simpa using congrArg Subtype.val h

/-- The morphisms out of the other objects are stable under tensor products and under composition
after them, but not before them. -/
theorem not_exists_source_pos :
    ¬ ∃ I : FourSidedIdeal IntNat, ∀ (X Y : IntNat) (f : X ⟶ Y),
      f ∈ I.hom X Y ↔ (1 ≤ X.as ∨ f = 0) := by
  rintro ⟨I, hI⟩
  have h1 := I.comp_mem_left ((hI ⟨1⟩ ⟨1⟩ (𝟙 _)).2 (Or.inl le_rfl))
    (HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le (Nat.zero_le 1) 1) : (⟨0⟩ : IntNat) ⟶ ⟨1⟩)
  rcases (hI _ _ _).1 h1 with h | h
  · simp at h
  · simpa using congrArg Subtype.val h

/-- The same for the natural numbers in the reversed order: the morphisms whose target is not the
unit are stable under composition before them, but not after them. -/
theorem not_exists_target_pos :
    ¬ ∃ I : FourSidedIdeal (HomSystem.ofLE ℤ ℤ ℕᵒᵈ).Cat,
      ∀ (X Y : (HomSystem.ofLE ℤ ℤ ℕᵒᵈ).Cat) (f : X ⟶ Y),
        f ∈ I.hom X Y ↔ (1 ≤ OrderDual.ofDual Y.as ∨ f = 0) := by
  rintro ⟨I, hI⟩
  have h1 := I.comp_mem_right
    ((hI ⟨OrderDual.toDual 1⟩ ⟨OrderDual.toDual 1⟩ (𝟙 _)).2 (Or.inl le_rfl))
    (HomSystem.homMk 1 (HomSystem.mem_ofLE_of_le
      (OrderDual.toDual_le_toDual.2 (Nat.zero_le 1)) 1) : _ ⟶ ⟨OrderDual.toDual 0⟩)
  rcases (hI _ _ _).1 h1 with h | h
  · simp at h
  · rw [Category.id_comp] at h
    exact one_ne_zero (congrArg Subtype.val h : (1 : ℤ) = 0)

/-- The ordinals as objects.  The morphisms from `a` to `b` with `a + 1 ≤ b` are stable under
composition and under tensor products on the left, but not on the right: `1 + ω = ω`. -/
theorem not_exists_succ_le :
    ¬ ∃ I : FourSidedIdeal (HomSystem.ofLE ℤ ℤ Ordinal.{0}).Cat,
      ∀ (X Y : (HomSystem.ofLE ℤ ℤ Ordinal.{0}).Cat) (f : X ⟶ Y),
        f ∈ I.hom X Y ↔ (X.as + 1 ≤ Y.as ∨ f = 0) := by
  rintro ⟨I, hI⟩
  have h1 := I.tensor_mem_right ((hI ⟨0⟩ ⟨1⟩ (HomSystem.homMk 1
    (HomSystem.mem_ofLE_of_le zero_le 1))).2 (Or.inl (by simp))) (𝟙 ⟨Ordinal.omega0⟩)
  rcases (hI _ _ _).1 h1 with h | h
  · simp only [HomSystem.tensorObj_as, zero_add, Ordinal.one_add_omega0] at h
    exact (lt_add_one Ordinal.omega0).not_ge h
  · simpa using congrArg Subtype.val h

/-- The words in two letters as objects, with concatenation as tensor product and no morphisms
between different words.  The morphisms of the words that begin with the first letter are stable
under composition and under tensor products on the right, but not on the left. -/
theorem not_exists_first_letter :
    ¬ ∃ I : FourSidedIdeal (HomSystem.discrete ℤ ℤ (FreeAddMonoid Bool)).Cat,
      ∀ (X Y : (HomSystem.discrete ℤ ℤ (FreeAddMonoid Bool)).Cat) (f : X ⟶ Y),
        f ∈ I.hom X Y ↔ (X.as.toList.head? = some true ∨ f = 0) := by
  rintro ⟨I, hI⟩
  have h1 := I.tensor_mem_left ((hI ⟨FreeAddMonoid.of true⟩ ⟨FreeAddMonoid.of true⟩ (𝟙 _)).2
    (Or.inl (by simp))) (𝟙 ⟨FreeAddMonoid.of false⟩)
  rcases (hI _ _ _).1 h1 with h | h
  · simp at h
  · simpa using congrArg Subtype.val h

end FurtherNotions.FourSidedIdealTest
