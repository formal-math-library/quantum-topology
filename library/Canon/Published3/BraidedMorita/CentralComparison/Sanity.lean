/-
Tests for left actions through the Drinfeld centre.
-/
import Canon.Published3.BraidedMorita.CentralComparison
import Canon.TensorCat.Picard.InducedBimodule
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Tests for left actions through the Drinfeld centre

* For a braided category, acting on itself from both sides, the braiding compares the two actions,
  and the bimodule category is the regular one.
* A left module category over a braided category is a bimodule category as in the literature.
* The two actions of a monoid on itself can be compared exactly when the monoid is commutative.
-/

namespace Published3.CentralComparison

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

/-- The structure of a bimodule category is determined by the middle associators. -/
theorem bimoduleCategory_ext {A C M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} C]
    [MonoidalCategory C] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction C M]
    {S T : BimoduleCategory A C M} (h : ∀ (a : A) (m : M) (c : C),
      (S.middleAssocIso a m c).hom = (T.middleAssocIso a m c).hom) : S = T := by
  cases S
  cases T
  congr
  funext a m c
  exact Iso.ext (h a m c)

section Braided

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- For a braided category `C`, embedded in its centre, the braiding compares the two actions of
`C` on itself, and the bimodule category is the regular one. -/
theorem exists_eq_regular :
    ∃ κ : CentralComparison (Center.ofBraided C) C, (∀ a m : C, κ.iso a m = β_ a m) ∧
      κ.bimoduleCategory = regularBimoduleCategory C := by
  refine ⟨⟨fun a m => β_ a m, fun {a a' m m'} f g => ?_, fun a b m => ?_, fun m => ?_⟩,
    fun _ _ => rfl, ?_⟩
  · exact BraidedCategory.braiding_naturality f g
  · change (α_ a b m).hom ≫ a ◁ (β_ b m).hom ≫ (β_ a (m ⊗ b)).hom =
      (β_ (a ⊗ b) m).hom ≫ m ◁ (𝟙 (a ⊗ b) ≫ (β_ a b).hom) ≫ (α_ m b a).inv
    simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  · change (β_ (𝟙_ C) m).hom ≫ m ◁ 𝟙 (𝟙_ C) ≫ (ρ_ m).hom = (λ_ m).hom
    simp
  · refine bimoduleCategory_ext fun a m c => ?_
    change (β_ a m).hom ▷ c ≫ ((α_ m a c).hom ≫ m ◁ (β_ a c).hom ≫ (α_ m c a).inv) ≫
      (β_ a (m ⊗ c)).inv = (α_ a m c).hom
    rw [← cancel_mono (β_ a (m ⊗ c)).hom]
    simp

/-- A left module category over a braided category `C`, with the right action given by the
inverse braiding. -/
theorem exists_eq_braided (M : Type u) [Category.{v} M] [MonoidalLeftAction C M] :
    letI := @braidedRightAction C _ _ (reverseBraiding C) M _ _
    ∃ κ : CentralComparison (Center.ofBraided C) M,
      (∀ (a : C) (m : M), κ.iso a m = Iso.refl (a ⊙ₗ m)) ∧
        κ.bimoduleCategory = @braidedBimoduleCategory C _ _ (reverseBraiding C) M _ _ := by
  let := @braidedRightAction C _ _ (reverseBraiding C) M _ _
  refine ⟨⟨fun a m => Iso.refl (a ⊙ₗ m), fun {a a' m m'} f g => ?_, fun a b m => ?_,
    fun m => ?_⟩, fun _ _ => rfl, ?_⟩
  · change (f ⊙ₗₘ g) ≫ 𝟙 (a' ⊙ₗ m') = 𝟙 (a ⊙ₗ m) ≫ a ⊴ₗ g ≫ f ⊵ₗ m'
    rw [Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHom_def']
  · change (αₗ a b m).hom ≫ a ⊴ₗ 𝟙 (b ⊙ₗ m) ≫ 𝟙 (a ⊙ₗ (b ⊙ₗ m)) =
      𝟙 ((a ⊗ b) ⊙ₗ m) ≫ (𝟙 (a ⊗ b) ≫ (β_ a b).hom) ⊵ₗ m ≫ (β_ a b).inv ⊵ₗ m ≫ (αₗ a b m).hom
    simp
  · change 𝟙 (𝟙_ C ⊙ₗ m) ≫ 𝟙 (𝟙_ C) ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom
    simp
  · refine bimoduleCategory_ext fun a m c => ?_
    change c ⊴ₗ 𝟙 (a ⊙ₗ m) ≫ (((αₗ c a m).inv ≫ (β_ c a).hom ⊵ₗ m) ≫ (β_ a c).hom ⊵ₗ m ≫
        (β_ a c).inv ⊵ₗ m ≫ (αₗ a c m).hom) ≫ 𝟙 (a ⊙ₗ (c ⊙ₗ m)) =
      (αₗ c a m).inv ≫ (β_ c a).hom ⊵ₗ m ≫ (αₗ a c m).hom
    simp

end Braided

/-- The left and the right action of a monoid on itself can be compared through its centre exactly
when the monoid is commutative. -/
theorem exists_discrete_iff (G : Type u) [Monoid G] :
    (∃ (F : Discrete G ⥤ Center (Discrete G)) (_ : F.Monoidal),
      Nonempty (CentralComparison F (Discrete G))) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · rintro ⟨F, _, ⟨κ⟩⟩ a b
    have h1 : a * 1 = 1 * (F.obj ⟨a⟩).1.as := Discrete.eq_of_hom (κ.iso ⟨a⟩ ⟨1⟩).hom
    have h2 : (F.obj ⟨a⟩).1.as * b = b * (F.obj ⟨a⟩).1.as :=
      Discrete.eq_of_hom ((F.obj ⟨a⟩).2.β ⟨b⟩).hom
    rwa [← one_mul (F.obj ⟨a⟩).1.as, ← h1, mul_one] at h2
  · intro h
    let : BraidedCategory (Discrete G) :=
      { braiding := fun X Y => Discrete.eqToIso (h X.as Y.as) }
    obtain ⟨κ, _⟩ := exists_eq_regular (Discrete G)
    exact ⟨_, _, ⟨κ⟩⟩

end Published3.CentralComparison
