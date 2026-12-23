import Canon.TensorCat.Component
import Canon.Lemmas.TensorCat.Component
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.SingleObj

/-!
# Tests for component subcategories

General properties of `TensorCat.componentSubcategory` (the statements of Remark 4.3.4 of
Etingof–Gelaki–Nikshych–Ostrik that make sense in a monoidal category), the agreement with
the form `𝟙ₚ ⊗ C ⊗ 𝟙_q`, and worked examples.
-/

namespace TensorCat

namespace ComponentSanity

open CategoryTheory MonoidalCategory Limits

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The components are closed under isomorphism. -/
theorem mem_of_iso {p q : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} (e : X ≅ Y)
    (h : componentSubcategory p q X) : componentSubcategory p q Y := by
  constructor
  · have := whisker_exchange p e.inv
    calc p ▷ Y = p ▷ Y ≫ 𝟙_ C ◁ e.inv ≫ 𝟙_ C ◁ e.hom := by
          rw [← MonoidalCategory.whiskerLeft_comp]; simp
      _ = 𝟙 _ := by
          rw [← whisker_exchange_assoc, h.1, Category.id_comp,
            ← MonoidalCategory.whiskerLeft_comp]; simp
  · calc Y ◁ q = e.inv ▷ 𝟙_ C ≫ e.hom ▷ 𝟙_ C ≫ Y ◁ q := by
          rw [← comp_whiskerRight_assoc]; simp
      _ = 𝟙 _ := by
          rw [← whisker_exchange, h.2, Category.id_comp, ← comp_whiskerRight]; simp

/-- The components are closed under subobjects. -/
theorem mem_of_mono {p q : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} (f : X ⟶ Y) [Mono f]
    (h : componentSubcategory p q Y) : componentSubcategory p q X :=
  componentSubcategory_of_mono f h

/-- The components are closed under quotients. -/
theorem mem_of_epi {p q : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} (f : X ⟶ Y) [Epi f]
    (h : componentSubcategory p q X) : componentSubcategory p q Y :=
  componentSubcategory_of_epi f h

/-- Every object lies in the component cut out by the identity of the unit on both sides:
when the unit is not decomposed there is one component, the whole category. -/
theorem mem_id_id (X : C) : componentSubcategory (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) X := by
  constructor <;> simp

/-- The unit object lies in the `(p, q)` component exactly when `p` and `q` are identities. -/
theorem unit_mem_iff (p q : 𝟙_ C ⟶ 𝟙_ C) :
    componentSubcategory p q (𝟙_ C) ↔ p = 𝟙 _ ∧ q = 𝟙 _ := by
  unfold componentSubcategory
  rw [whiskerRight_id, id_whiskerLeft]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, ?_⟩
    · have := congrArg (fun f => (ρ_ (𝟙_ C)).inv ≫ f ≫ (ρ_ (𝟙_ C)).hom) h₁
      simpa using this
    · have := congrArg (fun f => (λ_ (𝟙_ C)).inv ≫ f ≫ (λ_ (𝟙_ C)).hom) h₂
      simpa using this
  · rintro ⟨rfl, rfl⟩
    simp

/-- The tensor product maps `C_pq × C_rs` to `C_ps`. -/
theorem tensor_mem {p q r s : 𝟙_ C ⟶ 𝟙_ C} {X Y : C}
    (hX : componentSubcategory p q X) (hY : componentSubcategory r s Y) :
    componentSubcategory p s (X ⊗ Y) := by
  constructor
  · rw [whiskerRight_tensor, hX.1]; simp
  · rw [tensor_whiskerLeft, hY.2]; simp

/-- The tensor product of `C_pq` and `C_rs` is zero when `q` and `r` are orthogonal, in
particular for distinct summands of the unit. -/
theorem tensor_isZero [Preadditive C] [MonoidalPreadditive C] {p q r s : 𝟙_ C ⟶ 𝟙_ C} {X Y : C}
    (hX : componentSubcategory p q X) (hY : componentSubcategory r s Y) (hqr : q ≫ r = 0) :
    IsZero (X ⊗ Y) := by
  have h₁ : X ◁ (q ▷ Y) = 𝟙 _ := by
    have : (X ◁ q) ▷ Y = (α_ X (𝟙_ C) Y).hom ≫ X ◁ (q ▷ Y) ≫ (α_ X (𝟙_ C) Y).inv := by simp
    rw [hX.2] at this
    have h := congrArg (fun f => (α_ X (𝟙_ C) Y).inv ≫ f ≫ (α_ X (𝟙_ C) Y).hom) this
    simpa using h.symm
  have h₂ : X ◁ (r ▷ Y) = 𝟙 _ := by rw [hY.1]; simp
  have h₃ : X ◁ ((q ≫ r) ▷ Y) = 𝟙 _ := by
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, h₁, h₂, Category.id_comp]
  rw [hqr] at h₃
  have h₄ : (𝟙 (X ⊗ (𝟙_ C ⊗ Y))) = 0 := by rw [← h₃]; simp
  have h₅ : IsZero (X ⊗ (𝟙_ C ⊗ Y)) := (IsZero.iff_id_eq_zero _).2 h₄
  exact h₅.of_iso (whiskerLeftIso X (λ_ Y)).symm

end General

section Action

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism of `X` by which an endomorphism `p` of the unit object acts from the
left: `X ≅ 𝟙_ C ⊗ X`, then `p` on the first factor, then back. -/
def lact (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom

/-- The endomorphism of `X` by which an endomorphism `q` of the unit object acts from the
right: `X ≅ X ⊗ 𝟙_ C`, then `q` on the second factor, then back. -/
def ract (q : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom

theorem lact_eq_id_iff (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) : lact p X = 𝟙 X ↔ p ▷ X = 𝟙 _ := by
  unfold lact
  constructor
  · intro h
    have := congrArg (fun f => (λ_ X).hom ≫ f ≫ (λ_ X).inv) h
    simpa using this
  · intro h
    rw [h]; simp

theorem ract_eq_id_iff (q : 𝟙_ C ⟶ 𝟙_ C) (X : C) : ract q X = 𝟙 X ↔ X ◁ q = 𝟙 _ := by
  unfold ract
  constructor
  · intro h
    have := congrArg (fun f => (ρ_ X).hom ≫ f ≫ (ρ_ X).inv) h
    simpa using this
  · intro h
    rw [h]; simp

/-- Membership in a component, in terms of the two actions of the unit's endomorphisms. -/
theorem mem_iff_act (p q : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    componentSubcategory p q X ↔ lact p X = 𝟙 X ∧ ract q X = 𝟙 X := by
  rw [lact_eq_id_iff, ract_eq_id_iff]; rfl

theorem lact_naturality (p : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    lact p X ≫ f = f ≫ lact p Y := by
  simp only [lact, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

theorem ract_naturality (q : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    ract q X ≫ f = f ≫ ract q Y := by
  simp only [ract, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

theorem ract_whiskerRight (p : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    ract p X ▷ Y = X ◁ lact p Y := by
  simp only [ract, lact, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  monoidal

theorem lact_unit (p : 𝟙_ C ⟶ 𝟙_ C) : lact p (𝟙_ C) = p := by
  simp [lact, unitors_equal, unitors_inv_equal]

theorem ract_unit (p : 𝟙_ C ⟶ 𝟙_ C) : ract p (𝟙_ C) = p := by
  simp [ract, ← unitors_equal, ← unitors_inv_equal]

theorem lact_id (X : C) : lact (𝟙 (𝟙_ C)) X = 𝟙 X := by simp [lact]

theorem ract_id (X : C) : ract (𝟙 (𝟙_ C)) X = 𝟙 X := by simp [ract]

theorem lact_comp (p p' : 𝟙_ C ⟶ 𝟙_ C) (X : C) : lact (p ≫ p') X = lact p X ≫ lact p' X := by
  simp [lact]

theorem ract_comp (p p' : 𝟙_ C ⟶ 𝟙_ C) (X : C) : ract (p ≫ p') X = ract p X ≫ ract p' X := by
  simp [ract]

theorem lact_ract_comm (p q : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    lact p X ≫ ract q X = ract q X ≫ lact p X :=
  (ract_naturality q (lact p X)).symm

end Action

section Duals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- In an exact pairing `(X, Y)` (so `Y` is a right dual of `X`), if `X` lies in `C_pq` then
`Y` lies in `C_qp`. -/
theorem mem_of_exactPairing_left {p q : 𝟙_ C ⟶ 𝟙_ C} (X Y : C) [ExactPairing X Y]
    (h : componentSubcategory p q X) : componentSubcategory q p Y := by
  rw [mem_iff_act] at h ⊢
  have zig : (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
    rw [ExactPairing.coevaluation_evaluation_assoc]; simp
  constructor
  · have key : X ◁ lact q Y = 𝟙 _ := by
      rw [← ract_whiskerRight, h.2, id_whiskerRight]
    calc lact q Y
        = ((ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) ≫
            lact q Y := by rw [zig, Category.id_comp]
      _ = (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ Y ◁ (X ◁ lact q Y) ≫ (α_ Y X Y).inv ≫
            ε_ X Y ▷ Y ≫ (λ_ Y).hom := by
          simp only [Category.assoc]
          rw [← leftUnitor_naturality, ← whisker_exchange_assoc,
            ← associator_inv_naturality_right_assoc]
      _ = 𝟙 Y := by rw [key, MonoidalCategory.whiskerLeft_id, Category.id_comp, zig]
  · have key : ract p Y ▷ X = 𝟙 _ := by
      rw [ract_whiskerRight, h.1, MonoidalCategory.whiskerLeft_id]
    calc ract p Y
        = ract p Y ≫
            ((ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) := by
          rw [zig, Category.comp_id]
      _ = (ρ_ Y).inv ≫ Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ (ract p Y ▷ X) ▷ Y ≫
            ε_ X Y ▷ Y ≫ (λ_ Y).hom := by
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
            associator_inv_naturality_left_assoc]
      _ = 𝟙 Y := by rw [key, id_whiskerRight, Category.id_comp, zig]

/-- In an exact pairing `(X, Y)` (so `X` is a left dual of `Y`), if `Y` lies in `C_pq` then
`X` lies in `C_qp`. -/
theorem mem_of_exactPairing_right {p q : 𝟙_ C ⟶ 𝟙_ C} (X Y : C) [ExactPairing X Y]
    (h : componentSubcategory p q Y) : componentSubcategory q p X := by
  rw [mem_iff_act] at h ⊢
  have zag : (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = 𝟙 X := by
    rw [ExactPairing.evaluation_coevaluation_assoc]; simp
  constructor
  · have key : Y ◁ lact q X = 𝟙 _ := by
      rw [← ract_whiskerRight, h.2, id_whiskerRight]
    calc lact q X
        = lact q X ≫
            ((λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) := by
          rw [zag, Category.comp_id]
      _ = (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ (Y ◁ lact q X) ≫
            X ◁ ε_ X Y ≫ (ρ_ X).hom := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc]
      _ = 𝟙 X := by rw [key, MonoidalCategory.whiskerLeft_id, Category.id_comp, zag]
  · have key : ract p X ▷ Y = 𝟙 _ := by
      rw [ract_whiskerRight, h.1, MonoidalCategory.whiskerLeft_id]
    calc ract p X
        = ((λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) ≫
            ract p X := by rw [zag, Category.id_comp]
      _ = (λ_ X).inv ≫ η_ X Y ▷ X ≫ (ract p X ▷ Y) ▷ X ≫ (α_ X Y X).hom ≫
            X ◁ ε_ X Y ≫ (ρ_ X).hom := by
          simp only [Category.assoc]
          rw [← rightUnitor_naturality, whisker_exchange_assoc,
            associator_naturality_left_assoc]
      _ = 𝟙 X := by rw [key, id_whiskerRight, Category.id_comp, zag]

/-- A right dual of an object of `C_pq` lies in `C_qp`. -/
theorem rightDual_mem {p q : 𝟙_ C ⟶ 𝟙_ C} (X : C) [HasRightDual X]
    (h : componentSubcategory p q X) : componentSubcategory q p Xᘁ :=
  mem_of_exactPairing_left X Xᘁ h

/-- A left dual of an object of `C_pq` lies in `C_qp`. -/
theorem leftDual_mem {p q : 𝟙_ C ⟶ 𝟙_ C} (X : C) [HasLeftDual X]
    (h : componentSubcategory p q X) : componentSubcategory q p (ᘁX) :=
  mem_of_exactPairing_right (ᘁX) X h

end Duals

section Summands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A direct summand `U` of the unit object, with idempotent `r ≫ i`, lies in the diagonal
component of its own idempotent. -/
theorem retract_mem {U : C} (R : Retract U (𝟙_ C)) :
    componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i) U := by
  rw [mem_iff_act]
  have hl := lact_naturality (R.r ≫ R.i) R.i
  have hr := ract_naturality (R.r ≫ R.i) R.i
  rw [lact_unit] at hl
  rw [ract_unit] at hr
  constructor
  · have : lact (R.r ≫ R.i) U ≫ R.i ≫ R.r = R.i ≫ R.r := by
      rw [reassoc_of% hl]; simp
    simpa using this
  · have : ract (R.r ≫ R.i) U ≫ R.i ≫ R.r = R.i ≫ R.r := by
      rw [reassoc_of% hr]; simp
    simpa using this

/-- The source's form of the components: for direct summands `Uₚ`, `U_q` of the unit object
with idempotents `p`, `q`, an object lies in the `(p, q)` component exactly when it is
isomorphic to `Uₚ ⊗ Y ⊗ U_q` for some object `Y`. -/
theorem mem_iff_exists_iso {Up Uq : C} (Rp : Retract Up (𝟙_ C)) (Rq : Retract Uq (𝟙_ C))
    (X : C) :
    componentSubcategory (Rp.r ≫ Rp.i) (Rq.r ≫ Rq.i) X ↔
      ∃ Y : C, Nonempty (X ≅ (Up ⊗ Y) ⊗ Uq) := by
  constructor
  · intro h
    have h' := (mem_iff_act _ _ _).1 h
    refine ⟨X, ⟨?_⟩⟩
    have e₁ : Up ⊗ X ≅ X :=
      { hom := Rp.i ▷ X ≫ (λ_ X).hom
        inv := (λ_ X).inv ≫ Rp.r ▷ X
        hom_inv_id := by simp [← comp_whiskerRight]
        inv_hom_id := by simpa [lact] using h'.1 }
    have e₂ : X ⊗ Uq ≅ X :=
      { hom := X ◁ Rq.i ≫ (ρ_ X).hom
        inv := (ρ_ X).inv ≫ X ◁ Rq.r
        hom_inv_id := by simp [← MonoidalCategory.whiskerLeft_comp]
        inv_hom_id := by simpa [ract] using h'.2 }
    exact e₂.symm ≪≫ whiskerRightIso e₁.symm Uq
  · rintro ⟨Y, ⟨e⟩⟩
    refine mem_of_iso e.symm ?_
    exact tensor_mem (tensor_mem (retract_mem Rp) (mem_id_id Y)) (retract_mem Rq)

/-- A direct summand `U` of the unit object with idempotent `p` is a left unit on every
component `C_pq`: `U ⊗ X ≅ X` for `X` in `C_pq`. -/
theorem retract_tensor_iso_of_mem {U : C} (R : Retract U (𝟙_ C)) {q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (h : componentSubcategory (R.r ≫ R.i) q X) : Nonempty (U ⊗ X ≅ X) := by
  have h' := ((mem_iff_act _ _ _).1 h).1
  exact ⟨{ hom := R.i ▷ X ≫ (λ_ X).hom
           inv := (λ_ X).inv ≫ R.r ▷ X
           hom_inv_id := by simp [← comp_whiskerRight]
           inv_hom_id := by simpa [lact] using h' }⟩

/-- A direct summand `U` of the unit object with idempotent `q` is a right unit on every
component `C_pq`: `X ⊗ U ≅ X` for `X` in `C_pq`. -/
theorem tensor_retract_iso_of_mem {U : C} (R : Retract U (𝟙_ C)) {p : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (h : componentSubcategory p (R.r ≫ R.i) X) : Nonempty (X ⊗ U ≅ X) := by
  have h' := ((mem_iff_act _ _ _).1 h).2
  exact ⟨{ hom := X ◁ R.i ≫ (ρ_ X).hom
           inv := (ρ_ X).inv ≫ X ◁ R.r
           hom_inv_id := by simp [← MonoidalCategory.whiskerLeft_comp]
           inv_hom_id := by simpa [ract] using h' }⟩

/-- The tensor product of two direct summands of the unit object with orthogonal idempotents
is zero (Exercise 4.3.3). -/
theorem retract_tensor_isZero [Preadditive C] [MonoidalPreadditive C] {U V : C}
    (R : Retract U (𝟙_ C)) (S : Retract V (𝟙_ C)) (h : (R.r ≫ R.i) ≫ (S.r ≫ S.i) = 0) :
    IsZero (U ⊗ V) :=
  tensor_isZero (retract_mem R) (retract_mem S) h

/-- A direct summand `U` of the unit object satisfies `U ⊗ U ≅ U` (Exercise 4.3.3). -/
theorem retract_tensor_self_iso {U : C} (R : Retract U (𝟙_ C)) : Nonempty (U ⊗ U ≅ U) := by
  have h := ((mem_iff_act _ _ _).1 (retract_mem R)).1
  exact ⟨{ hom := R.i ▷ U ≫ (λ_ U).hom
           inv := (λ_ U).inv ≫ R.r ▷ U
           hom_inv_id := by simp [← comp_whiskerRight]
           inv_hom_id := by simpa [lact] using h }⟩

/-- Exercise 4.3.11 (1): for a simple direct summand `V` of the unit object with idempotent
`q`, the tensor product of a non-zero object of `C_pq` and a non-zero object of `C_qr`, each
with a left dual, is not zero. -/
theorem tensor_not_isZero [Preadditive C] [MonoidalPreadditive C] [HasKernels C] {V : C}
    (R : Retract V (𝟙_ C)) [Simple V] {p r : 𝟙_ C ⟶ 𝟙_ C} {X Y : C} [HasLeftDual X]
    [HasLeftDual Y] (hX : componentSubcategory p (R.r ≫ R.i) X)
    (hY : componentSubcategory (R.r ≫ R.i) r Y) (hX0 : ¬ IsZero X) (hY0 : ¬ IsZero Y) :
    ¬ IsZero (X ⊗ Y) :=
  componentSubcategory_tensor_not_isZero R hX hY hX0 hY0

end Summands

section Decomposition

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

theorem lact_zero (X : C) : lact (0 : 𝟙_ C ⟶ 𝟙_ C) X = 0 := by simp [lact]

theorem ract_zero (X : C) : ract (0 : 𝟙_ C ⟶ 𝟙_ C) X = 0 := by simp [ract]

theorem lact_sum {ι : Type*} (s : Finset ι) (p : ι → (𝟙_ C ⟶ 𝟙_ C)) (X : C) :
    lact (∑ i ∈ s, p i) X = ∑ i ∈ s, lact (p i) X := by
  simp [lact, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]

theorem ract_sum {ι : Type*} (s : Finset ι) (p : ι → (𝟙_ C ⟶ 𝟙_ C)) (X : C) :
    ract (∑ i ∈ s, p i) X = ∑ i ∈ s, ract (p i) X := by
  simp [ract, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]

variable {ι : Type*} [Fintype ι] (p : ι → End (𝟙_ C)) (hp : CompleteOrthogonalIdempotents p)

include hp

omit [MonoidalPreadditive C] in
theorem lact_idem (i : ι) (X : C) : lact (p i) X ≫ lact (p i) X = lact (p i) X := by
  rw [← lact_comp]; congr 1; exact hp.idem i

omit [MonoidalPreadditive C] in
theorem ract_idem (i : ι) (X : C) : ract (p i) X ≫ ract (p i) X = ract (p i) X := by
  rw [← ract_comp]; congr 1; exact hp.idem i

theorem lact_ortho {i j : ι} (hij : i ≠ j) (X : C) : lact (p i) X ≫ lact (p j) X = 0 := by
  rw [← lact_comp, show p i ≫ p j = 0 from hp.ortho hij.symm, lact_zero]

theorem ract_ortho {i j : ι} (hij : i ≠ j) (X : C) : ract (p i) X ≫ ract (p j) X = 0 := by
  rw [← ract_comp, show p i ≫ p j = 0 from hp.ortho hij.symm, ract_zero]

theorem sum_lact (X : C) : ∑ i, lact (p i) X = 𝟙 X := by
  rw [← lact_sum, show ∑ i, p i = 𝟙 (𝟙_ C) from hp.complete, lact_id]

theorem sum_ract (X : C) : ∑ i, ract (p i) X = 𝟙 X := by
  rw [← ract_sum, show ∑ i, p i = 𝟙 (𝟙_ C) from hp.complete, ract_id]

/-- Every indecomposable object belongs to some component: if the unit is decomposed by a
complete family of orthogonal idempotents `p i`, a non-zero object whose only idempotent
endomorphisms are `0` and the identity lies in `C_(p i)(p j)` for some `i`, `j`. -/
theorem exists_mem_of_indecomposable (X : C) (hX₀ : ¬ IsZero X)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) :
    ∃ i j, componentSubcategory (p i) (p j) X := by
  have hl : ∃ i, lact (p i) X = 𝟙 X := by
    by_contra hne
    push Not at hne
    have h0 : ∀ i, lact (p i) X = 0 := fun i =>
      (hX _ (lact_idem p hp i X)).resolve_right (hne i)
    have : 𝟙 X = 0 := by
      rw [← sum_lact p hp X]; simp [h0]
    exact hX₀ ((IsZero.iff_id_eq_zero X).2 this)
  have hr : ∃ j, ract (p j) X = 𝟙 X := by
    by_contra hne
    push Not at hne
    have h0 : ∀ j, ract (p j) X = 0 := fun j =>
      (hX _ (ract_idem p hp j X)).resolve_right (hne j)
    have : 𝟙 X = 0 := by
      rw [← sum_ract p hp X]; simp [h0]
    exact hX₀ ((IsZero.iff_id_eq_zero X).2 this)
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj⟩ := hr
  exact ⟨i, j, (mem_iff_act _ _ _).2 ⟨hi, hj⟩⟩

/-- The component of a non-zero object is unique: the components of a complete family of
orthogonal idempotents meet only in zero objects. -/
theorem component_unique (X : C) (hX₀ : ¬ IsZero X) {i j i' j' : ι}
    (h : componentSubcategory (p i) (p j) X) (h' : componentSubcategory (p i') (p j') X) :
    i = i' ∧ j = j' := by
  rw [mem_iff_act] at h h'
  constructor
  · by_contra hne
    have := lact_ortho p hp hne X
    rw [h.1, h'.1, Category.id_comp] at this
    exact hX₀ ((IsZero.iff_id_eq_zero X).2 this)
  · by_contra hne
    have := ract_ortho p hp hne X
    rw [h.2, h'.2, Category.id_comp] at this
    exact hX₀ ((IsZero.iff_id_eq_zero X).2 this)

/-- The decomposition `C = ⨁ C_ij`: when idempotents split, every object is a direct sum of
objects `Z (i, j)` of the components `C_(p i)(p j)`. -/
theorem exists_biproduct_decomposition [IsIdempotentComplete C] (X : C) :
    ∃ (Z : ι × ι → C) (b : Bicone Z), Nonempty (b.pt ≅ X) ∧ Nonempty b.IsBilimit ∧
      ∀ ij, componentSubcategory (p ij.1) (p ij.2) (Z ij) := by
  classical
  let E : ι × ι → (X ⟶ X) := fun ij => lact (p ij.1) X ≫ ract (p ij.2) X
  have hE_idem : ∀ ij, E ij ≫ E ij = E ij := by
    intro ij
    simp only [E, Category.assoc]
    rw [← Category.assoc (ract _ X), ← lact_ract_comm, Category.assoc, ract_idem p hp,
      ← Category.assoc, lact_idem p hp]
  have hE_ortho : ∀ ij ij', ij ≠ ij' → E ij ≫ E ij' = 0 := by
    intro ij ij' hne
    simp only [E, Category.assoc]
    rw [← Category.assoc (ract _ X), ← lact_ract_comm, Category.assoc, ← Category.assoc]
    by_cases h1 : ij.1 = ij'.1
    · have h2 : ij.2 ≠ ij'.2 := fun h2 => hne (Prod.ext h1 h2)
      rw [ract_ortho p hp h2]; simp
    · rw [lact_ortho p hp h1]; simp
  have hE_sum : ∑ ij, E ij = 𝟙 X := by
    rw [Fintype.sum_prod_type]
    simp only [E]
    simp_rw [← Preadditive.comp_sum, sum_ract p hp X, Category.comp_id]
    exact sum_lact p hp X
  choose Z incl proj h₁ h₂ using fun ij =>
    IsIdempotentComplete.idempotents_split X (E ij) (hE_idem ij)
  have hlE : ∀ ij, E ij ≫ lact (p ij.1) X = E ij := by
    intro ij
    simp only [E, Category.assoc]
    rw [← lact_ract_comm, ← Category.assoc, lact_idem p hp]
  have hrE : ∀ ij, E ij ≫ ract (p ij.2) X = E ij := by
    intro ij
    simp only [E, Category.assoc]
    rw [ract_idem p hp]
  let b : Bicone Z :=
    { pt := X
      π := proj
      ι := incl
      ι_π := by
        intro j j'
        by_cases h : j = j'
        · subst h; simp [h₁]
        · rw [dif_neg h]
          calc incl j ≫ proj j' = incl j ≫ (proj j ≫ incl j) ≫ (proj j' ≫ incl j') ≫ proj j' := by
                simp [reassoc_of% h₁, h₁]
            _ = 0 := by rw [h₂, h₂, reassoc_of% (hE_ortho j j' h)]; simp }
  refine ⟨Z, b, ⟨Iso.refl _⟩, ⟨isBilimitOfTotal b ?_⟩, ?_⟩
  · change ∑ j, proj j ≫ incl j = 𝟙 X
    simp_rw [h₂]; exact hE_sum
  · intro ij
    rw [mem_iff_act]
    constructor
    · have : lact (p ij.1) (Z ij) ≫ incl ij = incl ij := by
        rw [lact_naturality]
        calc incl ij ≫ lact (p ij.1) X = incl ij ≫ (proj ij ≫ incl ij) ≫ lact (p ij.1) X := by
              simp [reassoc_of% h₁]
          _ = incl ij := by rw [h₂, hlE, ← h₂]; simp [reassoc_of% h₁]
      have := congrArg (fun f => f ≫ proj ij) this
      simpa [h₁] using this
    · have : ract (p ij.2) (Z ij) ≫ incl ij = incl ij := by
        rw [ract_naturality]
        calc incl ij ≫ ract (p ij.2) X = incl ij ≫ (proj ij ≫ incl ij) ≫ ract (p ij.2) X := by
              simp [reassoc_of% h₁]
          _ = incl ij := by rw [h₂, hrE, ← h₂]; simp [reassoc_of% h₁]
      have := congrArg (fun f => f ≫ proj ij) this
      simpa [h₁] using this

end Decomposition

section Product

theorem zero_eq_id_unit_tensor_iff {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] (Y : D) : (0 : 𝟙_ D ⊗ Y ⟶ 𝟙_ D ⊗ Y) = 𝟙 _ ↔ IsZero Y := by
  constructor
  · intro h
    exact ((IsZero.iff_id_eq_zero _).2 h.symm).of_iso (λ_ Y).symm
  · intro h
    exact ((IsZero.iff_id_eq_zero _).1 (h.of_iso (λ_ Y))).symm

theorem zero_eq_id_tensor_unit_iff {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [Preadditive D] (Y : D) : (0 : Y ⊗ 𝟙_ D ⟶ Y ⊗ 𝟙_ D) = 𝟙 _ ↔ IsZero Y := by
  constructor
  · intro h
    exact ((IsZero.iff_id_eq_zero _).2 h.symm).of_iso (ρ_ Y).symm
  · intro h
    exact ((IsZero.iff_id_eq_zero _).1 (h.of_iso (ρ_ Y))).symm

variable (C₁ : Type u) [Category.{v} C₁] [MonoidalCategory C₁] [Preadditive C₁]
  [MonoidalPreadditive C₁]
variable (C₂ : Type u) [Category.{v} C₂] [MonoidalCategory C₂] [Preadditive C₂]
  [MonoidalPreadditive C₂]

/-- The idempotent `(𝟙, 0)` of the unit object `(𝟙_ C₁, 𝟙_ C₂)` of the direct sum `C₁ × C₂` of
two monoidal categories: the projector onto the summand `(𝟙_ C₁, 0)`. -/
def fstIdem : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂) := Prod.mkHom (𝟙 (𝟙_ C₁)) (0 : 𝟙_ C₂ ⟶ 𝟙_ C₂)

/-- The idempotent `(0, 𝟙)` of the unit object of `C₁ × C₂`: the projector onto the summand
`(0, 𝟙_ C₂)`. -/
def sndIdem : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂) := Prod.mkHom (0 : 𝟙_ C₁ ⟶ 𝟙_ C₁) (𝟙 (𝟙_ C₂))

variable {C₁ C₂}

omit [Preadditive C₁] [MonoidalPreadditive C₁] [Preadditive C₂] [MonoidalPreadditive C₂] in
theorem prod_mem_iff (p q : 𝟙_ (C₁ × C₂) ⟶ 𝟙_ (C₁ × C₂)) (X : C₁) (Y : C₂) :
    componentSubcategory p q (X, Y) ↔
      (p.1 ▷ X = 𝟙 _ ∧ X ◁ q.1 = 𝟙 _) ∧ (p.2 ▷ Y = 𝟙 _ ∧ Y ◁ q.2 = 𝟙 _) := by
  unfold componentSubcategory
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨congrArg Prod.fst h₁, congrArg Prod.fst h₂⟩,
      ⟨congrArg Prod.snd h₁, congrArg Prod.snd h₂⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨Prod.ext h₁ h₃, Prod.ext h₂ h₄⟩

omit [Preadditive C₁] [MonoidalPreadditive C₁] in
/-- In the direct sum `C₁ × C₂`, the diagonal component of the first summand of the unit
consists of the objects `(X, Y)` with `Y` a zero object: it is `C₁`. -/
theorem prod_mem_fst_fst_iff (X : C₁) (Y : C₂) :
    componentSubcategory (fstIdem C₁ C₂) (fstIdem C₁ C₂) (X, Y) ↔ IsZero Y := by
  rw [prod_mem_iff]
  simp [fstIdem, zero_eq_id_unit_tensor_iff, zero_eq_id_tensor_unit_iff]

omit [Preadditive C₂] [MonoidalPreadditive C₂] in
/-- The diagonal component of the second summand of the unit consists of the objects
`(X, Y)` with `X` a zero object: it is `C₂`. -/
theorem prod_mem_snd_snd_iff (X : C₁) (Y : C₂) :
    componentSubcategory (sndIdem C₁ C₂) (sndIdem C₁ C₂) (X, Y) ↔ IsZero X := by
  rw [prod_mem_iff]
  simp [sndIdem, zero_eq_id_unit_tensor_iff, zero_eq_id_tensor_unit_iff]

/-- The off-diagonal components of a direct sum `C₁ × C₂` are zero. -/
theorem prod_mem_fst_snd_iff (X : C₁) (Y : C₂) :
    componentSubcategory (fstIdem C₁ C₂) (sndIdem C₁ C₂) (X, Y) ↔ IsZero X ∧ IsZero Y := by
  rw [prod_mem_iff]
  simp [fstIdem, sndIdem, zero_eq_id_unit_tensor_iff, zero_eq_id_tensor_unit_iff]

/-- The off-diagonal components of a direct sum `C₁ × C₂` are zero. -/
theorem prod_mem_snd_fst_iff (X : C₁) (Y : C₂) :
    componentSubcategory (sndIdem C₁ C₂) (fstIdem C₁ C₂) (X, Y) ↔ IsZero X ∧ IsZero Y := by
  rw [prod_mem_iff]
  simp [fstIdem, sndIdem, zero_eq_id_unit_tensor_iff, zero_eq_id_tensor_unit_iff]

end Product

section Endofunctors

/-! A model in which the two sides differ: the monoidal category of endofunctors of the
one-object category of the multiplicative monoid `ℕ`, with composition as tensor product
(`F ⊗ G` applies `F` first). The endomorphisms of its unit object, the identity functor, are
the natural numbers `c`; on an endofunctor `F` the number `c` acts from the left by `F c` and
from the right by `c`. -/

attribute [local instance] endofunctorMonoidalCategory

/-- The endomorphism of the unit object of the monoidal category of endofunctors of the
one-object category of the multiplicative monoid `ℕ` (that is, the natural transformation
from the identity functor to itself) whose only component is the number `c`. -/
def scalarEnd (c : ℕ) : 𝟙_ (SingleObj ℕ ⥤ SingleObj ℕ) ⟶ 𝟙_ (SingleObj ℕ ⥤ SingleObj ℕ) where
  app _ := c
  naturality _ _ f := Nat.mul_comm c f

/-- The endofunctor of the one-object category of the multiplicative monoid `ℕ` that sends
every morphism to the identity. -/
def trivialEndo : SingleObj ℕ ⥤ SingleObj ℕ := SingleObj.mapHom ℕ ℕ 1

/-- The endofunctor `T` sending every morphism to the identity lies in the component
`(0, 1)`: the number `0` acts on it from the left by `T 0 = 1`. -/
theorem trivialEndo_mem_zero_one :
    componentSubcategory (scalarEnd 0) (𝟙 _) trivialEndo := by
  constructor
  · ext x
    rfl
  · simp

/-- The endofunctor `T` does not lie in the component `(1, 0)`: the number `0` acts on it
from the right by `0`, which is not the identity. So the first index of a component is the
one that acts from the left. -/
theorem trivialEndo_not_mem_one_zero :
    ¬ componentSubcategory (𝟙 _) (scalarEnd 0) trivialEndo := by
  rintro ⟨-, h⟩
  have h' : (0 : ℕ) = 1 := congrArg (fun α => α.app (SingleObj.star ℕ)) h
  exact absurd h' (by decide)

/-- The unit object does not lie in the component `(0, 1)`. -/
theorem unit_not_mem_zero_one :
    ¬ componentSubcategory (scalarEnd 0) (𝟙 _) (𝟙_ (SingleObj ℕ ⥤ SingleObj ℕ)) := by
  rintro ⟨h, -⟩
  have h' : (0 : ℕ) = 1 := congrArg (fun α => α.app (SingleObj.star ℕ)) h
  exact absurd h' (by decide)

end Endofunctors

end ComponentSanity

end TensorCat
