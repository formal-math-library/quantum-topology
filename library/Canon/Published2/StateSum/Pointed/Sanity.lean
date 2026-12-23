import Canon.Published2.StateSum.Pointed
import Canon.StateSum.Spherical

/-!
# Tests of the state sum model of a pointed category
-/

namespace Published2.StateSumPointedTests

universe u v u₁ v₁

open scoped TensorProduct
open _root_.Published2.StateSum _root_.StateSum CategoryTheory MonoidalCategory

variable {k : Type u} [Field k] {G : Type v} [Group G] (κ : G →* kˣ)

open Classical in
/-- Value. A triangle has a line of states if its labels multiply to the unit around it, and none
otherwise. -/
theorem finrank_H (a b c : G) :
    Module.finrank k ((pointedModel κ).H a b c) = if b = a * c then 1 else 0 := by
  have h : Module.finrank k (PLift (b = a * c) → k) = Fintype.card (PLift (b = a * c)) :=
    Module.finrank_fintype_fun_eq_card k
  refine h.trans ?_
  split_ifs with h
  · exact Fintype.card_eq_one_iff.2 ⟨⟨h⟩, fun _ => rfl⟩
  · exact Fintype.card_eq_zero_iff.2 ⟨fun h' => h h'.down⟩

theorem sum_proj_one {p : Prop} (hp : p) [Fintype (PLift p)] :
    (∑ h : PLift p, LinearMap.proj h : (PLift p → k) →ₗ[k] k) 1 = 1 := by
  have : Unique (PLift p) := ⟨⟨⟨hp⟩⟩, fun _ => rfl⟩
  rw [LinearMap.sum_apply, Fintype.sum_unique]
  rfl

/-- Value. The partition function of a positively oriented tetrahedron whose faces all have a
state. -/
theorem pos_one {a b c d e f : G} (h₁ : f = d * b) (h₃ : b = c * a) :
    (pointedModel κ).pos a b c d e f ((1 : PLift (f = d * b) → k) ⊗ₜ[k] (1 : PLift (b = c * a) → k)) =
      (κ e : k)⁻¹ • ((1 : PLift (e = d * c) → k) ⊗ₜ[k] (1 : PLift (f = e * a) → k)) := by
  classical
  have h : (pointedModel κ).pos a b c d e f
      ((1 : PLift (f = d * b) → k) ⊗ₜ[k] (1 : PLift (b = c * a) → k)) =
    (κ e)⁻¹ • ((∑ h : PLift (f = d * b), LinearMap.proj h : (PLift (f = d * b) → k) →ₗ[k] k) 1 *
      (∑ h : PLift (b = c * a), LinearMap.proj h : (PLift (b = c * a) → k) →ₗ[k] k) 1) •
        ((1 : PLift (e = d * c) → k) ⊗ₜ[k] (1 : PLift (f = e * a) → k)) := rfl
  rw [h, sum_proj_one h₁, sum_proj_one h₃, mul_one, one_smul, Units.smul_def, Units.val_inv_eq_inv_val]

/-- Value. The partition function of a negatively oriented tetrahedron whose faces all have a
state. -/
theorem neg_one {a b c d e f : G} (h₀ : e = d * c) (h₂ : f = e * a) :
    (pointedModel κ).neg a b c d e f ((1 : PLift (e = d * c) → k) ⊗ₜ[k] (1 : PLift (f = e * a) → k)) =
      (κ b : k)⁻¹ • ((1 : PLift (f = d * b) → k) ⊗ₜ[k] (1 : PLift (b = c * a) → k)) := by
  classical
  have h : (pointedModel κ).neg a b c d e f
      ((1 : PLift (e = d * c) → k) ⊗ₜ[k] (1 : PLift (f = e * a) → k)) =
    (κ b)⁻¹ • ((∑ h : PLift (e = d * c), LinearMap.proj h : (PLift (e = d * c) → k) →ₗ[k] k) 1 *
      (∑ h : PLift (f = e * a), LinearMap.proj h : (PLift (f = e * a) → k) →ₗ[k] k) 1) •
        ((1 : PLift (f = d * b) → k) ⊗ₜ[k] (1 : PLift (b = c * a) → k)) := rfl
  rw [h, sum_proj_one h₀, sum_proj_one h₂, mul_one, one_smul, Units.smul_def, Units.val_inv_eq_inv_val]

section Spherical

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

theorem inverseOrZero_apply {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {φ : A →ₗ[k] B} (hφ : Function.Bijective φ) {x : A} {y : B} (h : φ x = y) :
    inverseOrZero φ y = x := by
  rw [show inverseOrZero φ = (LinearEquiv.ofBijective φ hφ).symm.toLinearMap from dif_pos hφ,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  exact h.symm

theorem tracePairing_posForm (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {a b c d e f : C}
    (he : ∀ φ : e ⟶ e, ∃ r : k, r • 𝟙 e = φ) (h0 : tr e (𝟙 _) ≠ 0)
    (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a)
    (h : β ≫ d ◁ δ ≫ (α_ d c a).inv = γ ≫ α ▷ a) :
    tracePairing₂ tr e (d ⊗ c) f (e ⊗ a) ((tr e (𝟙 _))⁻¹ • (α ⊗ₜ[k] γ)) =
      posForm tr a b c d e f (β ⊗ₜ[k] δ) := by
  refine TensorProduct.ext' fun α' γ' => ?_
  obtain ⟨r, hr⟩ := he (α ≫ α')
  have h1 : β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α' ▷ a ≫ γ' = r • (γ ≫ γ') := by
    rw [reassoc_of% h, ← comp_whiskerRight_assoc, ← hr]
    simp
  have h2 : tracePairing₂ tr e (d ⊗ c) f (e ⊗ a) (α ⊗ₜ[k] γ) (α' ⊗ₜ[k] γ') =
    tr e (α ≫ α') * tr f (γ ≫ γ') := rfl
  have h3 : posForm tr a b c d e f (β ⊗ₜ[k] δ) (α' ⊗ₜ[k] γ') =
    tr f (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α' ▷ a ≫ γ') := rfl
  rw [map_smul, LinearMap.smul_apply, h3, h1, h2, ← hr, map_smul, map_smul]
  simp only [smul_eq_mul]
  field_simp

theorem tracePairing_negForm (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) {a b c d e f : C}
    (hb : ∀ φ : b ⟶ b, ∃ r : k, r • 𝟙 b = φ) (h0 : tr b (𝟙 _) ≠ 0)
    (β : f ⟶ d ⊗ b) (δ : b ⟶ c ⊗ a) (α : e ⟶ d ⊗ c) (γ : f ⟶ e ⊗ a)
    (h : β ≫ d ◁ δ ≫ (α_ d c a).inv = γ ≫ α ▷ a) :
    tracePairing₂ tr f (d ⊗ b) b (c ⊗ a) ((tr b (𝟙 _))⁻¹ • (β ⊗ₜ[k] δ)) =
      negForm tr a b c d e f (α ⊗ₜ[k] γ) := by
  refine TensorProduct.ext' fun β' δ' => ?_
  obtain ⟨r, hr⟩ := hb (δ ≫ δ')
  have h1 : γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ' ≫ β' = r • (β ≫ β') := by
    rw [← reassoc_of% h, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← hr]
    simp
  have h2 : tracePairing₂ tr f (d ⊗ b) b (c ⊗ a) (β ⊗ₜ[k] δ) (β' ⊗ₜ[k] δ') =
    tr f (β ≫ β') * tr b (δ ≫ δ') := rfl
  have h3 : negForm tr a b c d e f (α ⊗ₜ[k] γ) (β' ⊗ₜ[k] δ') =
    tr f (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ' ≫ β') := rfl
  rw [map_smul, LinearMap.smul_apply, h3, h1, h2, ← hr, map_smul, map_smul]
  simp only [smul_eq_mul]
  field_simp

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- Link. In a spherical category let vectors `β`, `δ`, `α`, `γ` of the four state spaces of a
tetrahedron compose alike on its two sides, as the basis vectors of a pointed category do. Then the
partition function of the positively oriented tetrahedron takes `β ⊗ δ` to `α ⊗ γ`, divided by the
dimension of the label `e`. -/
theorem categoryModel_pos {a b c d e f : {X : C // IsSimpleObject k X}}
    (hΘ : Function.Bijective (tracePairing₂ (sphericalTrace k) (e : C) ((d : C) ⊗ (c : C)) (f : C)
      ((e : C) ⊗ (a : C)))) (he : sphericalTrace k (e : C) (𝟙 _) ≠ 0)
    (β : (f : C) ⟶ (d : C) ⊗ (b : C)) (δ : (b : C) ⟶ (c : C) ⊗ (a : C))
    (α : (e : C) ⟶ (d : C) ⊗ (c : C)) (γ : (f : C) ⟶ (e : C) ⊗ (a : C))
    (h : β ≫ (d : C) ◁ δ ≫ (α_ (d : C) (c : C) (a : C)).inv = γ ≫ α ▷ (a : C)) :
    (categoryModel k C).pos a b c d e f (β ⊗ₜ[k] δ) =
      (sphericalTrace k (e : C) (𝟙 _))⁻¹ • (α ⊗ₜ[k] γ) :=
  inverseOrZero_apply hΘ (tracePairing_posForm _ e.2.2 he β δ α γ h)

/-- Link. Under the same condition the partition function of the negatively oriented tetrahedron
takes `α ⊗ γ` to `β ⊗ δ`, divided by the dimension of the label `b`. -/
theorem categoryModel_neg {a b c d e f : {X : C // IsSimpleObject k X}}
    (hΘ : Function.Bijective (tracePairing₂ (sphericalTrace k) (f : C) ((d : C) ⊗ (b : C)) (b : C)
      ((c : C) ⊗ (a : C)))) (hb : sphericalTrace k (b : C) (𝟙 _) ≠ 0)
    (β : (f : C) ⟶ (d : C) ⊗ (b : C)) (δ : (b : C) ⟶ (c : C) ⊗ (a : C))
    (α : (e : C) ⟶ (d : C) ⊗ (c : C)) (γ : (f : C) ⟶ (e : C) ⊗ (a : C))
    (h : β ≫ (d : C) ◁ δ ≫ (α_ (d : C) (c : C) (a : C)).inv = γ ≫ α ▷ (a : C)) :
    (categoryModel k C).neg a b c d e f (α ⊗ₜ[k] γ) =
      (sphericalTrace k (b : C) (𝟙 _))⁻¹ • (β ⊗ₜ[k] δ) :=
  inverseOrZero_apply hΘ (tracePairing_negForm _ b.2.2 hb β δ α γ h)

end Spherical

end Published2.StateSumPointedTests
