/-
Tests for unitary ribbon categories.
-/
import Canon.Lemmas.FusionMat.FibonacciGalois
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.YangLee.Automorphism
import Canon.Lemmas.YangLee.FibonacciUnitary
import Canon.TensorCat.UnitaryRibbon
import Canon.YangLee.Category

/-!
# Tests for unitary ribbon categories

The Fibonacci category with the conjugate transpose is a unitary ribbon category.  In a unitary
ribbon category dimensions are positive and twists have absolute value one, so the Yang-Lee
category is none, for any dagger.  The dual of the definition is tied to the chosen duals: the
norm of its coevaluation is the dimension, and its laws survive exactly unitary changes of the
pairing: a rescaled one has them only for a factor of absolute value one.
-/

noncomputable section

namespace TensorCat.UnitaryRibbonSanity

open CategoryTheory MonoidalCategory DaggerCategory YangLee.FibonacciConjugate FSymbol.Fibonacci
open scoped ComplexOrder

universe v u

/-- The dagger of an identity is the identity. -/
theorem dagger_id {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    (X : C) : dagger (𝟙 X) = 𝟙 X := by
  have h := dagger_comp (𝟙 X) (dagger (𝟙 X))
  rw [Category.id_comp, dagger_dagger, Category.id_comp] at h
  exact h.symm

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [DaggerCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a unitary ribbon category every non-zero object has a positive dimension. -/
theorem exists_pos_ribbonDim (h : IsUnitaryRibbon θ) (X : C) (hX : 𝟙 X ≠ 0) :
    ∃ c : ℂ, 0 < c ∧ ribbonDim θ X = c • 𝟙 (𝟙_ C) := by
  obtain ⟨c, hc, ht⟩ := h.2.2.2.2 (𝟙 X) hX
  rw [dagger_id, Category.comp_id] at ht
  exact ⟨c, hc, ht⟩

/-- In a unitary ribbon category a scalar twist of a non-zero object has absolute value one. -/
theorem conj_mul_twist (h : IsUnitaryRibbon θ) (X : C) (hX : 𝟙 X ≠ 0) (t : ℂ)
    (ht : θ.hom.app X = t • 𝟙 X) : starRingEnd ℂ t * t = 1 := by
  have h1 := h.2.2.1 X
  rw [ht, map_smulₛₗ] at h1
  have h3 : (starRingEnd ℂ t * t) • 𝟙 X = (1 : ℂ) • 𝟙 X := by
    have h4 := θ.hom_inv_id_app X
    rw [ht, ← h1] at h4
    dsimp only [Functor.id_obj] at h4
    rw [dagger_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm] at h4
    rw [one_smul]
    exact h4
  exact smul_left_injective ℂ hX h3

/-- The dual in the definition computes the dimension taken with the chosen duals: the norm of
its coevaluation is `dim X`. -/
theorem exists_coev_norm_eq_ribbonDim (h : IsUnitaryRibbon θ) (X : C) :
    ∃ (X' : C) (_ : ExactPairing X X'),
      η_ X X' ≫ dagger (η_ X X') = ribbonDim θ X := by
  obtain ⟨X', _, he, -⟩ := h.2.2.2.1 X
  refine ⟨X', inferInstance, ?_⟩
  rw [he, ribbonDim, ribbonTrace_eq_of_exactPairing θ X X' (𝟙 X), Category.id_comp]

/-- Rescaling a pairing with the dagger law by `c` keeps the law exactly for `|c| = 1`. -/
theorem dagger_smul_coev_iff (h : IsUnitaryRibbon θ) {X X' : C} [ExactPairing X X']
    (he : dagger (η_ X X') = θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X')
    (hne : dagger (η_ X X') ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    dagger (c • η_ X X') = θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫ (c⁻¹ • ε_ X X') ↔
      starRingEnd ℂ c * c = 1 := by
  obtain ⟨⟨⟨_, _⟩, -⟩, -⟩ := h
  rw [map_smulₛₗ, Linear.comp_smul, Linear.comp_smul, ← he]
  constructor
  · intro h1
    rw [smul_left_injective ℂ hne h1, inv_mul_cancel₀ hc]
  · intro h1
    rw [eq_inv_of_mul_eq_one_left h1]

/-- A unitary change `φ` of the dual keeps the dagger law of the coevaluation. -/
theorem dagger_coev_of_unitary (h : IsUnitaryRibbon θ) {X X' X'' : C} [ExactPairing X X']
    (he : dagger (η_ X X') = θ.hom.app X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X')
    (φ : X' ≅ X'') (hφ : dagger φ.hom = φ.inv) :
    dagger (η_ X X' ≫ X ◁ φ.hom) =
      θ.hom.app X ▷ X'' ≫ (β_ X X'').hom ≫ φ.inv ▷ X ≫ ε_ X X' := by
  rw [dagger_comp, ← id_tensorHom, h.1.2.2.1, dagger_id, hφ, id_tensorHom, he,
    ← BraidedCategory.braiding_naturality_right_assoc]
  exact (whisker_exchange_assoc (θ.hom.app X) φ.inv _).trans rfl

/-- The Fibonacci category with the conjugate transpose and `θ_τ = e^{4πi/5}` is a unitary
ribbon category. -/
theorem isUnitaryRibbon_fibonacci
    [RightRigidCategory (YangLee.FibonacciConjugate (RingHom.id ℂ)).Obj] :
    IsUnitaryRibbon (twist (RingHom.id ℂ)) :=
  isUnitaryRibbon_id

/-- So some category with a twist is a unitary ribbon category. -/
theorem exists_isUnitaryRibbon :
    ∃ _ : RightRigidCategory (YangLee.FibonacciConjugate (RingHom.id ℂ)).Obj,
      IsUnitaryRibbon (twist (RingHom.id ℂ)) :=
  let ⟨r⟩ := Fib.nonempty_rigidCategory (YangLee.conjugateParameters (RingHom.id ℂ))
  ⟨r.toRightRigidCategory, @isUnitaryRibbon_id r.toRightRigidCategory⟩

/-- The Yang-Lee category is a unitary ribbon category for no dagger: its dimension of `τ` is
negative. -/
theorem not_isUnitaryRibbon_yangLee (σ : ℂ →+* ℂ)
    (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ))
    [r : RightRigidCategory (YangLee.FibonacciConjugate σ).Obj]
    [DaggerCategory (YangLee.FibonacciConjugate σ).Obj] :
    ¬ IsUnitaryRibbon (twist σ) := by
  intro h
  have hd := @Fib.ribbonDim_obj ℂ _ (YangLee.conjugateParameters σ) (σ zeta)
    (YangLee.cyclotomic_sigma_zeta σ) (by simp [YangLee.conjugateParameters]) r 1
  have hne : 𝟙 (label σ 1) ≠ 0 := id_nonzero _
  have hne0 : 𝟙 (label σ 0) ≠ 0 := id_nonzero _
  obtain ⟨c, hc, hc'⟩ := exists_pos_ribbonDim h (label σ 1) hne
  have he : c = (σ (zeta - zeta ^ 4 - 1))⁻¹ := by
    refine smul_left_injective ℂ hne0 ?_
    exact hc'.symm.trans hd
  rw [inv_sigma_invPhi hσ] at he
  rw [he, Complex.zero_lt_real] at hc
  exact absurd hc (not_lt.2 one_sub_sqrt_five_div_two_neg.le)

/-- Some dagger category with a ribbon structure is not a unitary ribbon category. -/
theorem exists_not_isUnitaryRibbon :
    ∃ (σ : ℂ →+* ℂ) (_ : RightRigidCategory (YangLee.FibonacciConjugate σ).Obj),
      IsRibbon (twist σ) ∧ ¬ IsUnitaryRibbon (twist σ) := by
  obtain ⟨σ, hσ⟩ := YangLee.exists_ringEquiv_sqrt_five
  obtain ⟨r⟩ := Fib.nonempty_rigidCategory (YangLee.conjugateParameters σ.toRingHom)
  refine ⟨σ.toRingHom, r.toRightRigidCategory, ?_,
    @not_isUnitaryRibbon_yangLee σ.toRingHom hσ r.toRightRigidCategory _⟩
  exact @Fib.isRibbon_twist ℂ _ (YangLee.conjugateParameters σ.toRingHom) (σ.toRingHom zeta)
    (YangLee.cyclotomic_sigma_zeta σ.toRingHom) (by simp [YangLee.conjugateParameters])
    r.toRightRigidCategory

end TensorCat.UnitaryRibbonSanity

end
