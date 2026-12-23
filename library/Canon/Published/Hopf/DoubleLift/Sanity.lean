/-
Tests for the algebra maps out of the Drinfeld double.
-/
import Canon.Lemmas.Hopf.DoubleInduction
import Canon.Published.Hopf.DoubleLift

/-!
# Tests for the algebra maps out of the Drinfeld double

* The lift of a crossed pair restricts to the two maps of the pair.
* A pair of algebra maps `H → A` and `H* → A` is crossed if and only if it is the restriction of an
  algebra map `D(H) → A`, and this map is the lift of the pair.
-/

namespace Published.DrinfeldDouble

namespace DoubleLiftSanity

open TensorProduct Coalgebra Hopf.DrinfeldDouble

section General

variable {k H A : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [Semiring A]
  [Algebra k A]

variable (k H) in
/-- The inclusion of `H` in its Drinfeld double. -/
noncomputable def inrHom : H →ₐ[k] Hopf.DrinfeldDouble k H :=
  AlgHom.ofLinearMap (inr k H) (inr_one k H) fun a b => (inr_mul_inr k H a b).symm

variable (k H) in
/-- The inclusion of the dual of `H` in the Drinfeld double. -/
noncomputable def inlHom : Hopf.Dual k H →ₐ[k] Hopf.DrinfeldDouble k H :=
  AlgHom.ofLinearMap (inl k H) (inl_one k H) fun a b => (inl_mul_inl k H a b).symm

/-- Property. An algebra map from the Drinfeld double restricts to a crossed pair. -/
theorem isCrossed_comp (F : Hopf.DrinfeldDouble k H →ₐ[k] A) :
    IsCrossed (F.comp (inrHom k H)) (F.comp (inlHom k H)) := by
  intro h f
  have e := congr(F $(sum_inr_mul_inl_translate k H f _ _ _ (ℛ k h).eq))
  have hl (x : H) : Hopf.translate k x 1 f = leftTranslates f x :=
    Hopf.Dual.ext fun y => by simp [leftTranslates_apply]
  have hr (x : H) : Hopf.translate k 1 x f = rightTranslates f x :=
    Hopf.Dual.ext fun y => by simp [rightTranslates_apply]
  rw [← (ℛ k h).eq]
  simp only [map_sum, map_mul, TensorProduct.map_tmul, LinearMap.mul'_apply, hl, hr] at e ⊢
  exact e

/-- Value. The lift sends `f h` to `φ f * ρ h`. -/
theorem lift_inl_mul_inr (ρ : H →ₐ[k] A) (φ : Hopf.Dual k H →ₐ[k] A) (hρφ : IsCrossed ρ φ)
    (f : Hopf.Dual k H) (h : H) : lift ρ φ hρφ (inl k H f * inr k H h) = φ f * ρ h := by
  rw [inl_mul_inr]
  exact Hopf.doubleLift_tmul φ ρ f h

/-- Property. The restriction of the lift to `H`. -/
theorem lift_comp_inrHom (ρ : H →ₐ[k] A) (φ : Hopf.Dual k H →ₐ[k] A) (hρφ : IsCrossed ρ φ) :
    (lift ρ φ hρφ).comp (inrHom k H) = ρ := by
  ext h
  have := lift_inl_mul_inr ρ φ hρφ 1 h
  rwa [inl_one, one_mul, map_one, one_mul] at this

/-- Property. The restriction of the lift to the dual. -/
theorem lift_comp_inlHom (ρ : H →ₐ[k] A) (φ : Hopf.Dual k H →ₐ[k] A) (hρφ : IsCrossed ρ φ) :
    (lift ρ φ hρφ).comp (inlHom k H) = φ := by
  ext f
  have := lift_inl_mul_inr ρ φ hρφ f 1
  rwa [inr_one, mul_one, map_one, mul_one] at this

/-- Property. Algebra maps from the Drinfeld double are determined by their restrictions. -/
theorem lift_comp (F : Hopf.DrinfeldDouble k H →ₐ[k] A) :
    lift _ _ (isCrossed_comp F) = F := by
  refine AlgHom.ext fun z => induction_inl_mul_inr k H
    (p := fun z => lift _ _ (isCrossed_comp F) z = F z) ?_ ?_ ?_ z
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro f h
    rw [lift_inl_mul_inr, map_mul]
    rfl

/-- Property. The crossed pairs are the restrictions of the algebra maps from the double. -/
theorem isCrossed_iff (ρ : H →ₐ[k] A) (φ : Hopf.Dual k H →ₐ[k] A) :
    IsCrossed ρ φ ↔ ∃! F : Hopf.DrinfeldDouble k H →ₐ[k] A,
      F.comp (inrHom k H) = ρ ∧ F.comp (inlHom k H) = φ := by
  refine ⟨fun h => ⟨lift ρ φ h, ⟨lift_comp_inrHom ρ φ h, lift_comp_inlHom ρ φ h⟩, ?_⟩, ?_⟩
  · rintro F ⟨rfl, rfl⟩
    exact (lift_comp F).symm
  · rintro ⟨F, ⟨rfl, rfl⟩, -⟩
    exact isCrossed_comp F

end General

end DoubleLiftSanity

end Published.DrinfeldDouble
