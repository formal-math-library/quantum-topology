import Canon.RepresentationTheory.GeometricLanglands.KacMoody.FreeField.WeylAlgebra
import Canon.Lemmas.ComplementaryLemmas.UnipotentTorus
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Homogeneous coordinates on a unipotent group

* Homogeneous coordinates are those in which the torus acts by `-∑ β(h) y_β ∂/∂y_β`, and the weight
  of a monomial is minus the sum of its roots.
* For `SL_m` with its group `N₊` of upper unitriangular matrices the matrix entries are homogeneous
  coordinates for the derivative of the conjugation by the torus. On `SL₂` the coroot acts by
  `-2 y ∂/∂y`.
* For `SL₃` there are other homogeneous coordinates than the entries, and coordinates that are not
  homogeneous.
-/

noncomputable section

namespace ComplementaryLemmas.HomogeneousCoordinates

open MvPolynomial LieAlgebra UnipotentTorus

section General

variable {K 𝔥 A ι : Type*} [Field K] [AddCommGroup 𝔥] [Module K 𝔥] [CommRing A] [Algebra K A]
  [Fintype ι] {act : 𝔥 →ₗ[K] Derivation K A A} {root : ι → Module.Dual K 𝔥}
  {y : MvPolynomial ι K ≃ₐ[K] A}

/-- Coordinates are homogeneous if and only if the action is given by the formula (5.2-13) of the
source with `χ = 0`: `h` acts by `-∑ β(h) y_β ∂/∂y_β`. -/
theorem iff_eq_neg_sum : IsHomogeneousCoordinates act root y ↔
    ∀ h p, act h (y p) = -∑ β, root β h • y (X β * pderiv β p) := by
  classical
  constructor
  · intro hy h p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← algebraMap_eq, y.commutes, Derivation.map_algebraMap, Finset.sum_eq_zero, neg_zero]
      intro β _
      rw [Derivation.map_algebraMap, mul_zero, map_zero, smul_zero]
    | add p q hp hq =>
      simp only [map_add, mul_add, smul_add, Finset.sum_add_distrib, hp, hq]
      abel
    | mul_X p α hp =>
      have e : ∀ β, root β h • y (X β * pderiv β (p * X α)) =
          (if β = α then root α h • (y p * y (X α)) else 0) +
            y (X α) * (root β h • y (X β * pderiv β p)) := by
        intro β
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        split_ifs with hβ
        · subst hβ
          rw [pderiv_X_self, mul_one, mul_add, map_add, smul_add, mul_smul_comm]
          simp only [map_mul]
          ring_nf
        · rw [pderiv_X_of_ne (Ne.symm hβ), mul_zero, zero_add, zero_add, mul_smul_comm]
          simp only [map_mul]
          ring_nf
      rw [Finset.sum_congr rfl fun β _ => e β, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq' Finset.univ α, if_pos (Finset.mem_univ _), map_mul, Derivation.leibniz,
        hp, hy, smul_eq_mul, smul_eq_mul, mul_neg, neg_smul, mul_neg, mul_smul_comm, neg_add]
  · intro H h α
    rw [H, Finset.sum_eq_single α]
    · rw [pderiv_X_self, mul_one, neg_smul]
    · intro β _ hβ
      rw [pderiv_X_of_ne hβ.symm, mul_zero, map_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- The weight of a monomial is minus the sum of the roots of its factors. -/
theorem apply_monomial (hy : IsHomogeneousCoordinates act root y) (h : 𝔥) (s : ι →₀ ℕ) (c : K) :
    act h (y (monomial s c)) = -(∑ α, s α • root α h) • y (monomial s c) := by
  rw [iff_eq_neg_sum.1 hy, neg_smul, Finset.sum_smul]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun β _ => ?_)
  rw [X_mul_pderiv_monomial, map_nsmul, smul_comm, smul_assoc]

end General

/-- The operators `torusAction` are the derivative of the conjugation by the torus: the matrix
`(1 - εh) n (1 + εh)` is unipotent, and a function `f` takes the value `f(n) + ε (h · f)(n)` on
it. -/
theorem torusAction_eq_derivative {m : ℕ} (h : Cartan m) :
    moved h = unipotent (fun p => moved h p.1.1 p.1.2) ∧ ∀ f : MvPolynomial (Upper m) ℂ,
      aeval (fun p => moved h p.1.1 p.1.2) f =
        TrivSqZeroExt.inl f + TrivSqZeroExt.inr (torusAction m h f) :=
  ⟨moved_eq_unipotent h, aeval_moved h⟩

/-- The matrix entries are homogeneous coordinates on the unipotent group of `SL_m`. -/
theorem entries (m : ℕ) : IsHomogeneousCoordinates (torusAction m) (posRoot m) AlgEquiv.refl :=
  torusAction_X

/-- On the big cell of the flag variety of `SL₂` the coroot acts by `-2 y ∂/∂y`, as in (5.2-5). -/
theorem coroot_sl₂ (α : Upper 2) (f : MvPolynomial (Upper 2) ℂ) :
    torusAction 2 (coroot α) f = -2 * X α * pderiv α f := by
  have hs : ∀ β : Upper 2, β = α := by
    revert α
    decide
  refine (iff_eq_neg_sum.1 (entries 2) _ f).trans ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => absurd (hs β) hβ) fun h => absurd (Finset.mem_univ _) h,
    posRoot_coroot, AlgEquiv.coe_refl, id, smul_eq_C_mul, map_ofNat]
  ring

theorem aeval_update {ι : Type*} [DecidableEq ι] {a : ι} {f : MvPolynomial ι ℂ} (hf : a ∉ f.vars)
    (g : MvPolynomial ι ℂ) : aeval (Function.update X a g) f = f := by
  refine (eval₂Hom_congr' (g₂ := X) rfl (fun i hi _ => ?_) rfl).trans (aeval_X_left_apply f)
  exact Function.update_of_ne (fun h : i = a => hf (h ▸ hi)) _ _

/-- The change of coordinates that adds `f` to the variable `a`, where `f` does not contain `a`. -/
def shear {ι : Type*} [DecidableEq ι] (a : ι) (f : MvPolynomial ι ℂ) (hf : a ∉ f.vars) :
    MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ :=
  AlgEquiv.ofAlgHom (aeval (Function.update X a (X a + f))) (aeval (Function.update X a (X a - f)))
    (algHom_ext fun i => by
      rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
      rcases eq_or_ne i a with rfl | hi
      · rw [Function.update_self, map_sub, aeval_X, Function.update_self, aeval_update hf,
          add_sub_cancel_right]
      · rw [Function.update_of_ne hi, aeval_X, Function.update_of_ne hi])
    (algHom_ext fun i => by
      rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
      rcases eq_or_ne i a with rfl | hi
      · rw [Function.update_self, map_add, aeval_X, Function.update_self, aeval_update hf,
          sub_add_cancel]
      · rw [Function.update_of_ne hi, aeval_X, Function.update_of_ne hi])

theorem shear_X_self {ι : Type*} [DecidableEq ι] (a : ι) (f : MvPolynomial ι ℂ) (hf : a ∉ f.vars) :
    shear a f hf (X a) = X a + f :=
  (aeval_X _ a).trans (Function.update_self ..)

theorem shear_X_of_ne {ι : Type*} [DecidableEq ι] {a i : ι} (f : MvPolynomial ι ℂ)
    (hf : a ∉ f.vars) (hi : i ≠ a) : shear a f hf (X i) = X i :=
  (aeval_X _ i).trans (Function.update_of_ne hi ..)

/-- The place of the simple root `α₁` of `SL₃`. -/
abbrev e₁ : Upper 3 := ⟨(0, 1), by decide⟩

/-- The place of the simple root `α₂` of `SL₃`. -/
abbrev e₂ : Upper 3 := ⟨(1, 2), by decide⟩

/-- The place of the root `α₁ + α₂` of `SL₃`. -/
abbrev e₃ : Upper 3 := ⟨(0, 2), by decide⟩

/-- On the unipotent group of `SL₃` the entry of the highest root may be changed by a multiple of
the product of the two others: the coordinates `y₁`, `y₂`, `y₃ + c y₁ y₂` are homogeneous
as well. -/
theorem exists_other (c : ℂ) : ∃ y : MvPolynomial (Upper 3) ℂ ≃ₐ[ℂ] MvPolynomial (Upper 3) ℂ,
    y (X e₃) = X e₃ + C c * X e₁ * X e₂ ∧
      IsHomogeneousCoordinates (torusAction 3) (posRoot 3) y := by
  have hv : e₃ ∉ (C c * X e₁ * X e₂ : MvPolynomial (Upper 3) ℂ).vars := fun h => by
    rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
      · simp at h
      · simp [vars_X] at h
    · simp [vars_X] at h
  refine ⟨shear e₃ _ hv, shear_X_self .., fun h p => ?_⟩
  rcases eq_or_ne p e₃ with rfl | hp
  · have hr : posRoot 3 e₃ h = posRoot 3 e₁ h + posRoot 3 e₂ h := (sub_add_sub_cancel ..).symm
    rw [shear_X_self, map_add, Derivation.leibniz, Derivation.leibniz, torusAction_X, torusAction_X,
      torusAction_X, hr, ← algebraMap_eq, Derivation.map_algebraMap, smul_zero, add_zero]
    simp only [smul_eq_mul, smul_eq_C_mul, map_neg, map_add, algebraMap_eq]
    ring
  · rw [shear_X_of_ne _ _ hp, torusAction_X]

/-- On the unipotent group of `SL₃` there are coordinates `y₁ + y₂`, `y₂`, `y₃`, and they are not
homogeneous. -/
theorem exists_mixed : ∃ y : MvPolynomial (Upper 3) ℂ ≃ₐ[ℂ] MvPolynomial (Upper 3) ℂ,
    y (X e₁) = X e₁ + X e₂ ∧ ¬ IsHomogeneousCoordinates (torusAction 3) (posRoot 3) y := by
  refine ⟨shear e₁ (X e₂) (by simp [vars_X]), shear_X_self .., fun hy => ?_⟩
  have h := hy (coroot e₁) e₁
  rw [shear_X_self, map_add, torusAction_X, torusAction_X] at h
  have h2 := congrArg (coeff (Finsupp.single e₂ 1)) h
  have hne : Finsupp.single e₁ 1 ≠ Finsupp.single e₂ 1 := fun h => by
    simpa using Finsupp.single_left_injective one_ne_zero h
  simp [coeff_X, hne, posRoot, coroot] at h2
  norm_num at h2

/-- Coordinates with a constant term are not homogeneous. -/
theorem exists_translated {m : ℕ} (p : Upper m) :
    ∃ y : MvPolynomial (Upper m) ℂ ≃ₐ[ℂ] MvPolynomial (Upper m) ℂ,
      y (X p) = X p + 1 ∧ ¬ IsHomogeneousCoordinates (torusAction m) (posRoot m) y := by
  refine ⟨shear p 1 (by simp), shear_X_self .., fun hy => ?_⟩
  have h := hy (coroot p) p
  rw [shear_X_self, map_add, torusAction_X, Derivation.map_one_eq_zero, posRoot_coroot] at h
  have h2 := congrArg constantCoeff h
  simp at h2

end ComplementaryLemmas.HomogeneousCoordinates

end
