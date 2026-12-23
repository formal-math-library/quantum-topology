import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting

/-!
# The classes of a datum from the signs of its form on the kernels of its labels

A Hessian which is negative on a subspace of dimension `i` and nonnegative where the first `i`
labels vanish has a negative projection of rank `i` on which these labels are a framing.  So it
is a Morse point of index `i` when it is positive there, and a birth when it has a kernel vector
on which they vanish and the next label is one, with positive cubic term, and is positive where
also this label vanishes.  No coordinates are orthonormal in this, so the classes of a model can
be read in any frame.

## Main results

* `TangleGeneral.Higher.exists_splitting_of_labels`: the negative projection.
* `TangleGeneral.Higher.isMorse_of_labels`, `TangleGeneral.Higher.isBirth_of_labels`: the classes.
-/

open Matrix CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {n i : ℕ} {J : CriticalData n}

/-- The values of the first labels, linearly. -/
def labelValues (J : CriticalData n) (h : i ≤ n) : (Fin n → ℝ) →ₗ[ℝ] (Fin i → ℝ) :=
  (Matrix.of fun a : Fin i ↦ J.label (a.castLE h)).mulVecLin

/-- Their values. -/
theorem labelValues_apply (h : i ≤ n) (u : Fin n → ℝ) (a : Fin i) :
    labelValues J h u a = J.label (a.castLE h) ⬝ᵥ u :=
  rfl

/-- **The negative projection framed by the labels**: where the Hessian is negative on a subspace
of dimension `i` and nonnegative where the first `i` labels vanish. -/
theorem exists_splitting_of_labels (hJ : J.IsRegular) (h : i ≤ n)
    {f : (Fin i → ℝ) →ₗ[ℝ] Fin n → ℝ} (hneg : ∀ x, x ≠ 0 → J.hessian (f x) (f x) < 0)
    (hnn : ∀ u, labelValues J h u = 0 → 0 ≤ J.hessian u u) :
    ∃ P, J.IsSplitting i P ∧ LinearIndependent ℝ (fun a : Fin i ↦ P (J.label (a.castLE h))) ∧
      ∀ u, P u = 0 → 0 ≤ J.hessian u u := by
  classical
  obtain ⟨M, hM, -, hMneg⟩ := exists_isNegativeProjection hJ.isHermitian
    (Finset.univ.filter fun a ↦ hJ.isHermitian.eigenvalues a < 0)
    (fun a ha ↦ (Finset.mem_filter.1 ha).2.le) fun a ha ↦ by simpa using ha
  replace hMneg := hMneg fun a ha ↦ (Finset.mem_filter.1 ha).2
  have hP := CriticalData.isSplitting_toLin' hJ hM hMneg
  set P := Matrix.toLin' M
  have hker : ∀ u, P u = 0 → 0 ≤ J.hessian u u := fun u hu ↦ by
    rw [hJ.hessian_eq]
    exact hM.nonneg_of_eq_zero hu
  -- the labels are injective on the negative directions, and the subspace projects injectively
  have hℓ : Function.Injective ((labelValues J h).domRestrict (LinearMap.range P)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ Subtype.ext ?_
    obtain ⟨w, hw⟩ := u.2
    by_contra hne
    have := hP.neg w (by rw [hw]; exact hne)
    rw [hw] at this
    exact (hnn u.1 hu).not_gt this
  have hf : Function.Injective (P.rangeRestrict ∘ₗ f) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    by_contra hne
    exact (hker _ (congrArg Subtype.val hx)).not_gt (hneg x hne)
  have hle := LinearMap.finrank_le_finrank_of_injective hℓ
  have hge := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fin_fun] at hle hge
  have hdim : Module.finrank ℝ (LinearMap.range P) = i := le_antisymm hle hge
  refine ⟨P, ⟨hP.idempotent, hP.symm, hdim, hP.orth, hP.neg⟩,
    Fintype.linearIndependent_iff.2 fun c hc ↦ ?_, hker⟩
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hdim, Module.finrank_fin_fun])).1 hℓ
  obtain ⟨⟨_, w, rfl⟩, hw⟩ := hsurj c
  have hsum : ∑ a, c a * c a = 0 := by
    calc ∑ a, c a * c a = ∑ a, c a * (P (J.label (a.castLE h)) ⬝ᵥ w) :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [← congrFun hw a, hP.symm]
            rfl
      _ = (∑ a, c a • P (J.label (a.castLE h))) ⬝ᵥ w := by
          simp [sum_dotProduct, smul_dotProduct]
      _ = 0 := by rw [hc, zero_dotProduct]
  exact fun a ↦ mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_self_nonneg (c b)).1 hsum a (Finset.mem_univ a))

/-- Where the form is positive on the kernel of some covectors, and nonpositive on combinations
of the negative directions and more vectors killed by the projection and orthogonal for it, there
are no more of these than covectors. -/
theorem not_injective_of_pos {d m : ℕ} (ℓ : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hpos : ∀ u, ℓ u = 0 → u ≠ 0 → 0 < J.hessian u u)
    {φ : (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ} (hinj : Function.Injective φ)
    (hle : ∀ x, J.hessian (φ x) (φ x) ≤ 0) : m ≤ d := by
  have h : Function.Injective (ℓ ∘ₗ φ) := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    by_contra hne
    exact (hle x).not_gt (hpos _ hx ((map_ne_zero_iff φ hinj).2 hne))
  simpa using LinearMap.finrank_le_finrank_of_injective h

/-- A sum with a vector killed by a splitting and nonpositive, or one orthogonal to all. -/
theorem hessian_add_add {P : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ} (hJ : J.IsRegular)
    (hP : J.IsSplitting i P) (w u : Fin n → ℝ) (hu : P u = 0) :
    J.hessian (P w + u) (P w + u) = J.hessian (P w) (P w) + J.hessian u u := by
  have h₁ : J.hessian (P w) u = 0 := by simpa [hu] using (hP.orth w u).1
  have h₂ : J.hessian u (P w) = 0 := by rw [hJ.symm, h₁]
  simp only [hJ.hessian_eq, mulVec_add, dotProduct_add, add_dotProduct] at h₁ h₂ ⊢
  linarith

/-- **Morse points from the labels**: the Hessian is negative on a subspace of dimension `i` and
positive where the first `i` labels vanish. -/
theorem isMorse_of_labels (hJ : J.IsRegular) (h : i ≤ n)
    {f : (Fin i → ℝ) →ₗ[ℝ] Fin n → ℝ} (hneg : ∀ x, x ≠ 0 → J.hessian (f x) (f x) < 0)
    (hpos : ∀ u, labelValues J h u = 0 → u ≠ 0 → 0 < J.hessian u u) : J.IsMorse i := by
  obtain ⟨P, hP, hlin, hker⟩ := exists_splitting_of_labels hJ h hneg fun u hu ↦ by
    rcases eq_or_ne u 0 with rfl | h0
    · simp [hJ.hessian_eq]
    · exact (hpos u hu h0).le
  refine ⟨h, P, hP, fun u hu hu0 ↦ (hker u hu).lt_of_ne fun e ↦ ?_, hlin⟩
  -- the negative directions and a null vector off them would be one direction too many
  obtain ⟨b⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank ℝ (Fin i → ℝ) = Module.finrank ℝ (LinearMap.range P) by
      rw [Module.finrank_fin_fun, hP.finrank_range])
  let φ : (Fin (i + 1) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    (LinearMap.range P).subtype ∘ₗ b.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ Fin.castSucc +
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (i + 1) ↦ ℝ) (Fin.last i)).smulRight u
  have hfix : ∀ x : Fin (i + 1) → ℝ, ∃ w, φ x = P w + x (Fin.last i) • u ∧
      P w = b (x ∘ Fin.castSucc) := fun x ↦ by
    obtain ⟨w, hw⟩ := (b (x ∘ Fin.castSucc)).2
    exact ⟨w, by simp [φ, hw, LinearMap.funLeft, Function.comp_def], hw⟩
  refine absurd (not_injective_of_pos (labelValues J h) hpos (φ := φ) ?_ fun x ↦ ?_) (by omega)
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨w, hw, hb⟩ := hfix x
    rw [hx] at hw
    have hw0 : P w = 0 := by simpa [hu, hP.idempotent] using (congrArg P hw).symm
    rw [hw0, zero_add, eq_comm, smul_eq_zero] at hw
    have hc : x ∘ Fin.castSucc = 0 := b.map_eq_zero_iff.1 (Subtype.ext (hb.symm.trans hw0))
    exact funext fun a ↦ by
      cases a using Fin.lastCases with
      | last => exact hw.resolve_right hu0
      | cast a => exact congrFun hc a
  · obtain ⟨w, hw, -⟩ := hfix x
    rw [hw, hessian_add_add hJ hP w _ (by rw [map_smul, hu, smul_zero])]
    have h₀ : J.hessian (x (Fin.last i) • u) (x (Fin.last i) • u) = 0 := by
      rw [hJ.hessian_eq] at e ⊢
      simp [mulVec_smul, ← e]
    rw [h₀, add_zero]
    by_cases hw0 : P w = 0
    · simp [hw0, hJ.hessian_eq]
    · exact (hP.neg w hw0).le

/-- **Births from the labels**: a negative subspace of dimension `i`, a kernel vector on which the
first `i` labels vanish and the next is one, with positive cubic term, and the Hessian
nonnegative where the first `i` vanish and positive where also the next does. -/
theorem isBirth_of_labels (hJ : J.IsRegular) (h : i < n)
    {f : (Fin i → ℝ) →ₗ[ℝ] Fin n → ℝ} (hneg : ∀ x, x ≠ 0 → J.hessian (f x) (f x) < 0)
    (hnn : ∀ u, labelValues J h.le u = 0 → 0 ≤ J.hessian u u)
    (hpos : ∀ u, labelValues J (Nat.succ_le_of_lt h) u = 0 → u ≠ 0 → 0 < J.hessian u u)
    {e : Fin n → ℝ} (hker : ∀ w, J.hessian e w = 0)
    (hzero : ∀ a : Fin i, J.label (a.castLE h.le) ⬝ᵥ e = 0) (hone : J.label ⟨i, h⟩ ⬝ᵥ e = 1)
    (hcub : 0 < J.cubic e) : J.IsBirth i := by
  obtain ⟨P, hP, hlin, hkerP⟩ := exists_splitting_of_labels hJ h.le hneg hnn
  have he0 : e ≠ 0 := fun e0 ↦ by simp [e0] at hone
  have hPe : P e = 0 := by
    by_contra hne
    refine (hP.neg e hne).ne ?_
    have h₂ := (hP.orth e e).1
    have h₃ : J.hessian (P e) e = 0 := by rw [hJ.symm, hker]
    simp only [hJ.hessian_eq, mulVec_sub, dotProduct_sub] at h₂ h₃ ⊢
    linarith
  refine ⟨h, P, e, e, hP, hPe, he0, hker, fun u hu hue hu0 ↦ (hkerP u hu).lt_of_ne fun e' ↦ ?_,
    hlin, ⟨1, by rw [hPe, sub_zero, one_smul]⟩, hzero, hone,
    mul_pos (CriticalData.dotProduct_self_pos he0) hcub⟩
  obtain ⟨b⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank ℝ (Fin i → ℝ) = Module.finrank ℝ (LinearMap.range P) by
      rw [Module.finrank_fin_fun, hP.finrank_range])
  let φ : (Fin (i + 2) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    (LinearMap.range P).subtype ∘ₗ b.toLinearMap ∘ₗ
        LinearMap.funLeft ℝ ℝ (fun a : Fin i ↦ a.castSucc.castSucc) +
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (i + 2) ↦ ℝ) (Fin.last i).castSucc).smulRight u +
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (i + 2) ↦ ℝ) (Fin.last (i + 1))).smulRight e
  have hfix : ∀ x : Fin (i + 2) → ℝ, ∃ w,
      φ x = P w + (x (Fin.last i).castSucc • u + x (Fin.last (i + 1)) • e) ∧
      P w = b fun a ↦ x a.castSucc.castSucc := fun x ↦ by
    obtain ⟨w, hw⟩ := (b fun a ↦ x a.castSucc.castSucc).2
    exact ⟨w, by simp [φ, hw, LinearMap.funLeft, Function.comp_def, add_assoc], hw⟩
  refine absurd (not_injective_of_pos (labelValues J (Nat.succ_le_of_lt h)) hpos (φ := φ) ?_
    fun x ↦ ?_) (by omega)
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨w, hw, hb⟩ := hfix x
    rw [hx] at hw
    have hw0 : P w = 0 := by simpa [hu, hPe, hP.idempotent] using (congrArg P hw).symm
    rw [hw0, zero_add] at hw
    have hc : (fun a : Fin i ↦ x a.castSucc.castSucc) = 0 :=
      b.map_eq_zero_iff.1 (Subtype.ext (hb.symm.trans hw0))
    have hu' : x (Fin.last i).castSucc = 0 := by
      have := congrArg (fun y ↦ y ⬝ᵥ u) hw
      simp only [zero_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_comm e u, hue,
        smul_eq_mul, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (CriticalData.dotProduct_self_pos hu0).ne'
    have he' : x (Fin.last (i + 1)) = 0 := by
      rw [hu', zero_smul, zero_add, eq_comm, smul_eq_zero] at hw
      exact hw.resolve_right he0
    exact funext fun a ↦ by
      cases a using Fin.lastCases with
      | last => exact he'
      | cast a =>
        cases a using Fin.lastCases with
        | last => exact hu'
        | cast a => exact congrFun hc a
  · obtain ⟨w, hw, -⟩ := hfix x
    rw [hw, hessian_add_add hJ hP w _ (by simp [hu, hPe])]
    have h₀ : J.hessian (x (Fin.last i).castSucc • u + x (Fin.last (i + 1)) • e)
        (x (Fin.last i).castSucc • u + x (Fin.last (i + 1)) • e) = 0 := by
      have h₁ := hker u
      have h₂ := hker e
      have h₃ : J.hessian u e = 0 := by rw [hJ.symm, h₁]
      simp only [hJ.hessian_eq] at e' h₁ h₂ h₃ ⊢
      simp [mulVec_add, mulVec_smul, h₁, h₂, h₃, ← e']
    rw [h₀, add_zero]
    by_cases hw0 : P w = 0
    · simp [hw0, hJ.hessian_eq]
    · exact (hP.neg w hw0).le

end TangleGeneral.Higher
