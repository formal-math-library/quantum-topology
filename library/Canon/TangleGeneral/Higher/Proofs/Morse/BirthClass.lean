import Canon.TangleGeneral.Higher.Proofs.Classes.Slope
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthMarks

/-!
# Data read along an axis with slopes

Let the labels read coordinates up to an axis, let these be orthogonal to the coordinates beyond
it, and let the Hessian be a multiple of the square of the axis with the signed squares.  Where
the multiple is not positive the negative projection is that on the coordinates up to the axis
and the kernel is on the axis.  So the data are allowed with a slope as soon as its rows pair
positively with the coordinates up to the axis where the Hessian is not positive; the rising of
the kernel follows from this.  Where the axis is convex nothing is asked, as no negative
projection reaches the index above.

## Main definitions

* `TangleGeneral.Higher.Member.birthRows`: the rows of a vector of the plane of a member.

## Main results

* `TangleGeneral.Higher.Member.exists_negativeProjection_of_axis`: the negative directions.
* `TangleGeneral.Higher.Member.hasSlope_of_axis`: the data are allowed with the slope.
-/

open Set Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (rowDir)
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral.Higher.Member

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The rows of a vector of the plane after a change of the horizontal coordinates and a
matrix. -/
def birthRows (M : Member k n l) (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (N : (Fin (k + n) → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ)) (σ : Fin (l + 1) → ℝ)
    (τ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun b : Fin n ↦ (g *ᵥ N (M.dir σ τ)) (Fin.natAdd k b)) 0

/-- **The projection on the coordinates up to an axis** which splits orthogonally: it is symmetric
and of their rank. -/
theorem exists_axisProjection (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (horth : ∀ u v, (∀ a, a ≤ p → L u a = 0) → (∀ a, p < a → L v a = 0) → u ⬝ᵥ v = 0) :
    ∃ Q : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ),
      (∀ u a, L (Q u) a = if a ≤ p then L u a else 0) ∧ (∀ u, Q (Q u) = Q u) ∧
        (∀ u v, Q u ⬝ᵥ v = u ⬝ᵥ Q v) ∧
          Module.finrank ℝ (LinearMap.range Q) = (p : ℕ) + 1 := by
  let Q : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) := L.symm.toLinearMap ∘ₗ
    (LinearMap.pi fun a ↦ if a ≤ p then LinearMap.proj a else 0) ∘ₗ L.toLinearMap
  have hQ : ∀ u a, L (Q u) a = if a ≤ p then L u a else 0 := fun u a ↦ by
    simp only [Q, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.pi_apply]
    split_ifs <;> rfl
  have hQQ : ∀ u, Q (Q u) = Q u := fun u ↦ L.injective <| funext fun a ↦ by
    simp only [hQ]
    split_ifs <;> rfl
  have hsymm : ∀ u v, Q u ⬝ᵥ v = u ⬝ᵥ Q v := by
    have key : ∀ u v, Q u ⬝ᵥ (v - Q v) = 0 := fun u v ↦ by
      rw [dotProduct_comm]
      refine horth _ _ (fun a ha ↦ by simp [map_sub, hQ, ha]) fun a ha ↦ ?_
      simp [hQ, ha.not_ge]
    intro u v
    have h₁ := key u v
    have h₂ := key v u
    rw [dotProduct_sub, sub_eq_zero] at h₁ h₂
    rw [h₁, dotProduct_comm u (Q v), h₂, dotProduct_comm]
  refine ⟨Q, hQ, hQQ, hsymm, ?_⟩
  let e : (Fin ((p : ℕ) + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    L.symm.toLinearMap ∘ₗ LinearMap.pi fun a : Fin (n + 1) ↦
      if ha : (a : ℕ) < (p : ℕ) + 1 then LinearMap.proj ⟨a, ha⟩ else 0
  have hr : LinearMap.range Q = LinearMap.range e := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      refine ⟨fun b ↦ L u (b.castLE p.isLt), L.injective (funext fun a ↦ ?_)⟩
      rcases le_or_gt a p with h | h
      · simp [e, hQ, h]
      · simp [e, hQ, h.not_ge]
    · rintro _ ⟨y, rfl⟩
      refine ⟨e y, L.injective (funext fun a ↦ ?_)⟩
      rw [hQ]
      split_ifs with h
      · rfl
      · simp [e, h]
  rw [hr, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero e).2 fun y hy ↦ funext
    fun b ↦ by
      have := congrFun (congrArg L hy) (b.castLE p.isLt)
      simpa [e, show (b.castLE p.isLt : Fin (n + 1)) ≤ p from
        Fin.le_def.2 (Nat.le_of_lt_succ b.2)] using this), Module.finrank_fin_fun]

/-- **The negative projection of data read along an axis** where the axis is not positive: on the
coordinates up to the axis, which the labels read. -/
theorem exists_negativeProjection_of_axis {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) {m : ℝ}
    (hH : ∀ u v, J.hessian u v = L u p * L v p * m + ∑ i, 2 * axisSign p i * L u i * L v i)
    (hle : m ≤ 0) (hlabel : ∀ a, a ≤ p → ∀ u, J.label a ⬝ᵥ u = L u a)
    (horth : ∀ u v, (∀ a, a ≤ p → L u a = 0) → (∀ a, p < a → L v a = 0) → u ⬝ᵥ v = 0) :
    ∃ P₀, IsNegativeProjection J.hessianMatrix ((p : ℕ) + 1) P₀ ∧
      IsPositiveOff J.hessianMatrix P₀ ∧ ∀ (a : Fin ((p : ℕ) + 1)) u,
        P₀ *ᵥ J.label (a.castLE p.isLt) ⬝ᵥ u = L u (a.castLE p.isLt) := by
  classical
  obtain ⟨Q, hQ, hQQ, hsymm, hrank⟩ := exists_axisProjection L horth
  set P₀ := LinearMap.toMatrix' Q with hP₀
  have hmul : ∀ u, P₀ *ᵥ u = Q u := fun u ↦ LinearMap.toMatrix'_mulVec Q u
  have hHd : ∀ u v, u ⬝ᵥ J.hessianMatrix *ᵥ v = J.hessian u v := fun u v ↦
    (hJ.hessian_eq u v).symm
  have hP : IsNegativeProjection J.hessianMatrix ((p : ℕ) + 1) P₀ := by
    refine ⟨Matrix.ext_of_mulVec_single fun b ↦ funext fun a ↦ ?_, Matrix.ext_of_mulVec_single
      fun b ↦ ?_, Matrix.ext_of_mulVec_single fun b ↦ funext fun a ↦ ?_, ?_, fun v ↦ ?_, fun v ↦ ?_⟩
    · have := hsymm (Pi.single a 1) (Pi.single b 1)
      rw [← hmul, ← hmul, dotProduct_single, single_dotProduct, one_mul, mul_one] at this
      simpa [Matrix.mulVec_single] using this
    · rw [← Matrix.mulVec_mulVec, hmul, hmul, hQQ]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hc' : ∀ u v, J.hessian u (Q v) = J.hessian (Q u) v := fun u v ↦ by
        rw [hH, hH, hQ, hQ, if_pos le_rfl, if_pos le_rfl]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp only [hQ]
        split_ifs <;> ring
      have e := hc' (Pi.single a 1) (Pi.single b 1)
      rw [← hHd, ← hHd, ← hmul, single_dotProduct, one_mul, hsymm (Pi.single a 1),
        ← hmul (J.hessianMatrix *ᵥ Pi.single b 1), single_dotProduct, one_mul] at e
      exact e
    · rw [hP₀, CriticalData.trace_eq_finrank_range hQQ, hrank]
    · rw [hmul, hHd, hessian_self_of_axis L hH]
      refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _))
        (Finset.sum_nonpos fun i _ ↦ ?_)
      rw [hQ]
      rcases lt_trichotomy i p with h | rfl | h
      · simp [axisSign, h, h.le, sq_nonneg]
      · simp [axisSign_self]
      · simp [h.not_ge]
    · rw [hmul, hHd]
      exact (hessian_nonneg_of_axis L hH (fun a ha ↦ by simp [map_sub, hQ, ha.le])
        (by simp [map_sub, hQ])).1
  have hoff : IsPositiveOff J.hessianMatrix P₀ := fun v hv hv0 ↦ by
    rw [hHd]
    have e : ∀ a, a ≤ p → L v a = 0 := fun a ha ↦ by
      simpa [hQ, ha] using congrFun (congrArg L ((hmul v).symm.trans hv)) a
    exact (hessian_nonneg_of_axis L hH (fun a ha ↦ e a ha.le)
      (by simp [e p le_rfl])).2 hv0 (Or.inr (e p le_rfl))
  have hrow : ∀ (a : Fin ((p : ℕ) + 1)) u,
      P₀ *ᵥ J.label (a.castLE p.isLt) ⬝ᵥ u = L u (a.castLE p.isLt) := fun a u ↦ by
    have ha : (a.castLE p.isLt : Fin (n + 1)) ≤ p := Fin.le_def.2 (Nat.le_of_lt_succ a.2)
    rw [hmul, hsymm, show L u (a.castLE p.isLt) = L (Q u) (a.castLE p.isLt) by rw [hQ, if_pos ha],
      hlabel _ ha]
  exact ⟨P₀, hP, hoff, hrow⟩

/-- **The kernel of data read along an axis** is on the axis, and only where it is flat. -/
theorem kernel_of_axis {J : CriticalData (n + 1)} (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    {m : ℝ}
    (hH : ∀ u v, J.hessian u v = L u p * L v p * m + ∑ i, 2 * axisSign p i * L u i * L v i)
    {v : Fin (n + 1) → ℝ} (hv0 : v ≠ 0) (hker : ∀ w, J.hessian v w = 0) :
    (∀ a, a ≠ p → L v a = 0) ∧ L v p ≠ 0 ∧ m = 0 := by
  have hLv : ∀ a, a ≠ p → L v a = 0 := fun a ha ↦ by
    have := hker (L.symm (Pi.single a 1))
    rw [hH, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne ha.symm, Finset.sum_eq_single a
      (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp), Pi.single_eq_same] at this
    simpa [axisSign_ne_zero ha] using this
  have hLp : L v p ≠ 0 := fun e ↦ hv0 <| L.injective <| funext fun a ↦ by
    rcases eq_or_ne a p with rfl | ha
    · simp [e]
    · simp [hLv a ha]
  have hm0 : m = 0 := by
    have := hker (L.symm (Pi.single p 1))
    rw [hH, LinearEquiv.apply_symm_apply, Pi.single_eq_same, Finset.sum_eq_zero
      fun b _ ↦ ?_, add_zero, mul_one, mul_eq_zero] at this
    · exact this.resolve_left hLp
    rcases eq_or_ne b p with rfl | hb
    · simp [axisSign_self]
    · simp [Pi.single_eq_of_ne hb]
  exact ⟨hLv, hLp, hm0⟩

/-- **Data read along an axis are allowed with a slope** when, in coordinates read by the labels
up to the axis and split orthogonally by it, the rows of the slope pair positively with the
coordinates up to the axis where the Hessian is not positive. -/
theorem hasSlope_of_axis {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) {m t : ℝ}
    (hH : ∀ u v, J.hessian u v = L u p * L v p * m + ∑ i, 2 * axisSign p i * L u i * L v i)
    (hC : m = 0 → ∀ u, (∀ i, i ≠ p → L u i = 0) → J.cubic u = L u p ^ 3 * t)
    (hlabel : ∀ a, a ≤ p → ∀ u, J.label a ⬝ᵥ u = L u a)
    (horth : ∀ u v, (∀ a, a ≤ p → L u a = 0) → (∀ a, p < a → L v a = 0) → u ⬝ᵥ v = 0)
    {rows : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} (hslope : ∀ u, J.slope u = rows (L u))
    (ht : m = 0 → 0 < t)
    (hpair : m ≤ 0 → ∀ τ, τ ≠ 0 → τ p ^ 2 * m + ∑ i, 2 * axisSign p i * τ i ^ 2 ≤ 0 →
      ((p : ℕ) = n → τ 0 = 0) →
        0 < ∑ a : Fin ((p : ℕ) + 1), rows τ (rowDir a) * τ (a.castLE p.isLt)) :
    J.IsAllowed ((p : ℕ) + 1) ∧ HasSlope ((p : ℕ) + 1) J := by
  classical
  obtain ⟨hneg, hposM, hbirth⟩ := classes_of_axis hJ L hH hC hlabel
  rcases lt_or_ge 0 m with hpos | hle
  · obtain ⟨-, P₁, hP₁, -, hoff₁, -⟩ := (CriticalData.isMorse_iff hJ).1 (hposM hpos)
    refine ⟨Or.inl ⟨_, Nat.le_succ _, hposM hpos⟩, fun _ P hP ↦ ?_, fun i hi _ _ P hP ↦ ?_⟩
    · exact absurd (hP₁.rank_le_of_isPositiveOff hP hoff₁) (by omega)
    · exact absurd (hP₁.rank_le_of_isPositiveOff hP hoff₁) (by omega)
  refine ⟨?_, ?_⟩
  · rcases hle.lt_or_eq with h | h
    · exact Or.inl ⟨_, le_rfl, hneg h⟩
    · exact Or.inr ⟨_, Nat.lt_succ_self _, hbirth h (ht h)⟩
  obtain ⟨P₀, hP, hoff, hrow⟩ := exists_negativeProjection_of_axis hJ L hH hle hlabel horth
  have key : ∀ u, u ≠ 0 → J.hessian u u ≤ 0 → ((p : ℕ) = n → L u 0 = 0) →
      0 < J.morsePairing p.isLt P₀ u := fun u hu hu' ht ↦ by
    refine (hpair hle (L u) ((map_ne_zero_iff L L.injective).2 hu)
      (by rw [hessian_self_of_axis L hH] at hu'; linarith) ht).trans_eq
      (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [hslope, hrow]
  refine ⟨fun hk P hP' u hu hu' ↦ ?_, fun i hi hin hn P hP' ↦ ?_⟩
  · obtain rfl : P = P₀ := hP.eq_of_isPositiveOff hP' hoff
    exact key u hu hu' fun e ↦ absurd hk (by omega)
  obtain rfl : i = (p : ℕ) := by omega
  obtain rfl : P = P₀ := hP.eq_of_isPositiveOff hP' hoff
  refine ⟨fun u hu hu' ht ↦ key u hu hu' fun e ↦ ?_, fun v hPv hv hker ↦ ?_⟩
  · have := (hrow ⟨0, Nat.succ_pos _⟩ u).symm.trans (ht ⟨0, Nat.succ_pos _⟩ (by simp; omega))
    simpa using this
  have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hv
  obtain ⟨hLv, hLp, hm0⟩ := kernel_of_axis L hH hv0 hker
  have hrise : 0 < J.slope v (rowDir (Fin.last (p : ℕ))) * L v p := by
    have ht : (p : ℕ) = n → L v 0 = 0 := fun e ↦
      hLv 0 (Fin.ne_of_lt (Fin.lt_def.2 (by rw [Fin.val_zero]; omega)))
    refine (key v hv0 (hker v).le ht).trans_eq ?_
    simp only [CriticalData.morsePairing, hrow]
    rw [Finset.sum_eq_single (Fin.last (p : ℕ)) (fun b _ hb ↦ ?_) (by simp)]
    · rfl
    · rw [hLv _ fun e ↦ hb (Fin.ext (by simpa using congrArg Fin.val e)), mul_zero]
  rw [hC hm0 v hLv]
  have hsq := sq_pos_of_ne_zero hLp
  nlinarith [mul_pos (mul_pos hrise hsq) (ht hm0)]

end TangleGeneral.Higher.Member
