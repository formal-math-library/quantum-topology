import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.EquivariantMap

/-!
# The ends of the axis of a loxodromic element

In the group of an oriented hyperbolic manifold no element moves one fixed point of a loxodromic
element to the other.  So one of them is not in the orbit of a given point, and an equivariant map
of the points at infinity can have any value there.

## Main results

* `KashaevVolumeConjecture.RepresentationVolume.exists_smul_eq_forall_smul_ne`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.RepresentationVolume

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- An element other than the identity that fixes a point at infinity has exactly two fixed points,
if this point is not a parabolic fixed point. -/
theorem exists_ne_forall_smul_eq_iff (hΓ : S.IsOriented) {w : S.Γ} (hw : w ≠ 1) {x : OnePoint ℂ}
    (hx : ¬ IsParabolicFixedPoint S.Γ x) :
    letI := infinityAction hΓ
    w • x = x → ∃ y ≠ x, ∀ z : OnePoint ℂ, w • z = z ↔ z = x ∨ z = y := by
  let _ := infinityAction hΓ
  intro hwx
  obtain ⟨P, u, hu, hP⟩ := (isLoxodromic_of_fixed S.free hx (moebius_lift_mem hΓ w) hwx (by
    rw [moebius_lift]
    exact fun h => hw (Subtype.ext h))).exists_eq_dilationHom
  have hinj := Function.LeftInverse.injective (moebiusAtInfinity_inv_apply P)
  have key : ∀ t : OnePoint ℂ, w • moebiusAtInfinity P t = moebiusAtInfinity P t ↔
      t = ∞ ∨ t = (0 : ℂ) := fun t => by
    have h1 : w • moebiusAtInfinity P t =
        moebiusAtInfinity P (moebiusAtInfinity (affineMatrix u 0) t) := by
      show moebiusAtInfinity ((lift hΓ).toFun w) _ = _
      rw [← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul]
      refine SiteCells.moebiusAtInfinity_eq_of_moebius_eq ?_ t
      rw [map_mul, map_mul, hP, dilationHom_ofAdd, inv_mul_cancel_right]
    obtain ⟨h00, h01, h10, h11⟩ := affineMatrix_apply u 0
    rw [h1, hinj.eq_iff]
    induction t using OnePoint.rec with
    | infty => simpa using (Kleinian.moebiusAtInfinity_infty_iff _).2 h10
    | coe t =>
      have h0 : Complex.exp (-(u / 2)) ≠ 0 := Complex.exp_ne_zero _
      have h2 : Complex.exp (u / 2) ≠ Complex.exp (-(u / 2)) := fun h => by
        have := congrArg norm h
        rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at this
        simp at this
        linarith
      rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, h00, h01, h10, h11, zero_mul, zero_mul,
        zero_add, add_zero, if_neg h0, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, div_eq_iff h0]
      simp only [OnePoint.coe_ne_infty, false_or]
      rw [mul_comm, mul_eq_mul_left_iff, or_iff_right h2]
  obtain ⟨t, rfl⟩ : ∃ t, moebiusAtInfinity P t = x :=
    ⟨moebiusAtInfinity P⁻¹ x, Kleinian.moebiusAtInfinity_apply_inv P x⟩
  have h3 : ∀ s, s ≠ t → (∀ r, r = ∞ ∨ r = (0 : ℂ) ↔ r = t ∨ r = s) →
      ∃ y ≠ moebiusAtInfinity P t,
        ∀ z : OnePoint ℂ, w • z = z ↔ z = moebiusAtInfinity P t ∨ z = y :=
    fun s hs h => ⟨_, hinj.ne hs, fun z => by
      obtain ⟨r, rfl⟩ : ∃ r, moebiusAtInfinity P r = z :=
        ⟨moebiusAtInfinity P⁻¹ z, Kleinian.moebiusAtInfinity_apply_inv P z⟩
      rw [key, h, hinj.eq_iff, hinj.eq_iff]⟩
  rcases (key t).1 hwx with rfl | rfl
  · exact h3 _ (OnePoint.coe_ne_infty 0) fun r => Iff.rfl
  · exact h3 _ (OnePoint.infty_ne_coe 0) fun r => or_comm

variable {m l : Fin 1 → S.Γ} {g : Fin 1 → SL(2, ℂ)} {a b : Fin 1 → ℂ}

/-- In the group of a manifold with one cusp any two parabolic fixed points are translates. -/
theorem exists_smul_eq_of_isParabolicFixedPoint (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) {F x : OnePoint ℂ} (hF : IsParabolicFixedPoint S.Γ F)
    (hx : IsParabolicFixedPoint S.Γ x) :
    letI := infinityAction hΓ
    ∃ δ : S.Γ, δ • F = x := by
  let _ := infinityAction hΓ
  obtain ⟨A, i, hA, rfl⟩ := h.exists_centre_eq hΓ hF
  obtain ⟨B, j, hB, rfl⟩ := h.exists_centre_eq hΓ hx
  refine ⟨⟨moebius B, hB⟩ * ⟨moebius A, hA⟩⁻¹, ?_⟩
  show moebiusAtInfinity ((lift hΓ).toFun _) _ = _
  rw [Subsingleton.elim j i, ← moebiusAtInfinity_mul]
  refine SiteCells.moebiusAtInfinity_eq_of_moebius_eq ?_ _
  rw [map_mul, moebius_lift, map_mul, map_mul]
  show moebius B * (moebius A)⁻¹ * _ = _
  rw [← mul_assoc, inv_mul_cancel_right]

/-- **One end of an axis is not in the orbit of a given point.** -/
theorem exists_smul_eq_forall_smul_ne (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {F : OnePoint ℂ} (hF : IsParabolicFixedPoint S.Γ F) {w : S.Γ} :
    letI := infinityAction hΓ
    (∀ δ : S.Γ, w • δ • F ≠ δ • F) → ∀ p : OnePoint ℂ,
      ∃ q : OnePoint ℂ, w • q = q ∧ ∀ γ : S.Γ, γ • p ≠ q := by
  let _ := infinityAction hΓ
  intro hwF p
  have hpar : ∀ x, w • x = x → ¬ IsParabolicFixedPoint S.Γ x := fun x hwx hx => by
    obtain ⟨δ, rfl⟩ := exists_smul_eq_of_isParabolicFixedPoint hΓ h hF hx
    exact hwF δ hwx
  have hw : w ≠ 1 := by
    rintro rfl
    exact hwF 1 (one_smul _ _)
  obtain ⟨x, hx⟩ := exists_moebiusAtInfinity_eq_self ((lift hΓ).toFun w)
  have hwx : w • x = x := hx
  obtain ⟨y, hyx, hfix⟩ := exists_ne_forall_smul_eq_iff hΓ hw (hpar x hwx) hwx
  have hwy := (hfix y).2 (.inr rfl)
  by_contra! h
  obtain ⟨γ, rfl⟩ := h x hwx
  obtain ⟨δ, hδ⟩ := h y hwy
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = δ * γ⁻¹ := ⟨_, rfl⟩
  have hσx : σ • γ • p = y := by rw [hσ, mul_smul, inv_smul_smul, hδ]
  generalize γ • p = x at *
  -- the conjugate by `σ` fixes `y`, so it commutes with `w` and fixes `x` too
  have h1 : (σ * w * σ⁻¹) • y = y := by
    rw [mul_smul, mul_smul, ← hσx, inv_smul_smul, hwx]
  have h2 : (σ * w * σ⁻¹) • x = x :=
    moebiusAtInfinity_eq_self_of_commute (mul_comm_of_fixed (hpar y hwy)
      (moebius_lift_mem hΓ w) (moebius_lift_mem hΓ _) hwy h1) (by
        rw [moebius_lift]
        exact fun h => hw (Subtype.ext h)) hwx
  have h3 : σ • y = x := by
    rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul, hfix] at h2
    exact (inv_smul_eq_iff.1 (h2.resolve_left fun h => hyx
      (hσx.symm.trans (inv_smul_eq_iff.1 h).symm))).symm
  -- so the square of `σ` fixes three points
  obtain ⟨z, hz⟩ := exists_moebiusAtInfinity_eq_self ((lift hΓ).toFun σ)
  have hσz : σ • z = z := hz
  have h4 : σ * σ = 1 := by
    by_contra h4
    obtain ⟨t, -, ht⟩ := exists_ne_forall_smul_eq_iff hΓ h4 (hpar x hwx)
      (by rw [mul_smul, hσx, h3])
    have hy := ((ht y).1 (by rw [mul_smul, h3, hσx])).resolve_left hyx
    rcases (ht z).1 (by rw [mul_smul, hσz, hσz]) with rfl | h5
    · exact hyx (hσx.symm.trans hσz)
    · rw [← hy] at h5
      exact hyx (by rw [← h3, ← h5, hσz])
  have h5 : σ = 1 := Subtype.ext (eq_one_of_isOfFinOrder_of_forall_fixed_eq_one hΓ S.free σ.2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two]; exact congrArg Subtype.val h4⟩))
  exact hyx (by rw [← hσx, h5, one_smul])

end KashaevVolumeConjecture.RepresentationVolume

end
