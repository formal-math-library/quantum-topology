import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.OctahedraVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.ShapeEquations
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.ShapeMap
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.ShapeSum
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.VolumeBounds

/-!
# The volume of a double twist knot in terms of shapes

The volume of a hyperbolic double twist knot is twice the value of a pair of shapes that satisfy the
equations of both bands, and no such pair has a larger value.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_isShapePair`
* `KashaevVolumeConjecture.DoubleTwist.IsShapePair.le_volume`
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.CompleteStructure FiniteTypeFoundations
  KashaevVolumeConjecture.RepresentationVolume KashaevVolumeConjecture.CornerCount
open scoped Manifold MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DoubleTwist

open Published3

/-- A triangular matrix of a loxodromic isometry has an eigenvalue off the unit circle. -/
theorem norm_apply_ne_one {r : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hr : Kleinian.Gluing.IsLoxodromic r) {K A : SL(2, ℂ)}
    (hA : moebius K * r * (moebius K)⁻¹ = moebius A) (h0 : A 0 1 * A 1 0 = 0) : ‖A 1 1‖ ≠ 1 := by
  obtain ⟨D, rfl, hD⟩ := hr
  intro h1
  refine hD ?_
  rw [← map_mul, ← map_inv, ← map_mul] at hA
  have h2 : D.1.trace ^ 2 = A.1.trace ^ 2 := by
    rw [← Jorgensen.trace_conj K D]
    rcases coe_eq_or_eq_neg_of_moebius_eq hA with e | e
    · rw [e]
    · rw [e, trace_neg, neg_sq]
  have hdet := A.2
  rw [det_fin_two, h0, sub_zero] at hdet
  have h3 : A 0 0 = (starRingEnd ℂ) (A 1 1) := by
    rw [eq_inv_of_mul_eq_one_left hdet, Complex.inv_eq_conj h1]
  rw [h2, Kleinian.Gluing.sq_mem_iff, trace_fin_two, h3]
  have h4 := Complex.abs_re_le_norm (A 1 1)
  rw [h1] at h4
  simp only [Complex.add_im, Complex.conj_im, neg_add_cancel, Complex.add_re, Complex.conj_re,
    true_and]
  rw [← two_mul, abs_mul, abs_two]
  linarith

/-- A conjugate of a translation that fixes `1` is a parabolic matrix in normal form. -/
theorem exists_eq_parabolicMatrix {A : SL(2, ℂ)} {w : ℂ} (hw : w ≠ 0)
    (h : moebiusAtInfinity (A * translationMatrix w * A⁻¹) (1 : ℂ) = (1 : ℂ)) :
    ∃ τ : ℂ, τ ≠ 0 ∧ A * translationMatrix w * A⁻¹ = parabolicMatrix 1 τ := by
  obtain ⟨h00, h01, h10, h11⟩ := conj_translationMatrix_apply A w
  rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, h00, h01, h10, h11] at h
  split_ifs at h with h0
  · exact (OnePoint.infty_ne_coe _ h).elim
  rw [OnePoint.coe_eq_coe, div_eq_iff h0] at h
  have h1 : w * (A 0 0 - A 1 0) ^ 2 = 0 := by linear_combination h
  have h2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_left hw))
  have h3 : A 1 0 ≠ 0 := fun h3 => by
    have := A.2
    rw [det_fin_two, h2, h3] at this
    simp at this
  refine ⟨-(A 1 0 ^ 2 * w), neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 h3) hw), Subtype.ext ?_⟩
  rw [coe_parabolicMatrix_one]
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h00.trans (by rw [h2]; show _ = 1 + -(A 1 0 ^ 2 * w); ring),
    h01.trans (by rw [h2]; exact (neg_neg _).symm), h10,
    h11.trans (by rw [h2]; show _ = 1 - -(A 1 0 ^ 2 * w); ring)]

/-- A matrix that fixes `0` is triangular. -/
theorem apply_eq_zero_of_fixed {A : SL(2, ℂ)} (h : moebiusAtInfinity A (0 : ℂ) = (0 : ℂ)) :
    A 0 1 = 0 := by
  rw [moebiusAtInfinity, Kleinian.toGL_smul_coe] at h
  split_ifs at h with h0
  · exact (OnePoint.infty_ne_coe _ h).elim
  · rw [OnePoint.coe_eq_coe, div_eq_iff h0] at h
    simpa using h

section NormalForm

variable {X : Type} [TopologicalSpace X] {S : CompleteStructure X} {m l : Fin 1 → S.Γ}
  {g : Fin 1 → SL(2, ℂ)} {x y : Fin 1 → ℂ} {n : ℤ}

/-- **The normal form of the group of a double twist knot**: the meridian fixes `1`, the element
round the first band fixes `∞`, and the element round the second band fixes `0`. -/
theorem exists_normalForm (hΓ : S.IsOriented) (hc : S.IsCuspCoordinates m l g x y) {a b v w : S.Γ}
    {F : OnePoint ℂ} (hv : v = b * a⁻¹) (hrel : w ^ n * a = b * w ^ n) :
    letI := infinityAction hΓ
    (∀ y : OnePoint ℂ, b • y = y ↔ y = F) →
    (∀ δ : S.Γ, v • δ • F ≠ δ • F ∧ w • δ • F ≠ δ • F) →
    ∃ (p₁ p₂ : OnePoint ℂ) (K B V : SL(2, ℂ)) (τ : ℂ)
      (θ : S.Γ →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)),
      v • p₁ = p₁ ∧ w • p₂ = p₂ ∧ moebiusAtInfinity K p₁ = ∞ ∧
      moebiusAtInfinity K p₂ = (0 : ℂ) ∧ moebiusAtInfinity K F = (1 : ℂ) ∧
      (∀ (γ : S.Γ) (A : SL(2, ℂ)), θ γ = moebius A → ∀ z,
        moebiusAtInfinity K (γ • z) = moebiusAtInfinity A (moebiusAtInfinity K z)) ∧
      θ b = moebius (parabolicMatrix 1 τ) ∧ θ v = moebius V ∧ θ (w ^ (-n)) = moebius B ∧
      τ ≠ 0 ∧ V = parabolicMatrix 1 τ * B * (parabolicMatrix 1 τ)⁻¹ * B⁻¹ ∧ V 1 0 = 0 ∧
      ‖V 1 1‖ ≠ 1 ∧ B 0 1 = 0 ∧ B 1 0 + B 1 1 ≠ 0 ∧ B 0 0 ≠ B 1 0 + B 1 1 ∧ B 0 0 ^ 2 ≠ 1 := by
  let _ := infinityAction hΓ
  intro hb hne
  have hF := isParabolicFixedPoint_of_unique hΓ hb
  obtain ⟨p₁, h₁⟩ := exists_moebiusAtInfinity_eq_self ((lift hΓ).toFun v)
  have hp₁ : v • p₁ = p₁ := h₁
  obtain ⟨p₂, hp₂, h₁₂⟩ := exists_smul_eq_forall_smul_ne hΓ hc hF (fun δ => (hne δ).2) p₁
  have e₁ : ∀ δ : S.Γ, δ • F ≠ p₁ := fun δ e => (hne δ).1 (by rw [e, hp₁])
  have e₂ : ∀ δ : S.Γ, δ • F ≠ p₂ := fun δ e => (hne δ).2 (by rw [e, hp₂])
  have h1 := e₁ 1
  have h2 := e₂ 1
  have h12 := h₁₂ 1
  rw [one_smul] at h1 h2 h12
  obtain ⟨K, hK⟩ := exists_moebius_eq_infty_zero_one ![p₁, p₂, F, F] h12 h1.symm h2.symm h1.symm
  have hK₁ : moebiusAtInfinity K p₁ = ∞ := congrFun hK 0
  have hK₂ : moebiusAtInfinity K p₂ = (0 : ℂ) := congrFun hK 1
  have hKF : moebiusAtInfinity K F = (1 : ℂ) := congrFun hK 2
  let θ : S.Γ →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :=
    (MulAut.conj (moebius K)).toMonoidHom.comp S.Γ.subtype
  have hφ : ∀ (γ : S.Γ) (A : SL(2, ℂ)), θ γ = moebius A → ∀ z,
      moebiusAtInfinity K (γ • z) = moebiusAtInfinity A (moebiusAtInfinity K z) :=
    fun γ A hA z => TwistKnots.moebiusAtInfinity_smul_of_conj hΓ hA z
  have hlox : ∀ (γ : S.Γ) (p : OnePoint ℂ), γ ≠ 1 → (∀ δ : S.Γ, δ • F ≠ p) → γ • p = p →
      Kleinian.Gluing.IsLoxodromic γ.1 := fun γ p h1 hp hγ => by
    rw [← moebius_lift hΓ γ]
    refine isLoxodromic_of_fixed S.free (fun hx => ?_) (moebius_lift_mem hΓ γ) hγ fun h => h1 ?_
    · obtain ⟨δ, hδ⟩ := exists_smul_eq_of_isParabolicFixedPoint hΓ hc hF hx
      exact hp δ hδ
    · exact Subtype.ext ((moebius_lift hΓ γ).symm.trans h)
  have hv1 := hne 1
  rw [one_smul] at hv1
  have hBF := zpow_neg_smul_ne hv hrel ((hb F).2 rfl) hv1.1
  obtain ⟨P, hP⟩ := exists_eq_conj_translation hΓ hc hF
  obtain ⟨c, hbc⟩ := hP b ((hb F).2 rfl)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hb1 : b = 1 := Subtype.ext (by rw [hbc, translation_zero, mul_one, mul_inv_cancel]; rfl)
    exact h1 (((hb p₁).1 (by rw [hb1, one_smul])).symm)
  have hbK : θ b = moebius (K * P * translationMatrix c * (K * P)⁻¹) := by
    show moebius K * b.1 * (moebius K)⁻¹ = _
    rw [hbc, map_mul, map_mul, map_mul, map_inv, map_mul, moebius_translationMatrix]
    group
  have hbF := hφ b _ hbK F
  rw [(hb F).2 rfl, hKF] at hbF
  obtain ⟨τ, hτ, hbτ⟩ := exists_eq_parabolicMatrix hc0 hbF.symm
  rw [hbτ] at hbK
  obtain ⟨B, hB⟩ : ∃ B, θ (w ^ (-n)) = moebius B :=
    ⟨K * (lift hΓ).toFun (w ^ (-n)) * K⁻¹, by rw [map_mul, map_mul, map_inv, moebius_lift]; rfl⟩
  have hBp₂ : w ^ (-n) • p₂ = p₂ :=
    MulAction.mem_stabilizer_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 hp₂) (-n))
  have hB0 : B 0 1 = 0 := apply_eq_zero_of_fixed (by rw [← hK₂, ← hφ _ _ hB, hBp₂])
  have hBK := hφ _ _ hB F
  rw [hKF] at hBK
  replace hBK := hBK.trans (Kleinian.toGL_smul_coe B 1)
  rw [mul_one, mul_one, hB0, add_zero] at hBK
  have hinj := Function.LeftInverse.injective (moebiusAtInfinity_inv_apply K)
  have hB1 : B 1 0 + B 1 1 ≠ 0 := fun h => by
    rw [if_pos h] at hBK
    exact e₁ _ (hinj (hBK.trans hK₁.symm))
  obtain ⟨V, hV⟩ : ∃ V, V = parabolicMatrix 1 τ * B * (parabolicMatrix 1 τ)⁻¹ * B⁻¹ := ⟨_, rfl⟩
  have hvV : θ v = moebius V := by
    rw [eq_mul_inv_of_mul_eq (mul_zpow_neg hv hrel), hV]
    simp only [map_mul, map_inv, hbK, hB]
  have hV0 : V 1 0 = 0 := (Kleinian.moebiusAtInfinity_infty_iff _).1 (by
    rw [← hK₁, ← hφ _ _ hvV, hp₁])
  refine ⟨p₁, p₂, K, B, V, τ, θ, hp₁, hp₂, hK₁, hK₂, hKF, hφ, hbK, hvV, hB, hτ, hV, hV0,
    norm_apply_ne_one (hlox _ p₁ (fun e => hv1.1 (by rw [e, one_smul])) e₁ hp₁) hvV
      (by rw [hV0, mul_zero]), hB0, hB1, fun h => ?_, fun h => ?_⟩
  · rw [if_neg hB1, h, div_self hB1] at hBK
    exact hBF (hinj (hBK.trans hKF.symm))
  · have hn := norm_apply_ne_one (hlox _ p₂ (fun e => hBF (by rw [e, one_smul])) e₂ hBp₂) hB
      (by rw [hB0, zero_mul])
    have hdet := B.2
    rw [det_fin_two, hB0, zero_mul, sub_zero] at hdet
    exact sq_ne_one_of_norm_ne_one hn
      (by linear_combination (B 0 0 * B 1 1 + 1) * hdet - B 1 1 ^ 2 * h)

end NormalForm

section Knot

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : CompleteStructure K.complement} {k n : ℤ} {s t : ℂ}

/-- **No pair of shapes has a larger value than the volume.** -/
theorem IsShapePair.le_volume (hst : IsShapePair k (2 * n) s t) (hk : 3 ≤ |k|) (hn : 2 ≤ |n|)
    (h : Knot.IsDoubleTwist k (2 * n) K) (hΓ : S.IsOriented) (hS : S.volume < ⊤) :
    2 * |octahedronValue s + octahedronValue t| ≤ S.volume.toReal := by
  let _ := infinityAction hΓ
  have hk0 : k ≠ 0 := abs_pos.1 (by omega)
  have hn0 : n ≠ 0 := abs_pos.1 (by omega)
  obtain ⟨-, -, m', l', g, x, y, -, -, hdata⟩ := exists_pair_isCuspData hk0 h S hS
  have hc := isCuspCoordinates_of_isCuspData (hdata.height_pos ()) hdata
  rw [← abs_two, ← abs_mul, ← abs_neg, ← neg_mul]
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · obtain ⟨a, b, v, w, F, hab, hv, hw, -, hb, -, hne, hvol⟩ :=
      exists_octahedra_even (by omega) hn0 h hΓ hS
    obtain ⟨p₁, p₂, f, κ, μ, φ, hp₁, hp₂, hμ, hκ, hfb, hfv, hfw, hφ, hF, h₁, h₂⟩ :=
      hst.exists_equivariantMap hΓ hc hab hv
        (hw.trans (by rw [lift_doubleTwistWord_even, hv])) hb hne
    rw [← hst.sum_evenTetrahedra (θ := moebius.comp f)
      (fun γ A hA x => (hφ γ x).trans (SiteCells.moebiusAtInfinity_eq_of_moebius_eq hA _))
      hμ hκ (congrArg moebius hfb) (congrArg moebius hfv) (congrArg moebius hfw) h₁ h₂ hF]
    exact (hvol p₁ p₂ hp₁ hp₂).abs_le φ fun γ => ⟨f γ, hφ γ⟩
  · obtain ⟨a, b, v, w, F, hab, hv, hw, -, hb, -, hne, hvol⟩ := exists_octahedra_odd hk hn h hΓ hS
    obtain ⟨p₁, p₂, f, κ, μ, φ, hp₁, hp₂, hμ, hκ, hfb, hfv, hfw, hφ, hF, h₁, h₂⟩ :=
      hst.exists_equivariantMap hΓ hc hab hv
        (hw.trans (by rw [lift_doubleTwistWord_odd, hv])) hb hne
    rw [← hst.sum_oddTetrahedra (θ := moebius.comp f)
      (fun γ A hA x => (hφ γ x).trans (SiteCells.moebiusAtInfinity_eq_of_moebius_eq hA _))
      hμ hκ (congrArg moebius hfb) (congrArg moebius hfv) (congrArg moebius hfw) h₁ h₂ hF]
    exact (hvol p₁ p₂ hp₁ hp₂).abs_le φ fun γ => ⟨f γ, hφ γ⟩

/-- **The volume is the value of a pair of shapes.** -/
theorem exists_isShapePair (hk : 3 ≤ |k|) (hn : 2 ≤ |n|) (h : Knot.IsDoubleTwist k (2 * n) K)
    (hΓ : S.IsOriented) (hS : S.volume < ⊤) :
    ∃ s t : ℂ, IsShapePair k (2 * n) s t ∧
      S.volume.toReal = 2 * |octahedronValue s + octahedronValue t| := by
  let _ := infinityAction hΓ
  have hk0 : k ≠ 0 := abs_pos.1 (by omega)
  have hn0 : n ≠ 0 := abs_pos.1 (by omega)
  obtain ⟨-, -, m', l', g, x, y, -, -, hdata⟩ := exists_pair_isCuspData hk0 h S hS
  have hc := isCuspCoordinates_of_isCuspData (hdata.height_pos ()) hdata
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · obtain ⟨a, b, v, w, F, -, hv, hw, hrel, hb, -, hne, hvol⟩ :=
      exists_octahedra_even (by omega) hn0 h hΓ hS
    obtain ⟨p₁, p₂, K, B, V, τ, θ, hp₁, hp₂, h₁, h₂, hF, hφ, hθb, hθv, hθB, hτ, hV, hV0, hV1, hB0,
      hB1, hB2, hB3⟩ := exists_normalForm hΓ hc hv hrel hb hne
    obtain ⟨W, hW⟩ : ∃ W, W = V ^ m * (parabolicMatrix 1 τ)⁻¹ * (V ^ m)⁻¹ * parabolicMatrix 1 τ :=
      ⟨_, rfl⟩
    have hθw : θ w = moebius W := by
      rw [hw, (zpow_inv_mul_eq a b m).2, ← hv, hW]
      simp only [map_mul, map_inv, map_zpow, hθb, hθv, _root_.zpow_neg, mul_assoc]
    obtain ⟨s, t, κ, μ, hst, hμ, hκ, rfl, rfl, rfl⟩ := exists_isShapePair_even (n := n)
      (by omega) hτ hB0 hB1 hB2 hB3 hV hV0 hV1 hW
      (apply_eq_zero_of_fixed (by rw [← h₂, ← hφ _ _ hθw, hp₂]))
      (by rw [map_zpow, ← hθw, ← map_zpow, hθB])
    refine ⟨s, t, hst, ?_⟩
    rw [← (hvol p₁ p₂ hp₁ hp₂).abs_eq, ← abs_two, ← abs_mul, ← abs_neg (_ * _), ← neg_mul,
      ← hst.sum_evenTetrahedra hφ hμ hκ hθb hθv hθw h₁ h₂ hF]
    exact congrArg (|blochWignerHom ·|)
      (Finset.sum_congr rfl fun i _ => congrArg _ (PreBloch.tupleSymbol_moebius K _).symm)
  · obtain ⟨a, b, v, w, F, -, hv, hw, hrel, hb, -, hne, hvol⟩ := exists_octahedra_odd hk hn h hΓ hS
    obtain ⟨p₁, p₂, K, B, V, τ, θ, hp₁, hp₂, h₁, h₂, hF, hφ, hθb, hθv, hθB, hτ, hV, hV0, hV1, hB0,
      hB1, hB2, hB3⟩ := exists_normalForm hΓ hc hv hrel hb hne
    obtain ⟨W, hW⟩ : ∃ W, W = V ^ m * parabolicMatrix 1 τ * (V ^ (m + 1))⁻¹ * parabolicMatrix 1 τ :=
      ⟨_, rfl⟩
    have hθw : θ w = moebius W := by
      rw [show w = v ^ m * b * (v ^ (m + 1))⁻¹ * b by
        rw [hw, (zpow_inv_mul_eq a b m).2, ← hv, show a = v⁻¹ * b by rw [hv]; group]
        group, hW]
      simp only [map_mul, map_inv, map_zpow, hθb, hθv]
    obtain ⟨s, t, κ, μ, hst, hμ, hκ, rfl, rfl, rfl⟩ := exists_isShapePair_odd (n := n)
      hτ hB0 hB1 hB2 hB3 hV hV0 hV1 hW
      (apply_eq_zero_of_fixed (by rw [← h₂, ← hφ _ _ hθw, hp₂]))
      (by rw [map_zpow, ← hθw, ← map_zpow, hθB])
    refine ⟨s, t, hst, ?_⟩
    rw [← (hvol p₁ p₂ hp₁ hp₂).abs_eq, ← abs_two, ← abs_mul, ← abs_neg (_ * _), ← neg_mul,
      ← hst.sum_oddTetrahedra hφ hμ hκ hθb hθv hθw h₁ h₂ hF]
    exact congrArg (|blochWignerHom ·|)
      (Finset.sum_congr rfl fun i _ => congrArg _ (PreBloch.tupleSymbol_moebius K _).symm)

end Knot

end KashaevVolumeConjecture.DoubleTwist
