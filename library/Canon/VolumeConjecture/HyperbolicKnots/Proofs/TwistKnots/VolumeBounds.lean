import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.FurtherProofs.StokesIntegrality.Proofs.TetrahedronVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.AxisCount
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.EquivariantMap
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.NormalForm
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Shapes
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.ShapeSum

/-!
# Bounds for the volume of a twist knot

The group of a hyperbolic structure on the complement of a twist knot has an equivariant map of the
points at infinity for the representation that belongs to the saddle of the potential.  The volume
of this representation is at most that of the structure.  Conversely the structure has a shape that
satisfies the same equation, and among its roots the saddle has the largest value.

## Main results

* `KashaevVolumeConjecture.TwistKnots.IsSaddle.le_volume`
* `KashaevVolumeConjecture.TwistKnots.IsSaddle.volume_le`
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.CompleteStructure FiniteTypeFoundations
  KashaevVolumeConjecture.RepresentationVolume KashaevVolumeConjecture.CornerCount
open scoped MatrixGroups OnePoint Real ComplexConjugate

namespace KashaevVolumeConjecture.TwistKnots

/-- The relation of the group of the twist knot with `q` full twists between two meridians. -/
def TwistRelation {G : Type*} [Group G] (q : ℤ) (x y : G) : Prop :=
  (y * x * y⁻¹ * x⁻¹) ^ q * x * ((y * x * y⁻¹ * x⁻¹) ^ q)⁻¹ = x * y * x⁻¹

variable {q : ℤ} {u : ℂ}

/-- The only fourth root of unity in the upper half-plane is `i`. -/
theorem pow_four_ne_one {s : ℂ} (hs : 0 < s.im) (hI : s ≠ Complex.I) : s ^ 4 ≠ 1 := fun h => by
  have h1 : (s - 1) * (s + 1) * ((s - Complex.I) * (s + Complex.I)) = 0 := by
    linear_combination h - (s ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.1 h1 with h1 | h1 <;> rcases mul_eq_zero.1 h1 with h1 | h1
  · simp [sub_eq_zero.1 h1] at hs
  · simp [eq_neg_of_add_eq_zero_left h1] at hs
  · exact hI (sub_eq_zero.1 h1)
  · simp [eq_neg_of_add_eq_zero_left h1] at hs
    linarith

/-- **The saddle gives a representation.** -/
theorem IsSaddle.exists_twistRelation (hu : IsSaddle |4 * (q : ℝ) + 1| u) :
    ∃ s : ℂ, 0 < s.im ∧ s ≠ Complex.I ∧
      Complex.blochWigner s + Complex.blochWigner (-s⁻¹) = π * (potential |4 * (q : ℝ) + 1| u).re ∧
      TwistRelation q (translationMatrix 1) (parabolicMatrix 0 (s - s⁻¹)) ∧
      ∃ b : ℂ, (commutatorMatrix (s - s⁻¹) ^ q).1 =
        !![-(s - s⁻¹) * b, b; -(s - s⁻¹) * b, 2 * b] := by
  obtain ⟨s, hs, hI, h1, h2⟩ := hu.exists_shape
  obtain ⟨b, hb⟩ := commutatorMatrix_zpow_eq (fun h => by simp [h] at hs)
    (fun h => by simp [eq_neg_of_add_eq_zero_left h] at hs)
    (fun h => hI ((sq_eq_sq_iff_eq_or_eq_neg.1
      ((eq_neg_of_add_eq_zero_left h).trans Complex.I_sq.symm)).resolve_right fun h => by
        simp [h] at hs
        linarith)) h1
  exact ⟨s, hs, hI, h2, mul_translationMatrix_mul_inv hb, b, hb⟩

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The saddle bounds the volume from below.** -/
theorem IsSaddle.le_volume (hu : IsSaddle |4 * (q : ℝ) + 1| u) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) {p e : OnePoint ℂ} {x y : S.Γ}
    (hom : ∀ A B : SL(2, ℂ), TwistRelation q A B → ∃ f : S.Γ →* SL(2, ℂ), f x = A ∧ f y = B) :
    letI := infinityAction hΓ
    x • p = p → (y * x * y⁻¹ * x⁻¹) • e = e → (∀ γ : S.Γ, γ • p ≠ e) →
    HasMaximalVolume hΓ orientation (tetrahedron y ((y * x * y⁻¹ * x⁻¹) ^ q) p e) →
    2 * π * (potential |4 * (q : ℝ) + 1| u).re ≤ S.volume.toReal := by
  let _ := infinityAction hΓ
  intro hxp hce hne hV
  obtain ⟨s, hs, hI, hD, hrel, b, hb⟩ := hu.exists_twistRelation
  obtain ⟨f, hfx, hfy⟩ := hom _ _ hrel
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hs4 := pow_four_ne_one hs hI
  have hs2 : s ^ 2 ≠ 1 := fun h => hs4 (by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, h, one_pow])
  have hs1 : s - 1 ≠ 0 := fun h => hs2 (by rw [sub_eq_zero.1 h, one_pow])
  have hfc : f (y * x * y⁻¹ * x⁻¹) = commutatorMatrix (s - s⁻¹) := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hfx, hfy]
    rfl
  have hfm : f ((y * x * y⁻¹ * x⁻¹) ^ q) = commutatorMatrix (s - s⁻¹) ^ q := by rw [map_zpow, hfc]
  obtain ⟨φ, hφ, hφ'⟩ := exists_equivariantMap hΓ h f ![p, e]
    ![∞, ((s / (s - 1) : ℂ) : OnePoint ℂ)] (fun i j γ hγ => by
      fin_cases i <;> fin_cases j
      · refine moebiusAtInfinity_eq_self_of_commute (A := f x) ?_ ?_ ?_
        · rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm_of_smul_eq hΓ h p x hxp γ hγ]
        · rw [hfx, moebius_translationMatrix, ← translation_zero]
          exact fun h => one_ne_zero (translation_injective h)
        · rw [hfx]
          exact (Kleinian.moebiusAtInfinity_infty_iff _).2 rfl
      · exact (hne γ hγ).elim
      · exact (hne γ⁻¹ (inv_smul_eq_iff.2 hγ.symm)).elim
      · refine moebiusAtInfinity_eq_self_of_commute (A := f (y * x * y⁻¹ * x⁻¹)) ?_ ?_ ?_
        · rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm_of_smul_eq hΓ h e _ hce γ hγ]
        · rw [hfc]
          intro h1
          refine trace_commutatorMatrix_sq_ne hs0 hs4 ?_
          rcases (moebius_eq_one_iff _).1 h1 with h1 | h1 <;> rw [h1] <;>
            norm_num [trace_fin_two]
        · rw [hfc]
          exact moebiusAtInfinity_commutatorMatrix hs0 hs1)
  have key := hV.abs_le φ fun γ => ⟨f γ, hφ γ⟩
  have hp' : φ p = ∞ := hφ' 0
  have he' : φ e = ((s / (s - 1) : ℂ) : OnePoint ℂ) := hφ' 1
  rw [blochWignerHom_sum_tetrahedron hs0 hs2 hb (fun w => by rw [hφ, hfy])
    (fun w => by rw [hφ, hfm]) hp' he', hD] at key
  linarith [neg_abs_le (-2 * (π * (potential |4 * (q : ℝ) + 1| u).re))]

/-- A change of coordinates carries the action at infinity to that of the conjugate matrix. -/
theorem moebiusAtInfinity_smul_of_conj (hΓ : S.IsOriented) {K A : SL(2, ℂ)} {γ : S.Γ}
    (hA : moebius K * γ.1 * (moebius K)⁻¹ = moebius A) (w : OnePoint ℂ) :
    letI := infinityAction hΓ
    moebiusAtInfinity K (γ • w) = moebiusAtInfinity A (moebiusAtInfinity K w) := by
  show moebiusAtInfinity K (moebiusAtInfinity ((lift hΓ).toFun γ) w) = _
  rw [← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul]
  refine SiteCells.moebiusAtInfinity_eq_of_moebius_eq ?_ w
  rw [map_mul, map_mul, ← hA, moebius_lift, inv_mul_cancel_right]

/-- The fixed points of the commutator in terms of a shape. -/
theorem exists_shape_of_fixed {t : ℂ} (ht : t ≠ 0) {z : OnePoint ℂ}
    (hz : moebiusAtInfinity (commutatorMatrix t) z = z) :
    ∃ s : ℂ, s ≠ 0 ∧ s ^ 2 ≠ 1 ∧ t = s - s⁻¹ ∧ z = ((s / (s - 1) : ℂ) : OnePoint ℂ) := by
  have h := coe_commutatorMatrix t
  have e00 : commutatorMatrix t 0 0 = 1 - t := congrFun (congrFun h 0) 0
  have e01 : commutatorMatrix t 0 1 = t := congrFun (congrFun h 0) 1
  have e10 : commutatorMatrix t 1 0 = -t ^ 2 := congrFun (congrFun h 1) 0
  have e11 : commutatorMatrix t 1 1 = t ^ 2 + t + 1 := congrFun (congrFun h 1) 1
  induction z using OnePoint.rec with
  | infty =>
    rw [Kleinian.moebiusAtInfinity_infty_iff, e10] at hz
    exact (ht (pow_eq_zero_iff two_ne_zero |>.1 (neg_eq_zero.1 hz))).elim
  | coe z =>
    rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, e00, e01, e10, e11] at hz
    split_ifs at hz with h0
    · exact (OnePoint.coe_ne_infty z hz.symm).elim
    · rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hz
      have h1 : t * z ^ 2 - (t + 2) * z + 1 = 0 := mul_left_cancel₀ ht (by linear_combination hz)
      have h2 : (t * z - 1) ^ 2 - t * (t * z - 1) - 1 = 0 := by linear_combination t * h1
      have hs : t * z - 1 ≠ 0 := fun h => by simp [h] at h2
      have h3 : t = (t * z - 1) - (t * z - 1)⁻¹ := by
        field_simp
        linear_combination -h2
      have hs' : (t * z - 1) ^ 2 ≠ 1 := fun h => ht (by
        rw [h3, sub_eq_zero]
        exact eq_inv_of_mul_eq_one_left (by rw [← sq, h]))
      refine ⟨t * z - 1, hs, hs', h3, ?_⟩
      rw [OnePoint.coe_eq_coe, eq_div_iff fun h => hs' (by rw [sub_eq_zero.1 h, one_pow])]
      linear_combination h1

/-- **The saddle bounds the volume from above.** -/
theorem IsSaddle.volume_le (hu : IsSaddle |4 * (q : ℝ) + 1| u) (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume ≠ ⊤) {p e : OnePoint ℂ}
    (hp : IsParabolicFixedPoint S.Γ p) {x y : S.Γ} (hxy : TwistRelation q x y)
    (hne : x * y ≠ y * x) :
    letI := infinityAction hΓ
    x • p = p → (y * x * y⁻¹ * x⁻¹) • e = e →
    HasMaximalVolume hΓ orientation (tetrahedron y ((y * x * y⁻¹ * x⁻¹) ^ q) p e) →
    S.volume.toReal ≤ 2 * π * (potential |4 * (q : ℝ) + 1| u).re := by
  let _ := infinityAction hΓ
  intro hxp hce hV
  have hconj : IsConj x y := isConj_iff.2 ⟨x⁻¹ * (y * x * y⁻¹ * x⁻¹) ^ q, by
    have h1 : (y * x * y⁻¹ * x⁻¹) ^ q * x * ((y * x * y⁻¹ * x⁻¹) ^ q)⁻¹ = x * y * x⁻¹ := hxy
    generalize (y * x * y⁻¹ * x⁻¹) ^ q = M at h1
    calc x⁻¹ * M * x * (x⁻¹ * M)⁻¹ = x⁻¹ * (M * x * M⁻¹) * x := by group
      _ = y := by rw [h1]; group⟩
  obtain ⟨K, t, ht, hKx, hKy⟩ := exists_conj_normalForm hΓ h hp hxp hconj hne
  let θ : S.Γ →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :=
    (MulAut.conj (moebius K)).toMonoidHom.comp S.Γ.subtype
  have hθx : θ x = moebius (translationMatrix 1) := hKx
  have hθy : θ y = moebius (parabolicMatrix 0 t) := hKy
  have hθc : θ (y * x * y⁻¹ * x⁻¹) = moebius (commutatorMatrix t) := by
    simp only [map_mul, map_inv, hθx, hθy, commutatorMatrix]
  have hθm : θ ((y * x * y⁻¹ * x⁻¹) ^ q) = moebius (commutatorMatrix t ^ q) := by
    rw [map_zpow, hθc, map_zpow]
  have hrel : commutatorMatrix t ^ q * translationMatrix 1 * (commutatorMatrix t ^ q)⁻¹ =
      translationMatrix 1 * parabolicMatrix 0 t * (translationMatrix 1)⁻¹ := by
    have h1 : moebius (commutatorMatrix t ^ q * translationMatrix 1 * (commutatorMatrix t ^ q)⁻¹) =
        moebius (translationMatrix 1 * parabolicMatrix 0 t * (translationMatrix 1)⁻¹) := by
      have h2 := congrArg θ hxy
      rw [map_mul, map_mul, map_inv, hθm, hθx, map_mul, map_mul, map_inv, hθx, hθy] at h2
      simpa only [map_mul, map_inv] using h2
    refine eq_of_moebius_eq h1 ?_ ?_ <;> rw [Jorgensen.trace_conj]
    · rw [Jorgensen.trace_conj, parabolicMatrix_zero_left_coe]
      show (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).trace = _
      rw [trace_fin_two_of, trace_fin_two_of]
    · rw [parabolicMatrix_zero_left_coe, trace_fin_two_of]
      norm_num
  have hφ : ∀ (γ : S.Γ) (A : SL(2, ℂ)), θ γ = moebius A → ∀ w,
      moebiusAtInfinity K (γ • w) = moebiusAtInfinity A (moebiusAtInfinity K w) :=
    fun γ A hA w => moebiusAtInfinity_smul_of_conj hΓ hA w
  have hKp : moebiusAtInfinity K p = ∞ := by
    have h1 := hφ _ _ hθx p
    rw [hxp] at h1
    refine (SiteCells.eq_of_shift_of_moebiusAtInfinity_eq (g := 1) one_ne_zero (fun r => ?_)
      h1.symm).trans (moebiusAtInfinity_one _)
    rw [one_smul, one_smul, moebius_translationMatrix]
    rfl
  have hKe := hφ _ _ hθc e
  rw [hce] at hKe
  obtain ⟨s, hs, hs', rfl, he⟩ := exists_shape_of_fixed ht hKe.symm
  obtain ⟨b, -, hb⟩ := exists_eq_of_relation ht (Commute.self_zpow _ q) hrel
  have hs1 : s + 1 ≠ 0 := fun h => hs' (by linear_combination (s - 1) * h)
  have hzs := zpow_shape_eq hs hs1 hb
  have key := blochWignerHom_sum_tetrahedron hs hs' hb (hφ _ _ hθy) (hφ _ _ hθm) hKp he
  have e1 : ∀ t, PreBloch.tupleSymbol (moebiusAtInfinity K ∘
      tetrahedron y ((y * x * y⁻¹ * x⁻¹) ^ q) p e t) =
        PreBloch.tupleSymbol (tetrahedron y ((y * x * y⁻¹ * x⁻¹) ^ q) p e t) := fun t =>
    PreBloch.tupleSymbol_moebius K _
  simp only [e1] at key
  have hc1 := hV.abs_eq
  rw [key] at hc1
  have main : ∀ s : ℂ, 0 < s.im → s ^ 2 + 1 ≠ 0 → s ^ (-4 * q) = -s * (s - 1) / (s + 1) →
      |Complex.blochWigner s + Complex.blochWigner (-s⁻¹)| ≤
        π * (potential |4 * (q : ℝ) + 1| u).re := fun s him h1 h2 => by
    rw [abs_of_nonneg]
    · exact hu.blochWigner_shape_le him (fun h => h1 (by simp [h])) h2
    · refine add_nonneg (FurtherProofs.StokesIntegrality.blochWigner_nonneg him.le)
        (FurtherProofs.StokesIntegrality.blochWigner_nonneg ?_)
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_nonneg him.le (Complex.normSq_nonneg s)
  have hsq := sq_add_one_ne_zero_of_zpow_eq hb
  have him : s.im ≠ 0 := fun him => by
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = s := ⟨s.re, Complex.ext rfl him.symm⟩
    have h1 : -(r : ℂ)⁻¹ = ((-r⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, FurtherTheory.QuadType.blochWigner_ofReal, FurtherTheory.QuadType.blochWigner_ofReal,
      add_zero, mul_zero, abs_zero] at hc1
    exact (ENNReal.toReal_pos S.volume_ne_zero hvol).ne hc1
  rw [← hc1, abs_mul, abs_neg, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rcases him.lt_or_gt with him | him
  · have h1 : Complex.blochWigner s + Complex.blochWigner (-s⁻¹) =
        -(Complex.blochWigner (conj s) + Complex.blochWigner (-(conj s)⁻¹)) := by
      rw [← map_inv₀, ← map_neg, blochWigner_conj, blochWigner_conj]
      ring
    rw [h1, abs_neg]
    refine main (conj s) (by simpa using him) (fun h => hsq ?_) ?_
    · simpa using congrArg conj h
    · rw [← map_zpow₀, hzs]
      simp
  · exact main s him hsq hzs

end KashaevVolumeConjecture.TwistKnots
