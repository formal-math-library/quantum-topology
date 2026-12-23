/-
Comparing upper growth rates through sums of squared values on tubes.
-/
import Canon.Bridge.Proofs.TuraevViro.TubesMonotone
import Canon.TuraevViro.GromovNorm.Proofs.Basic.Rate

/-!
# Exteriors of two systems of tubes

Exteriors of framed tubes in one closed manifold whose sums of squared coloured values differ by a
polynomial factor in the level have upper growth rates in that order.

## Main results

* `TuraevViro.upperRate_natCast_pow`
* `TuraevViro.GluedTetrahedra.upperGrowthRate_le_of_sum_le`
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff Real ENNReal

namespace TuraevViro

open Canon

/-- A power of the level has rate zero. -/
theorem upperRate_natCast_pow (n : ℕ) : upperRate (fun r : ℕ => (r : ℂ) ^ n) = 0 := by
  have := OddLevels.neBot
  refine Tendsto.limsup_eq ?_
  have h : Tendsto (fun r : ℕ => 2 * π * n * (Real.log r / r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
      (𝓝 0) := by
    simpa using ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).mono_left inf_le_left).const_mul (2 * π * n)
  refine (EReal.tendsto_coe.2 h).congr' ?_
  refine Eventually.filter_mono inf_le_left ((eventually_ge_atTop 1).mono fun r hr => ?_)
  rw [levelRate, ← ofReal_norm, norm_pow, RCLike.norm_natCast,
    ENNReal.log_ofReal_of_pos (pow_pos (by exact_mod_cast hr) n), Real.log_pow, ← EReal.coe_mul]
  exact congrArg _ (by ring)

variable {k l : ℕ} {X : ClosedOrientedManifold 3} {t : Fin k → Circle × ℂ → X.carrier}
  {t' : Fin l → Circle × ℂ → X.carrier} {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- **Comparison of exteriors.**  If at every level `2 m + 1` every linear form has at most
`(2 m + 1) ^ p` times the sum of squared values on the coloured cores of the tubes `t` as its sum
on those of the tubes `t'`, the exterior of `t'` grows at most as fast as that of `t`. -/
theorem GluedTetrahedra.upperGrowthRate_le_of_sum_le (T' : GluedTetrahedra M')
    (T : GluedTetrahedra M) (h' : IsFramedLinkTubes X.orientation t')
    (h : IsFramedLinkTubes X.orientation t) (e' : M' ≃ₜ ↥(⋃ i, t' i '' {p | ‖p.2‖ < 1})ᶜ)
    (e : M ≃ₜ ↥(⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ) (p : ℕ)
    (hle : ∀ (m : ℕ) (a : ℂˣ), ‖(a : ℂ)‖ = 1 →
      ∀ (Φ : SkeinModule X.orientation ℂ a →ₗ[ℂ] ℂ) (C C' : FramedLink (𝓡 3) X.carrier)
        (eC : Fin k ≃ Fin C.numComponents) (eC' : Fin l ≃ Fin C'.numComponents),
        (∀ j u, C.band (eC j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t j ∘ Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) →
        (∀ j u, C'.band (eC' j) u = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (t' j ∘ Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), (1 : ℂ))⟩) →
        ∑ c : Fin l → Fin m, ‖Φ (SkeinModule.threadEach X.orientation a C'
            fun i => Polynomial.Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ))‖ ^ 2 ≤
          ((2 * m + 1 : ℕ) : ℝ) ^ p * ∑ c : Fin k → Fin m, ‖Φ (SkeinModule.threadEach X.orientation
            a C fun i => Polynomial.Chebyshev.S ℂ ((c (eC.symm i) : ℕ) : ℤ))‖ ^ 2) :
    T'.upperGrowthRate ≤ T.upperGrowthRate := by
  rw [GluedTetrahedra.upperGrowthRate_eq_upperRate_invariantSO3,
    GluedTetrahedra.upperGrowthRate_eq_upperRate_invariantSO3]
  refine upperRate_le_of_norm_le_mul (v := fun r : ℕ => (r : ℂ) ^ p)
    (OddLevels.eventually_iff.2 ⟨3, fun r hr hodd => ?_⟩) (upperRate_natCast_pow p).le
  obtain ⟨m, rfl⟩ := hodd
  set a : ℂˣ := Units.mk0 (Complex.exp (π * Complex.I / (2 * m + 1 : ℕ))) (Complex.exp_ne_zero _)
  have ha : (a : ℂ) = Complex.exp (π * Complex.I / (2 * m + 1 : ℕ)) := rfl
  have hm : 1 ≤ m := by omega
  have hq : ((a ^ 2 : ℂˣ) : ℂ) = Complex.exp (2 * π * Complex.I / (2 * m + 1 : ℕ)) := by
    rw [Units.val_pow_eq_pow_val, ha, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)) := by
    rw [ha, show (π : ℂ) * Complex.I / (2 * m + 1 : ℕ) =
      2 * π * Complex.I / (2 * (2 * m + 1) : ℕ) by push_cast; field_simp]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  have hna : ‖(a : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by omega)
  obtain ⟨huniq, -⟩ := exists_bhmv_tqft_proved (2 * m + 1) hr a hprim
  choose θ hθ using fun W => (huniq W).exists
  obtain ⟨Φ, hΦ⟩ := exists_closedFunctional hr hprim hθ X
  obtain ⟨C, eC, hC, -⟩ := h.exists_straightCores
  obtain ⟨C', eC', hC', -⟩ := h'.exists_straightCores
  set s := ∑ c : Fin k → Fin m, ‖Φ (SkeinModule.threadEach X.orientation a C
    fun i => Polynomial.Chebyshev.S ℂ ((c (eC.symm i) : ℕ) : ℤ))‖ ^ 2
  set s' := ∑ c : Fin l → Fin m, ‖Φ (SkeinModule.threadEach X.orientation a C'
    fun i => Polynomial.Chebyshev.S ℂ ((c (eC'.symm i) : ℕ) : ℤ))‖ ^ 2
  have hle' : s' ≤ ((2 * m + 1 : ℕ) : ℝ) ^ p * s := hle m a hna Φ C C' eC eC' hC hC'
  have hT' : T'.invariantSO3 (2 * m + 1) a = _ :=
    (T'.turaevViroSO3_eq_other_of_homeomorph e' h'.isTopologicalManifoldWithBoundary_exterior.1
      (by omega) a).trans (h'.so3TuraevViroSum_exterior_eq_sum hm hq ha hθ hΦ C' eC' hC' _)
  have hT : T.invariantSO3 (2 * m + 1) a = _ :=
    (T.turaevViroSO3_eq_other_of_homeomorph e h.isTopologicalManifoldWithBoundary_exterior.1
      (by omega) a).trans (h.so3TuraevViroSum_exterior_eq_sum hm hq ha hθ hΦ C eC hC _)
  rw [hT', hT, h.eulerCharacteristic_exterior, h'.eulerCharacteristic_exterior]
  set z : ℂ := (_ : ℂ) ^ (-eulerCharacteristic X.carrier)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc ‖z‖ * s' ≤ ‖z‖ * (((2 * m + 1 : ℕ) : ℝ) ^ p * s) :=
        mul_le_mul_of_nonneg_left hle' (norm_nonneg _)
    _ = ((2 * m + 1 : ℕ) : ℝ) ^ p * (‖z‖ * s) := mul_left_comm _ _ _

end TuraevViro

end
