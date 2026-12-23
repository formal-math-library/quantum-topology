import Canon.Other.Proofs.Lemmas.LinearAlgebra.Alternant
import Canon.Other.Proofs.Lemmas.MeasureTheory.CharacterAverage
import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.Torus
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The alternating family of irreducible characters of a unitary group

For every exponent vector `γ` the class function whose product with the alternant of the
staircase weight is the alternant of `γ` on the torus is zero or, up to sign, an irreducible
character. The family satisfies Pieri's rule for all exponents.

## Main definitions

* `Canon.UnitaryGroup.IsCharacterFamily`

## Main results

* `Canon.UnitaryGroup.IsCharacterFamily.mul_eq_sum`
* `Canon.UnitaryGroup.exists_isCharacterFamily_of_reps`
-/

open MeasureTheory Matrix

namespace Canon

theorem weylDimension_eq_det {a : ℕ} (γ : Fin a → ℤ) :
    weylDimension γ = (vandermonde fun i => (γ i : ℂ)).det /
      (vandermonde fun i => (staircaseWeight a i : ℂ)).det := by
  simp only [det_vandermonde, ← Finset.prod_div_distrib, weylDimension]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr (by ext j; simp) fun j _ => ?_
  push_cast
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

theorem weylDimension_comp_perm {a : ℕ} (γ : Fin a → ℤ) (π : Equiv.Perm (Fin a)) :
    weylDimension (γ ∘ π) = (π.sign : ℂ) * weylDimension γ := by
  rw [weylDimension_eq_det, weylDimension_eq_det, ← mul_div_assoc]
  congr 1
  exact det_permute π (vandermonde fun i => (γ i : ℂ))

theorem weylDimension_eq_zero {a : ℕ} {γ : Fin a → ℤ} (h : ¬ Function.Injective γ) :
    weylDimension γ = 0 := by
  rw [weylDimension_eq_det, det_vandermonde_eq_zero_iff.2, zero_div]
  obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.1 h
  exact ⟨i, j, by simp [he], hne⟩

namespace UnitaryGroup

variable {a : ℕ}

/-- A family of class functions, indexed by all exponents, whose values on the torus are the
quotients of alternants, bounded by the Weyl dimension, each an averaging character. -/
structure IsCharacterFamily (χ : (Fin a → ℤ) → unitaryGroup (Fin a) ℂ → ℂ) : Prop where
  conj_eq : ∀ γ g u, χ γ (u * g * u⁻¹) = χ γ g
  continuous : ∀ γ, Continuous (χ γ)
  torus_mul : ∀ γ x, χ γ (torus x) * alternant (staircaseWeight a) x = alternant γ x
  norm_le : ∀ γ g, ‖χ γ g‖ ≤ ‖weylDimension γ‖
  averaging : ∀ [MeasurableSpace (unitaryGroup (Fin a) ℂ)] [BorelSpace (unitaryGroup (Fin a) ℂ)]
    (μ : Measure (unitaryGroup (Fin a) ℂ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] (γ),
    IsAveragingCharacter μ (χ γ) (weylDimension γ)

namespace IsCharacterFamily

variable {χ : (Fin a → ℤ) → unitaryGroup (Fin a) ℂ → ℂ}

/-- A continuous class function times a member is a combination of members if this holds on the
torus for the alternants. -/
theorem mul_eq_of_torus (hχ : IsCharacterFamily χ) {f : unitaryGroup (Fin a) ℂ → ℂ}
    (hf : Continuous f) (hconj : ∀ g u, f (u * g * u⁻¹) = f g) {ι : Type*} {S : Finset ι}
    (c : ι → ℂ) (v : ι → Fin a → ℤ) (γ : Fin a → ℤ)
    (h : ∀ x, f (torus x) * alternant γ x = ∑ i ∈ S, c i * alternant (v i) x)
    (g : unitaryGroup (Fin a) ℂ) : f g * χ γ g = ∑ i ∈ S, c i * χ (v i) g := by
  obtain ⟨u, x, rfl⟩ := exists_conj_torus g
  simp only [hconj, hχ.conj_eq]
  refine congrFun (eq_of_mul_alternant_eq ((hf.comp continuous_torus).mul
    ((hχ.continuous γ).comp continuous_torus))
    (continuous_finsetSum S fun i _ =>
      continuous_const.mul ((hχ.continuous (v i)).comp continuous_torus)) fun y => ?_) x
  simp only [mul_assoc, hχ.torus_mul, Finset.sum_mul, Function.comp_apply, Pi.mul_apply, h]

theorem trace_conj_eq (g u : unitaryGroup (Fin a) ℂ) :
    (↑(u * g * u⁻¹) : Matrix (Fin a) (Fin a) ℂ).trace = (g : Matrix (Fin a) (Fin a) ℂ).trace := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, trace_mul_cycle, ← Submonoid.coe_mul, inv_mul_cancel,
    Submonoid.coe_one, one_mul]

theorem trace_torus (x : Fin a → Circle) :
    (torus x : Matrix (Fin a) (Fin a) ℂ).trace = ∑ j, (x j : ℂ) := by
  simp [trace_diagonal]

theorem star_trace_torus (x : Fin a → Circle) :
    star (torus x : Matrix (Fin a) (Fin a) ℂ).trace = ∑ j, (x j : ℂ) ^ (-1 : ℤ) := by
  rw [trace_torus, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.zpow_neg_one, ← Circle.coe_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- Multiplication by `|a - tr g| ^ 2` is a second difference in the exponents. -/
theorem mul_eq_sum (hχ : IsCharacterFamily χ) (γ : Fin a → ℤ) (g : unitaryGroup (Fin a) ℂ) :
    ((a : ℂ) - (g : Matrix (Fin a) (Fin a) ℂ).trace) *
        ((a : ℂ) - star (g : Matrix (Fin a) (Fin a) ℂ).trace) * χ γ g =
      ∑ i, ∑ k, (χ γ g - χ (γ + Pi.single i 1) g - χ (γ - Pi.single k 1) g +
        χ (γ + Pi.single i 1 - Pi.single k 1) g) := by
  have htr : Continuous fun g : unitaryGroup (Fin a) ℂ => (g : Matrix (Fin a) (Fin a) ℂ).trace :=
    continuous_subtype_val.matrix_trace
  have h1 : ∀ γ (g : unitaryGroup (Fin a) ℂ), (g : Matrix (Fin a) (Fin a) ℂ).trace * χ γ g =
      ∑ i, χ (γ + Pi.single i 1) g := fun γ g => by
    simpa using hχ.mul_eq_of_torus htr trace_conj_eq (S := Finset.univ) (fun _ => (1 : ℂ))
      (fun i => γ + Pi.single i 1) γ (fun x => by
        rw [trace_torus]
        simpa using sum_coe_zpow_mul_alternant 1 γ x) g
  have h2 : ∀ γ (g : unitaryGroup (Fin a) ℂ), star (g : Matrix (Fin a) (Fin a) ℂ).trace * χ γ g =
      ∑ i, χ (γ - Pi.single i 1) g := fun γ g => by
    simpa using hχ.mul_eq_of_torus htr.star (fun g u => by rw [trace_conj_eq]) (S := Finset.univ)
      (fun _ => (1 : ℂ)) (fun i => γ - Pi.single i 1) γ (fun x => by
        rw [star_trace_torus]
        simpa [sub_eq_add_neg, ← Pi.single_neg] using sum_coe_zpow_mul_alternant (-1) γ x) g
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← h2, ← Finset.mul_sum, ← h1]
  ring

end IsCharacterFamily

open Classical in
/-- Representations with scalar commutant and the Weyl characters give a character family. -/
theorem exists_isCharacterFamily_of_reps
    (hrep : ∀ γ : Fin a → ℤ, StrictAnti γ → ∃ (d : ℕ)
      (ρ : unitaryGroup (Fin a) ℂ →* Matrix (Fin d) (Fin d) ℂ), 0 < d ∧ Continuous ρ ∧
        (∀ A, (∀ g, Commute A (ρ g)) → ∃ c : ℂ, A = c • 1) ∧
        (∀ x, (ρ (torus x)).trace * alternant (staircaseWeight a) x = alternant γ x) ∧
        (∀ g, ‖(ρ g).trace‖ ≤ d) ∧ (d : ℂ) = weylDimension γ) :
    ∃ χ : (Fin a → ℤ) → unitaryGroup (Fin a) ℂ → ℂ, IsCharacterFamily χ := by
  choose d ρ hd hc hirr htorus hnorm hdim using hrep
  let T : ∀ γ : Fin a → ℤ, StrictAnti γ → unitaryGroup (Fin a) ℂ → ℂ :=
    fun γ h g => (ρ γ h g).trace
  refine ⟨fun γ g => if h : ∃ π : Equiv.Perm (Fin a), StrictAnti (γ ∘ π) then
    (h.choose.sign : ℂ) * T _ h.choose_spec g else 0, ?_⟩
  have hsq : ∀ π : Equiv.Perm (Fin a), (π.sign : ℂ) * (π.sign : ℂ) = 1 := fun π => by
    rcases Int.units_eq_one_or π.sign with e | e <;> simp [e]
  have hninj : ∀ γ : Fin a → ℤ, (¬ ∃ π : Equiv.Perm (Fin a), StrictAnti (γ ∘ π)) →
      ¬ Function.Injective γ := by
    intro γ h hinj
    refine h ⟨Tuple.sort γ * Fin.revPerm, fun i j hij => ?_⟩
    exact ((Tuple.monotone_sort γ).strictMono_of_injective
      (hinj.comp (Equiv.injective _))) (Fin.rev_lt_rev.2 hij)
  refine ⟨fun γ g u => ?_, fun γ => ?_, fun γ x => ?_, fun γ g => ?_, fun μ _ _ γ => ?_⟩
  · simp only [T]
    split_ifs with h
    · rw [map_mul, map_mul, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · rfl
  · split_ifs with h
    · exact continuous_const.mul (hc _ h.choose_spec).matrix_trace
    · exact continuous_const
  · simp only [T]
    split_ifs with h
    · rw [mul_assoc, htorus, alternant_comp_perm, ← mul_assoc, hsq, one_mul]
    · obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.1 (hninj γ h)
      rw [zero_mul, alternant_eq_zero hne he]
  · split_ifs with h
    · rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hnorm _ h.choose_spec g) (norm_nonneg _)).trans
        (le_of_eq ?_)
      rw [← Complex.norm_natCast, ← norm_mul, hdim, weylDimension_comp_perm, ← mul_assoc, hsq,
        one_mul]
    · simp
  · by_cases h : ∃ π : Equiv.Perm (Fin a), StrictAnti (γ ∘ π)
    · have key := isAveragingCharacter_trace (μ := μ) (hc _ h.choose_spec) (hd _ h.choose_spec)
        (hirr _ h.choose_spec)
      rw [hdim, weylDimension_comp_perm] at key
      rcases Int.units_eq_one_or h.choose.sign with e | e
      · simpa [h, T, e] using key
      · have := key.neg
        simp only [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
          neg_neg] at this
        simpa [h, T, e, Pi.neg_def] using this
    · simpa [h, weylDimension_eq_zero (hninj γ h)] using IsAveragingCharacter.zero μ

end UnitaryGroup

end Canon
