import Canon.Published3.Analysis.ExtremalTrace
import Canon.Lemmas.LambdaLattice.CommutingSquares
import Canon.Lemmas.Subfactor.Gap.Overlaps
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tests for extremal traces

* The extremal traces are the extreme points of the convex set of tracial states.
* The normalised trace of a matrix algebra is extremal.
* On `ℂ × ℂ` only the two coordinates are extremal traces.
* An extremal trace takes the value `0` or `1` at each central projection.
-/

namespace Published3.ExtremalTraceSanity

open scoped ComplexOrder

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- A positive functional that vanishes at the unit is zero, by the Cauchy–Schwarz inequality. -/
theorem eq_zero_of_apply_one_eq_zero [StarModule ℂ A] {σ : A →ₗ[ℂ] ℂ}
    (h : ∀ a, 0 ≤ σ (star a * a)) (h1 : σ 1 = 0) : σ = 0 := by
  have hpos : ∀ a, ∃ r : ℝ, 0 ≤ r ∧ σ (star a * a) = r := fun a => by
    obtain ⟨h0, h2⟩ := Complex.le_def.1 (h a)
    exact ⟨(σ (star a * a)).re, h0, Complex.ext rfl h2.symm⟩
  have hstar := LinearMap.map_star_of_forall_star_map_star_mul_self σ fun a => by
    obtain ⟨r, -, hr⟩ := hpos a
    rw [hr, Complex.star_def, Complex.conj_ofReal]
  ext a
  have := Subfactor.Gap.normSq_tr_star_mul_le σ hpos hstar 1 a
  rw [star_one, one_mul, one_mul, h1, Complex.zero_re, zero_mul] at this
  exact Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))

/-- Property. The extremal traces are the extreme points of the convex set of tracial states. -/
theorem isExtremalTrace_iff_mem_extremePoints [StarModule ℂ A] (τ : A →ₗ[ℂ] ℂ) :
    IsExtremalTrace τ ↔ τ ∈ Set.extremePoints ℝ {τ : A →ₗ[ℂ] ℂ |
      τ 1 = 1 ∧ (∀ a b, τ (a * b) = τ (b * a)) ∧ ∀ a, 0 ≤ τ (star a * a)} := by
  rw [mem_extremePoints_iff_left]
  refine and_congr_right fun hτ => ⟨fun h σ hσ ρ hρ hτ' => ?_, fun h σ hσ hσ' hle => ?_⟩
  · obtain ⟨s, t, hs, ht, hst, rfl⟩ := hτ'
    obtain ⟨c, hc⟩ := h (s • σ)
      (fun a b => by rw [LinearMap.smul_apply, LinearMap.smul_apply, hσ.2.1 a b])
      (fun a => by
        rw [LinearMap.smul_apply]
        exact smul_nonneg hs.le (hσ.2.2 a))
      fun a => by
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
        exact le_add_of_nonneg_right (smul_nonneg ht.le (hρ.2.2 a))
    have h1 := LinearMap.congr_fun hc 1
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hτ.1, hσ.1, Complex.real_smul, mul_one,
      smul_eq_mul, mul_one] at h1
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    ext a
    have h3 := LinearMap.congr_fun hc a
    rw [← h1, LinearMap.smul_apply, LinearMap.smul_apply, Complex.real_smul, smul_eq_mul] at h3
    exact mul_left_cancel₀ hs' h3
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, σ 1 = r := by
      have := hσ' 1
      rw [star_one, one_mul] at this
      exact ⟨(σ 1).re, Complex.ext rfl (Complex.le_def.1 this).2.symm⟩
    have hr0 : 0 ≤ r := by
      have := hσ' 1
      rw [star_one, one_mul, hr] at this
      exact_mod_cast this
    have hr1 : r ≤ 1 := by
      have := hle 1
      rw [star_one, one_mul, hr, hτ.1] at this
      exact_mod_cast this
    rcases hr0.eq_or_lt with h0 | h0
    · exact ⟨0, by rw [zero_smul, eq_zero_of_apply_one_eq_zero hσ' (by rw [hr, ← h0]; rfl)]⟩
    rcases hr1.eq_or_lt with h1 | h1
    · refine ⟨1, ?_⟩
      rw [one_smul]
      have := eq_zero_of_apply_one_eq_zero (σ := τ - σ)
        (fun a => by rw [LinearMap.sub_apply, sub_nonneg]; exact hle a)
        (by rw [LinearMap.sub_apply, hτ.1, hr, h1, Complex.ofReal_one, sub_self])
      exact (sub_eq_zero.1 this).symm
    have h2 : 0 < 1 - r := by linarith
    have key := h (r⁻¹ • σ) ⟨?_, ?_, ?_⟩ ((1 - r)⁻¹ • (τ - σ)) ⟨?_, ?_, ?_⟩
      ⟨r, 1 - r, h0, h2, by ring, by
        rw [smul_smul, smul_smul, mul_inv_cancel₀ h0.ne', mul_inv_cancel₀ h2.ne', one_smul,
          one_smul, add_sub_cancel]⟩
    · refine ⟨r, ?_⟩
      rw [← key]
      ext a
      rw [LinearMap.smul_apply, LinearMap.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one, one_mul]
    · rw [LinearMap.smul_apply, hr, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h0.ne', Complex.ofReal_one]
    · intro a b
      rw [LinearMap.smul_apply, LinearMap.smul_apply, hσ a b]
    · intro a
      rw [LinearMap.smul_apply]
      exact smul_nonneg (inv_nonneg.2 hr0) (hσ' a)
    · rw [LinearMap.smul_apply, LinearMap.sub_apply, hr, hτ.1, Complex.real_smul,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, inv_mul_cancel₀ h2.ne']
    · intro a b
      rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply,
        hσ a b, hτ.2.1 a b]
    · intro a
      rw [LinearMap.smul_apply, LinearMap.sub_apply]
      exact smul_nonneg (inv_nonneg.2 h2.le) (sub_nonneg.2 (hle a))

/-- Property. An extremal trace takes the value `0` or `1` at each central projection. -/
theorem apply_eq_zero_or_one {τ : A →ₗ[ℂ] ℂ} (h : IsExtremalTrace τ) {p : A}
    (hp : IsStarProjection p) (hc : ∀ a, p * a = a * p) : τ p = 0 ∨ τ p = 1 := by
  have hi := hp.isIdempotentElem.eq
  have key : ∀ q : A, IsStarProjection q → (∀ a, q * a = a * q) → ∀ a,
      0 ≤ τ (q * (star a * a)) := fun q hq hqc a => by
    have : q * (star a * a) = star (q * a) * (q * a) := by
      rw [star_mul, hq.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc q q a,
        hq.isIdempotentElem.eq, ← mul_assoc, hqc, mul_assoc]
    rw [this]
    exact h.1.2.2 _
  obtain ⟨c, hcτ⟩ := h.2 (τ ∘ₗ LinearMap.mulLeft ℂ p)
    (fun a b => by
      show τ (p * (a * b)) = τ (p * (b * a))
      rw [← mul_assoc, hc, mul_assoc, h.1.2.1, mul_assoc])
    (key p hp hc) fun a => by
      have := key (1 - p) hp.one_sub (fun a => by rw [sub_mul, mul_sub, hc, one_mul, mul_one]) a
      rw [sub_mul, one_mul, map_sub] at this
      exact sub_nonneg.1 this
  have h1 : τ (p * 1) = c * τ 1 := LinearMap.congr_fun hcτ 1
  have h2 : τ (p * p) = c * τ p := LinearMap.congr_fun hcτ p
  rw [mul_one, h.1.1, mul_one] at h1
  rw [hi, ← h1] at h2
  have h3 : τ p * (τ p - 1) = 0 := by linear_combination -h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact Or.inl h4
  · exact Or.inr (sub_eq_zero.1 h4)

/-- Example. The normalised trace of a matrix algebra is an extremal trace. -/
theorem isExtremalTrace_matrix (n : ℕ) [NeZero n] :
    IsExtremalTrace ((n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  refine ⟨⟨?_, fun a b => ?_, fun a => ?_⟩, fun σ hσ _ _ => ⟨σ 1, ?_⟩⟩
  · simp [hn]
  · simp [Matrix.trace_mul_comm a b]
  · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (Matrix.posSemidef_conjTranspose_mul_self a).trace_nonneg
  have h1 : ∀ (i j : Fin n) (c : ℂ), i ≠ j → σ (Matrix.single i j c) = 0 := fun i j c hij => by
    have := hσ (Matrix.single i i 1) (Matrix.single i j c)
    rwa [Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      map_zero] at this
  have h2 : ∀ (i : Fin n) (c : ℂ), σ (Matrix.single i i c) = c * σ (Matrix.single 0 0 1) :=
    fun i c => by
    have := hσ (Matrix.single i 0 c) (Matrix.single 0 i 1)
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, one_mul] at this
    rw [this, ← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have h3 : ∀ a, σ a = a.trace * σ (Matrix.single 0 0 1) := fun a => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single a]
    simp only [map_sum]
    rw [Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => h1 i j _ hj.symm) (by simp), h2, Matrix.diag_apply]
  ext1 a
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h3 a, h3 1, Matrix.trace_one, Fintype.card_fin]
  simp only [Matrix.traceLinearMap_apply, smul_eq_mul]
  field_simp

/-- Example and non-example. On `ℂ × ℂ` the functional `t x + (1 - t) y` is an extremal trace only
for `t = 0` and `t = 1`. -/
theorem isExtremalTrace_prod_iff (t : ℝ) :
    IsExtremalTrace ((t : ℂ) • LinearMap.fst ℂ ℂ ℂ + (1 - t : ℂ) • LinearMap.snd ℂ ℂ ℂ) ↔
      t = 0 ∨ t = 1 := by
  constructor
  · intro h
    have := apply_eq_zero_or_one h (p := (1, 0)) ⟨by simp [IsIdempotentElem], by
      simp [IsSelfAdjoint, Prod.star_def]⟩ fun a => mul_comm _ _
    simpa using this
  · have key : ∀ σ : ℂ × ℂ →ₗ[ℂ] ℂ, ∀ a, σ a = a.1 * σ (1, 0) + a.2 * σ (0, 1) := fun σ a => by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      simp
    rintro (rfl | rfl)
    · refine ⟨⟨by simp, fun a b => by simp [mul_comm], fun a => by
        simpa using star_mul_self_nonneg a.2⟩, fun σ _ h0 h => ⟨σ (0, 1), ?_⟩⟩
      have h1 := h (1, 0)
      have h2 := h0 (1, 0)
      simp [Prod.star_def] at h1 h2
      ext <;> simp [le_antisymm h1 h2]
    · refine ⟨⟨by simp, fun a b => by simp [mul_comm], fun a => by
        simpa using star_mul_self_nonneg a.1⟩, fun σ _ h0 h => ⟨σ (1, 0), ?_⟩⟩
      have h1 := h (0, 1)
      have h2 := h0 (0, 1)
      simp [Prod.star_def] at h1 h2
      ext <;> simp [le_antisymm h1 h2]

end Published3.ExtremalTraceSanity
