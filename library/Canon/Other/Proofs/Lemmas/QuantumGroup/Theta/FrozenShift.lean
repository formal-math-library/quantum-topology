import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.ThetaSeries

/-!
# Multiplication by a frozen monomial

An exponent `f₀` without mutable entries pairs to zero with all the degrees. So the theta series
of `m` is that of `m + f₀`, and the Weyl product of `z^f₀` with the theta function of `m` is the
theta function of `m + f₀`.

## Main statements

* `Canon.QuantumSeed.isThetaSeries_add_frozen`;
* `Canon.QuantumSeed.IsPointedExpansion.weylShift`.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.QuantumSeed

open Matrix Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k] {v : kˣ}
  {F : Type*} [DivisionRing F] [Algebra k F] {S : QuantumSeed v F ex} {m f₀ : ι → ℤ}

/-- An exponent without mutable entries pairs to zero with every degree. -/
lemma seriesPairing_frozen (hf : ∀ j ∈ ex, f₀ j = 0) (n : ex →₀ ℕ) :
    seriesPairing S.B S.Λ n f₀ = 0 := by
  induction n using Finsupp.induction with
  | zero => simp
  | single_add j l n _ _ ih =>
    rw [seriesPairing_add, ih, seriesPairing_single, seriesPairing_seed S, hf _ j.2]
    ring

lemma seriesPairing_add_frozen (hf : ∀ j ∈ ex, f₀ j = 0) (n : ex →₀ ℕ) (x : ι → ℤ) :
    seriesPairing S.B S.Λ n (x + f₀) = seriesPairing S.B S.Λ n x := by
  rw [seriesPairing_add_right, seriesPairing_frozen hf, add_zero]

lemma isFactorizationAt_add_frozen (hf : ∀ j ∈ ex, f₀ j = 0) {x : ι → ℤ}
    {g a b c : (ex →₀ ℕ) → RatFunc ℚ} :
    IsFactorizationAt S.B S.Λ (x + f₀) g a b c ↔ IsFactorizationAt S.B S.Λ x g a b c := by
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · exact ⟨h₁, h₂, h₃, fun n hn h => seriesPairing_add_frozen (S := S) hf n x ▸ h₄ n hn h,
      fun n hn h => seriesPairing_add_frozen (S := S) hf n x ▸ h₅ n hn h,
      fun n hn h => seriesPairing_add_frozen (S := S) hf n x ▸ h₆ n hn h, h₇⟩
  · exact ⟨h₁, h₂, h₃, fun n hn h => by rw [seriesPairing_add_frozen hf]; exact h₄ n hn h,
      fun n hn h => by rw [seriesPairing_add_frozen hf]; exact h₅ n hn h,
      fun n hn h => by rw [seriesPairing_add_frozen hf]; exact h₆ n hn h, h₇⟩

/-- The theta series only depends on the mutable entries of the exponent. -/
theorem isThetaSeries_add_frozen (hf : ∀ j ∈ ex, f₀ j = 0) {P : (ex →₀ ℕ) → RatFunc ℚ} :
    IsThetaSeries S.B S.Λ (m + f₀) P ↔ IsThetaSeries S.B S.Λ m P := by
  have htw : ∀ a, seriesTwist S.B S.Λ (m + f₀) a = seriesTwist S.B S.Λ m a := fun a => by
    ext n; rw [seriesTwist, seriesTwist, seriesPairing_add_frozen hf]
  have hfac : ∀ (n : ex →₀ ℕ) (g a b c : (ex →₀ ℕ) → RatFunc ℚ),
      IsFactorizationAt S.B S.Λ (m + f₀ + seriesExponent S.B n) g a b c ↔
        IsFactorizationAt S.B S.Λ (m + seriesExponent S.B n) g a b c := fun n g a b c => by
    rw [add_right_comm, isFactorizationAt_add_frozen hf]
  simp only [IsThetaSeries, htw, hfac]

/-- The Weyl product with a monomial shifts a pointed expansion. -/
theorem IsPointedExpansion.weylShift
    {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : F} (h : S.IsPointedExpansion m P f) :
    S.IsPointedExpansion (m + f₀) P
      (((v ^ (-S.pairing f₀ m) : kˣ) : k) • (S.M f₀ * f)) := by
  obtain ⟨h0, s, hs, rfl⟩ := h
  refine ⟨h0, s, hs, ?_⟩
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_smul_comm, smul_comm, ← mul_assoc, S.M_mul_M f₀ m, smul_mul_assoc,
    units_zpow_smul_smul, neg_add_cancel, units_zpow_zero_smul, add_comm f₀ m]

lemma IsThetaFunction.isPointedExpansion {θ : F} (h : S.IsThetaFunction m θ) :
    ∃ P, S.IsPointedExpansion m P θ ∧ IsThetaSeries S.B S.Λ m (ratSeries P) := by
  obtain ⟨s, P, hs, hP, rfl⟩ := h
  refine ⟨P, ⟨?_, s, hs, rfl⟩, hP⟩
  obtain ⟨g, hg, hu⟩ := hP
  obtain ⟨a, b, c, u, hfa, he, h0⟩ := hu 0
  have e := congrFun he 0
  simp only [seriesMul_zero_apply, seriesTwist_zero, hfa.left_zero, one_mul, mul_one, h0] at e
  refine eval₂_qUnit_injective (e.symm.trans ?_)
  classical
  simp [seriesOne]

/-- The Weyl product with a frozen monomial of the theta function of `m` is that of `m + f₀`. -/
theorem IsThetaFunction.frozenShift (hf : ∀ j ∈ ex, f₀ j = 0) {θ : F}
    (h : S.IsThetaFunction m θ) :
    S.IsThetaFunction (m + f₀) (((v ^ (-S.pairing f₀ m) : kˣ) : k) • (S.M f₀ * θ)) := by
  obtain ⟨P, hP, hθ⟩ := h.isPointedExpansion
  exact hP.weylShift.isThetaFunction ((isThetaSeries_add_frozen hf).2 hθ)

end Canon.QuantumSeed
