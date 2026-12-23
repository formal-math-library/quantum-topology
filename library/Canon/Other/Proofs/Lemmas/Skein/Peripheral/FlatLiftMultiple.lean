import Canon.Other.Proofs.Lemmas.Skein.BaseChange
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingWinding
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.HeightFlip
import Canon.Other.Proofs.Skein.SkeinAlgebra
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Flat lifts with the same class up to the framing

If two flat lifts differ over `ℤ[T, T⁻¹]` by a power `u ^ k` of `u = -T³`, then they do so, with
the same `k`, for all parameters. Turning the thickening upside down gives `u ^ (-k)` as well, so
they are equal at a parameter with `(-A) ^ N = 1` for an odd `N`.
-/

noncomputable section

open Module Function
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- Flat lifts differing by a framing multiple over `ℤ[T, T⁻¹]` differ at every parameter by the
power `k` of `-A³` and by the same power of `-A⁻³`. -/
theorem mk_flatLift_eq_zpow_smul (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (γ δ : SimpleClosedCurve I F) {k : ℤ}
    (hk : SkeinModule.mk (thickeningOrientation o) ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
        γ.flatLift =
      (↑((-((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k) : ℤ[T;T⁻¹]) •
        SkeinModule.mk (thickeningOrientation o) ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
          δ.flatLift)
    (R : Type*) [CommRing R] (A : Rˣ) :
      SkeinModule.mk (thickeningOrientation o) R A γ.flatLift =
          (↑((-(A ^ 3)) ^ k) : R) • SkeinModule.mk (thickeningOrientation o) R A δ.flatLift ∧
        SkeinModule.mk (thickeningOrientation o) R A γ.flatLift =
          (↑((-(A⁻¹ ^ 3)) ^ k) : R) • SkeinModule.mk (thickeningOrientation o) R A δ.flatLift := by
  set oT := thickeningOrientation o
  set T₀ : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit
  have hval : ∀ (B : Rˣ) (φ : ℤ[T;T⁻¹] →+* R), φ T₀ = B →
      φ ↑((-(T₀ ^ 3)) ^ k) = ↑((-(B ^ 3)) ^ k) := fun B φ hB => by
    rw [← show Units.map (φ : ℤ[T;T⁻¹] →* R) T₀ = B from Units.ext hB]
    show ((Units.map (φ : ℤ[T;T⁻¹] →* R) ((-(T₀ ^ 3)) ^ k) : Rˣ) : R) = _
    rw [map_zpow]
    congr 2
    refine Units.ext ?_
    simp
  have hT : ∀ B : Rˣ, LaurentPolynomial.eval₂ (Int.castRingHom R) B T₀ = B := fun B => by
    simp [T₀]
  have h₁ : SkeinModule.mk oT R A γ.flatLift =
      (↑((-(A ^ 3)) ^ k) : R) • SkeinModule.mk oT R A δ.flatLift := by
    let φ := LaurentPolynomial.eval₂ (Int.castRingHom R) A
    let _ : Algebra ℤ[T;T⁻¹] R := φ.toAlgebra
    obtain ⟨e, he⟩ := SkeinModule.exists_baseChange_equiv oT (R := ℤ[T;T⁻¹]) (R' := R) (A := T₀)
      (A' := A) (hT A)
    rw [← he, ← he, hk, TensorProduct.tmul_smul, ← algebraMap_smul R, map_smul,
      ← hval A φ (hT A)]
    rfl
  have h₂ : SkeinModule.mk oT R A γ.flatLift =
      (↑((-(A⁻¹ ^ 3)) ^ k) : R) • SkeinModule.mk oT R A δ.flatLift := by
    let φ := LaurentPolynomial.eval₂ (Int.castRingHom R) A⁻¹
    let _ : Algebra ℤ[T;T⁻¹] R := φ.toAlgebra
    obtain ⟨g, hg⟩ := SkeinModule.exists_reversingMap (R := ℤ[T;T⁻¹]) (R' := R) (A := T₀) (A' := A)
      (hT A⁻¹) contMDiff_flipMap flipMap_injective (isOrientationReversing_flipMap o)
    have := congrArg g hk
    rw [map_smul, hg, hg, mk_map_flipMap_flatLift hE o R A γ, mk_map_flipMap_flatLift hE o R A δ,
      ← algebraMap_smul R] at this
    rw [this, ← hval A⁻¹ φ (hT A⁻¹)]
    rfl
  exact ⟨h₁, h₂⟩

/-- Flat lifts differing by a framing multiple over `ℤ[T, T⁻¹]` have equal classes at a parameter
with `(-A) ^ N = 1`, `N` odd. -/
theorem mk_flatLift_eq_of_isFramingMultiple (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    {R : Type*} [CommRing R] {A : Rˣ} {N : ℕ} (hN : Odd N) (hA : (-A) ^ N = 1)
    (γ δ : SimpleClosedCurve I F)
    (h : IsFramingMultiple (thickeningOrientation o) ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
      (SkeinModule.mk _ _ _ γ.flatLift) (SkeinModule.mk _ _ _ δ.flatLift)) :
    SkeinAlgebra.mk o R A γ.flatLift = SkeinAlgebra.mk o R A δ.flatLift := by
  set oT := thickeningOrientation o
  obtain ⟨k, hk⟩ := h
  obtain ⟨h₁, h₂⟩ := mk_flatLift_eq_zpow_smul hE o γ δ hk R A
  set u : Rˣ := (-(A ^ 3)) ^ k with hu
  have hinv : (-(A⁻¹ ^ 3)) ^ k = u⁻¹ := by
    rw [hu, ← inv_zpow]
    congr 1
  have huN : u ^ N = 1 := by
    rw [hu, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      show -(A ^ 3) = (-A) ^ 3 from ((show Odd 3 by decide).neg_pow A).symm, ← pow_mul, mul_comm,
      pow_mul, hA, one_pow, one_zpow]
  set x := SkeinModule.mk oT R A δ.flatLift
  have h2 : ((u ^ 2 : Rˣ) : R) • x = x := by
    rw [h₁, hinv] at h₂
    have := congrArg (fun y => (u : R) • y) h₂
    simp only [smul_smul] at this
    rw [Units.mul_inv, one_smul, ← sq] at this
    simpa using this
  obtain ⟨j, hj⟩ := hN.add_odd odd_one
  have hpow : ∀ n : ℕ, (((u ^ 2) ^ n : Rˣ) : R) • x = x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Units.val_mul, ← smul_smul, h2, ih]
  have hux : (u : R) • x = x := by
    have := hpow j
    rwa [← pow_mul, show 2 * j = N + 1 by omega, pow_succ, huN, one_mul] at this
  exact h₁.trans hux

end Canon.Skein

end
