import Canon.Skein.SolidTorusJonesWenzlSkein
import Canon.Skein.SolidTorus
import Canon.Lemmas.Skein.LensSpace.ShellKernel
import Canon.Lemmas.Skein.SolidTorus
import Canon.Lemmas.Skein.SolidTorusCopies
import Canon.Lemmas.TemperleyLieb.AnnularClosure
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.QuantumInteger
import Mathlib.Data.Complex.Basic

/-!
# Tests for the Jones–Wenzl skeins of the solid torus

The skein `S_c` of the solid torus is tested against the source's description of it:

* `S_0` is the empty link, `S_1` the core, `S_2` two parallel copies less the empty link and
  `S_3` three parallel copies less twice the core; the recursion
  `α S_(c + 1) = S_(c + 2) + S_c`;
* `S_c` is the closure around the core of the Jones–Wenzl idempotent on `c` strands, a loop
  bounding a disc counting `-A² - A⁻²` and a loop parallel to the core `α`, and at a complex
  parameter which is not a root of unity the idempotent exists for every `c`;
* the skeins `S_c` are a basis, and `S_2` is not two parallel copies of the core;
* in the quotient of the skein algebra of the torus they are the classes of the Chebyshev
  polynomials of the longitude.
-/

namespace Skein

open Polynomial TemperleyLiebB QuantumTorus
open scoped Manifold

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- `S_0` is the class of the empty link. -/
theorem solidTorusJonesWenzlSkein_zero : solidTorusJonesWenzlSkein R A 0 = 1 := by
  rw [solidTorusJonesWenzlSkein, Nat.cast_zero, Chebyshev.S_zero, map_one]

/-- `S_1` is the class of the core. -/
theorem solidTorusJonesWenzlSkein_one :
    solidTorusJonesWenzlSkein R A 1 = annulusCoreClass R A := by
  rw [solidTorusJonesWenzlSkein, Nat.cast_one, Chebyshev.S_one, aeval_X]

/-- `S_2` is two parallel copies of the core less the empty link. -/
theorem solidTorusJonesWenzlSkein_two :
    solidTorusJonesWenzlSkein R A 2 = annulusCoreClass R A ^ 2 - 1 := by
  rw [solidTorusJonesWenzlSkein, Nat.cast_ofNat, Chebyshev.S_two, map_sub, map_one, aeval_X_pow]

/-- `S_3` is three parallel copies of the core less twice the core. -/
theorem solidTorusJonesWenzlSkein_three :
    solidTorusJonesWenzlSkein R A 3 =
      annulusCoreClass R A ^ 3 - (2 : R) • annulusCoreClass R A := by
  have h : Chebyshev.S R 3 = X ^ 3 - C 2 * X := by
    have h := Chebyshev.S_add_two R 1
    norm_num [Chebyshev.S_two, Chebyshev.S_one] at h
    rw [h, map_ofNat]
    ring
  rw [solidTorusJonesWenzlSkein, Nat.cast_ofNat, h, map_sub, map_mul, aeval_C, aeval_X_pow,
    aeval_X, Algebra.smul_def]

/-- The core times `S_(c + 1)` is `S_(c + 2) + S_c`. -/
theorem annulusCoreClass_mul_solidTorusJonesWenzlSkein (c : ℕ) :
    annulusCoreClass R A * solidTorusJonesWenzlSkein R A (c + 1) =
      solidTorusJonesWenzlSkein R A (c + 2) + solidTorusJonesWenzlSkein R A c := by
  simp only [solidTorusJonesWenzlSkein]
  rw [show ((c + 2 : ℕ) : ℤ) = (c : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two,
    show ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 by push_cast; ring, map_sub, map_mul, aeval_X,
    sub_add_cancel]

/-- `S_c` is the Jones–Wenzl element on `c` strands closed up around the core, at the loop
value `-A² - A⁻²` and when the idempotents on at most `c` strands exist. -/
theorem solidTorusJonesWenzlSkein_eq_annularClosure (c : ℕ)
    (hΔ : ∀ j : ℕ, j < c → IsUnit ((Chebyshev.S R j).eval
      (-((A ^ 2 : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)))) :
    aeval (annulusCoreClass R A) (annularClosure (-((A ^ 2 : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R))
      c (jonesWenzl R (-((A ^ 2 : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) c)) =
      solidTorusJonesWenzlSkein R A c := by
  rw [annularClosure_jonesWenzl _ c hΔ, solidTorusJonesWenzlSkein]

/-- The source's case: at a complex number `t` which is not a root of unity there is a
Jones–Wenzl idempotent on `c` strands for every `c`, and its closure around the core is
`S_c`. -/
theorem exists_isJonesWenzlIdempotent_closure_eq (t : ℂˣ)
    (ht : ∀ j : ℕ, 0 < j → (t : ℂ) ^ j ≠ 1) (c : ℕ) :
    ∃ f : TL ℂ (-((t ^ 2 : ℂˣ) : ℂ) - ((t ^ (-2 : ℤ) : ℂˣ) : ℂ)) c,
      IsJonesWenzlIdempotent f ∧ aeval (annulusCoreClass ℂ t)
        (annularClosure (-((t ^ 2 : ℂˣ) : ℂ) - ((t ^ (-2 : ℤ) : ℂˣ) : ℂ)) c f) =
        solidTorusJonesWenzlSkein ℂ t c := by
  have hΔ : ∀ j : ℕ, j < c → IsUnit ((Chebyshev.S ℂ j).eval
      (-((t ^ 2 : ℂˣ) : ℂ) - ((t ^ (-2 : ℤ) : ℂˣ) : ℂ))) := by
    intro j _
    have hq : (-((t ^ 2 : ℂˣ) : ℂ)) * (-((t ^ (-2 : ℤ) : ℂˣ) : ℂ)) = 1 := by
      rw [neg_mul_neg, ← Units.val_mul, ← zpow_natCast t 2, ← zpow_add]
      simp
    have h := QuantumInteger.eval_S_ne_zero hq (fun k hk => by
      rw [neg_sq, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul]
      exact ht _ (by omega)) j
    rw [← sub_eq_add_neg] at h
    exact isUnit_iff_ne_zero.2 h
  exact ⟨jonesWenzl ℂ _ c, isJonesWenzlIdempotent_jonesWenzl hΔ,
    solidTorusJonesWenzlSkein_eq_annularClosure ℂ t c hΔ⟩

/-- The skeins `S_c` are a basis of the skein module of the solid torus. -/
theorem exists_basis_solidTorusJonesWenzlSkein :
    ∃ b : Module.Basis ℕ R (SkeinAlgebra annulusOrientation R A), ∀ c : ℕ,
      b c = solidTorusJonesWenzlSkein R A c := by
  obtain ⟨b, hb⟩ := Chebyshev.exists_basis_S R
  refine ⟨b.map (LinearEquiv.ofBijective (aeval (annulusCoreClass R A)).toLinearMap
    (bijective_aeval_annulus_core R A)), fun c => ?_⟩
  rw [Module.Basis.map_apply, hb]
  rfl

/-- `S_2` is not two parallel copies of the core, over a non-trivial ring. -/
theorem solidTorusJonesWenzlSkein_two_ne [Nontrivial R] :
    solidTorusJonesWenzlSkein R A 2 ≠ annulusCoreClass R A ^ 2 := by
  intro h
  have h1 := (bijective_aeval_annulus_core R A).1 (a₁ := Chebyshev.S R 2) (a₂ := X ^ 2)
    (h.trans (aeval_X_pow _).symm)
  rw [Chebyshev.S_two] at h1
  exact one_ne_zero (sub_eq_self.1 h1)

/-- The skeins `S_c` are the classes of the Chebyshev polynomials of the longitude `(1, 0)_T`
in the skein module of the solid torus as a quotient of the skein algebra of the torus. -/
theorem exists_linearEquiv_mk_aeval_chebyshevS :
    ∃ Φ : SolidTorusSkein R A ≃ₗ[R] SkeinAlgebra annulusOrientation R A, ∀ c : ℕ,
      Φ (SolidTorusSkein.mk R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c))) =
        solidTorusJonesWenzlSkein R A c := by
  obtain ⟨Υ, hΥ, -⟩ := (exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A).1
  obtain ⟨Φ, hΦ⟩ := Lens.exists_linearEquiv_solidTorusSkein R A Υ hΥ.2
  have hpow : ∀ n : ℕ, Φ (SolidTorusSkein.mk R A (threaded A detForm (1, 0) ^ n)) =
      annulusCoreClass R A ^ n := fun n => by
    rw [← hΥ.2, ← map_pow, hΦ]
    exact Lens.map_shell_torusThreaded_one_zero_pow R A n
  refine ⟨Φ, fun c => ?_⟩
  have h : (Φ.toLinearMap.comp ((SolidTorusSkein.mk R A).restrictScalars R)).comp
      (aeval (threaded A detForm (1, 0))).toLinearMap =
      (aeval (annulusCoreClass R A)).toLinearMap := by
    refine (basisMonomials R).ext fun n => ?_
    simp [← X_pow_eq_monomial, hpow]
  exact LinearMap.congr_fun h _

end Skein
