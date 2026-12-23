import Canon.RingTheory.FormalGroup.Height
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Tactic.LinearCombination

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

namespace FormalGroup.HeightSanity

open FormalGroup

section BaseChange

/-- Degenerate case (Rezk §19.4): base change along the identity `A → A` gives back `R`,
`A ⊗[A] R ≃ R` as `A`-algebras by `a ⊗ r ↦ a • r` (`Algebra.TensorProduct.lid`). -/
theorem baseChange_self (A R : Type*) [CommRing A] [CommRing R] [Algebra A R] :
    ∃ e : A ⊗[A] R ≃ₐ[A] R, ∀ (a : A) (r : R), e (a ⊗ₜ r) = a • r :=
  ⟨Algebra.TensorProduct.lid A R, fun _ _ ↦ rfl⟩

/-- Test (Rezk §19.4): base change of a polynomial algebra along `A → A'` is the polynomial
algebra over `A'`, `A' ⊗[A] A[X] ≃ A'[X]` as `A'`-algebras, with `a' ⊗ x_i ↦ a' x_i`
(`MvPolynomial.algebraTensorAlgEquiv`). -/
theorem baseChange_mvPolynomial (A A' σ : Type*) [CommRing A] [CommRing A'] [Algebra A A'] :
    ∃ e : A' ⊗[A] MvPolynomial σ A ≃ₐ[A'] MvPolynomial σ A',
      ∀ (a' : A') (i : σ), e (a' ⊗ₜ MvPolynomial.X i) = MvPolynomial.C a' * MvPolynomial.X i :=
  ⟨MvPolynomial.algebraTensorAlgEquiv A A', fun a' i ↦ by
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.map_X, MvPolynomial.smul_eq_C_mul]⟩

end BaseChange

section Frobenius

/-- Test (Rezk §21.1; Shoup Example 7.48): on `𝔽_p` the Frobenius `a ↦ a ^ p` is the identity
(Fermat's little theorem). -/
theorem frobenius_zmod_eq_id (p : ℕ) [Fact p.Prime] : frobenius (ZMod p) p = RingHom.id _ :=
  ZMod.frobenius_zmod p

/-- Non-instance (Rezk §21.1: in general `σ_B` is not a map of `A`-algebras): for
`A = B = 𝔽_p[X]`, `σ_B (X • 1) = X ^ p ≠ X = X • σ_B 1`, so `σ_B` is not `A`-linear. -/
theorem frobenius_not_linear (p : ℕ) [Fact p.Prime] :
    ¬ ∀ a b : Polynomial (ZMod p),
      frobenius (Polynomial (ZMod p)) p (a • b) = a • frobenius (Polynomial (ZMod p)) p b := by
  intro h
  have h1 := congrArg (Polynomial.coeff · 1) (h Polynomial.X 1)
  have hp := (Fact.out : p.Prime).one_lt
  simp only [smul_eq_mul, mul_one, map_one, frobenius_def, Polynomial.coeff_X_pow,
    Polynomial.coeff_X_one, if_neg hp.ne] at h1
  exact zero_ne_one h1

end Frobenius

section Twist

variable (A : Type u) [CommRing A] (p : ℕ) [ExpChar A p]

/-- Helper instance: `A[X]` has the exponential characteristic of `A`. -/
local instance expChar_mvPolynomial (ι : Type u) : ExpChar (MvPolynomial ι A) p :=
  expChar_of_injective_algebraMap
    (by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.C_injective ι A) p

/-- Characterisation (Rezk §21.1): the relative Frobenius `φ : σ*B → B` is a map of `A`-algebras,
`φ (a • 1) = a • 1`, for the `A`-algebra structure of `σ*B` through its twisted factor. -/
theorem relativeFrobenius_algebraMap (B : Type u) [CommRing B] [Algebra A B] [ExpChar B p]
    (a : A) :
    (Algebra.relativeFrobenius A p B).hom (algebraMap A (Algebra.frobeniusTwist A p B).pt a) =
      algebraMap A B a := by
  have h := congrArg (fun f ↦ CommRingCat.Hom.hom f a)
    (PushoutCocone.IsColimit.inl_desc (Algebra.frobeniusTwistIsColimit A p B)
      (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (frobenius B p))
      (CommRingCat.hom_ext ((algebraMap A B).frobenius_comm p)))
  exact h

/-- Test (Rezk §21.1): for a polynomial algebra `B = A[X]`, `σ*B ≃ A[X]` as `A`-algebras, and
under this identification `φ` sends each variable `x` to `x ^ p`. -/
theorem frobeniusTwist_mvPolynomial (ι : Type u) :
    ∃ e : (Algebra.frobeniusTwist A p (MvPolynomial ι A)).pt ≅ CommRingCat.of (MvPolynomial ι A),
      (∀ a : A, e.hom.hom (algebraMap A _ a) = MvPolynomial.C a) ∧
      ∀ i : ι, (Algebra.relativeFrobenius A p (MvPolynomial ι A)).hom
        (e.inv.hom (MvPolynomial.X i)) = MvPolynomial.X i ^ p := by
  have w : CommRingCat.ofHom (frobenius A p) ≫
      CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial ι A) =
      CommRingCat.ofHom (algebraMap A (MvPolynomial ι A)) ≫
        CommRingCat.ofHom (MvPolynomial.map (frobenius A p)) :=
    CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp [MvPolynomial.algebraMap_eq])
  have hc : IsColimit (PushoutCocone.mk _ _ w) := PushoutCocone.IsColimit.mk w
    (fun s ↦ CommRingCat.ofHom
      (MvPolynomial.eval₂Hom s.inl.hom fun i ↦ s.inr.hom (MvPolynomial.X i)))
    (fun s ↦ CommRingCat.hom_ext (RingHom.ext fun a ↦ by simp))
    (fun s ↦ CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun a ↦ by
        have h := congrArg (fun f ↦ CommRingCat.Hom.hom f a) s.condition
        simpa [MvPolynomial.algebraMap_eq] using h) (fun i ↦ by simp)))
    (fun s m h1 h2 ↦ CommRingCat.hom_ext (MvPolynomial.ringHom_ext (fun a ↦ by
        have h := congrArg (fun f ↦ CommRingCat.Hom.hom f a) h1
        simpa using h) (fun i ↦ by
        have h := congrArg (fun f ↦ CommRingCat.Hom.hom f (MvPolynomial.X i)) h2
        simpa using h)))
  let ht := Algebra.frobeniusTwistIsColimit A p (MvPolynomial ι A)
  let e := ht.coconePointUniqueUpToIso hc
  refine ⟨e, fun a ↦ ?_, fun i ↦ ?_⟩
  · have h := congrArg (fun f ↦ CommRingCat.Hom.hom f a)
      (IsColimit.comp_coconePointUniqueUpToIso_hom ht hc WalkingSpan.left)
    exact h
  · have h1 := congrArg (fun f ↦ CommRingCat.Hom.hom f (MvPolynomial.X i))
      (IsColimit.comp_coconePointUniqueUpToIso_inv ht hc WalkingSpan.right)
    have h1' : e.inv.hom (MvPolynomial.X i) =
        (Algebra.frobeniusTwist A p (MvPolynomial ι A)).inr.hom (MvPolynomial.X i) :=
      (congrArg e.inv.hom (MvPolynomial.map_X (frobenius A p) i).symm).trans h1
    have h2 := congrArg (fun f ↦ CommRingCat.Hom.hom f (MvPolynomial.X i))
      (PushoutCocone.IsColimit.inr_desc ht (CommRingCat.ofHom (algebraMap A (MvPolynomial ι A)))
        (CommRingCat.ofHom (frobenius (MvPolynomial ι A) p))
        (CommRingCat.hom_ext ((algebraMap A (MvPolynomial ι A)).frobenius_comm p)))
    exact (congrArg (Algebra.relativeFrobenius A p (MvPolynomial ι A)).hom h1').trans h2

end Twist

section Series

variable {R : Type*} [CommRing R]

/-- The formal group law `F_t(x, y) = x + y + t x y` (for `t = 1` the multiplicative
law, for `t = 0` the additive law; for `t` a non-unit not isomorphic to either in general). -/
def rescaledMul (t : R) : FormalGroup R where
  toPowerSeries := MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    t • (MvPowerSeries.X 0 * MvPowerSeries.X 1)
  zero_constantCoeff := by simp
  lin_coeff_X := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  lin_coeff_Y := by
    simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial,
      Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]
  assoc := by
    open MvPowerSeries in
    obtain aux₁ := HasSubst.cons_subst_zero_left
      (f := (X 0 + X 1 + t • (X 0 * X 1) : MvPowerSeries (Fin 2) R)) (0 : Fin 3) 1 2 (by simp)
    open MvPowerSeries in
    obtain aux₂ := HasSubst.cons_subst_zero_right
      (f := (X 0 + X 1 + t • (X 0 * X 1) : MvPowerSeries (Fin 2) R)) (0 : Fin 3) 1 2 (by simp)
    simp_rw [MvPowerSeries.subst_add aux₁, MvPowerSeries.subst_smul aux₁,
      MvPowerSeries.subst_mul aux₁, MvPowerSeries.subst_X aux₁, MvPowerSeries.subst_add aux₂,
      MvPowerSeries.subst_smul aux₂, MvPowerSeries.subst_mul aux₂, MvPowerSeries.subst_X aux₂]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, MvPowerSeries.subst_add .X_X, Fin.isValue,
      MvPowerSeries.subst_X .X_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, MvPowerSeries.subst_mul .X_X, MvPowerSeries.subst_smul .X_X]
    simp only [MvPowerSeries.smul_eq_C_mul]
    ring

/-- The `n`-series has no constant term. -/
theorem constantCoeff_nSeries (F : FormalGroup R) (n : ℕ) :
    PowerSeries.constantCoeff (F.nSeries n) = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X)
      (fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X) F.zero_constantCoeff

/-- Agreement (Mathlib reuse): the `n`-series is Mathlib's `n • x` for the point `x` of `F` in the
monoid `FormalGroup.Point` (whose `nsmul` is `nsmulRec`, the same left-bracketed sum). -/
theorem nSeries_eq_nsmul_point (F : FormalGroup R) (n : ℕ) :
    F.nSeries n =
      (n • (show F.Point Unit from ⟨PowerSeries.X, PowerSeries.HasSubst.X'⟩)).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succ_nsmul, FormalGroup.add_apply, ← ih]
    rfl

/-- The recursion `[n + 1](x) = [n](x) + x + t [n](x) x` for `x + y + t x y`. -/
theorem nSeries_rescaledMul_succ (t : R) (n : ℕ) :
    (rescaledMul t).nSeries (n + 1) = (rescaledMul t).nSeries n + PowerSeries.X +
      t • ((rescaledMul t).nSeries n * PowerSeries.X) := by
  have ha : MvPowerSeries.HasSubst ![(rescaledMul t).nSeries n, PowerSeries.X] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s
      · exact constantCoeff_nSeries _ n
      · exact PowerSeries.constantCoeff_X
  show MvPowerSeries.subst _ (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    t • (MvPowerSeries.X 0 * MvPowerSeries.X 1)) = _
  rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_add ha, MvPowerSeries.subst_smul ha,
    MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
  rfl

/-- For `x + y + t x y`, `t [n](x) = (1 + t x) ^ n - 1`. -/
theorem C_mul_nSeries_rescaledMul (t : R) (n : ℕ) :
    PowerSeries.C t * (rescaledMul t).nSeries n =
      (1 + PowerSeries.C t * PowerSeries.X) ^ n - 1 := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    rw [nSeries_rescaledMul_succ, PowerSeries.smul_eq_C_mul, pow_succ]
    linear_combination (1 + PowerSeries.C t * PowerSeries.X) * ih

/-- `𝔾ₘ` is `x + y + 1 x y`. -/
theorem gm_eq_rescaledMul : (𝔾ₘ : FormalGroup R) = rescaledMul 1 :=
  FormalGroup.ext (by simp [rescaledMul])

/-- `𝔾ₐ` is `x + y + 0 x y`. -/
theorem ga_eq_rescaledMul : (𝔾ₐ : FormalGroup R) = rescaledMul 0 :=
  FormalGroup.ext (by simp [rescaledMul])

/-- Test (Behrens §1.5): the `n`-series of the multiplicative formal group law
`x + y + xy` is `[n](x) = (1 + x) ^ n - 1`; in particular `[p](x) = (1 + x) ^ p - 1`. -/
theorem nSeries_gm (n : ℕ) :
    (𝔾ₘ : FormalGroup R).nSeries n = (1 + PowerSeries.X) ^ n - 1 := by
  rw [gm_eq_rescaledMul]
  simpa using C_mul_nSeries_rescaledMul (1 : R) n

/-- Characterisation (Behrens §1.5): the `n`-series of the additive formal group law is
`[n](x) = n x`. -/
theorem nSeries_ga (n : ℕ) :
    (𝔾ₐ : FormalGroup R).nSeries n = (n : PowerSeries R) * PowerSeries.X := by
  rw [ga_eq_rescaledMul]
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    rw [nSeries_rescaledMul_succ, ih, zero_smul, _root_.add_zero]
    push_cast
    ring

variable (p : ℕ) [Fact p.Prime]

/-- In characteristic `p`, `[p]_{𝔾ₘ}(x) = x ^ p`. -/
theorem nSeries_gm_prime [CharP R p] : (𝔾ₘ : FormalGroup R).nSeries p = PowerSeries.X ^ p := by
  have : ExpChar (PowerSeries R) p :=
    expChar_of_injective_ringHom (f := PowerSeries.C (R := R)) PowerSeries.C_injective p
  rw [nSeries_gm, add_pow_expChar, one_pow, add_sub_cancel_left]

/-- Test (Rezk §21.4): the multiplicative formal group law has height `1` over every ring of
characteristic `p`, since `[p](x) = (1 + x) ^ p - 1 = x ^ p` has leading coefficient `1`. -/
theorem gm_hasHeight_one [CharP R p] : (𝔾ₘ : FormalGroup R).HasHeight p 1 := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [nSeries_gm_prime, PowerSeries.coeff_X_pow, if_neg (by simp at hk; omega)]
  · rw [nSeries_gm_prime, PowerSeries.coeff_X_pow, pow_one, if_pos rfl]
    exact isUnit_one

/-- Non-instance: the multiplicative formal group law over `𝔽_p` does not have height `2`
(the coefficient of `x ^ (p ^ 2)` in `[p](x) = x ^ p` is `0`). -/
theorem gm_not_hasHeight_two : ¬ (𝔾ₘ : FormalGroup (ZMod p)).HasHeight p 2 := by
  rintro ⟨-, h⟩
  have hp := (Fact.out : p.Prime).two_le
  rw [nSeries_gm_prime, PowerSeries.coeff_X_pow, if_neg (by rw [sq]; nlinarith)] at h
  exact not_isUnit_zero h

/-- Test (Rezk §21.4): the additive formal group law over `𝔽_p` has `[p](x) = 0`, hence no
height `n` for any `n`. -/
theorem ga_not_hasHeight (n : ℕ) : ¬ (𝔾ₐ : FormalGroup (ZMod p)).HasHeight p n := by
  rintro ⟨-, h⟩
  have hp : ((p : ℕ) : PowerSeries (ZMod p)) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := ZMod p)) p, ZMod.natCast_self, map_zero]
  rw [nSeries_ga, hp, zero_mul, map_zero] at h
  exact not_isUnit_zero h

/-- Non-instance (Rezk §21.4: over a ring that is not a field a formal group law may have no
height): `x + y + T x y` over `𝔽_p[T]` has `[p](x) = T ^ (p - 1) x ^ p`, whose leading coefficient
is nonzero but not a unit, so it does not have height `1`. -/
theorem rescaledMul_X_not_hasHeight_one :
    ¬ (rescaledMul (Polynomial.X : Polynomial (ZMod p))).HasHeight p 1 := by
  rintro ⟨-, hu⟩
  have : ExpChar (PowerSeries (Polynomial (ZMod p))) p :=
    expChar_of_injective_ringHom (f := PowerSeries.C (R := Polynomial (ZMod p)))
      PowerSeries.C_injective p
  have h := congrArg (PowerSeries.coeff p)
    (C_mul_nSeries_rescaledMul (Polynomial.X : Polynomial (ZMod p)) p)
  rw [add_pow_expChar, one_pow, add_sub_cancel_left, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul_X_pow, if_pos rfl] at h
  have hp := (Fact.out : p.Prime).one_lt
  have h' : PowerSeries.coeff p ((rescaledMul (Polynomial.X : Polynomial (ZMod p))).nSeries p) =
      Polynomial.X ^ (p - 1) :=
    mul_left_cancel₀ Polynomial.X_ne_zero (by rw [h, ← pow_succ', Nat.sub_add_cancel hp.le])
  rw [pow_one, h', isUnit_pow_iff (by omega)] at hu
  exact Polynomial.not_isUnit_X hu

/-- Test (Rezk §21.4): `𝔾ₘ` is an object of `fgl_1(𝔽_p)`. -/
theorem gm_mem_fglOfHeight_one :
    ∃ X : FGL.OfHeight (ZMod p) p 1, X.obj.toFormalGroup = 𝔾ₘ :=
  ⟨⟨⟨𝔾ₘ⟩, gm_hasHeight_one p⟩, rfl⟩

/-- Non-instance: `𝔾ₘ` is not an object of `fgl_2(𝔽_p)` (`fgl_n` is height exactly `n`). -/
theorem gm_not_mem_fglOfHeight_two (X : FGL.OfHeight (ZMod p) p 2) :
    X.obj.toFormalGroup ≠ 𝔾ₘ := by
  intro h
  have hX : X.obj.toFormalGroup.HasHeight p 2 := X.property
  rw [h] at hX
  exact gm_not_hasHeight_two p hX

end Series

end FormalGroup.HeightSanity
