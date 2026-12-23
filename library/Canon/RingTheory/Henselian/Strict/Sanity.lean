import Canon.RingTheory.Henselian.Strict
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

universe u

open IsLocalRing Polynomial
open scoped Matrix

/-- Separable closedness transports along a ring isomorphism. -/
theorem isSepClosed_of_ringEquiv {k L : Type*} [Field k] [Field L] (e : k ≃+* L)
    [IsSepClosed k] : IsSepClosed L := by
  refine ⟨fun p hp => ?_⟩
  have h := (IsSepClosed.splits_of_separable (p.map (e.symm : L →+* k)) hp.map).map
    (e : k →+* L)
  have hp' : (p.map (e.symm : L →+* k)).map (e : k →+* L) = p := by
    ext n; simp [Polynomial.coeff_map]
  rwa [hp'] at h

/-- The residue map of a field is a ring isomorphism `K ≃+* K/𝔪_K`. -/
noncomputable def residueEquivOfField (K : Type u) [Field K] : K ≃+* ResidueField K :=
  RingEquiv.ofBijective (residue K)
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      rwa [residue_eq_zero_iff, (maximalIdeal K).eq_bot_of_prime, Ideal.mem_bot] at hx,
     residue_surjective⟩

instance spanX_isPrime (K : Type u) [Field K] : (Ideal.span {(X : K[X])}).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).2 prime_X

/-- The local ring `K[X]_(X)`. -/
abbrev LocX (K : Type u) [Field K] := Localization.AtPrime (Ideal.span {(X : K[X])})

/-- `X + 1` is not a square in `K[X]_(X)`: compare parities of degrees. -/
theorem not_exists_sq_eq_X_add_one (K : Type u) [Field K] :
    ¬ ∃ a : LocX K, a ^ 2 = algebraMap K[X] (LocX K) (X + C 1) := by
  rintro ⟨a, ha⟩
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Ideal.span {(X : K[X])}).primeCompl a
  dsimp only at hps
  have hinj : Function.Injective (algebraMap K[X] (LocX K)) :=
    IsLocalization.injective _
      (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(X : K[X])}))
  have hs : (s : K[X]) ≠ 0 := fun h => s.2 (h ▸ Ideal.zero_mem _)
  have key : p ^ 2 = (X + C 1) * (s : K[X]) ^ 2 := by
    apply hinj
    rw [map_pow, ← hps, mul_pow, ha, map_mul, map_pow]
  have h1 := congrArg natDegree key
  rw [natDegree_pow, natDegree_mul (monic_X_add_C 1).ne_zero (pow_ne_zero 2 hs), natDegree_pow,
    natDegree_X_add_C] at h1
  omega

theorem algebraMap_X_mem_maximalIdeal (K : Type u) [Field K] :
    algebraMap K[X] (LocX K) X ∈ maximalIdeal (LocX K) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocX K) (Ideal.span {(X : K[X])}) X).2
    (Ideal.subset_span (Set.mem_singleton X))

theorem isUnit_two_of_ringHom {K H : Type*} [Field K] [CommRing H] (g : K →+* H)
    (h2 : (2 : K) ≠ 0) : IsUnit (2 : H) := by
  have h := (isUnit_iff_ne_zero.2 h2).map g
  rwa [map_ofNat] at h

/-- First-order Taylor expansion modulo an ideal `I` with `I * I = 0`. -/
theorem eval_add_of_mul_eq_zero {A : Type u} [CommRing A] (I : Ideal A)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x * y = 0) {n : ℕ} (a b : Fin n → A) (hb : ∀ j, b j ∈ I)
    (p : MvPolynomial (Fin n) A) :
    MvPolynomial.eval (a + b) p = MvPolynomial.eval a p +
      ∑ j, MvPolynomial.eval a (MvPolynomial.pderiv j p) * b j := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p k hp =>
    have hS : (∑ j, MvPolynomial.eval a (MvPolynomial.pderiv j p) * b j) ∈ I :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hb j)
    have hz := hI _ hS _ (hb k)
    have hXk : ∑ j, MvPolynomial.eval a
        (MvPolynomial.pderiv j (MvPolynomial.X k : MvPolynomial (Fin n) A)) * b j = b k := by
      rw [Finset.sum_eq_single k
        (fun j _ hj => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hj), map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ k) h), MvPolynomial.pderiv_X_self, map_one, one_mul]
    have hR : ∑ j, MvPolynomial.eval a (MvPolynomial.pderiv j (p * MvPolynomial.X k)) * b j =
        (∑ j, MvPolynomial.eval a (MvPolynomial.pderiv j p) * b j) * a k +
          MvPolynomial.eval a p * b k := by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib]
      rw [← hXk, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    rw [hR, map_mul, map_mul, hp, MvPolynomial.eval_X, MvPolynomial.eval_X, Pi.add_apply]
    linear_combination hz

/-- Characterisation (easiest instance of Milne, Lemma 4.6): every local ring whose maximal ideal
squares to zero satisfies condition (*). Newton's method converges in one step.
Catalogue: nt-def-condition-on-a-local-ring-jacobian-lifting-criterion. -/
theorem IsLocalRing.hasJacobianLifting_of_mul_eq_zero (A : Type u) [CommRing A] [IsLocalRing A]
    (hm : ∀ x ∈ maximalIdeal A, ∀ y ∈ maximalIdeal A, x * y = 0) :
    IsLocalRing.HasJacobianLifting A := by
  classical
  intro n f a₀ hzero hdet
  choose a' ha' using fun i => residue_surjective (a₀ i)
  have hred : ∀ q : MvPolynomial (Fin n) A,
      residue A (MvPolynomial.eval a' q) = MvPolynomial.eval a₀ (q.map (residue A)) := by
    intro q
    show residue A (MvPolynomial.eval₂ (RingHom.id A) a' q) = _
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval_map, RingHom.comp_id,
      show (⇑(residue A) ∘ a') = a₀ from funext ha']
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin n) (Fin n) A,
      J = Matrix.of fun i j => MvPolynomial.eval a' (MvPolynomial.pderiv j (f i)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n → A, v = fun i => MvPolynomial.eval a' (f i) := ⟨_, rfl⟩
  have hvm : ∀ i, v i ∈ maximalIdeal A := fun i =>
    (residue_eq_zero_iff _).1 (by simp only [hv]; rw [hred]; exact hzero i)
  have hJmap : (residue A).mapMatrix J = Matrix.of fun i j =>
      MvPolynomial.eval a₀ (MvPolynomial.pderiv j ((f i).map (residue A))) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hJ, Matrix.of_apply, Matrix.of_apply, hred,
      MvPolynomial.pderiv_map]
  have hJu : IsUnit J.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, hJmap]
    exact hdet
  obtain ⟨b, hbdef⟩ : ∃ b : Fin n → A, b = -(J⁻¹ *ᵥ v) := ⟨_, rfl⟩
  have hb : ∀ j, b j ∈ maximalIdeal A := fun j => by
    simp only [hbdef, Pi.neg_apply, Matrix.mulVec, dotProduct]
    exact neg_mem (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hvm k))
  have hJb : J *ᵥ b = -v := by
    rw [hbdef, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJu,
      Matrix.one_mulVec]
  refine ⟨a' + b, fun i => ?_, fun i => ?_⟩
  · rw [eval_add_of_mul_eq_zero (maximalIdeal A) hm a' b hb (f i)]
    have := congrFun hJb i
    simp only [Matrix.mulVec, dotProduct, hJ, Matrix.of_apply, Pi.neg_apply] at this
    rw [this, hv]
    exact add_neg_cancel _
  · rw [Pi.add_apply, map_add, ha', (residue_eq_zero_iff _).2 (hb i), add_zero]

/-- Instance (a non-field): the dual numbers `K[ε]` over a field satisfy condition (*).
Catalogue: nt-def-condition-on-a-local-ring-jacobian-lifting-criterion. -/
theorem DualNumber.hasJacobianLifting (K : Type u) [Field K] :
    IsLocalRing.HasJacobianLifting (DualNumber K) := by
  refine IsLocalRing.hasJacobianLifting_of_mul_eq_zero _ fun x hx y hy => ?_
  rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.mem_span_singleton'] at hx hy
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨d, rfl⟩ := hy
  calc c * DualNumber.eps * (d * DualNumber.eps)
      = c * d * (DualNumber.eps * DualNumber.eps) := by ring
    _ = 0 := by rw [DualNumber.eps_mul_eps, mul_zero]

/-- Non-instance: if `2 ≠ 0` in `K`, then `K[X]_(X)` fails condition (*). The system `T² − (1 + X)`
has the simple residue zero `1` (Jacobian `2`), but `1 + X` is not a square.
Catalogue: nt-def-condition-on-a-local-ring-jacobian-lifting-criterion. -/
theorem LocX.not_hasJacobianLifting (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ IsLocalRing.HasJacobianLifting (LocX K) := by
  intro h
  set c := algebraMap K[X] (LocX K) (X + C 1) with hcdef
  have hc : residue (LocX K) c = 1 := by
    simp only [hcdef, map_add, map_one,
      (residue_eq_zero_iff _).2 (algebraMap_X_mem_maximalIdeal K), zero_add]
  have h2k : (2 : ResidueField (LocX K)) ≠ 0 := by
    have := (residue_ne_zero_iff_isUnit (2 : LocX K)).2
      (isUnit_two_of_ringHom (algebraMap K (LocX K)) h2)
    rwa [map_ofNat] at this
  have hentry : MvPolynomial.eval (fun _ => (1 : ResidueField (LocX K))) (MvPolynomial.pderiv
      (0 : Fin 1) ((MvPolynomial.X (0 : Fin 1) ^ 2 - MvPolynomial.C c :
        MvPolynomial (Fin 1) (LocX K)).map (residue (LocX K)))) = 2 := by
    simp
  obtain ⟨a, ha, -⟩ := h 1 (fun _ => MvPolynomial.X 0 ^ 2 - MvPolynomial.C c) (fun _ => 1)
    (fun _ => by simp [hc]) (by
      rw [Matrix.det_unique, Matrix.of_apply, Fin.default_eq_zero, hentry]
      exact h2k)
  have h0 : MvPolynomial.eval a (MvPolynomial.X 0 ^ 2 - MvPolynomial.C c) = 0 := ha 0
  rw [MvPolynomial.eval_sub, MvPolynomial.eval_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_C] at h0
  exact not_exists_sq_eq_X_add_one K ⟨a 0, sub_eq_zero.1 h0⟩

/-- Degenerate case: a field is strictly Henselian iff it is separably closed (separably, not
algebraically: a field is always Henselian and is its own residue field).
Catalogue: nt-def-strictly-henselian-local-ring. -/
theorem StrictlyHenselianLocalRing.field_iff (K : Type u) [Field K] :
    StrictlyHenselianLocalRing K ↔ IsSepClosed K := by
  constructor
  · intro h
    exact isSepClosed_of_ringEquiv (residueEquivOfField K).symm
  · intro h
    exact { toHenselianLocalRing := inferInstance
            isSepClosed_residueField := isSepClosed_of_ringEquiv (residueEquivOfField K) }

/-- Non-instance: for `K` separably closed with `2 ≠ 0`, `K[X]_(X)` (residue field `K`) is not
strictly Henselian, because it is not Henselian: `T² − (1 + X)` has the simple residue root `1`
but no root.
Catalogue: nt-def-strictly-henselian-local-ring. -/
theorem LocX.not_strictlyHenselianLocalRing (K : Type u) [Field K] [IsSepClosed K]
    (h2 : (2 : K) ≠ 0) : ¬ StrictlyHenselianLocalRing (LocX K) := by
  intro h
  have hev' : (X ^ 2 - C (algebraMap K[X] (LocX K) (X + C 1))).eval 1 =
      -algebraMap K[X] (LocX K) X := by
    rw [eval_sub, eval_pow, eval_X, eval_C, map_add, C_1, map_one]
    ring
  have hev : (X ^ 2 - C (algebraMap K[X] (LocX K) (X + C 1))).eval 1 ∈
      maximalIdeal (LocX K) := by
    rw [hev']
    exact neg_mem (algebraMap_X_mem_maximalIdeal K)
  have hd : (X ^ 2 - C (algebraMap K[X] (LocX K) (X + C 1))).derivative.eval 1 = 2 := by
    rw [derivative_sub, derivative_X_sq, derivative_C, sub_zero, eval_mul, eval_C, eval_X, mul_one]
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian _ (monic_X_pow_sub_C _ two_ne_zero) 1 hev
    (by rw [hd]; exact isUnit_two_of_ringHom (algebraMap K (LocX K)) h2)
  have h0 : (X ^ 2 - C (algebraMap K[X] (LocX K) (X + C 1))).eval a = 0 := ha
  rw [eval_sub, eval_pow, eval_X, eval_C] at h0
  exact not_exists_sq_eq_X_add_one K ⟨a, sub_eq_zero.1 h0⟩

theorem StrictlyHenselianLocalRing.exists_mul_self_eq_neg_one (H : Type) [CommRing H]
    [StrictlyHenselianLocalRing H] (h2 : IsUnit (2 : H)) : ∃ c : H, c * c = -1 := by
  have h2k : (2 : ResidueField H) ≠ 0 := by
    have := (residue_ne_zero_iff_isUnit (2 : H)).2 h2
    rwa [map_ofNat] at this
  have : NeZero ((2 : ℕ) : ResidueField H) := ⟨by exact_mod_cast h2k⟩
  obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq (-1 : ResidueField H) 2
  obtain ⟨c₀, rfl⟩ := residue_surjective r
  have hc₀ : IsUnit c₀ := (residue_ne_zero_iff_isUnit c₀).1 fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hr
    exact one_ne_zero (neg_eq_zero.1 hr.symm)
  have hev : (X ^ 2 - C (-1 : H)).eval c₀ ∈ maximalIdeal H := by
    rw [← residue_eq_zero_iff, eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, hr,
      map_neg, map_one, sub_self]
  have hd : (X ^ 2 - C (-1 : H)).derivative.eval c₀ = 2 * c₀ := by
    rw [derivative_sub, derivative_X_sq, derivative_C, sub_zero, eval_mul, eval_C, eval_X]
  obtain ⟨c, hc, -⟩ := HenselianLocalRing.is_henselian _ (monic_X_pow_sub_C _ two_ne_zero) c₀
    hev (by rw [hd]; exact h2.mul hc₀)
  have h0 : (X ^ 2 - C (-1 : H)).eval c = 0 := hc
  rw [eval_sub, eval_pow, eval_X, eval_C] at h0
  exact ⟨c, by linear_combination h0⟩

/-- Test (Milne, Definition 4.18, for a field: `k^sh = k^sep`): `ℂ` is a strict Henselization
of `ℝ`. Every local `ℝ → H` into a strictly Henselian `H` extends to `ℂ`, since Hensel lifts a
residue square root of `−1`. Two extensions with the same residue map agree. Complex conjugation
shows the residue-map clause cannot be dropped.
Catalogue: nt-def-strict-henselization-of-a-local-ring. -/
theorem isStrictHenselization_real_complex : IsStrictHenselization ℝ ℂ where
  isLocalHom_algebraMap := inferInstance
  strictlyHenselianLocalRing := (StrictlyHenselianLocalRing.field_iff ℂ).2 inferInstance
  exists_lift := by
    intro H _ _ g _
    obtain ⟨c, hc⟩ := StrictlyHenselianLocalRing.exists_mul_self_eq_neg_one H
      (isUnit_two_of_ringHom g two_ne_zero)
    let _ : Algebra ℝ H := g.toAlgebra
    refine ⟨(Complex.lift ⟨c, hc⟩ : ℂ →ₐ[ℝ] H).toRingHom, inferInstance, ?_⟩
    ext r
    simp [RingHom.algebraMap_toAlgebra]
  lift_unique := by
    intro H _ _ h₁ h₂ _ _ hcomp hres
    have hr : ∀ r : ℝ, h₁ (r : ℂ) = h₂ (r : ℂ) := fun r => by
      simpa using RingHom.congr_fun hcomp r
    have h2 : IsUnit (2 : H) := isUnit_two_of_ringHom h₁ two_ne_zero
    have h2k : (2 : ResidueField H) ≠ 0 := by
      have := (residue_ne_zero_iff_isUnit (2 : H)).2 h2
      rwa [map_ofNat] at this
    have hu : h₁ Complex.I * h₁ Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hw : h₂ Complex.I * h₂ Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hwu : IsUnit (h₂ Complex.I) :=
      IsUnit.of_mul_eq_one (-h₂ Complex.I) (by linear_combination -hw)
    have hsum : IsUnit (h₁ Complex.I + h₂ Complex.I) := by
      rw [← residue_ne_zero_iff_isUnit, map_add, hres Complex.I, ← two_mul]
      exact mul_ne_zero h2k ((residue_ne_zero_iff_isUnit _).2 hwu)
    have hI : h₁ Complex.I = h₂ Complex.I := by
      have hprod : (h₁ Complex.I - h₂ Complex.I) * (h₁ Complex.I + h₂ Complex.I) = 0 := by
        linear_combination hu - hw
      exact sub_eq_zero.1 ((hsum.mul_left_eq_zero).1 hprod)
    ext z
    rw [← Complex.re_add_im z]
    simp only [map_add, map_mul, hr, hI]

/-- Degenerate case: a field `K` is its own strict Henselization iff it is separably closed.
Catalogue: nt-def-strict-henselization-of-a-local-ring. -/
theorem IsStrictHenselization.self_iff (K : Type u) [Field K] :
    IsStrictHenselization K K ↔ IsSepClosed K := by
  constructor
  · intro h
    exact (StrictlyHenselianLocalRing.field_iff K).1 h.strictlyHenselianLocalRing
  · intro hK
    exact
      { isLocalHom_algebraMap := inferInstance
        strictlyHenselianLocalRing := (StrictlyHenselianLocalRing.field_iff K).2 hK
        exists_lift := fun _ _ _ g hg => ⟨g, hg, by ext; rfl⟩
        lift_unique := fun _ _ _ h₁ h₂ _ _ hcomp _ => by
          ext x
          exact RingHom.congr_fun hcomp x }

/-- A local ring Henselian at its maximal ideal (Mathlib's `HenselianRing`) is a Henselian local
ring. -/
theorem henselianLocalRing_of_henselianRing (R : Type*) [CommRing R] [IsLocalRing R]
    [h : HenselianRing R (maximalIdeal R)] : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ := h.is_henselian f hf a₀ h₁ (h₂.map _)

/-- For a separably closed field `k`, `k⟦X⟧` is strictly Henselian: it is `X`-adically complete
(so Henselian) and its residue field is `k`. -/
theorem PowerSeries.strictlyHenselianLocalRing (k : Type*) [Field k] [IsSepClosed k] :
    StrictlyHenselianLocalRing (PowerSeries k) := by
  have : HenselianRing (PowerSeries k) (maximalIdeal (PowerSeries k)) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  exact
    { toHenselianLocalRing := henselianLocalRing_of_henselianRing (PowerSeries k)
      isSepClosed_residueField :=
        isSepClosed_of_ringEquiv (PowerSeries.residueFieldOfPowerSeries (k := k)).symm }

/-- Test (Milne, Lectures on étale cohomology, §4: a complete local ring is Henselian):
`ℂ⟦X⟧`, the complete local ring of a smooth complex curve at a point, is a strictly Henselian
local ring. It is not a field (`complexPowerSeries_not_isField`).
Catalogue: nt-def-strictly-henselian-local-ring. -/
instance complexPowerSeries_strictlyHenselian : StrictlyHenselianLocalRing (PowerSeries ℂ) :=
  PowerSeries.strictlyHenselianLocalRing ℂ

/-- `ℂ⟦X⟧` is not a field: `X` is a nonzero nonunit. -/
theorem complexPowerSeries_not_isField : ¬ IsField (PowerSeries ℂ) := by
  intro h
  have hX : (PowerSeries.X : PowerSeries ℂ) ∈ maximalIdeal (PowerSeries ℂ) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hX
  obtain ⟨y, hy⟩ := h.mul_inv_cancel (PowerSeries.X_ne_zero (R := ℂ))
  exact hX (IsUnit.of_mul_eq_one y hy)

