import Canon.RingTheory.FormalGroup.FormalAModule.Twisted
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

noncomputable section

open MvPowerSeries TensorProduct

namespace FormalAModule.TwistedSanity

open FormalAModule FormalGroup

/-- `X_j(γ(t)) = γ_j(t)` for a curve `γ`. -/
theorem subst_X_curve {R : Type*} [CommRing R] {m : ℕ} (γ : Fin m → PowerSeries R)
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (j : Fin m) :
    (X j : MvPowerSeries (Fin m) R).subst γ = γ j :=
  subst_X (hasSubst_of_constantCoeff_zero hγ) j

/-- The step `g ↦ X − (f − X)(g)` of the iteration defining `compInv f`. -/
def step {R : Type*} [CommRing R] {m : ℕ} (f : Fin m → MvPowerSeries (Fin m) R)
    (g : Fin m → MvPowerSeries (Fin m) R) : Fin m → MvPowerSeries (Fin m) R :=
  fun j ↦ X j - (f j - X j).subst g

/-- `compInv X = X`. -/
theorem compInv_X {R : Type*} [CommRing R] {m : ℕ} :
    compInv (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) = fun i ↦ X i := by
  have hstep : step (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) X = X := by
    funext i
    simp only [step, sub_self]
    rw [← coe_substAlgHom HasSubst.X, map_zero, sub_zero]
  funext i
  ext n
  change coeff n ((step _)^[n.degree] X i) = _
  rw [Function.iterate_fixed hstep]

/-- The law with logarithm `f(X) = X` is the additive law `X + Y`. -/
theorem lawOfLog_X {R : Type*} [CommRing R] {m : ℕ} :
    lawOfLog (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) = fun i ↦ X (0, i) + X (1, i) := by
  have h0 : HasSubst (fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have h1 : HasSubst (fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  funext i
  simp only [lawOfLog, compInv_X, subst_X h0, subst_X h1]
  exact subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ by simp) i

/-- For `f = X`, `e^q(γ)` keeps exactly the `t^{qⁱ}` terms of `γ`. -/
theorem typificationOfLog_X {R : Type*} [CommRing R] {m : ℕ} (q : ℕ)
    (γ : Fin m → PowerSeries R) (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    typificationOfLog (fun i ↦ X i) q γ = fun i ↦ PowerSeries.mk fun n ↦
      if q ^ Nat.log q n = n then PowerSeries.coeff n (γ i) else 0 := by
  funext i
  have hy : HasSubst (fun j ↦ PowerSeries.mk fun n ↦
      if q ^ Nat.log q n = n then PowerSeries.coeff n (γ j) else 0) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      change PowerSeries.constantCoeff _ = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      simp
  simp only [typificationOfLog_def, compInv_X, subst_X_curve γ hγ]
  exact subst_X hy i

/-- The swap `σ(x, y) = (y, x)` of `ℤ × ℤ`, an endomorphism of order `2`. -/
abbrev swap : ℤ × ℤ →+* ℤ × ℤ := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom

/-- `swap^k` is the identity for even `k` and the swap for odd `k`. -/
theorem swap_iterate (k : ℕ) (x : ℤ × ℤ) : Prod.swap^[k] x = if Even k then x else x.swap := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    by_cases h : Even k <;> simp [h, Nat.even_add_one]

/-- Values of `r_2(n) = padicValNat 2 n` for `n ≤ 4`. -/
theorem padicValNat_two : padicValNat 2 1 = 0 ∧ padicValNat 2 2 = 1 ∧ padicValNat 2 3 = 0 ∧
    padicValNat 2 4 = 2 := by
  refine ⟨padicValNat_one_right 2, ?_, ?_, ?_⟩
  · simp
  · simp [padicValNat, Nat.maxPowDvdDiv_of_not_dvd (show ¬ 2 ∣ 3 by norm_num)]
  · simpa using padicValNat_base_pow_mul (p := 2) (n := 1) one_lt_two one_ne_zero 2

/-- No power of `2` is `3`. -/
theorem two_pow_ne_three (k : ℕ) : 2 ^ k ≠ 3 := by
  intro h
  rcases k with _ | k
  · norm_num at h
  · rw [pow_succ] at h; omega

/-- For the additive logarithm `f = X`: `{b}(γ)(t) = Σ σ^{r_q(n)}(b) γ_n tⁿ`.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
theorem twistedSMulOfLog_X {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R) (q : ℕ) (b : R)
    (γ : Fin m → PowerSeries R) (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    twistedSMulOfLog (fun i ↦ X i) σ q b γ = fun i ↦ PowerSeries.mk fun n ↦
      (σ ^ padicValNat q n) b * PowerSeries.coeff n (γ i) := by
  funext i
  have hy : HasSubst (fun j ↦ PowerSeries.mk fun n ↦
      (σ ^ padicValNat q n) b * PowerSeries.coeff n (γ j)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      change PowerSeries.constantCoeff _ = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ j, mul_zero]
  simp only [twistedSMulOfLog, compInv_X, subst_X_curve γ hγ]
  exact subst_X hy i

/-- Over `ℤ × ℤ` with `σ` the swap, `q = 2`, `f = X`, `b = (1, 0)`:
`{b}(t + t² + t³ + t⁴) = (1,0)t + (0,1)t² + (1,0)t³ + (1,0)t⁴` (`r_2 = 0, 1, 0, 2`).
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
theorem twistedSMulOfLog_X_swap :
    twistedSMulOfLog (fun i ↦ X i : Fin 1 → MvPowerSeries (Fin 1) (ℤ × ℤ)) swap 2 (1, 0)
      (fun _ ↦ PowerSeries.X ^ 1 + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + PowerSeries.X ^ 4) =
    fun _ ↦ PowerSeries.C (1, 0) * PowerSeries.X ^ 1 + PowerSeries.C (0, 1) * PowerSeries.X ^ 2 +
      PowerSeries.C (1, 0) * PowerSeries.X ^ 3 + PowerSeries.C (1, 0) * PowerSeries.X ^ 4 := by
  rw [twistedSMulOfLog_X _ _ _ _ fun _ ↦ by simp]
  obtain ⟨h1, h2, h3, h4⟩ := padicValNat_two
  have hs := swap_iterate
  have he := @Nat.even_iff
  funext i
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, *]
  · simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega]

/-- `{1} = id` for the additive logarithm.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
theorem twistedSMulOfLog_X_one {R : Type*} [CommRing R] {m : ℕ} (σ : R →+* R) (q : ℕ)
    (γ : Fin m → PowerSeries R) (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    twistedSMulOfLog (fun i ↦ X i) σ q 1 γ = γ := by
  rw [twistedSMulOfLog_X σ q 1 γ hγ]
  funext i
  ext n
  simp

variable {A K B B' : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [Algebra A B]
  [CommRing B'] {m : ℕ}

/-- `γ_C` has no constant term. -/
theorem constantCoeff_universalCurveC {R : Type*} [CommRing R] (j : Fin m) :
    PowerSeries.constantCoeff (universalCurveC R m j) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [universalCurveC]

/-- `γ_C` over `B[C]` maps to `γ_C` over `(B ⊗_A K)[C]`. -/
theorem map_universalCurveC (i : Fin m) :
    PowerSeries.map (MvPolynomial.map (Algebra.TensorProduct.includeLeftRingHom :
      B →+* B ⊗[A] K)) (universalCurveC B m i) = universalCurveC (B ⊗[A] K) m i := by
  ext n
  simp only [universalCurveC, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-- The classifying map `φ_γ` takes the universal curve `γ_C` to `γ` (`φ_γ*(γ_C) = γ`).
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
theorem classifying_universalCurveC (ψ : B →+* B') (γ : Fin m → PowerSeries B')
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (i : Fin m) :
    PowerSeries.map (curveClassifyingMap ψ γ) (universalCurveC B m i) = γ i := by
  ext n
  simp only [universalCurveC, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs with h
  · simp [curveClassifyingMap]
  · obtain rfl : n = 0 := by omega
    rw [map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ i]

/-- The pullback is the unique one when `B → B ⊗_A K` is injective. -/
theorem twistedPullback_eq
    (hinj : Function.Injective (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K))
    {ψ : B →+* B'} {γ δ : Fin m → PowerSeries B'}
    {u : Fin m → PowerSeries (MvPolynomial (ℕ+ × Fin m) (B ⊗[A] K))}
    (h : IsTwistedPullback ψ γ u δ) : twistedPullback ψ γ u = δ := by
  obtain ⟨w', h1', h2'⟩ := Classical.epsilon_spec (p := IsTwistedPullback ψ γ u) ⟨δ, h⟩
  obtain ⟨w, h1, h2⟩ := h
  funext i
  have hw : w' i = w i := PowerSeries.map_injective _ (MvPolynomial.map_injective _ hinj)
    ((h1' i).trans (h1 i).symm)
  unfold twistedPullback
  rw [← h2' i, hw, h2 i]

/-- The pullback of the universal curve `γ_C` along the classifying map of `γ` is `γ`.
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
theorem twistedPullback_universalCurveC
    (hinj : Function.Injective (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K))
    (ψ : B →+* B') (γ : Fin m → PowerSeries B') (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    twistedPullback ψ γ (universalCurveC (B ⊗[A] K) m) = γ :=
  twistedPullback_eq hinj
    ⟨universalCurveC B m, map_universalCurveC, classifying_universalCurveC ψ γ hγ⟩

/-- The logarithm `X` over `(B ⊗_A K)[C]`. -/
theorem logC_of_log_eq_X {D : TwistedLubinTate.Data A K} [Module.IsTorsionFree A B]
    (T : TwistedMatrixLog D B m) (hT : T.log = fun i ↦ X i) : T.logC = fun i ↦ X i := by
  funext j
  simp [TwistedMatrixLog.logC, hT]

/-- `{1}_F γ = γ` for a law of (25.10.3) with logarithm `X` (`B → B ⊗_A K` injective).
Catalogue: ht-con-the-operators-b-f-on-f-giving-a-functorial-a-module-structur. -/
theorem smulCurve_one_of_log_eq_X {D : TwistedLubinTate.Data A K} [Module.IsTorsionFree A B]
    (T : TwistedMatrixLog D B m) (hT : T.log = fun i ↦ X i)
    (hinj : Function.Injective (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K))
    (ψ : B →+* B') (γ : Fin m → PowerSeries B') (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    T.smulCurve ψ 1 γ = γ := by
  rw [TwistedMatrixLog.smulCurve, logC_of_log_eq_X T hT, ← Algebra.TensorProduct.one_def,
    map_one, twistedSMulOfLog_X_one _ _ _ constantCoeff_universalCurveC,
    twistedPullback_universalCurveC hinj ψ γ hγ]

/-- With logarithm `X`, a curve supported in degrees `qⁱ` is q-typical.
Catalogue: ht-def-p-typical-curve. -/
theorem mem_qTypicalCurves_of_log_eq_X {D : TwistedLubinTate.Data A K} [Module.IsTorsionFree A B]
    (T : TwistedMatrixLog D B m) (hT : T.log = fun i ↦ X i) (ψ : B →+* B')
    (γ : Fin m → PowerSeries B') (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0)
    (hsupp : ∀ i n, D.q ^ Nat.log D.q n ≠ n → PowerSeries.coeff n (γ i) = 0) :
    γ ∈ T.qTypicalCurves ψ := by
  change IsTwistedPullback ψ γ _ γ
  rw [logC_of_log_eq_X T hT, typificationOfLog_X _ _ constantCoeff_universalCurveC]
  refine ⟨typificationOfLog (fun i ↦ X i) D.q (universalCurveC B m), fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [typificationOfLog_X _ _ constantCoeff_universalCurveC]
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs
    · rw [← PowerSeries.coeff_map, map_universalCurveC]
    · simp
  · rw [typificationOfLog_X _ _ constantCoeff_universalCurveC]
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [← PowerSeries.coeff_map, classifying_universalCurveC ψ γ hγ]
    · rw [map_zero, hsupp i n h]

/-- Non-instance: for `q = 2` and logarithm `X`, the curve `t³` is not q-typical.
Catalogue: ht-def-p-typical-curve. -/
theorem not_mem_qTypicalCurves_X_pow_three {D : TwistedLubinTate.Data A K} (hq : D.q = 2)
    [Module.IsTorsionFree A B] (T : TwistedMatrixLog D B 1) (hT : T.log = fun i ↦ X i)
    (hinj : Function.Injective (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K))
    [Nontrivial B'] (ψ : B →+* B') :
    (fun _ ↦ PowerSeries.X ^ 3 : Fin 1 → PowerSeries B') ∉ T.qTypicalCurves ψ := by
  intro hmem
  obtain ⟨w, h1, h2⟩ := hmem
  rw [logC_of_log_eq_X T hT, hq, typificationOfLog_X _ _ constantCoeff_universalCurveC] at h1
  have h3 : PowerSeries.coeff 3 (w 0) = 0 := by
    apply MvPolynomial.map_injective _ hinj
    have := congrArg (PowerSeries.coeff 3) (h1 0)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, if_neg (two_pow_ne_three _)] at this
    rw [this, map_zero]
  have := congrArg (PowerSeries.coeff 3) (h2 0)
  rw [PowerSeries.coeff_map, h3, map_zero, PowerSeries.coeff_X_pow_self] at this
  exact zero_ne_one this

/-- For the additive logarithm `f = X`: `f^σ_{q,π}(γ)(t) = Σ σ^{r_q(n)}(π) γ_{qn} tⁿ`.
Catalogue: ht-def-twisted-frobenius-operator-f-q-on-q-typical-curves-of-a-twis. -/
theorem twistedFrobeniusOfLog_X {R : Type*} [CommRing R] (σ : R →+* R) (q : ℕ) (π : R)
    (γ : Fin m → PowerSeries R) (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    twistedFrobeniusOfLog (fun i ↦ X i) σ q π γ = fun i ↦ PowerSeries.mk fun n ↦
      (σ ^ padicValNat q n) π * PowerSeries.coeff (q * n) (γ i) := by
  funext i
  have hy : HasSubst (fun j ↦ PowerSeries.mk fun n ↦
      (σ ^ padicValNat q n) π * PowerSeries.coeff (q * n) (γ j)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      change PowerSeries.constantCoeff _ = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ j, mul_zero]
  simp only [twistedFrobeniusOfLog, compInv_X, subst_X_curve γ hγ]
  exact subst_X hy i

/-- Over `ℤ × ℤ` with `σ` the swap, `q = 2`, `f = X`, `π = (1, 0)`:
`f^σ_{2,π}(t² + t⁴) = (1,0)t + (0,1)t²` (the `t²` term is twisted once, `r_2(2) = 1`).
Catalogue: ht-def-twisted-frobenius-operator-f-q-on-q-typical-curves-of-a-twis. -/
theorem twistedFrobeniusOfLog_X_swap :
    twistedFrobeniusOfLog (fun i ↦ X i : Fin 1 → MvPowerSeries (Fin 1) (ℤ × ℤ)) swap 2 (1, 0)
      (fun _ ↦ PowerSeries.X ^ 2 + PowerSeries.X ^ 4) =
    fun _ ↦ PowerSeries.C (1, 0) * PowerSeries.X ^ 1 +
      PowerSeries.C (0, 1) * PowerSeries.X ^ 2 := by
  rw [twistedFrobeniusOfLog_X _ _ _ _ fun _ ↦ by simp]
  obtain ⟨h1, h2, -, -⟩ := padicValNat_two
  have hs := swap_iterate
  have he := @Nat.even_iff
  funext i
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n <;> simp [PowerSeries.coeff_X_pow, *]
  · simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show 2 * n ≠ 2 by omega, show 2 * n ≠ 4 by omega]

/-- `f^σ_{q,π} V_q = {π}` for the additive logarithm: if `δ_{qn} = γ_n` (`δ = V_q γ`), then
`f^σ_{q,π}(δ) = {π}(γ)`.
Catalogue: ht-def-twisted-frobenius-operator-f-q-on-q-typical-curves-of-a-twis. -/
theorem twistedFrobeniusOfLog_X_verschiebung {R : Type*} [CommRing R] (σ : R →+* R) (q : ℕ)
    (π : R) (γ δ : Fin m → PowerSeries R) (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0)
    (hδ : ∀ j, PowerSeries.constantCoeff (δ j) = 0)
    (h : ∀ i n, PowerSeries.coeff (q * n) (δ i) = PowerSeries.coeff n (γ i)) :
    twistedFrobeniusOfLog (fun i ↦ X i) σ q π δ = twistedSMulOfLog (fun i ↦ X i) σ q π γ := by
  rw [twistedFrobeniusOfLog_X σ q π δ hδ, twistedSMulOfLog_X σ q π γ hγ]
  funext i
  ext n
  simp only [PowerSeries.coeff_mk, h]

/-- `σ̄(a S) = σ(a) S^q`: `σ̄` is `σ` on coefficients and raises every `S` to the `q`-th power.
Catalogue: ht-con-universal-twisted-formal-a-module-f-m-s-x-y. -/
theorem sigmaBar_C_mul_X {L : Type*} [CommRing L] (m : ℕ) (σ : L →+* L) (q : ℕ) (a : L)
    (s : SIdx m) : sigmaBar m σ q (MvPolynomial.C a * MvPolynomial.X s) =
      MvPolynomial.C (σ a) * MvPolynomial.X s ^ q := by
  simp [sigmaBar, MvPolynomial.expand_X]

/-- Agreement: for `σ = id`, `F_m^{S,σ̄}` is the untwisted universal law `F^S` of (25.4.9).
Catalogue: ht-con-universal-twisted-formal-a-module-f-m-s-x-y. -/
theorem lawSTwisted_id (A K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ}
    (hq : 2 ≤ q) (m : ℕ) : lawSTwisted A K π hq m (RingHom.id K) = lawS A K π hq m := by
  have h : sigmaBar m (RingHom.id K) q = (MvPolynomial.expand q).toRingHom := by
    ext <;> simp [sigmaBar]
  unfold lawSTwisted logSSharpTwisted logSharpTwisted
  rw [h]
  rfl

/-- Fermat, `a ≡ a^p mod p` in `ℤ`. -/
theorem fermat_int (p : ℕ) (hp : p.Prime) (a : ℤ) : ∃ b : ℤ, a - a ^ p = p * b := by
  have := Fact.mk hp
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a - a ^ p) p).mp
    (by push_cast; rw [ZMod.pow_card, sub_self])

/-- The data `ℤ ⊂ ℚ`, `π = q = p`, `σ = id`. -/
def dataIntRat (p : ℕ) (hp : p.Prime) : TwistedLubinTate.Data ℤ ℚ where
  injective := fun x y h ↦ by simpa using h
  π := p
  isUnit_π := by simpa [isUnit_iff_ne_zero] using hp.ne_zero
  σ := RingHom.id ℚ
  p := p
  q := p
  p_prime := hp
  exists_q_eq := ⟨1, one_pos, (pow_one p).symm⟩
  frobenius := fun a ↦ by
    obtain ⟨b, hb⟩ := fermat_int p hp a
    exact ⟨b, by simp only [RingHom.id_apply, algebraMap_int_eq, eq_intCast]; exact_mod_cast hb⟩
  p_mem := Ideal.mem_span_singleton_self _

/-- The additive datum of (25.10.3) over `B = ℤ`: `σ_B = id`, `b_i = 0`, `f = X`. -/
def additiveLog (p : ℕ) (hp : p.Prime) : TwistedMatrixLog (dataIntRat p hp) ℤ 1 where
  σB := RingHom.id _
  σB_tmul _ := rfl
  σB_frobenius b := by
    obtain ⟨c, hc⟩ := fermat_int p hp b
    refine ⟨c, ?_⟩
    rw [RingHom.id_apply, Algebra.TensorProduct.tmul_pow, one_pow, ← TensorProduct.sub_tmul,
      smul_eq_mul]
    exact congrArg (· ⊗ₜ[ℤ] (1 : ℚ)) hc
  b _ := 0
  log i := X i
  log_linear i n _ := coeff_X n i
  funEq i n := ⟨if n = Finsupp.single i 1 then 1 else 0, by
    simp only [Matrix.zero_apply, TensorProduct.zero_tmul, mul_zero, zero_mul,
      Finset.sum_const_zero, sub_zero, coeff_X]
    split_ifs
    · exact Algebra.TensorProduct.one_def
    · exact (TensorProduct.zero_tmul _ _).symm⟩

/-- Instance: over `ℤ ⊂ ℚ`, the additive law `X + Y` over `ℤ` is a twisted formal `ℤ`-module
(type (i), `f = X`, `b_i = 0`).
Catalogue: ht-def-twisted-formal-a-module. -/
theorem exists_twistedFormalAModule_additive (p : ℕ) (hp : p.Prime) :
    ∃ M : TwistedFormalAModule (dataIntRat p hp) ℤ 1, M.law = MvFormalGroup.additive ℤ 1 :=
  ⟨{ B := ℤ
     T := additiveLog p hp
     φ := AlgHom.id ℤ ℤ
     law := MvFormalGroup.additive ℤ 1
     law_eq := ⟨fun i ↦ X (0, i) + X (1, i), fun i ↦ by
        change _ = lawOfLog (fun i ↦ X i) i
        simp only [lawOfLog_X, map_add, MvPowerSeries.map_X], fun i ↦ by
        simp only [map_add, MvPowerSeries.map_X]; rfl⟩ }, rfl⟩

/-- The law of a twisted formal `A`-module is `φ_* F`: if `f = X` (and `B → B ⊗_A K` is
injective) it is the additive law over `B'`.
Catalogue: ht-def-twisted-formal-a-module. -/
theorem TwistedFormalAModule.law_eq_additive {D : TwistedLubinTate.Data A K} {B'' : Type*}
    [CommRing B''] [Algebra A B''] (M : TwistedFormalAModule D B'' m)
    (hT : M.T.log = fun i ↦ X i)
    (hinj : Function.Injective (Algebra.TensorProduct.includeLeftRingHom : M.B →+* M.B ⊗[A] K)) :
    M.law = MvFormalGroup.additive B'' m := by
  obtain ⟨w, h1, h2⟩ := M.law_eq
  have hw : ∀ i, w i = X (0, i) + X (1, i) := fun i ↦ by
    ext n
    apply hinj
    have := congrArg (coeff n) (h1 i)
    rw [TwistedMatrixLog.law, hT, lawOfLog_X, coeff_map] at this
    rw [this, ← coeff_map]
    simp only [map_add, MvPowerSeries.map_X]
  refine MvFormalGroup.ext (funext fun i ↦ ?_)
  rw [← h2 i, hw i]
  simp only [map_add, MvPowerSeries.map_X]
  rfl

section Gaussian

open ComplexConjugate

/-- `ℤ[i]` as a subring of `ℂ`. -/
abbrev gaussianAlgebra : Algebra GaussianInt ℂ := GaussianInt.toComplex.toAlgebra

attribute [local instance] gaussianAlgebra

/-- `conj a ≡ a³ mod 3` in `ℤ[i]` (`3` is inert, conjugation is the Frobenius). -/
theorem star_sub_pow_three (a : GaussianInt) : ∃ b : GaussianInt, star a - a ^ 3 = 3 * b := by
  obtain ⟨c, hc⟩ := fermat_int 3 Nat.prime_three a.re
  obtain ⟨d, hd⟩ := fermat_int 3 Nat.prime_three a.im
  refine ⟨⟨c + a.re * a.im ^ 2, -d - a.re ^ 2 * a.im⟩, ?_⟩
  push_cast at hc hd
  ext
  · simp [pow_succ]
    linear_combination hc
  · simp [pow_succ]
    linear_combination -hd

/-- `conj a ≡ a³ mod 3` for `a ∈ ℤ[i] ⊂ ℂ`. -/
theorem conj_sub_pow_three (a : GaussianInt) :
    ∃ b : GaussianInt, conj (a : ℂ) - (a : ℂ) ^ 3 = ((3 * b : GaussianInt) : ℂ) := by
  obtain ⟨b, hb⟩ := star_sub_pow_three a
  exact ⟨b, by rw [← GaussianInt.toComplex_star, ← map_pow, ← map_sub, hb]⟩

/-- The data of (25.9.1) over `ℤ[i] ⊂ ℂ`: `π = p = q = 3`, `σ` complex conjugation. -/
def gaussianData : TwistedLubinTate.Data GaussianInt ℂ where
  injective := GaussianInt.toComplex_injective
  π := 3
  isUnit_π := by
    rw [isUnit_iff_ne_zero, map_ofNat]
    norm_num
  σ := starRingEnd ℂ
  p := 3
  q := 3
  p_prime := Nat.prime_three
  exists_q_eq := ⟨1, one_pos, (pow_one 3).symm⟩
  frobenius a := conj_sub_pow_three a
  p_mem := by
    rw [Nat.cast_ofNat]
    exact Ideal.mem_span_singleton_self _

/-- Data with `σ(π) ≠ π`: over `ℤ[i] ⊂ ℂ` with `σ` complex conjugation and `p = q = 3`, the element
`π = 3i` has `σ(π) = -π`. -/
theorem exists_data_conj_π_eq_neg :
    ∃ D : TwistedLubinTate.Data GaussianInt ℂ, D.q = 3 ∧
      algebraMap GaussianInt ℂ D.π = 3 * Complex.I ∧
        D.σ (algebraMap GaussianInt ℂ D.π) = -algebraMap GaussianInt ℂ D.π := by
  have hI : algebraMap GaussianInt ℂ ⟨0, 3⟩ = 3 * Complex.I := by
    change GaussianInt.toComplex ⟨0, 3⟩ = _
    simp [GaussianInt.toComplex_def]
  have hσ : conj (algebraMap GaussianInt ℂ ⟨0, 3⟩) = -algebraMap GaussianInt ℂ ⟨0, 3⟩ := by
    rw [hI, map_mul, Complex.conj_I, map_ofNat, mul_neg]
  refine ⟨{ injective := GaussianInt.toComplex_injective
            π := ⟨0, 3⟩
            isUnit_π := by
              rw [hI, isUnit_iff_ne_zero]
              exact mul_ne_zero (by norm_num) Complex.I_ne_zero
            σ := starRingEnd ℂ
            p := 3
            q := 3
            p_prime := Nat.prime_three
            exists_q_eq := ⟨1, one_pos, (pow_one 3).symm⟩
            frobenius := fun a ↦ ?_
            p_mem := Ideal.mem_span_singleton.2 ⟨⟨0, -1⟩, by ext <;> simp⟩
            exists_σ_π_eq := ⟨-1, by rw [hσ, Units.val_neg, Units.val_one, neg_one_mul, map_neg]⟩ },
    rfl, hI, hσ⟩
  obtain ⟨b, hb⟩ := conj_sub_pow_three a
  exact ⟨⟨0, -1⟩ * b, hb.trans (congrArg _ (by rw [← mul_assoc]; congr 1))⟩

/-- `σ_B` on `ℤ[i] ⊗_{ℤ[i]} ℂ ≅ ℂ`, complex conjugation. -/
def sigmaGaussian : GaussianInt ⊗[GaussianInt] ℂ →+* GaussianInt ⊗[GaussianInt] ℂ :=
  (Algebra.TensorProduct.lid GaussianInt ℂ).symm.toRingHom.comp
    ((starRingEnd ℂ).comp (Algebra.TensorProduct.lid GaussianInt ℂ).toRingHom)

/-- The datum of (25.10.3) over `B = ℤ[i]`: `σ_B = conj`, `b_i = 0`, `f = X`. -/
def gaussianLog : TwistedMatrixLog gaussianData GaussianInt 1 where
  σB := sigmaGaussian
  σB_tmul x := by
    simp [sigmaGaussian, gaussianData]
  σB_frobenius b := by
    obtain ⟨c, hc⟩ := conj_sub_pow_three b
    refine ⟨c, (Algebra.TensorProduct.lid GaussianInt ℂ).injective ?_⟩
    simp [sigmaGaussian, gaussianData, Algebra.smul_def] at hc ⊢
    exact hc
  b _ := 0
  log i := X i
  log_linear i n _ := coeff_X n i
  funEq i n := ⟨if n = Finsupp.single i 1 then 1 else 0, by
    simp only [Matrix.zero_apply, TensorProduct.zero_tmul, mul_zero, zero_mul,
      Finset.sum_const_zero, sub_zero, coeff_X]
    split_ifs
    · exact Algebra.TensorProduct.one_def
    · exact (TensorProduct.zero_tmul _ _).symm⟩

/-- The twist of `gaussianLog` is non-trivial: `σ_B(1 ⊗ i) = 1 ⊗ (-i) ≠ 1 ⊗ i`.
Catalogue: ht-def-twisted-formal-a-module. -/
theorem gaussianLog_σB_ne_id : gaussianLog.σB ≠ RingHom.id _ := by
  intro h
  have h1 := gaussianLog.σB_tmul Complex.I
  rw [h, RingHom.id_apply] at h1
  have := congrArg (Algebra.TensorProduct.lid GaussianInt ℂ) h1
  simp [gaussianData, Complex.ext_iff] at this
  norm_num at this

/-- Instance: a twisted formal `ℤ[i]`-module over `ℤ[i]` with twist `σ` = complex conjugation
(`π = q = 3`): type (i) of (25.10.7) for the datum `σ_B = conj`, `b_i = 0`, `f = X`, whose law
is `X + Y` and whose operators are `{a}γ = Σ σ^{r_3(n)}(a) γ_n tⁿ`.
Catalogue: ht-def-twisted-formal-a-module. -/
def twistedGaussian : TwistedFormalAModule gaussianData GaussianInt 1 where
  B := GaussianInt
  T := gaussianLog
  φ := AlgHom.id GaussianInt GaussianInt
  law := MvFormalGroup.additive GaussianInt 1
  law_eq := ⟨fun i ↦ X (0, i) + X (1, i), fun i ↦ by
      change _ = lawOfLog (fun i ↦ X i) i
      simp only [lawOfLog_X, map_add, MvPowerSeries.map_X], fun i ↦ by
      simp only [map_add, MvPowerSeries.map_X]; rfl⟩

end Gaussian

end FormalAModule.TwistedSanity
