import Canon.Published3.QuantumSl2.FormalRMatrix
import Canon.Published3.QuantumSl2.QuasiRMatrix
import Canon.Lemmas.Hadic.Truncation.Tensor
import Canon.Lemmas.QuantumSl2.UhRibbon.Central
import Canon.Lemmas.QuantumSl2.TensorPowerFirstOrder
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Sl2

/-!
# Tests of the factors of the universal R-matrix of `U_h(sl₂)`

* The truncated tensor square is the tensor square of the truncated algebra. Modulo `h` the
  generators form an `sl₂`-triple, and modulo `h ^ 0` nothing is left.
* The Cartan factor starts with `1 + (h / 4) H_i H_j`, and conjugation by it multiplies `E_i` by
  `K_j`. On two weight modules it is `Published3.QuantumSl2.cartanFactor`.
* The first terms of `Θ`, its value at an element of square zero, and the universal R-matrix as the
  product of the two factors.
-/

namespace Published3.QuantumSl2

open PowerSeries _root_.QuantumSl2 TensorProduct Hadic StructureMaps

/-! ### Truncated tensor powers -/

/-- An algebra map to an algebra killed by `h ^ N` factors through the truncation. -/
theorem exists_truncation_lift {A B : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] [Ring B] [Algebra ℚ⟦X⟧ B]
    {N : ℕ} (hB : ∀ b : B, (X ^ N : ℚ⟦X⟧) • b = 0) (φ : A →ₐ[ℚ⟦X⟧] B) :
    ∃ ψ : Truncation ℚ A N →ₐ[ℚ⟦X⟧] B, ∀ a, ψ (Truncation.mk ℚ A N a) = φ a :=
  ⟨Ideal.Quotient.liftₐ (powIdeal ℚ A N) φ fun a ha => by
      obtain ⟨y, rfl⟩ := (mem_powIdeal ℚ A).1 ha
      rw [map_smul, hB], fun a => rfl⟩

/-- Maps of `U_h(sl₂)` with commuting images define a map of the completed tensor power. -/
theorem exists_tensorPower_hom {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B] {n : ℕ} (f : Fin n → Uh →ₐ[ℚ⟦X⟧] B)
    (hf : ∀ i j, i ≠ j → ∀ x y, Commute (f i x) (f j y)) :
    ∃ φ : TensorPower n →ₐ[ℚ⟦X⟧] B, ∀ i g, φ (gen i g) = f i (gen 0 g) :=
  ⟨TensorPower.lift (fun x => f x.1 (gen 0 x.2)) (evalSeries_relations_eq_zero _
    (fun i => by
      change f i (gen 0 .H) * f i (gen 0 .E) = f i (gen 0 .E) * f i (gen 0 .H) + 2 * f i (gen 0 .E)
      rw [← map_mul, gen_H_mul_gen_E, map_add, map_mul, map_mul, map_ofNat])
    (fun i => by
      change f i (gen 0 .H) * f i (gen 0 .F) = f i (gen 0 .F) * f i (gen 0 .H) - 2 * f i (gen 0 .F)
      rw [← map_mul, gen_H_mul_gen_F, map_sub, map_mul, map_mul, map_ofNat])
    (fun i => by
      change f i (gen 0 .E) * f i (gen 0 .F) = f i (gen 0 .F) * f i (gen 0 .E) +
        cartanScale • CartanSeries.sinhQuot (f i (gen 0 .H))
      rw [← map_mul, gen_E_mul_gen_F, map_add, map_mul, map_smul, CartanSeries.map_sinhQuot])
    fun i j hij _ _ => hf i j hij _ _), fun i g => TensorPower.lift_gen _ _ i g⟩

/-- What commutes with the images of the generators commutes with the whole image. -/
theorem commute_of_commute_gen_hom {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : ℚ⟦X⟧)}) B] (f : Uh →ₐ[ℚ⟦X⟧] B) {z : B}
    (h : ∀ g, Commute z (f (gen 0 g))) (x : Uh) : Commute z (f x) := by
  have := UhRibbon.intertwine ((Algebra.lmul ℚ⟦X⟧ B).comp f) ((Algebra.lmul ℚ⟦X⟧ B).comp f)
    (LinearMap.mulLeft ℚ⟦X⟧ z) (fun i g m => by
      rw [Subsingleton.elim i 0]
      change z * (f (gen 0 g) * m) = f (gen 0 g) * (z * m)
      rw [← mul_assoc, (h g).eq, mul_assoc]) x 1
  change z * (f x * 1) = f x * (z * 1) at this
  rwa [mul_one, mul_one] at this

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries LieRing.ofAssociativeRing

/-- Characterisation. The tensor square of `U_h(sl₂)` modulo `h ^ N` is the tensor product of two
copies of `U_h(sl₂) / h ^ N` over `ℚ⟦h⟧ / h ^ N`. -/
theorem truncatedTensorPower_two (N : ℕ) : Nonempty (TruncatedTensorPower 2 N ≃ₐ[ℚ⟦X⟧]
    TruncatedTensorPower 1 N ⊗[TruncatedSeries ℚ N] TruncatedTensorPower 1 N) := by
  obtain ⟨φ, hφ⟩ := exists_tensorPower_hom
    ![(Algebra.TensorProduct.includeLeft.comp (Truncation.mk ℚ Uh N) : Uh →ₐ[ℚ⟦X⟧]
        TruncatedTensorPower 1 N ⊗[TruncatedSeries ℚ N] TruncatedTensorPower 1 N),
      (Algebra.TensorProduct.includeRight.restrictScalars ℚ⟦X⟧).comp (Truncation.mk ℚ Uh N)]
    (by
      have h : ∀ a b : TruncatedTensorPower 1 N,
          Commute (a ⊗ₜ[TruncatedSeries ℚ N] (1 : TruncatedTensorPower 1 N)) (1 ⊗ₜ b) := by
        intro a b
        rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
      intro i j hij x y
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h _ _
      · exact (h _ _).symm
      · exact absurd rfl hij)
  obtain ⟨φ', hφ'⟩ := exists_truncation_lift (N := N)
    (fun b => pow_smul_eq_zero_of_isScalarTower ℚ N b) φ
  have hs : ∀ i : Fin 2, ∃ ψ : TruncatedTensorPower 1 N →ₐ[TruncatedSeries ℚ N]
      TruncatedTensorPower 2 N, ∀ a, ψ (Truncation.mk ℚ Uh N a) =
        Truncation.mk ℚ (TensorPower 2) N (UhRibbon.factorHom i a) := fun i => by
    obtain ⟨ψ, hψ⟩ := exists_truncation_lift (N := N) (Truncation.pow_smul ℚ (TensorPower 2) N)
      ((Truncation.mk ℚ (TensorPower 2) N).comp (UhRibbon.factorHom i))
    refine ⟨{ ψ with commutes' := fun c => ?_ }, hψ⟩
    obtain ⟨c, rfl⟩ := algebraMap_truncatedSeries_surjective ℚ N c
    change ψ (algebraMap _ _ (algebraMap ℚ⟦X⟧ _ c)) = _
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  choose s hs using hs
  have hc : ∀ x y, Commute (s 0 x) (s 1 y) := fun x y => by
    obtain ⟨a, rfl⟩ := Truncation.mk_surjective ℚ Uh N x
    obtain ⟨b, rfl⟩ := Truncation.mk_surjective ℚ Uh N y
    rw [hs, hs]
    refine Commute.map (commute_of_commute_gen_hom _ (fun g => ?_) b) _
    refine (commute_of_commute_gen_hom _ (fun g' => ?_) a).symm
    rw [UhRibbon.factorHom_gen, UhRibbon.factorHom_gen]
    exact commute_gen (by decide) _ _
  let ψ := (Algebra.TensorProduct.lift (s 0) (s 1) hc).restrictScalars ℚ⟦X⟧
  refine ⟨AlgEquiv.ofAlgHom φ' ψ (AlgHom.ext fun z => ?_) (AlgHom.ext fun t => ?_)⟩
  · induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      obtain ⟨a, rfl⟩ := Truncation.mk_surjective ℚ Uh N x
      obtain ⟨b, rfl⟩ := Truncation.mk_surjective ℚ Uh N y
      have h0 : φ.comp (UhRibbon.factorHom 0) =
          Algebra.TensorProduct.includeLeft.comp (Truncation.mk ℚ Uh N) :=
        TensorPower.hom_ext fun i g => by
          rw [Subsingleton.elim i 0, AlgHom.comp_apply, UhRibbon.factorHom_gen, hφ]
          rfl
      have h1 : φ.comp (UhRibbon.factorHom 1) =
          (Algebra.TensorProduct.includeRight.restrictScalars ℚ⟦X⟧).comp (Truncation.mk ℚ Uh N) :=
        TensorPower.hom_ext fun i g => by
          rw [Subsingleton.elim i 0, AlgHom.comp_apply, UhRibbon.factorHom_gen, hφ]
          rfl
      change φ' (s 0 (Truncation.mk ℚ Uh N a) * s 1 (Truncation.mk ℚ Uh N b)) = _
      rw [hs, hs, map_mul, hφ', hφ', ← AlgHom.comp_apply, ← AlgHom.comp_apply, h0, h1]
      change (_ ⊗ₜ 1) * (1 ⊗ₜ _) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
  · obtain ⟨u, rfl⟩ := Truncation.mk_surjective ℚ (TensorPower 2) N t
    have h : ψ.comp φ = Truncation.mk ℚ (TensorPower 2) N := TensorPower.hom_ext fun i g => by
      rw [AlgHom.comp_apply, hφ]
      fin_cases i
      · change s 0 (Truncation.mk ℚ Uh N (gen 0 g)) * s 1 1 = _
        rw [hs, map_one, mul_one, UhRibbon.factorHom_gen]
        rfl
      · change s 0 1 * s 1 (Truncation.mk ℚ Uh N (gen 0 g)) = _
        rw [hs, map_one, one_mul, UhRibbon.factorHom_gen]
        rfl
    change ψ (φ' _) = _
    rw [hφ', ← AlgHom.comp_apply, h]
    rfl

/-- Value. Modulo `h ^ 0` the tensor power is zero. -/
theorem truncatedTensorPower_zero (n : ℕ) : Subsingleton (TruncatedTensorPower n 0) :=
  ⟨fun a b => by
    have h := fun c : TruncatedTensorPower n 0 => Truncation.pow_smul ℚ (TensorPower n) 0 c
    simp only [pow_zero, one_smul] at h
    rw [h a, h b]⟩

/-- Value. Modulo `h` the generators of `U_h(sl₂)` form an `sl₂`-triple. -/
theorem isSl2Triple_truncatedTensorPower_one :
    IsSl2Triple (Truncation.mk ℚ Uh 1 (gen 0 .H)) (Truncation.mk ℚ Uh 1 (gen 0 .E))
      (Truncation.mk ℚ Uh 1 (gen 0 .F)) where
  h_ne_zero h := by
    obtain ⟨y, hy⟩ := (Truncation.mk_eq_zero_iff ℚ).1 h
    have := congrArg (UhTensorPowerRep.tensorRepModH 1) hy
    rw [UhTensorPowerRep.tensorRepModH_smul, UhTensorPowerRep.tensorRepModH_gen] at this
    have := congrFun (congrFun this 0) 0
    simp [UhTensorPowerRep.genMatrix, UhTwoDimRep.genMatrix] at this
  lie_e_f := by
    have h1 : ∃ c : ℚ⟦X⟧, cartanScale = 1 + X * c := by
      have : X ∣ cartanScale - 1 := by
        rw [X_dvd_iff, map_sub, map_one, cartanScale, constantCoeff_inv,
          ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
        norm_num [vDiff]
      obtain ⟨c, hc⟩ := this
      exact ⟨c, by rw [← hc]; ring⟩
    obtain ⟨c, hc⟩ := h1
    have h2 : ∃ y : Uh, CartanSeries.sinhQuot (gen 0 .H : Uh) = gen 0 .H + (X : ℚ⟦X⟧) • y := by
      rw [CartanSeries.sinhQuot, hsum_succ]
      norm_num
    obtain ⟨y, hy⟩ := h2
    have hX : ∀ y : Uh, Truncation.mk ℚ Uh 1 ((X : ℚ⟦X⟧) • y) = 0 := fun y =>
      (Truncation.mk_eq_zero_iff ℚ).2 ⟨y, by rw [pow_one]⟩
    rw [Ring.lie_def, ← map_mul, ← map_mul, gen_E_mul_gen_F, map_add, add_sub_cancel_left, hc, hy,
      add_smul, one_smul, mul_smul, map_add, map_add, hX, hX, add_zero, add_zero]
  lie_h_e_nsmul := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, gen_H_mul_gen_E, map_add, add_sub_cancel_left, two_mul,
      map_add, two_nsmul]
  lie_h_f_nsmul := by
    rw [Ring.lie_def, ← map_mul, ← map_mul, gen_H_mul_gen_F, map_sub, sub_sub_cancel_left, two_mul,
      map_add, two_nsmul]

/-! ### The Cartan factor -/

/-- Property. Moving `E_i` past the Cartan factor gives a factor `K_j`. -/
theorem formalCartanFactor_mul_E {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    formalCartanFactor i j * gen i .E = gen i .E * formalCartanFactor i j * K j := by
  have h := UhRibbon.expHH_mul_E hij (1 / 4)
  rw [← UhRibbon.mk_cartanWord, show (2 * (1 / 4) : ℚ) = 1 / 2 by norm_num, ← K_eq_expElt] at h
  exact h

/-- Value. The first two terms of the Cartan factor are `1 + (h / 4) H_i H_j`. -/
theorem formalCartanFactor_firstOrder {n : ℕ} (i j : Fin n) : ∃ z : TensorPower n,
    formalCartanFactor i j = 1 + (X : ℚ⟦X⟧) • ((C (1 / 4) : ℚ⟦X⟧) • (gen i .H * gen j .H)) +
      (X ^ 2 : ℚ⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := hsum_spec (X : ℚ⟦X⟧) (fun k => (C ((1 / 4 : ℚ) ^ k / k.factorial) : ℚ⟦X⟧) •
    (gen i .H * gen j .H : TensorPower n) ^ k) 2
  refine ⟨z, ?_⟩
  rw [← hz, formalCartanFactor, ← TensorPower.mk_apply, UhRibbon.mk_cartanWord,
    CartanSeries.expElt, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Link. When `U_h(sl₂) ⊗ U_h(sl₂)` acts on the tensor product of two weight modules, the Cartan
factor acts as the Cartan factor of the two modules at `s = exp (h / 4)`. -/
theorem cartanFactor_eq_map {K : Type*} [Field K] (f : ℚ⟦X⟧ →+* K) {s : Kˣ}
    (hs : (s : K) = f (rescale (1 / 4 : ℚ) (exp ℚ))) (V W : WeightModuleB (s ^ 2))
    (φ : TensorPower 2 →ₐ[ℚ⟦X⟧] Matrix (V.ι × W.ι) (V.ι × W.ι) ℚ⟦X⟧)
    (hV : φ (gen 0 .H) = Matrix.diagonal fun p => (V.wt p.1 : ℚ⟦X⟧))
    (hW : φ (gen 1 .H) = Matrix.diagonal fun p => (W.wt p.2 : ℚ⟦X⟧)) :
    cartanFactor V W = (φ (formalCartanFactor 0 1)).map f := by
  have : IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) (V.ι × W.ι → ℚ⟦X⟧) := isAdicComplete_pi X _
  have h1 : φ (formalCartanFactor 0 1) = Matrix.diagonal fun p =>
      rescale (1 / 4 * (V.wt p.1 * W.wt p.2) : ℚ) (exp ℚ) := by
    have h2 : formalCartanFactor (n := 2) 0 1 = CartanSeries.expElt (1 / 4) (gen 0 .H * gen 1 .H) :=
      UhRibbon.mk_cartanWord 0 1 (1 / 4)
    rw [h2, CartanSeries.map_expElt, map_mul, hV, hW, Matrix.diagonal_mul_diagonal]
    have h3 := CartanSeries.map_expElt (Matrix.diagonalAlgHom ℚ⟦X⟧ (n := V.ι × W.ι) (α := ℚ⟦X⟧))
      (1 / 4) fun p => (V.wt p.1 : ℚ⟦X⟧) * (W.wt p.2 : ℚ⟦X⟧)
    refine h3.symm.trans (congrArg Matrix.diagonal (funext fun p => ?_))
    refine (CartanSeries.map_expElt (Pi.evalAlgHom ℚ⟦X⟧ (fun _ : V.ι × W.ι => ℚ⟦X⟧) p) (1 / 4)
      _).trans ?_
    have h4 := UhRibbon.expElt_const (B := ℚ⟦X⟧) (1 / 4) (V.wt p.1 * W.wt p.2)
    simpa using h4
  have he : ∀ m : ℤ, ((s ^ m : Kˣ) : K) = f (rescale (1 / 4 * m : ℚ) (exp ℚ)) := by
    have hadd : ∀ a b : ℚ, rescale a (exp ℚ) * rescale b (exp ℚ) = rescale (a + b) (exp ℚ) :=
      exp_mul_exp_eq_exp_add
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [zpow_add_one, Units.val_mul, ih, hs, ← map_mul, hadd]
      push_cast
      ring_nf
    | pred m ih =>
      refine s.isUnit.mul_right_cancel ?_
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih, hs, ← map_mul, hadd]
      push_cast
      ring_nf
  rw [h1, Matrix.diagonal_map (map_zero f)]
  refine congrArg Matrix.diagonal (funext fun p => (he _).trans ?_)
  simp

/-! ### The series `Θ` -/

/-- Value. `Θ = 1 + x h + x² h² / 2 + (x / 24 + x² / 4 + x³ / 6) h³ + ⋯`. -/
theorem coeff_thetaSeries {A : Type*} [Ring A] [Algebra ℚ A] (x : A) :
    coeff 0 (thetaSeries x) = 1 ∧ coeff 1 (thetaSeries x) = x ∧
      coeff 2 (thetaSeries x) = (1 / 2 : ℚ) • x ^ 2 ∧
      coeff 3 (thetaSeries x) = (1 / 24 : ℚ) • x + (1 / 4 : ℚ) • x ^ 2 + (1 / 6 : ℚ) • x ^ 3 := by
  have h1 : thetaCoeff 1 = vDiff := by
    simp [thetaCoeff, balancedFactorial, balancedInt]
  have hd : coeff 0 vDiff = 0 ∧ coeff 1 vDiff = 1 ∧ coeff 2 vDiff = 0 ∧
      coeff 3 vDiff = 1 / 24 := by norm_num [vDiff, Nat.factorial]
  have hv : coeff 0 (vUnit : ℚ⟦X⟧) = 1 ∧ coeff 1 (vUnit : ℚ⟦X⟧) = 1 / 2 := by
    constructor <;> change coeff _ (rescale (1 / 2 : ℚ) (exp ℚ)) = _ <;>
    norm_num [coeff_rescale, coeff_exp]
  have hi : coeff 0 ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 ∧
      coeff 1 ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = -1 / 2 := by
    constructor <;> change coeff _ (rescale (-1 / 2 : ℚ) (exp ℚ)) = _ <;>
    norm_num [coeff_rescale, coeff_exp]
  have h2 : coeff 3 (thetaCoeff 2) = 1 / 4 := by
    have hb : balancedInt vUnit ((1 : ℕ) + 1 : ℤ) =
        (vUnit : ℚ⟦X⟧) + ((vUnit⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
      rw [balancedInt, show Int.sign ((1 : ℕ) + 1 : ℤ) = 1 from rfl]
      simp [Finset.sum_range_succ]
    have e := congrArg (coeff 3) (thetaCoeff_succ 1)
    rw [hb, h1] at e
    have h0 := X_pow_dvd_iff.1 (X_pow_dvd_thetaCoeff 2)
    have h3 := coeff_thetaCoeff_self 2
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, hv, hi, hd, h0, h3] at e
    linarith
  have h3 := coeff_thetaCoeff_self 2
  have h4 := coeff_thetaCoeff_self 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp [thetaSeries, Finset.sum_range_succ, thetaCoeff_zero, h1, h2, h3, h4, hd, coeff_one,
    Nat.factorial]

/-- Value. At `x = 1` the series is `1 + h + h² / 2 + 11 h³ / 24 + ⋯`. -/
theorem thetaSeries_one : coeff 1 (thetaSeries (1 : ℚ)) = 1 ∧
    coeff 3 (thetaSeries (1 : ℚ)) = 11 / 24 := by
  obtain ⟨-, h1, -, h3⟩ := coeff_thetaSeries (1 : ℚ)
  exact ⟨h1, h3.trans (by norm_num)⟩

/-- Value. At an element of square zero, as for `F ⊗ E` in the two-dimensional representations, the
series is `1 + (v - v⁻¹) x`. -/
theorem thetaSeries_of_sq_eq_zero {A : Type*} [Ring A] [Algebra ℚ A] {x : A} (hx : x ^ 2 = 0) :
    thetaSeries x = 1 + PowerSeries.map (algebraMap ℚ A) vDiff * C x := by
  have h1 : thetaCoeff 1 = vDiff := by
    simp [thetaCoeff, balancedFactorial, balancedInt]
  ext k
  rw [thetaSeries, coeff_mk, map_add, coeff_mul_C, coeff_map, ← Algebra.smul_def]
  rcases k with _ | k
  · simp [thetaCoeff_zero, vDiff]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun m _ => by
      rw [add_assoc, pow_add, hx, mul_zero, smul_zero]]
    simp [thetaCoeff_zero, h1, coeff_one]

/-- Link. The universal R-matrix is the product of the Cartan factor and the value of `Θ` at
`F_i E_j`. -/
theorem rMatrix_eq_formalCartanFactor_mul_thetaSeries {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rMatrix i j = formalCartanFactor i j * TensorPower.mk n
      (thetaSeries (FreeAlgebra.ι ℚ (i, .F) * FreeAlgebra.ι ℚ (j, .E))) := by
  have h : TensorPower.mk n (thetaSeries (FreeAlgebra.ι ℚ (i, .F) * FreeAlgebra.ι ℚ (j, .E))) =
      TensorPower.mk n (thetaWord thetaCoeff i j) := by
    rw [mk_eq_evalSeries, mk_eq_evalSeries, TensorPower.evalSeries, thetaSeries, thetaWord,
      seriesEval_mk, seriesEval_mk]
    refine hsum_congr _ fun k => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_mul, map_mul, map_pow,
      map_pow, TensorPower.wordHom_ι, TensorPower.wordHom_ι, (commute_gen hij _ _).mul_pow]
  rw [h, rMatrix, rMatrixWord, map_mul]
  rfl

end Published3.QuantumSl2
