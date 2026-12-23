import Canon.StandardForms.LieQuantization
import Canon.Algebra.Lie.Bialgebra.Quantization.RMatrix.Sanity
import Canon.Lemmas.Hadic.TripleTensor
import Canon.Lemmas.StandardForms.LieQuantization.Triangular

/-!
# Tests for triangular QUE algebras

For the undeformed product the notion is quasitriangularity with `R₂₁ R = 1`, equivalently
`R R₂₁ = 1`, in the series over `U(g) ⊗ U(g)`, and the term of index `1` of a triangular `R` is
antisymmetric. The Jordanian quantization of `𝔤𝔩₂(ℚ)` is triangular, and so is `1 ⊗ 1` on a
rescaled `U(g)⟦h⟧`. On `U(ℚ²)⟦h⟧` the series `exp(h (x ⊗ y - y ⊗ x))` is triangular, while
`exp(h x ⊗ y)` is quasitriangular and not triangular; over the dual numbers a series with
`R₂₁ R = 1` that is no R-matrix is not triangular. An `h`-adic triangular structure gives one in
coefficients.
-/

noncomputable section

universe u v

open scoped TensorProduct
open TensorProduct (lid rid)
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open PowerSeries (mk coeff)

namespace LieQuantizationSanity

open QuantizationRMatrixSanity

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- For the undeformed product `R₂₁ R = 1` is an identity of series over `U(g) ⊗ U(g)`. -/
theorem isTriangular_iff (A : QUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hu : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))
    (R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    StandardForms.LieQuantization.IsTriangular A R ↔ A.IsQuasitriangular R ∧
      mk (fun n => TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (R n)) * mk R = 1 := by
  have hone : ∀ n, (seriesConst (TensorProduct.map
      (Algebra.linearMap k (UniversalEnvelopingAlgebra k g))
      (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∘ₗ (lid k k).symm.toLinearMap) :
        ℕ → k →ₗ[k] UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) n 1 =
      if n = 0 then 1 else 0 := fun n => by
    rcases n with _ | n <;> simp [seriesConst, Algebra.TensorProduct.one_def]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨h, PowerSeries.ext fun n => ?_⟩
    simp only [hm, hu, FormalLinearMap.seriesPairMul, FormalLinearMap.seriesProd, const_const,
      comp_const_const, series_ext_ring_iff, pair_apply, hone] at h'
    simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one, m₂_tmul] using h' n
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    simp only [hm, hu, FormalLinearMap.seriesPairMul, FormalLinearMap.seriesProd, const_const,
      comp_const_const, series_ext_ring_iff, pair_apply, hone]
    intro n
    simpa [PowerSeries.coeff_mul, PowerSeries.coeff_one, m₂_tmul] using
      congrArg (coeff n) h'

/-- The order of the two factors is immaterial: the page's `R R₂₁ = 1` gives the same notion. -/
theorem isTriangular_iff' (A : QUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hu : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))
    (R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    StandardForms.LieQuantization.IsTriangular A R ↔ A.IsQuasitriangular R ∧
      mk R * mk (fun n => TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (R n)) = 1 := by
  rw [isTriangular_iff A hm hu]
  let e := Algebra.TensorProduct.comm k (UniversalEnvelopingAlgebra k g)
    (UniversalEnvelopingAlgebra k g)
  let σ := PowerSeries.map e.toAlgHom.toRingHom
  have h₁ : σ (mk R) = mk (fun n => TensorProduct.comm k _ _ (R n)) := PowerSeries.ext fun n => by
    simp only [σ, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  have h₂ : σ (mk fun n => TensorProduct.comm k _ _ (R n)) = mk R := PowerSeries.ext fun n => by
    simp only [σ, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    change TensorProduct.comm k _ _ (TensorProduct.comm k _ _ (R n)) = R n
    simp
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [map_mul, map_one, h₁, h₂] using congrArg σ h
  · simpa only [map_mul, map_one, h₁, h₂] using congrArg σ h

/-- The series of a triangular structure with undeformed product is a unit. -/
theorem isUnit_mk_of_isTriangular (A : QUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hu : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))
    {R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g}
    (h : StandardForms.LieQuantization.IsTriangular A R) : IsUnit (mk R) :=
  ⟨⟨mk R, _, ((isTriangular_iff' A hm hu R).1 h).2, ((isTriangular_iff A hm hu R).1 h).2⟩, rfl⟩

/-- The term of index `1` of a triangular structure is antisymmetric: the classical limit is an
antisymmetric element. -/
theorem comm_apply_one_add_apply_one (A : QUEAlgebra k g)
    (hm : A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)))
    (hu : A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)))
    {R : ℕ → UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g}
    (h : StandardForms.LieQuantization.IsTriangular A R) :
    TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g) (R 1) +
      R 1 = 0 := by
  have h' := congrArg (coeff 1) ((isTriangular_iff A hm hu R).1 h).2
  have h₁ : TensorProduct.comm k (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
      (1 : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) = 1 := by
    simp [Algebra.TensorProduct.one_def]
  simpa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, PowerSeries.coeff_one,
    h.isQuasitriangular.apply_zero, h₁, add_comm] using h'

section Examples

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- **Example.** The undeformed QUE algebra of any Lie algebra is triangular with `R = 1`. -/
theorem exists_isTriangular_one (K : Type u) [CommRing K] (L : Type v) [LieRing L]
    [LieAlgebra K L] : ∃ A : QUEAlgebra K L,
      StandardForms.LieQuantization.IsTriangular A (Pi.single 0 1) := by
  obtain ⟨A, hm, hu, hc, -⟩ := QuantizationSanity.exists_que_const K L
  refine ⟨A, (isTriangular_iff A hm hu _).2 ⟨(isQuasitriangular_const_iff A hm hu hc _).2
    ⟨Pi.single_eq_same _ _, PowerSeries.isUnit_iff_constantCoeff.2 (by simp),
      fun n x => ?_, fun n => ?_, fun n => ?_⟩, PowerSeries.ext fun n => ?_⟩⟩ <;>
  rcases n with _ | n
  all_goals first
    | (simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Pi.single_apply]; done)
    | simp [PowerSeries.coeff_mul, Algebra.TensorProduct.one_def, Pi.single_apply]

/-- **Non-example.** Over the dual numbers, with `x` the generator of `g`, the series
`R = 1 + ε h (x ⊗ 1 - 1 ⊗ x)` has `R₂₁ R = 1` and is `1` modulo `h`, but is not triangular, as it
is no universal R-matrix. -/
theorem exists_not_isTriangular_of_comm_mul :
    ∃ A : QUEAlgebra (DualNumber ℚ) (DualNumber ℚ),
      A.mul = seriesConst (LinearMap.mul' (DualNumber ℚ) _) ∧
      A.unit = seriesConst (Algebra.linearMap (DualNumber ℚ) _) ∧
      A.comul = seriesConst Coalgebra.comul ∧
      let x := UniversalEnvelopingAlgebra.ι (DualNumber ℚ) (1 : DualNumber ℚ)
      ¬ StandardForms.LieQuantization.IsTriangular A (Pi.single 0 1 +
        Pi.single 1 ((DualNumber.eps : DualNumber ℚ) •
          (x ⊗ₜ[DualNumber ℚ] (1 : UniversalEnvelopingAlgebra (DualNumber ℚ) (DualNumber ℚ)) -
            (1 : UniversalEnvelopingAlgebra (DualNumber ℚ) (DualNumber ℚ))
              ⊗ₜ[DualNumber ℚ] x))) := by
  obtain ⟨A, hm, hu, hc, -⟩ := QuantizationSanity.exists_que_const (DualNumber ℚ) (DualNumber ℚ)
  let φ : UniversalEnvelopingAlgebra (DualNumber ℚ) (DualNumber ℚ) →ₐ[DualNumber ℚ]
    DualNumber ℚ := UniversalEnvelopingAlgebra.lift (DualNumber ℚ) LieHom.id
  let ψ : UniversalEnvelopingAlgebra (DualNumber ℚ) (DualNumber ℚ) →ₐ[DualNumber ℚ]
    DualNumber ℚ := UniversalEnvelopingAlgebra.lift (DualNumber ℚ) 0
  have hd := QuasiHopfQUEAlgebra.comul_ι_eq (DualNumber ℚ) (DualNumber ℚ) (1 : DualNumber ℚ)
  refine ⟨A, hm, hu, hc, fun h => ?_⟩
  have h' := ((isQuasitriangular_const_iff A hm hu hc _).1 h.isQuasitriangular).2.2.2.1 1
  have h1 := congrArg (TensorProduct.map (TensorProduct.map ψ.toLinearMap ψ.toLinearMap)
      φ.toLinearMap) h'
  simp [Finset.Nat.antidiagonal_succ, Algebra.TensorProduct.one_def, φ, ψ, hd, mul_add, add_mul,
    mul_sub, sub_mul, TensorProduct.add_tmul, mul_smul_comm,
    smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    -UniversalEnvelopingAlgebra.ι_apply] at h1
  have h2 := congrArg (fun t => TrivSqZeroExt.snd (LinearMap.mul' (DualNumber ℚ) (DualNumber ℚ)
    ((LinearMap.mul' (DualNumber ℚ) (DualNumber ℚ)).rTensor (DualNumber ℚ) t))) h1
  simp at h2

open QuantizationSanity QuantizationSanity.PrepWitness QuantizationSanity.QHAssoc in
/-- The element `x ⊗ y - y ⊗ x` of `U(ℚ²) ⊗ U(ℚ²)`. -/
abbrev skew : U₂ ⊗[ℚ] U₂ :=
  UniversalEnvelopingAlgebra.ι ℚ xG ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ yG -
    UniversalEnvelopingAlgebra.ι ℚ yG ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ xG

open QuantizationSanity QuantizationSanity.PrepWitness QuantizationSanity.QHAssoc in
open Algebra.TensorProduct (includeLeft includeRight) in
/-- **Example, with `R ≠ 1`.** On the undeformed `U(ℚ²)⟦h⟧` the series
`exp(h (x ⊗ y - y ⊗ x))` is a triangular structure. -/
theorem isTriangular_exp_skew :
    StandardForms.LieQuantization.IsTriangular undeformed (fun n => coeff n (E skew)) := by
  obtain ⟨hm, hu, hc, -⟩ := undeformed_spec
  have hmk : mk (fun n => coeff n (E skew)) = E skew := by ext; simp
  refine (isTriangular_iff _ hm hu _).2 ⟨(isQuasitriangular_const_iff _ hm hu hc _).2
    ⟨by simp [E, Algebra.TensorProduct.one_def], ?_, fun n x => ?_, fun n => ?_, fun n => ?_⟩, ?_⟩
  · rw [hmk]
    exact ⟨⟨E skew, E (-skew), by rw [E_add, add_neg_cancel, E_zero],
      by rw [E_add, neg_add_cancel, E_zero]⟩, rfl⟩
  · rw [mul_comm]
    congr 1
    simp
  · let D : U₂ ⊗[ℚ] U₂ →ₐ[ℚ] (U₂ ⊗[ℚ] U₂) ⊗[ℚ] U₂ :=
      Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ U₂) (AlgHom.id ℚ U₂)
    have hD : ∀ z, (Coalgebra.comul (R := ℚ) (A := U₂)).rTensor U₂ z = D z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [D]
    have hDc : D skew = Algebra.TensorProduct.map (includeLeft (R := ℚ) (S := ℚ) (B := U₂))
        (AlgHom.id ℚ U₂) skew + Algebra.TensorProduct.map (includeRight (R := ℚ) (A := U₂))
        (AlgHom.id ℚ U₂) skew := by
      simp [D, comul_ι, TensorProduct.add_tmul, -UniversalEnvelopingAlgebra.ι_apply]
      abel
    rw [hD, coeff_E_map, hDc, ← E_add, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p _ =>
      (congrArg₂ (· * ·) (coeff_E_map _ _ _) (coeff_E_map _ _ _)).symm
  · let D : U₂ ⊗[ℚ] U₂ →ₐ[ℚ] U₂ ⊗[ℚ] (U₂ ⊗[ℚ] U₂) :=
      Algebra.TensorProduct.map (AlgHom.id ℚ U₂) (Bialgebra.comulAlgHom ℚ U₂)
    have hD : ∀ z, (Coalgebra.comul (R := ℚ) (A := U₂)).lTensor U₂ z = D z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [D]
    have hDc : D skew = Algebra.TensorProduct.map (AlgHom.id ℚ U₂)
        (includeRight (R := ℚ) (A := U₂)) skew + Algebra.TensorProduct.map (AlgHom.id ℚ U₂)
        (includeLeft (R := ℚ) (S := ℚ) (B := U₂)) skew := by
      simp [D, comul_ι, TensorProduct.tmul_add, -UniversalEnvelopingAlgebra.ι_apply]
      abel
    rw [hD, coeff_E_map, hDc, ← E_add, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p _ =>
      (congrArg₂ (· * ·) (coeff_E_map _ _ _) (coeff_E_map _ _ _)).symm
  · have hs : mk (fun n => TensorProduct.comm ℚ U₂ U₂ (coeff n (E skew))) = E (-skew) := by
      refine PowerSeries.ext fun n => ?_
      rw [PowerSeries.coeff_mk]
      refine (coeff_E_fun (fun z => TensorProduct.comm ℚ U₂ U₂ z)
        (Algebra.TensorProduct.comm ℚ U₂ U₂).toAlgHom (fun z => rfl) skew n).trans ?_
      simp [skew]
    rw [hmk, hs, E_add, neg_add_cancel, E_zero]

open QuantizationSanity QuantizationSanity.PrepWitness in
/-- The linear forms of `ℚ²`, as homomorphisms of Lie algebras, extended to `U(ℚ²)`. -/
def coord (f : G →ₗ[ℚ] ℚ) : U₂ →ₐ[ℚ] ℚ :=
  UniversalEnvelopingAlgebra.lift ℚ
    { f with map_lie' := fun {a b} => by simp [Ring.lie_def, mul_comm] }

open QuantizationSanity QuantizationSanity.PrepWitness in
/-- The first coordinate of `ℚ²`. -/
def fstG : G →ₗ[ℚ] ℚ where
  toFun a := a.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open QuantizationSanity QuantizationSanity.PrepWitness in
/-- The second coordinate of `ℚ²`. -/
def sndG : G →ₗ[ℚ] ℚ where
  toFun a := a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open QuantizationSanity QuantizationSanity.PrepWitness in
/-- The pairing `s ⊗ t ↦ s_x t_y` of `U(ℚ²) ⊗ U(ℚ²)`. -/
def pairXY : U₂ ⊗[ℚ] U₂ →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (coord fstG).toLinearMap
    (coord sndG).toLinearMap

open QuantizationSanity QuantizationSanity.PrepWitness QuantizationSanity.QHAssoc in
/-- The pairing is `1` on `x ⊗ y` and `0` on `y ⊗ x`. -/
theorem pairXY_apply : pairXY xy = 1 ∧ pairXY skew = 1 ∧
    pairXY (TensorProduct.comm ℚ U₂ U₂ xy) = 0 := by
  have h : ∀ (f : G →ₗ[ℚ] ℚ) (a : G), coord f (UniversalEnvelopingAlgebra.ι ℚ a) = f a :=
    fun f a => UniversalEnvelopingAlgebra.lift_ι_apply ℚ _ a
  have hx : fstG xG = 1 ∧ sndG xG = 0 := ⟨rfl, rfl⟩
  have hy : fstG yG = 0 ∧ sndG yG = 1 := ⟨rfl, rfl⟩
  simp only [pairXY, xy, skew, LinearMap.comp_apply, map_sub, TensorProduct.comm_tmul,
    TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, h]
  rw [hx.1, hx.2, hy.1, hy.2]
  norm_num

open QuantizationSanity QuantizationSanity.PrepWitness QuantizationSanity.QHAssoc in
/-- Some triangular structure with undeformed product over `ℚ` has a nonzero term of index `1`. -/
theorem exists_isTriangular_apply_one_ne_zero :
    ∃ (A : QUEAlgebra ℚ (ℚ × ℚ))
      (R : ℕ → UniversalEnvelopingAlgebra ℚ (ℚ × ℚ) ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (ℚ × ℚ)),
      A.mul = seriesConst (LinearMap.mul' ℚ _) ∧ A.unit = seriesConst (Algebra.linearMap ℚ _) ∧
      StandardForms.LieQuantization.IsTriangular A R ∧ R 1 ≠ 0 := by
  obtain ⟨hm, hu, -, -⟩ := undeformed_spec
  refine ⟨undeformed, _, hm, hu, isTriangular_exp_skew, fun h => ?_⟩
  have h₀ : (coeff 1 (E skew) : U₂ ⊗[ℚ] U₂) = 0 := h
  have h' : skew = 0 := by simpa [E, ← Algebra.TensorProduct.one_def] using h₀
  exact one_ne_zero (pairXY_apply.2.1.symm.trans ((congrArg pairXY h').trans (map_zero _)))

open QuantizationSanity QuantizationSanity.PrepWitness QuantizationSanity.QHAssoc in
/-- **Non-example.** On the undeformed `U(ℚ²)⟦h⟧` the series `exp(h x ⊗ y)` is quasitriangular
and not triangular. -/
theorem isQuasitriangular_and_not_isTriangular_exp :
    undeformed.IsQuasitriangular (fun n => coeff n (E xy)) ∧
      ¬ StandardForms.LieQuantization.IsTriangular undeformed (fun n => coeff n (E xy)) := by
  obtain ⟨hm, hu, -, -⟩ := undeformed_spec
  refine ⟨isQuasitriangular_exp.1, fun h => ?_⟩
  have h' := congrArg pairXY (comm_apply_one_add_apply_one undeformed hm hu h)
  have h₁ : coeff 1 (E xy) = xy := isQuasitriangular_exp.2
  rw [h₁, map_add, pairXY_apply.1, pairXY_apply.2.2, map_zero] at h'
  norm_num at h'

/-- **Example, with `Δ ≠ Δᵒᵖ` and `U(g)` noncommutative.** The Jordanian element
`r = e₀ ⊗ e₁ - e₁ ⊗ e₀` of `𝔤𝔩₂(ℚ)`, with `⁅e₀, e₁⁆ = e₁`, gives a triangular quantization of
the cobracket `⁅·, r⁆` with `R = 1 + h r` modulo `h²` and the product undeformed. -/
theorem exists_isTriangular_jordanian :
    ∃ (A : QUEAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (R : ℕ → U₁ ⊗[ℚ] U₁),
      A.mul = seriesConst (LinearMap.mul' ℚ _) ∧
      A.IsQuantization (LieAlgebra.coboundaryCobracket ℚ (e₀ ⊗ₜ[ℚ] e₁ - e₁ ⊗ₜ[ℚ] e₀)) ∧
      StandardForms.LieQuantization.IsTriangular A R ∧
      R 1 = UniversalEnvelopingAlgebra.ι ℚ e₀ ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ e₁ -
        UniversalEnvelopingAlgebra.ι ℚ e₁ ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ e₀ := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  set r := e₀ ⊗ₜ[ℚ] e₁ - e₁ ⊗ₜ[ℚ] e₀ with hrdef
  have h0 : r + TensorProduct.comm ℚ _ _ r = 0 := by simp [hrdef]
  have hinv : ∀ a : Matrix (Fin 2) (Fin 2) ℚ, ⁅a, r + TensorProduct.comm ℚ _ _ r⁆ = 0 :=
    fun a => by simp [h0]
  have hr : LieAlgebra.IsClassicalYangBaxter ℚ r := isClassicalYangBaxter_of_lie_eq lie_e₀_e₁
  obtain ⟨B, hB⟩ := LieAlgebra.exists_lieBialgebra_coboundaryCobracket r hr hinv
  have ht : LieAlgebra.IsSymmInvariantTensor ℚ (r + TensorProduct.comm ℚ _ _ r) :=
    ⟨by simp [h0], hinv⟩
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra ℚ
  obtain ⟨G, htw, hG, hl, hr', hR⟩ :=
    LieBialgebra.exists_twist hB hr hinv (⟨Φ, hΦ⟩ : LieBialgebra.UnitAssociator ℚ)
  have hassoc := hΦ.isAlgAssociator_eval ht
  obtain ⟨A, hm, hu, hc⟩ :=
    UniversalEnvelopingAlgebra.exists_queAlgebra_comul G hG hl hr' hassoc.invariant htw
  refine ⟨A, fun n => coeff n
    (UniversalEnvelopingAlgebra.twistRSeries G (r + TensorProduct.comm ℚ _ _ r)), hm, ?_,
    ⟨UniversalEnvelopingAlgebra.isQuasitriangular_twistRSeries G ht hassoc htw hG A hm hu hc, ?_⟩,
    ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp only [QUEAlgebra.cobracket, hc, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearEquiv.coe_coe, LieHom.coe_toLinearMap]
    exact UniversalEnvelopingAlgebra.twistComulSeries_one_sub G hG ht.2 hR x
  · rw [h0]
    exact StandardForms.LieQuantization.seriesProd_comm_twistRSeries_zero G A hm hu
  · refine hR.trans ?_
    rw [hrdef, map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]
    rfl

open QuantizationSanity (scal scal_congr seriesConst_eq_scal seriesTensor_scal seriesComp_scal
  exists_que_rescaled) in
/-- **Example, with a deformed product.** On the undeformed `U(g)⟦h⟧` rescaled by `1 - h`, whose
unit has `1` as term of index `1`, the unit `R = 1 ⊗ 1` of the completed tensor square is
triangular; its term of index `1` is `2 (1 ⊗ 1)`. Its flip is its inverse for the deformed product,
not for that of `U(g) ⊗ U(g)`. -/
theorem exists_isTriangular_rescaled :
    ∃ (A : QUEAlgebra ℚ (ℚ × ℚ))
      (R : ℕ → UniversalEnvelopingAlgebra ℚ (ℚ × ℚ) ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (ℚ × ℚ)),
      A.unit 1 = Algebra.linearMap ℚ _ ∧ StandardForms.LieQuantization.IsTriangular A R ∧
        R 1 = 1 + 1 := by
  let V := UniversalEnvelopingAlgebra ℚ (ℚ × ℚ)
  let s : PowerSeries ℚ := 1 - PowerSeries.X
  let t : PowerSeries ℚ := PowerSeries.mk 1
  have hst : s * t = 1 := by rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one ℚ
  obtain ⟨A, hm, hu, hc, -, -⟩ := exists_que_rescaled ℚ (ℚ × ℚ) s t hst (by simp [s]) (by simp [t])
  have hel : ∀ φ : PowerSeries ℚ, (fun n => LinearMap.toSpanSingleton ℚ (V ⊗[ℚ] V)
      (coeff n φ • (1 : V ⊗[ℚ] V))) = scal φ (LinearMap.toSpanSingleton ℚ _ (1 : V ⊗[ℚ] V)) :=
    fun φ => funext fun n => LinearMap.ext_ring (by simp [scal])
  have hflip : (fun n => LinearMap.toSpanSingleton ℚ (V ⊗[ℚ] V) (TensorProduct.comm ℚ V V
      (coeff n (t * t) • (1 : V ⊗[ℚ] V)))) = scal (t * t)
        (LinearMap.toSpanSingleton ℚ _ (1 : V ⊗[ℚ] V)) :=
    funext fun n => LinearMap.ext_ring (by simp [scal, Algebra.TensorProduct.one_def])
  refine ⟨A, fun n => coeff n (t * t) • 1, ?_, ⟨⟨⟨fun n => coeff n (t * t) • 1, ?_⟩,
    ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hu]; simp [scal, t]
  · dsimp only
    rw [hel]
    simp only [hm, hu, FormalLinearMap.seriesProd, FormalLinearMap.seriesPairMul,
      seriesConst_eq_scal, seriesTensor_scal, seriesComp_scal]
    exact ⟨scal_congr (by linear_combination (t * t * (s * t + 1)) * hst)
      (LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])),
      scal_congr (by linear_combination (t * t * (s * t + 1)) * hst)
      (LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def]))⟩
  · dsimp only
    rw [hel]
    simp only [hm, hc, FormalLinearMap.seriesPairMul, seriesConst_eq_scal, seriesTensor_scal,
      seriesComp_scal]
    exact scal_congr (by ring) (LinearMap.ext fun x => by
      simp [m₂_tmul])
  · dsimp only
    rw [hel]
    simp only [hm, hu, hc, FormalLinearMap.seriesProd, FormalLinearMap.seriesPairMul,
      seriesConst_eq_scal, seriesTensor_scal, seriesComp_scal]
    exact scal_congr (by linear_combination -(t * t * t) * ((s * t) ^ 2 + s * t + 1) * hst)
      (LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def]))
  · dsimp only
    rw [hel]
    simp only [hm, hu, hc, FormalLinearMap.seriesProd, FormalLinearMap.seriesPairMul,
      seriesConst_eq_scal, seriesTensor_scal, seriesComp_scal]
    exact scal_congr (by linear_combination -(t * t * t) * ((s * t) ^ 2 + s * t + 1) * hst)
      (LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def]))
  · simp [t]
  · dsimp only
    rw [hel, hflip]
    simp only [hm, hu, FormalLinearMap.seriesProd, FormalLinearMap.seriesPairMul,
      seriesConst_eq_scal, seriesTensor_scal, seriesComp_scal]
    exact scal_congr (by linear_combination (t * t * (s * t + 1)) * hst)
      (LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def]))
  · have h : coeff 1 (t * t) = 2 := by
      simp [t, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [h, two_smul]

/-- An `h`-adic triangular structure on the undeformed `U(g)⟦h⟧` gives one in coefficients. -/
theorem exists_isTriangular_of_hadic {K : Type u} [Field K] {L : Type u} [LieRing L]
    [LieAlgebra K L] (A : QUEAlgebra K L)
    (hm : A.mul = seriesConst (LinearMap.mul' K (UniversalEnvelopingAlgebra K L)))
    (hu : A.unit = seriesConst (Algebra.linearMap K (UniversalEnvelopingAlgebra K L)))
    (hc : A.comul = seriesConst Coalgebra.comul)
    {S : Hadic.FormalSeries (UniversalEnvelopingAlgebra K L) →ₗ[PowerSeries K]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra K L)}
    {R : Hadic.completedTensor K (Hadic.FormalSeries (UniversalEnvelopingAlgebra K L))
      (Hadic.FormalSeries (UniversalEnvelopingAlgebra K L))}
    (hR : Hadic.IsTriangularQUEAlgebra K (Hadic.EnvelopingSeries.comul K L)
      (Hadic.EnvelopingSeries.counit K L) S R) :
    ∃ r, StandardForms.LieQuantization.IsTriangular A r ∧ ∀ n,
      Hadic.FormalSeries.pairToPower K (UniversalEnvelopingAlgebra K L) (r n) =
        coeff n (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K L) R)) := by
  obtain ⟨r, hq, hr⟩ :=
    exists_isQuasitriangular_of_hadic A hm hu hc hR.isQuasitriangularQUEAlgebra
  refine ⟨r, (isTriangular_iff' A hm hu r).2 ⟨hq, PowerSeries.ext fun n => ?_⟩, hr⟩
  refine (Hadic.EnvelopingSeries.pairToPower_bijective K L).1 ?_
  have h := congrArg (fun z => coeff n (Hadic.FormalSeries.toPowerSeries
    (Hadic.FormalSeries.tensorSquare K (UniversalEnvelopingAlgebra K L) z))) hR.mul_comm
  simp only [map_mul, map_one, UniversalEnvelopingAlgebra.tensorSquare_completedTensorComm,
    Hadic.FormalSeries.toPowerSeries_map, PowerSeries.coeff_mul, PowerSeries.coeff_map] at h
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, map_sum, map_mul,
    Hadic.EnvelopingSeries.pairToPower_comm, hr]
  refine h.trans ?_
  rcases n with _ | n <;> simp [PowerSeries.coeff_one]

end Examples

end LieQuantizationSanity

end
