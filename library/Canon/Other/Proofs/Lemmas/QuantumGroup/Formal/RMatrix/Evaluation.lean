import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Evaluation
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.DrinfeldJimbo

/-!
# Evaluation of the Drinfeld–Jimbo R-matrix

In a pair of actions of the symbols with commuting images that evaluate to representations of the
quantum group over a field, the ordered product of q-exponentials of the R-matrix becomes the
quasi-R-matrix of the word and the Cartan part the exponential of its values.

## Main definitions

* `Canon.FormalQuantumGroup.pairEval`: two actions as a map of the tensor square.

## Main results

* `Canon.FormalQuantumGroup.Evaluates.map_drinfeldJimboRSeries`: the value of the R-matrix.
* `Canon.FormalQuantumGroup.isUnit_drinfeldJimboRSeries`: the R-matrix is invertible.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- Two actions with commuting images as one map of the tensor square. -/
def pairEval (φ φ' : Free I k →ₐ[k] PowerSeries B) (hc : ∀ x y, Commute (φ x) (φ' y)) :
    (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries B :=
  tensorPowerLift ![φ, φ'] fun i j hij x y ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hc x y
    · exact (hc y x).symm
    · exact absurd rfl hij

/-- The values of a pair of actions on the elements of one leg. -/
theorem pairEval_single (φ φ' : Free I k →ₐ[k] PowerSeries B)
    (hc : ∀ x y, Commute (φ x) (φ' y)) (i : Fin 2) (x : Free I k) :
    pairEval φ φ' hc (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) i x) =
      (![φ, φ'] i) x :=
  tensorPowerLift_single _ _ i x

/-- The values of a pair of actions on the two legs. -/
theorem pairEval_legSeries (φ φ' : Free I k →ₐ[k] PowerSeries B)
    (hc : ∀ x y, Commute (φ x) (φ' y)) (u : PowerSeries (Free I k)) :
    HAdic.extend (pairEval φ φ' hc) (legSeries 0 u) = HAdic.extend φ u ∧
      HAdic.extend (pairEval φ φ' hc) (legSeries 1 u) = HAdic.extend φ' u :=
  ⟨(HAdic.extend_map_right _ _ u).trans
      (congrArg (HAdic.extend · u) (AlgHom.ext fun x ↦ pairEval_single φ φ' hc 0 x)),
    (HAdic.extend_map_right _ _ u).trans
      (congrArg (HAdic.extend · u) (AlgHom.ext fun x ↦ pairEval_single φ φ' hc 1 x))⟩

section Powers

variable {A : Type*} [Ring A] [Algebra k A] {x : PowerSeries A}

omit [Algebra k A] in
/-- The power `x ^ m` of a series without constant term has no term below `ℏ ^ m`. -/
theorem coeff_pow_eq_zero_of_lt (hx : constantCoeff x = 0) :
    ∀ {N m : ℕ}, N < m → coeff N (x ^ m) = 0
  | N, m + 1, h => by
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rcases Nat.eq_zero_or_pos p.1 with h0 | h0
    · rw [h0, coeff_zero_eq_constantCoeff_apply, hx, zero_mul]
    · rw [coeff_pow_eq_zero_of_lt hx (by omega), mul_zero]

/-- A continuous extension of a series without constant term has none. -/
theorem constantCoeff_extend_eq_zero (φ : A →ₐ[k] PowerSeries B) (hx : constantCoeff x = 0) :
    constantCoeff (HAdic.extend φ x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, HAdic.coeff_extend]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [show p.1 = 0 by omega, coeff_zero_eq_constantCoeff_apply x, hx, map_zero, map_zero]

end Powers

/-- The coefficient `1 / (m)_p!` of the q-exponential. -/
def qExpCoeff (p : PowerSeries k) (m : ℕ) : PowerSeries k :=
  Ring.inverse (∏ j ∈ Finset.range m, ∑ s ∈ Finset.range (j + 1), p ^ s)

/-- The coefficient of `ℏ ^ N` of the q-exponential of a series without constant term is that of any
of its partial sums past `N`. -/
theorem coeff_qExp {A : Type*} [Ring A] [Algebra k A] {x : PowerSeries A}
    (hx : constantCoeff x = 0) (p : PowerSeries k) {N M : ℕ} (hM : N < M) :
    coeff N (qExp p x) =
      coeff N (∑ m ∈ Finset.range M, scalarSeries (qExpCoeff p m) * x ^ m) := by
  rw [qExp, coeff_mk, map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_subset_range.2 hM) fun m _ hm ↦ ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  rw [coeff_pow_eq_zero_of_lt hx (by simp at hm; omega), mul_zero]

/-- The q-exponential of a nilpotent series without constant term is a finite sum. -/
theorem qExp_eq_sum {A : Type*} [Ring A] [Algebra k A] {x : PowerSeries A}
    (hx : constantCoeff x = 0) (p : PowerSeries k) {M : ℕ} (hM : x ^ M = 0) :
    qExp p x = ∑ m ∈ Finset.range M, scalarSeries (qExpCoeff p m) * x ^ m := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_qExp hx p (show N < N + 1 + M by omega),
    ← Finset.sum_subset (Finset.range_subset_range.2 (show M ≤ N + 1 + M by omega))]
  intro m _ hm
  rw [pow_eq_zero_of_le (by simpa using hm) hM, mul_zero]

/-- A continuous extension commutes with the q-exponential. -/
theorem extend_qExp {A : Type*} [Ring A] [Algebra k A] (φ : A →ₐ[k] PowerSeries B)
    {x : PowerSeries A} (hx : constantCoeff x = 0) (p : PowerSeries k) :
    HAdic.extend φ (qExp p x) = qExp p (HAdic.extend φ x) := by
  refine PowerSeries.ext fun N ↦ ?_
  rw [coeff_qExp (constantCoeff_extend_eq_zero φ hx) p N.lt_succ_self, HAdic.coeff_extend]
  have e : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal N, coeff q.2 (φ (coeff q.1 (qExp p x))) =
      coeff q.2 (φ (coeff q.1 (∑ m ∈ Finset.range (N + 1),
        scalarSeries (qExpCoeff p m) * x ^ m))) := fun q hq ↦ by
    rw [coeff_qExp hx p (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; omega :
      q.1 < N + 1)]
  rw [Finset.sum_congr rfl e, ← HAdic.coeff_extend, map_sum]
  simp only [map_mul, map_pow, HAdic.extend_scalarSeries]

/-- The q-exponential has constant term one. -/
theorem constantCoeff_qExp {A : Type*} [Ring A] [Algebra k A] (p : PowerSeries k)
    (x : PowerSeries A) : constantCoeff (qExp p x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, qExp, coeff_mk]
  simp [scalarSeries]

variable [Algebra ℚ k]

/-- The R-matrix is invertible. -/
theorem isUnit_drinfeldJimboRSeries [Fintype I] [DecidableEq I] (D : CartanDatum I) (w : List I) :
    IsUnit (drinfeldJimboRSeries k D w) := by
  refine isUnit_iff_constantCoeff.2 ?_
  rw [drinfeldJimboRSeries, map_mul, map_list_prod, List.prod_eq_one, one_mul]
  · simp [expSeries, ← coeff_zero_eq_constantCoeff_apply]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
    exact constantCoeff_qExp _ _

namespace Evaluates

variable {L : Type*} [Field L] {A : Type*} [Ring A] [Algebra L A] {D : CartanDatum I}
  {d : I → kˣ} {q : Lˣ} {σ : PowerSeries k →+* L} {ι : PowerSeries B →+* A}
  {φ φ' : Free I k →ₐ[k] PowerSeries B} {π π' : QuantumGroup D.rootLattice q →ₐ[L] A}
  {h h' : I → B} (hev : Evaluates D d q σ ι φ π h) (hev' : Evaluates D d q σ ι φ' π' h')
  (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hev hq

/-- The value of `(q - q⁻¹) ^ m / (m)_{q⁻²}!` at `q_i` is the coefficient of the quasi-R-matrix. -/
theorem map_qExpCoeff (i : I) (m : ℕ) :
    σ (qExpCoeff (((FormalQuantumGroup.q d i)⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) m) *
        σ ((FormalQuantumGroup.q d i : PowerSeries k) -
          (((FormalQuantumGroup.q d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ m =
      QuantumGroup.quasiRCoefficient (q ^ D.d i) m := by
  set Q : Lˣ := q ^ D.d i with hQ
  set p := (((FormalQuantumGroup.q d i)⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k) with hp
  have hinv : σ ((FormalQuantumGroup.q d i)⁻¹ : (PowerSeries k)ˣ) = ((Q⁻¹ : Lˣ) : L) := by
    rw [← zpow_neg_one, hev.map_q_zpow, zpow_neg_one]
  have hp0 : constantCoeff p = 1 := by
    rw [hp, Units.val_pow_eq_pow_val, map_pow, ← coeff_zero_eq_constantCoeff_apply]
    simp [FormalQuantumGroup.q, QuantumGroup.formalExp, coeff_rescale,
      -coeff_zero_eq_constantCoeff]
  have hu : ∀ n, IsUnit (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), p ^ s) := fun n ↦
    IsUnit.prod_iff.2 fun j _ ↦ isUnit_iff_constantCoeff.2 (by
      simpa [hp0] using (IsUnit.mk0 _ (Nat.cast_add_one_ne_zero (R := ℚ) j)).map (algebraMap ℚ k))
  have hC : ∀ n, σ (qExpCoeff p n) =
      (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), σ p ^ s)⁻¹ := fun n ↦ by
    refine eq_inv_of_mul_eq_one_left ?_
    have e : σ (qExpCoeff p n) * σ (∏ j ∈ Finset.range n, ∑ s ∈ Finset.range (j + 1), p ^ s) =
        1 := by
      rw [← map_mul, qExpCoeff, Ring.inverse_mul_cancel _ (hu n), map_one]
    simpa [map_prod, map_sum, map_pow] using e
  induction m with
  | zero => simp [hC, QuantumGroup.quasiRCoefficient, qFactorial_zero]
  | succ m ih =>
    have hgeom : qNat Q (m + 1) =
        (Q : L) ^ m * ∑ s ∈ Finset.range (m + 1), σ p ^ s := by
      rw [qNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hp, Units.val_pow_eq_pow_val ((FormalQuantumGroup.q d i)⁻¹), map_pow, hinv,
        ← Units.val_pow_eq_pow_val Q, ← Units.val_pow_eq_pow_val Q⁻¹,
        ← Units.val_pow_eq_pow_val (Q⁻¹ ^ 2), ← Units.val_mul]
      congr 1
      rw [← zpow_natCast Q m, inv_pow, inv_pow, ← zpow_natCast Q 2,
          ← zpow_natCast (Q ^ ((2 : ℕ) : ℤ)),
        ← zpow_mul, ← zpow_neg, ← zpow_add]
      congr 1
      push_cast
      ring
    have hne : qNat Q (m + 1) ≠ 0 := fun h0 ↦ by
      refine QuantumGroup.qFactorial_qi_ne_zero (D := D) hq i (m + 1) ?_
      rw [qFactorial, Finset.prod_range_succ, qInt_natCast, h0, mul_zero]
    apply mul_right_cancel₀ hne
    rw [QuantumGroup.quasiRCoefficient_succ hq (i := i) m, ← ih, hC, hC, Finset.prod_range_succ,
      hgeom, mul_inv, pow_succ, map_sub, hev.map_q, hinv,
      show QuantumGroup.qp D q i (m : ℤ) = (Q : L) ^ m by simp [QuantumGroup.qp, hQ],
      show QuantumGroup.qGap D q i = (Q : L) - ((Q⁻¹ : Lˣ) : L) from rfl]
    have hs : ∑ s ∈ Finset.range (m + 1), σ p ^ s ≠ 0 := fun h0 ↦
      hne (by rw [hgeom, h0, mul_zero])
    rw [hQ] at *
    field_simp

variable {N : ℕ} {w : List I} (hc : ∀ x y, Commute (φ x) (φ' y))
  (hι : Function.Injective ι) (hN : QuantumGroup.IsRootNilpotent π π' N w)
  (hπ : ∀ x y, Commute (π x) (π' y))

include hev' hι hN hπ

/-- The value of one q-exponential of the R-matrix. -/
theorem map_qExp_root [DecidableEq I] (r : Fin w.length) :
    ι (HAdic.extend (pairEval φ φ' hc)
        (qExp (((FormalQuantumGroup.q d (w.get r))⁻¹ ^ 2 : (PowerSeries k)ˣ) : PowerSeries k)
          (scalarSeries ((FormalQuantumGroup.q d (w.get r) : PowerSeries k) -
              (((FormalQuantumGroup.q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) *
            (legSeries 0 (FormalQuantumGroup.braidWord D.a d (w.take r) (freeE (w.get r))) *
              legSeries 1
                (FormalQuantumGroup.braidWord D.a d (w.take r) (freeF (w.get r))))))) =
      ∑ n ∈ Finset.range N, QuantumGroup.quasiRCoefficient (q ^ D.d (w.get r)) n •
        (π (QuantumGroup.rootVectorE D.rootLattice q w r ^ n) *
          π' (QuantumGroup.rootVectorF D.rootLattice q w r ^ n)) := by
  set δ : PowerSeries k := (FormalQuantumGroup.q d (w.get r) : PowerSeries k) -
    (((FormalQuantumGroup.q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) with hδ
  have hx : constantCoeff (scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) δ *
      (legSeries 0 (FormalQuantumGroup.braidWord D.a d (w.take r) (freeE (w.get r))) *
        legSeries 1 (FormalQuantumGroup.braidWord D.a d (w.take r) (freeF (w.get r))))) = 0 := by
    rw [map_mul, show constantCoeff (scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) δ) = 0 by
      simp [hδ, scalarSeries, FormalQuantumGroup.q, QuantumGroup.formalExp,
        ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, -coeff_zero_eq_constantCoeff],
      zero_mul]
  rw [extend_qExp _ hx]
  have hy := constantCoeff_extend_eq_zero (pairEval φ φ' hc) hx
  set y := HAdic.extend (pairEval φ φ' hc) (scalarSeries δ *
    (legSeries 0 (FormalQuantumGroup.braidWord D.a d (w.take r) (freeE (w.get r))) *
      legSeries 1 (FormalQuantumGroup.braidWord D.a d (w.take r) (freeF (w.get r))))) with hydef
  have hv : ∀ n, ι (y ^ n) = σ δ ^ n • (π (QuantumGroup.rootVectorE D.rootLattice q w r ^ n) *
      π' (QuantumGroup.rootVectorF D.rootLattice q w r ^ n)) := fun n ↦ by
    rw [map_pow, hydef, map_mul (HAdic.extend (pairEval φ φ' hc)),
      map_mul (HAdic.extend (pairEval φ φ' hc)), HAdic.extend_scalarSeries,
          (pairEval_legSeries _ _ hc _).1,
      (pairEval_legSeries _ _ hc _).2, hev.map_scalar, map_mul, hev.map_rootVectorE hq,
      hev'.map_rootVectorF hq, smul_pow, (hπ _ _).mul_pow, map_pow, map_pow]
  have hyN : y ^ N = 0 := hι (by rw [hv, (hN r).1, zero_mul, smul_zero, map_zero])
  rw [qExp_eq_sum hy _ hyN, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hev.map_scalar, hv, smul_smul, hev.map_qExpCoeff hq]

end Evaluates

/-- The value of the R-matrix: the quasi-R-matrix of the word times the exponential of the values
of the Cartan part. -/
theorem Evaluates.map_drinfeldJimboRSeries [Fintype I] [DecidableEq I] {L : Type*} [Field L]
    {A : Type*} [Ring A] [Algebra L A] {D : CartanDatum I} {q : Lˣ} {σ : PowerSeries k →+* L}
    {ι : PowerSeries B →+* A} {φ φ' : Free I k →ₐ[k] PowerSeries B}
    {π π' : QuantumGroup D.rootLattice q →ₐ[L] A} {h h' : I → B}
    (hev : Evaluates D (D.doubledScaling k) q σ ι φ π h)
    (hev' : Evaluates D (D.doubledScaling k) q σ ι φ' π' h')
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hc : ∀ x y, Commute (φ x) (φ' y))
    (hι : Function.Injective ι) {N : ℕ} {w : List I}
    (hN : QuantumGroup.IsRootNilpotent π π' N w) (hπ : ∀ x y, Commute (π x) (π' y)) :
    ι (HAdic.extend (pairEval φ φ' hc) (drinfeldJimboRSeries k D w)) =
      QuantumGroup.quasiRMatrix π π' N w *
        ι (expSeries (k := k) (∑ i, ∑ j,
          algebraMap ℚ k ((D.d i : ℚ) * (Matrix.of fun i j ↦ ((D.d i : ℤ) * D.a i j : ℚ))⁻¹ i j *
            D.d j) • (h i * h' j))) := by
  rw [drinfeldJimboRSeries, map_mul, map_mul, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn, QuantumGroup.quasiRMatrix]
  congr 1
  · refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
    exact hev.map_qExp_root hev' hq hc hι hN hπ r
  · refine congrArg ι (extend_expSeries_of_apply _ ?_)
    have hpair : ∀ i j, pairEval φ φ' hc (cartanPair i j) = PowerSeries.C (h i * h' j) :=
      fun i j ↦ by
      rw [cartanPair, map_mul, pairEval_single, pairEval_single]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hev.action_H, hev'.action_H, map_mul]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hpair]
    exact (map_smul (constSeries k B) _ _).symm

end Canon.FormalQuantumGroup

end
