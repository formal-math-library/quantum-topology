import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Sandwich
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GramMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Relations
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootVectorWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.IdempotentedCommutation
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence

/-!
# The ribbon element as a merged crossing

The sum `∑ F_n K_n r₀ E_n` is `∑ a g b` for `R⁻¹ = Θ D⁻¹ = ∑ a ⊗ b`: a root vector of weight `β`
moves across `D⁻¹` at the cost of `K_β` in the other leg, and `D⁻¹` multiplied out is the
exponential of the Cartan part.

## Main statements

* `Canon.FormalQuantumGroup.hasAdicSum_quasiRMatrix`: the quasi-R-matrix as a sum of its terms.
* `Canon.FormalQuantumGroup.IsStandardData.rootMerge_rMatrix_inv_balanced`: the merged crossing
  around the balanced element is the ribbon element.
-/

open scoped TensorProduct
open PowerSeries Finset

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ} {N : ℕ}

variable (a d N) in
/-- The constants of a power of `U_√ℏ`. -/
def rootConst : (⨂[k] _ : Fin N, Free I k) →ₐ[k] RootPower a d N :=
  (rootMk a d N).comp (constSeries k _)

theorem rootConst_apply (x : ⨂[k] _ : Fin N, Free I k) :
    rootConst a d N x = rootMk a d N (C x) := rfl

theorem rootConst_inLeg (i : Fin N) (x : Free I k) :
    rootConst a d N (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin N ↦ Free I k) i x) =
      rootLeg a d i (FormalQuantumGroup.mk a d (C x)) := by
  rw [rootLeg_mk, legSeries_C_apply, HAdic.squareParameter_C]
  rfl

omit [Algebra ℚ k] in
/-- Scalars come out of a product read backwards. -/
theorem prod_reverse_ofFn_smul {A : Type*} [Ring A] [Algebra (PowerSeries k) A] : ∀ {n : ℕ}
    (c : Fin n → PowerSeries k) (v : Fin n → A),
    (List.ofFn fun r ↦ c r • v r).reverse.prod = (∏ r, c r) • (List.ofFn v).reverse.prod
  | 0, c, v => by simp
  | n + 1, c, v => by
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, Fin.prod_univ_succ]
    rw [prod_reverse_ofFn_smul (fun r ↦ c r.succ) fun r ↦ v r.succ, smul_mul_smul_comm,
      mul_comm (c 0)]

/-- The class of a series in `ℏ` only depends on the classes of its coefficients. -/
theorem rootMk_squareParameter_eq_of_rootConst {u v : PowerSeries (⨂[k] _ : Fin N, Free I k)}
    (h : mapAlgHom (rootConst a d N) u = mapAlgHom (rootConst a d N) v) :
    rootMk a d N (HAdic.squareParameter (k := k) u) =
      rootMk a d N (HAdic.squareParameter (k := k) v) := by
  have hm : ∀ m, rootMk a d N (C (coeff m u)) = rootMk a d N (C (coeff m v)) := fun m ↦ by
    simpa [mapAlgHom_apply, rootConst_apply] using congrArg (coeff m) h
  refine hasAdicSum_rootPower_unique (hasAdicSum_rootMk _) ?_
  convert hasAdicSum_rootMk (a := a) (d := d) (HAdic.squareParameter (k := k) v) using 2 with m
  rw [HAdic.coeff_squareParameter, HAdic.coeff_squareParameter]
  split_ifs
  · rw [hm]
  · rfl

/-- The exponential of a constant is the sum of its powers. -/
theorem hasAdicSum_expSeries (x : ⨂[k] _ : Fin N, Free I k) :
    HasAdicSum (X : PowerSeries k)
      (fun m : ℕ ↦ (if Even m then algebraMap ℚ k (1 / (m / 2).factorial) else 0) •
        (X : PowerSeries k) ^ m • rootConst a d N x ^ (m / 2))
      (rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k) x))) := by
  convert hasAdicSum_rootMk (a := a) (d := d)
    (HAdic.squareParameter (k := k) (expSeries (k := k) x)) using 2 with m
  rw [HAdic.coeff_squareParameter]
  split_ifs
  · simp only [expSeries, coeff_mk, ← smul_constant, map_smul, map_pow, rootConst_apply, one_div]
    rw [smul_comm]
  · simp

/-- What moves a constant to another moves their exponentials to one another. -/
theorem semiconjBy_expSeries {u : RootPower a d N} {x y : ⨂[k] _ : Fin N, Free I k}
    (h : SemiconjBy u (rootConst a d N x) (rootConst a d N y)) :
    SemiconjBy u (rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k) x)))
      (rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k) y))) := by
  refine hasAdicSum_rootPower_unique
    ((hasAdicSum_expSeries x).map (LinearMap.mulLeft (PowerSeries k) u)) ?_
  convert (hasAdicSum_expSeries y).map (LinearMap.mulRight (PowerSeries k) u) using 2 with m
  · simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_smul_comm, smul_mul_assoc,
      (h.pow_right (m / 2)).eq]
  · rfl

/-- The exponential of a sum of commuting constants. -/
theorem rootMk_expSeries_add {x y : ⨂[k] _ : Fin N, Free I k}
    (h : Commute (rootConst a d N x) (rootConst a d N y)) :
    rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k) (x + y))) =
      rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k) x)) *
        rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k) y)) := by
  rw [← map_mul, ← map_mul]
  refine rootMk_squareParameter_eq_of_rootConst ?_
  rw [map_mul, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply,
    map_add, expSeries_add_of_commute h]

/-- A series in a leg of the exponential of a constant. -/
theorem rootLeg_mk_expSeries (i : Fin N) (x : Free I k) :
    rootLeg a d i (FormalQuantumGroup.mk a d (expSeries (k := k) x)) =
      rootMk a d N (HAdic.squareParameter (k := k) (expSeries (k := k)
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin N ↦ Free I k) i x))) := by
  rw [rootLeg_mk, legSeries, mapAlgHom_expSeries_apply]

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- The quasi-R-matrix is the sum of its terms. -/
theorem hasAdicSum_quasiRMatrix {D : CartanDatum I} {w : List I}
    (hzero : ∀ (n : Fin w.length → ℕ) (m : ℕ), m < ∑ r, n r →
      coeff m (quasiRTerm D.a d w n) = 0) :
    HasAdicSum (X : PowerSeries k)
      (fun n ↦ rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRTerm D.a d w n)))
      (rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRMatrix D.a d w))) := by
  classical
  intro K
  set s : Finset (Fin w.length → ℕ) := Fintype.piFinset fun _ ↦ range K
  refine ⟨s, fun s' h' ↦ ?_⟩
  have hdvd : (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) ^ K ∣
      quasiRMatrix D.a d w - ∑ n ∈ s', quasiRTerm D.a d w n := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum, sub_eq_zero, quasiRMatrix, coeff_mk]
    refine (sum_bij_ne_zero (fun (n : Fin w.length → Fin (m + 1)) _ _ ↦ fun r ↦ (n r : ℕ))
      (fun n _ _ ↦ h' ?_) (fun n _ _ n' _ _ e ↦ ?_) (fun n _ hn ↦ ?_) fun n _ _ ↦ rfl)
    · simp only [s, Fintype.mem_piFinset, mem_range]
      intro r
      have := (n r).isLt
      omega
    · exact funext fun r ↦ Fin.ext (congrFun e r)
    · refine ⟨fun r ↦ ⟨n r, ?_⟩, mem_univ _, hn, rfl⟩
      by_contra hlt
      exact hn (hzero n m ((not_lt.1 hlt).trans
        (single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (mem_univ r))))
  obtain ⟨v, hv⟩ := hdvd
  refine ⟨(X : PowerSeries k) ^ K • rootMk D.a d 2 (HAdic.squareParameter (k := k) v), ?_⟩
  rw [← map_sum, ← map_sum, ← map_sub, ← map_sub, hv, map_mul, HAdic.squareParameter_X_pow,
    ← X_pow_smul_rootMk, smul_smul, ← pow_add, two_mul]

omit [Fintype I] in
/-- A term of the quasi-R-matrix is the clasp factor times `ℏ` to its degree times its divided
powers of root vectors in the two legs. -/
theorem rootMk_quasiRTerm {D : CartanDatum I} {w : List I} (n : Fin w.length → ℕ) :
    rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRTerm D.a d w n)) =
      (HAdic.squareParameter (k := k) (claspFactor d w n) * X ^ (2 * ∑ r, n r)) •
        (rootLeg D.a d 0 (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
            (invFactorial d (w.get r) (n r)) * rootVectorF D.a d w r ^ n r).reverse.prod *
          rootLeg D.a d 1 (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
            (invFactorial d (w.get r) (n r)) * rootVectorE D.a d w r ^ n r).reverse.prod) := by
  have hlist : ∀ v : Fin w.length → FormalQuantumGroup D.a d,
      (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
        (invFactorial d (w.get r) (n r)) * v r ^ n r).reverse.prod =
      (∏ r, invFactorial d (w.get r) (n r)) • (List.ofFn fun r ↦ v r ^ n r).reverse.prod :=
    fun v ↦ by
    simp only [← Algebra.smul_def]
    exact prod_reverse_ofFn_smul _ _
  have hsq : ∀ s : PowerSeries k, HAdic.squareParameter (k := k)
      (scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) s) =
        scalarSeries (HAdic.squareParameter (k := k) s) := fun s ↦ by
    ext m
    simp only [HAdic.coeff_squareParameter, scalarSeries, PowerSeries.coeff_map]
    split_ifs <;> simp
  have hq : ∀ (i : I) (m : ℕ),
      ((q d i : PowerSeries k) - (((q d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ m =
        invFactorial d i m * ∏ j ∈ range m, ((q d i : PowerSeries k) ^ (j + 1) -
          (((q d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (j + 1)) := fun i m ↦ by
    have e : qFactorial (q d i) m * ((q d i : PowerSeries k) -
        (((q d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ m =
        ∏ j ∈ range m, ((q d i : PowerSeries k) ^ (j + 1) -
          (((q d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) ^ (j + 1)) := by
      rw [qFactorial, ← card_range m, ← prod_const, card_range, ← prod_mul_distrib]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [mul_comm, sub_inv_mul_qInt, zpow_natCast, zpow_neg, zpow_natCast,
        Units.val_pow_eq_pow_val,
        ← inv_pow, Units.val_pow_eq_pow_val]
    rw [← e, ← mul_assoc, invFactorial_mul_qFactorial, one_mul]
  have hs : HAdic.squareParameter (k := k) (claspFactor d w n) * X ^ (2 * ∑ r, n r) *
      (HAdic.squareParameter (k := k) (∏ r, invFactorial d (w.get r) (n r)) *
        HAdic.squareParameter (k := k) (∏ r, invFactorial d (w.get r) (n r))) =
      HAdic.squareParameter (k := k) (∏ r, (-1) ^ n r *
        ((q d (w.get r) ^ (-((n r).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
        invFactorial d (w.get r) (n r) *
        ((q d (w.get r) : PowerSeries k) -
          (((q d (w.get r))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ n r) := by
    rw [← HAdic.squareParameter_X_pow (k := k) (A := k), ← map_mul, ← map_mul, ← map_mul,
      claspFactor_mul_X_pow,
      ← prod_mul_distrib, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun r _ ↦ ?_
    rw [hq]
    ring
  rw [hlist, hlist, rootLeg_smul, rootLeg_smul, smul_mul_smul_comm, smul_smul, hs, quasiRTerm,
    map_mul, map_mul, hsq, ← algebraMap_rootPower, ← Algebra.smul_def, map_mul, map_mul,
    ← rootLeg_mk, ← rootLeg_mk]
  simp only [rootVectorE, rootVectorF, map_list_prod, List.map_reverse, List.map_ofFn,
    Function.comp_def, map_pow]

namespace IsStandardData

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {d : I → kˣ} {D : CartanDatum I}
  {w : List I} (h : IsStandardData D d w)
include h

/-- A product of root vectors `E` passes `H` at the cost of its weight. -/
theorem H_mul_pbwE (n : Fin w.length → ℕ) (j : I) :
    H D.a d j * (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
        (invFactorial d (w.get r) (n r)) * rootVectorE D.a d w r ^ n r).reverse.prod -
      (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
        (invFactorial d (w.get r) (n r)) * rootVectorE D.a d w r ^ n r).reverse.prod * H D.a d j =
      (D.rootLattice.coroot j (∑ r, n r • D.wordRoot w r) : k) •
        (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
          (invFactorial d (w.get r) (n r)) * rootVectorE D.a d w r ^ n r).reverse.prod := by
  have hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[k] FormalQuantumGroup D.a d, ∀ u,
      f (FormalQuantumGroup.mk D.a d u) =
        FormalQuantumGroup.mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := fun i ↦ by
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling h.isFiniteType (one_ne_zero (α := k))
      (fun j ↦ by rw [one_mul]; exact h.coe_scaling j) i
    exact ⟨T.restrictScalars k, hT⟩
  simpa [pbwMonomial] using H_mul_pbwMonomial_of_descent hT w 0 n 0 j

/-- The inverse Cartan factor passes an element of weight `γ` in the second leg at the cost of
`K γ` in the first. -/
theorem rootLeg_mul_cartanFactor {γ : I →₀ ℤ} {x : FormalQuantumGroup D.a d}
    (hx : ∀ j, H D.a d j * x - x * H D.a d j = (D.rootLattice.coroot j γ : k) • x) :
    rootLeg D.a d (1 : Fin 2) x *
        rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹))) =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹))) *
        rootLeg D.a d 0 (K D.a d γ) * rootLeg D.a d 1 x := by
  set G := (gramMatrix D.a d)⁻¹ with hG
  set Y : ⨂[k] _ : Fin 2, Free I k := algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-G) i j • cartanPair i j
  set Z : ⨂[k] _ : Fin 2, Free I k :=
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (cartanSymbol d γ)
  set H₀ := fun j ↦ rootLeg D.a d (0 : Fin 2) (H D.a d j)
  set H₁ := fun j ↦ rootLeg D.a d (1 : Fin 2) (H D.a d j)
  have hY : rootConst D.a d 2 Y =
      algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-G) i j • (H₀ i * H₁ j) := by
    simp only [Y, map_smul, map_sum, cartanPair, map_mul, rootConst_inLeg]
    rfl
  -- the weight in the coordinates of the Cartan factor
  have hcoroot : ∀ i, ∑ j, G i j * (D.rootLattice.coroot j γ : k) = (γ i : k) * (d i : k) := by
    intro i
    have hg : ∀ j, ∑ l, gramMatrix D.a d j l * ((γ l : k) * (d l : k)) =
        (D.rootLattice.coroot j γ : k) := fun j ↦ by
      conv_rhs => rw [← Finsupp.univ_sum_single γ]
      rw [map_sum, Int.cast_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      have hs := symmetrizes_scaling h j l
      have hu : (d j : k) * (d j : k)⁻¹ = 1 := mul_inv_cancel₀ (d j).ne_zero
      simp [gramMatrix, CartanDatum.rootLattice, Finsupp.linearCombination_single]
      linear_combination (-(γ l : k) * (d j : k)⁻¹) * hs + (γ l : k) * (D.a j l : k) * hu
    simp only [← hg, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, ← Matrix.mul_apply, hG,
      Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix h.isFiniteType d), Matrix.one_apply,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  have hZ : rootConst D.a d 2 Z = algebraMap ℚ k (1 / 2) •
      ∑ i, ∑ j, (G i j * (D.rootLattice.coroot j γ : k)) • H₀ i := by
    simp only [Z, rootConst_inLeg, cartanSymbol, map_sum, map_smul, ← sum_smul, hcoroot,
      smul_sum, smul_smul, half]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show algebraMap ℚ k (1 / 2) * ((γ i : k) * (d i : k)) =
      (γ i : k) * (algebraMap ℚ k (1 / 2) * (d i : k)) by ring]
    rfl
  have hHH : ∀ (l l' : Fin 2) (i j : I), Commute (rootLeg D.a d l (H D.a d i))
      (rootLeg D.a d l' (H D.a d j)) := fun l l' i j ↦ by
    by_cases hll : l = l'
    · subst hll
      exact (commute_H D.a d i j).map _
    · exact commute_of_mem_legSupp (by simpa using hll) (rootLeg_mem_legSupp l _)
        (rootLeg_mem_legSupp l' _)
  have hcomm : Commute (rootConst D.a d 2 Y) (rootConst D.a d 2 Z) := by
    rw [hY, hZ]
    refine ((Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun j _ ↦
      Commute.sum_right _ _ _ fun i' _ ↦ Commute.sum_right _ _ _ fun j' _ ↦
        ?_).smul_left _).smul_right _
    exact (((hHH 0 0 i i').mul_left (hHH 1 0 j i')).smul_left _).smul_right _
  have hxH : ∀ j, rootLeg D.a d (1 : Fin 2) x * H₁ j =
      (H₁ j - algebraMap k _ (D.rootLattice.coroot j γ : k)) * rootLeg D.a d 1 x := fun j ↦ by
    rw [sub_mul, ← Algebra.smul_def, ← map_mul, ← map_mul, ← map_smul, ← map_sub]
    congr 1
    rw [← hx j]
    abel
  have hsemi : SemiconjBy (rootLeg D.a d (1 : Fin 2) x) (rootConst D.a d 2 Y)
      (rootConst D.a d 2 (Y + Z)) := by
    rw [SemiconjBy, map_add, hY, hZ, ← smul_add, ← sum_add_distrib, mul_smul_comm, smul_mul_assoc,
      mul_sum, sum_mul]
    refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
    rw [← sum_add_distrib, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    have hc : Commute (rootLeg D.a d (1 : Fin 2) x) (H₀ i) :=
      commute_of_mem_legSupp (by simp) (rootLeg_mem_legSupp 1 _) (rootLeg_mem_legSupp 0 _)
    rw [mul_smul_comm, ← mul_assoc, hc.eq, mul_assoc, hxH, sub_mul, mul_sub, smul_sub,
      ← Algebra.smul_def, mul_smul_comm, smul_smul, add_mul, smul_mul_assoc, smul_mul_assoc,
      Matrix.neg_apply, neg_smul, neg_smul, mul_assoc, sub_eq_add_neg]
    simp
  rw [cartanFactor, (semiconjBy_expSeries hsemi).eq, rootMk_expSeries_add hcomm,
    K_eq_mk, rootLeg_mk_expSeries]

omit h in
/-- The inverse Cartan factor multiplied out is the exponential of the Cartan part. -/
theorem rootMerge_cartanFactor :
    rootMerge D.a d (0 : Fin 2) 1
        (rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹)))) =
      rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (expSeries (k := k)
        (algebraMap ℚ k (-1 / 2) • ∑ i, ∑ j,
          (gramMatrix D.a d)⁻¹ i j • (freeH i * freeH j)))) := by
  set G := (gramMatrix D.a d)⁻¹
  set Y : ⨂[k] _ : Fin 2, Free I k := algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-G) i j • cartanPair i j
  set Q : Free I k := algebraMap ℚ k (-1 / 2) • ∑ i, ∑ j, G i j • (freeH i * freeH j)
  set H₀ := fun j ↦ rootLeg D.a d (0 : Fin 2) (H D.a d j)
  set H₁ := fun j ↦ rootLeg D.a d (1 : Fin 2) (H D.a d j)
  have hY : rootConst D.a d 2 Y =
      algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-G) i j • (H₀ i * H₁ j) := by
    simp only [Y, map_smul, map_sum, cartanPair, map_mul, rootConst_inLeg]
    rfl
  have hQ : rootConst D.a d 2
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 Q) =
      algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, (-G) i j • (H₀ i * H₀ j) := by
    simp only [Q, map_smul, map_sum, map_mul, rootConst_inLeg, Matrix.neg_apply, neg_smul,
      sum_neg_distrib, smul_neg]
    rw [← neg_smul, ← map_neg]
    norm_num
    rfl
  let M : RootPower D.a d 2 →ₗ[PowerSeries k] RootPower D.a d 2 :=
    { toFun := rootMerge D.a d 0 1
      map_add' := map_add _
      map_smul' := rootMerge_smul zero_ne_one }
  have hMk : ∀ (c : k) (z : RootPower D.a d 2),
      rootMerge D.a d 0 1 (c • z) = c • rootMerge D.a d 0 1 z := fun c z ↦ by
    rw [← algebraMap_smul (PowerSeries k) c z, rootMerge_smul zero_ne_one,
      algebraMap_smul]
  have hHH : ∀ (l l' : Fin 2) (i j : I), Commute (rootLeg D.a d l (H D.a d i))
      (rootLeg D.a d l' (H D.a d j)) := fun l l' i j ↦ by
    by_cases hll : l = l'
    · subst hll
      exact (commute_H D.a d i j).map _
    · exact commute_of_mem_legSupp (by simpa using hll) (rootLeg_mem_legSupp l _)
        (rootLeg_mem_legSupp l' _)
  have hpow : ∀ m : ℕ, rootMerge D.a d 0 1 (rootConst D.a d 2 Y ^ m) =
      rootConst D.a d 2
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 Q) ^ m := by
    intro m
    induction m with
    | zero => simp [rootMerge_one]
    | succ m ih =>
      rw [pow_succ, pow_succ, hQ, hY, mul_smul_comm, hMk, mul_smul_comm, mul_sum, map_sum,
        mul_sum, ← hY, ← hQ]
      refine congrArg _ (sum_congr rfl fun i _ ↦ ?_)
      rw [mul_sum, map_sum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have hc : Commute (rootConst D.a d 2 Y) (H₀ i) := by
        rw [hY]
        exact (Commute.sum_left _ _ _ fun i' _ ↦ Commute.sum_left _ _ _ fun j' _ ↦
          ((hHH 0 0 i' i).mul_left (hHH 1 0 j' i)).smul_left _).smul_left _
      have hc' : Commute (rootConst D.a d 2
          (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 Q)) (H₀ i) := by
        rw [hQ]
        exact (Commute.sum_left _ _ _ fun i' _ ↦ Commute.sum_left _ _ _ fun j' _ ↦
          ((hHH 0 0 i' i).mul_left (hHH 0 0 j' i)).smul_left _).smul_left _
      rw [mul_smul_comm, hMk, mul_smul_comm, ← mul_assoc, ← mul_assoc, (hc.pow_left m).eq,
        rootMerge_mul_right _ (zero_ne_one : (0 : Fin 2) ≠ 1)
          (rootLeg_mem_legSupp (1 : Fin 2) _) (by simp),
        rootMerge_mul_left _ zero_ne_one (rootLeg_mem_legSupp (0 : Fin 2) _) (by simp), ih,
        (hc'.pow_left m).eq, rootMerge_rootLeg zero_ne_one one_ne_zero, if_pos rfl]
  rw [cartanFactor, rootLeg_mk_expSeries]
  refine hasAdicSum_rootPower_unique ((hasAdicSum_expSeries Y).map M) ?_
  convert hasAdicSum_expSeries (a := D.a) (d := d)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 Q) using 2 with m
  rw [show M _ = rootMerge D.a d 0 1 _ from rfl, hMk, rootMerge_smul zero_ne_one, hpow]

/-- The inverse R-matrix multiplied out around the balanced element is the ribbon element. -/
theorem rootMerge_rMatrix_inv_balanced :
    rootMerge D.a d (0 : Fin 2) 1 ((↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) *
        rootPlace D.a d (singleLeg 0) (rootBalanced D d w 1)) =
      rootPlace D.a d (singleLeg 0) (ribbonUnit h : RootPower D.a d 1) := by
  have hzero : ∀ (n : Fin w.length → ℕ) (m : ℕ), m < ∑ r, n r →
      coeff m (quasiRTerm D.a d w n) = 0 := fun n m hm ↦ by
    obtain ⟨c, hc⟩ := exists_quasiRTerm_eq (D := D) (d := d) n
    rw [hc, coeff_scalarSeries_mul]
    refine sum_eq_zero fun p hp ↦ ?_
    have := mem_antidiagonal.1 hp
    rw [coeff_X_pow_mul', if_neg (by omega), zero_smul]
  let M : RootPower D.a d 2 →ₗ[PowerSeries k] RootPower D.a d 2 :=
    { toFun := rootMerge D.a d 0 1
      map_add' := map_add _
      map_smul' := rootMerge_smul zero_ne_one }
  have hg : rootPlace D.a d (singleLeg (0 : Fin 2)) (rootBalanced D d w 1) =
      rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)) := by
    rw [rootBalanced, rootPlace_rootLeg]
    rfl
  rw [coe_rootRMatrix_inv, rMatrixInvSeries, map_mul (HAdic.squareParameter (k := k)),
    map_mul (rootMk D.a d 2), hg]
  set Dinv := rootMk D.a d 2
    (HAdic.squareParameter (k := k) (cartanFactor (-(gramMatrix D.a d)⁻¹))) with hDinv
  set g := FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)
  refine hasAdicSum_rootPower_unique
    ((((hasAdicSum_quasiRMatrix hzero).map (LinearMap.mulRight (PowerSeries k) Dinv)).map
      (LinearMap.mulRight (PowerSeries k) (rootLeg D.a d 0 g))).map M) ?_
  convert ((isRibbonSum_ribbonUnit h).2).map
    (rootPlace D.a d (singleLeg (0 : Fin 2))).toLinearMap using 2 with n
  swap
  · rfl
  simp only [LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_smul, rootPlace_rootLeg,
    show singleLeg (0 : Fin 2) (0 : Fin 1) = 0 from rfl]
  rw [show M _ = rootMerge D.a d 0 1 _ from rfl, rootMk_quasiRTerm, smul_mul_assoc, smul_mul_assoc,
    rootMerge_smul zero_ne_one]
  congr 1
  set A := (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
    (invFactorial d (w.get r) (n r)) * rootVectorF D.a d w r ^ n r).reverse.prod with hA
  set B := (List.ofFn fun r ↦ algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
    (invFactorial d (w.get r) (n r)) * rootVectorE D.a d w r ^ n r).reverse.prod with hB
  set κ := K D.a d (∑ r, n r • D.wordRoot w r)
  have h10 : Commute (rootLeg D.a d (1 : Fin 2) B) (rootLeg D.a d 0 g) :=
    commute_of_mem_legSupp (by simp) (rootLeg_mem_legSupp 1 _) (rootLeg_mem_legSupp 0 _)
  have hHg : ∀ γ j, Commute (H D.a d j) (K D.a d γ) := fun γ j ↦ commute_H_K γ j
  have hgK : g = K D.a d (-∑ r, D.wordRoot w r) := by
    rw [K_eq_mk, cartanSymbol]
    refine congrArg _ (congrArg (expSeries (k := k)) ?_)
    refine sum_congr rfl fun i _ ↦ ?_
    simp
  have hDg : Commute Dinv (rootLeg D.a d (0 : Fin 2) (κ * g)) := by
    refine (semiconjBy_expSeries (u := rootLeg D.a d (0 : Fin 2) (κ * g)) ?_).symm
    rw [cartanFactor] at hDinv
    have hc : ∀ j, Commute (κ * g) (H D.a d j) := fun j ↦ by
      rw [hgK]
      exact ((hHg _ j).mul_right (hHg _ j)).symm
    simp only [map_smul, map_sum, cartanPair, map_mul, rootConst_inLeg]
    rw [← map_mul (rootLeg D.a d (0 : Fin 2)) κ g]
    refine Commute.smul_right (Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
      Commute.smul_right ?_ _) _
    refine Commute.mul_right ((hc i).map (rootLeg D.a d (0 : Fin 2))) ?_
    exact commute_of_mem_legSupp (by simp) (rootLeg_mem_legSupp 0 _) (rootLeg_mem_legSupp 1 _)
  rw [show rootLeg D.a d (0 : Fin 2) A * rootLeg D.a d 1 B * Dinv * rootLeg D.a d 0 g =
      rootLeg D.a d 0 A * (rootLeg D.a d 0 (κ * g) * Dinv * rootLeg D.a d 1 B) by
    have e := h.rootLeg_mul_cartanFactor (h.H_mul_pbwE n)
    rw [← hB, ← hDinv] at e
    rw [← hDg.eq, mul_assoc (rootLeg D.a d 0 A), e, map_mul]
    simp only [κ, mul_assoc, h10.eq],
    rootMerge_mul_left _ zero_ne_one (rootLeg_mem_legSupp (0 : Fin 2) _) (by simp),
    rootMerge_mul_right _ (zero_ne_one : (0 : Fin 2) ≠ 1) (rootLeg_mem_legSupp (1 : Fin 2) _)
      (by simp),
    rootMerge_mul_left _ zero_ne_one (rootLeg_mem_legSupp (0 : Fin 2) _) (by simp),
    rootMerge_cartanFactor, rootMerge_rootLeg zero_ne_one one_ne_zero, if_pos rfl]
  simp only [← map_mul]
  congr 1
  rw [pbwMonomial, pbwMonomial, ribbonCartan, hgK, hA, hB]
  simp [κ, mul_assoc]

end IsStandardData

end Canon.FormalQuantumGroup

end
