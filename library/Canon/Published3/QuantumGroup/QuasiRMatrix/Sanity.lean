/-
Tests for the quasi-R-matrix along a word.
-/
import Canon.Published3.QuantumGroup.QuasiRMatrix
import Canon.QuantumGroup.LusztigRepQuasiR.Sanity
import Canon.Lemmas.QuantumGroup.PBW.DividedChevalley
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.QuantumGroup.RMatrix.ProductFormula
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided

/-!
# Tests for the quasi-R-matrix along a word

* `isQuasiRMatrix_quasiRMatrix`: along a reduced word of the longest element, for a Cartan datum of
  finite type and `q` not a root of unity, it is the quasi-R-matrix of the quantum group: its
  component of degree `0` is `1 ⊗ 1` and it intertwines the coproduct and its bar conjugate.
* `quasiRMatrix_eq_quasiRMatrix`: so it does not depend on the word.
* `quasiRMatrix_singleton`, `quasiRMatrix_singleton_root`: its values for a word with one letter.
* `quasiRMatrix_nil`, `quasiRMatrix_nil_of_ne`: its values for the empty word.
-/

namespace Published3.QuasiRMatrixSanity

open _root_.QuantumGroup TensorProduct

section Reverse

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The square `σ ⊗ σ` of the anti-involution `σ` reverses products. -/
theorem map_sigma_mul (x y : Uq k q (RootDatum.rootLattice C) ⊗[k]
    Uq k q (RootDatum.rootLattice C)) :
    TensorProduct.map (Uq.sigma k q (RootDatum.rootLattice C))
        (Uq.sigma k q (RootDatum.rootLattice C)) (x * y) =
      TensorProduct.map (Uq.sigma k q (RootDatum.rootLattice C))
          (Uq.sigma k q (RootDatum.rootLattice C)) y *
        TensorProduct.map (Uq.sigma k q (RootDatum.rootLattice C))
          (Uq.sigma k q (RootDatum.rootLattice C)) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, mul_add]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, add_mul]
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, Uq.sigma_mul]

/-- The anti-involution `σ` maps the span of the words of degree `ν` in the `E i`, or in the
`F i`, into itself. -/
theorem sigma_mem_monomialSpan {x : I → Uq k q (RootDatum.rootLattice C)}
    (hx : ∀ i, Uq.sigma k q (RootDatum.rootLattice C) (x i) = x i) {ν : I →₀ ℤ}
    {u : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ Uq.monomialSpan k q C x ν) :
    Uq.sigma k q (RootDatum.rootLattice C) u ∈ Uq.monomialSpan k q C x ν := by
  unfold Uq.monomialSpan at hu ⊢
  induction hu using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨l, hl, rfl⟩ := ht
    refine Submodule.subset_span ⟨l.reverse, ?_, ?_⟩
    · rw [← hl, List.map_reverse, List.sum_reverse]
    · rw [Uq.sigma_list_prod, List.map_reverse, List.map_map]
      exact congrArg (fun l' => List.prod (List.reverse l'))
        (List.map_congr_left fun i _ => hx i)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- The square `σ ⊗ σ` maps a quasi-R-matrix to a quasi-R-matrix. -/
theorem isQuasiRMatrix_map_sigma {Θ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k]
    Uq k q (RootDatum.rootLattice C)} (h : Uq.IsQuasiRMatrix k q C Θ) :
    Uq.IsQuasiRMatrix k q C fun ν =>
      TensorProduct.map (Uq.sigma k q (RootDatum.rootLattice C))
        (Uq.sigma k q (RootDatum.rootLattice C)) (Θ ν) := by
  refine ⟨?_, fun ν => ?_, fun ν i => ?_, fun ν i => ?_⟩
  · simp only [h.zero, Algebra.TensorProduct.one_def, TensorProduct.map_tmul, Uq.sigma_one]
  · have h1 := h.mem_span ν
    dsimp only
    generalize Θ ν = t at h1 ⊢
    induction h1 using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ht
      exact Submodule.subset_span ⟨_, sigma_mem_monomialSpan Uq.sigma_F hx, _,
        sigma_mem_monomialSpan Uq.sigma_E hy, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  · have h1 := congrArg (TensorProduct.map (Uq.sigma k q (RootDatum.rootLattice C))
      (Uq.sigma k q (RootDatum.rootLattice C))) (h.comul_E_mul ν i)
    simp only [map_add, map_sigma_mul, TensorProduct.map_tmul, Uq.sigma_E, Uq.sigma_K,
      Uq.sigma_one, neg_neg] at h1
    exact h1.symm
  · have h1 := congrArg (TensorProduct.map (Uq.sigma k q (RootDatum.rootLattice C))
      (Uq.sigma k q (RootDatum.rootLattice C))) (h.comul_F_mul ν i)
    simp only [map_add, map_sigma_mul, TensorProduct.map_tmul, Uq.sigma_F, Uq.sigma_K,
      Uq.sigma_one, neg_neg] at h1
    exact h1.symm

end Reverse

section LongestWord

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The scalars of a product in the opposite order can be moved to the front. -/
theorem prod_reverse_ofFn_smul {A : Type*} [Ring A] [Algebra k A] {t : ℕ} (c : Fin t → k)
    (z : Fin t → A) : (List.ofFn fun r => c r • z r).reverse.prod =
      (∏ r, c r) • (List.ofFn z).reverse.prod := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.reverse_cons, List.prod_append,
      List.prod_append, ih, List.prod_singleton, List.prod_singleton, Fin.prod_univ_succ,
      smul_mul_smul_comm, mul_comm (c 0)]

/-- The decreasing ordered monomial in the root vectors `E_r` is the product of the quantum
factorials of its exponents times the ordered monomial in the divided powers. -/
theorem prod_pow_eq_smul_posDividedMonomial [DecidableEq I] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (w : List I) (m : Fin w.length → ℕ) :
    (List.ofFn fun r => Uq.posRootVector k q C w r ^ m r).reverse.prod =
      (∏ r, qFactorial (q ^ C.d (w.get r)) (m r)) • Uq.posDividedMonomial k q C w m := by
  have h : ∀ r, Uq.posRootVector k q C w r ^ m r = qFactorial (q ^ C.d (w.get r)) (m r) •
      dividedPowerB (q ^ C.d (w.get r)) (Uq.posRootVector k q C w r) (m r) := fun r =>
    (qFactorial_smul_dividedPower _ _ (KBinomial.qFactorial_ne_zero (fun j hj h => by
      rw [← pow_mul] at h
      exact hq _ (Nat.mul_ne_zero (C.d_pos _).ne' hj) h) _)).symm
  simp only [h]
  exact prod_reverse_ofFn_smul _ _

/-- The scalar of one position: the coefficient of the `q`-exponential at `p = v⁻¹` times the square
of the quantum factorial is `(-1) ^ m v ^ (-m (m - 1) / 2) {m}_v!`. -/
theorem qExpCoeff_mul_qFactorial (v : kˣ) (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (m : ℕ) :
    ((v⁻¹ : kˣ) - (((v⁻¹)⁻¹ : kˣ) : k)) ^ m * (∏ j ∈ Finset.range m,
        ∑ l ∈ Finset.range (j + 1), ((((v⁻¹) ^ (-2 : ℤ) : kˣ) : k)) ^ l)⁻¹ *
        (qFactorial v m * qFactorial v m) =
      (-1) ^ m * ((v ^ (-(m.choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial v m := by
  have h1 := qFactorial_eq_pow_choose_mul_prod v⁻¹ m
  rw [qFactorial_inv] at h1
  have h0 := KBinomial.qFactorial_ne_zero hv m
  set P := ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), ((((v⁻¹) ^ (-2 : ℤ) : kˣ) : k)) ^ l
  have hP : P ≠ 0 := fun hP => h0 (by rw [h1, hP, mul_zero])
  have h2 : P⁻¹ * qFactorial v m = ((v ^ (-(m.choose 2 : ℤ)) : kˣ) : k) := by
    rw [h1, mul_comm, mul_assoc, mul_inv_cancel₀ hP, mul_one, zpow_neg, zpow_natCast, inv_pow]
  have h3 : ((v⁻¹ : kˣ) - (((v⁻¹)⁻¹ : kˣ) : k)) ^ m =
      (-1) ^ m * ((v : k) - ((v⁻¹ : kˣ) : k)) ^ m := by
    rw [← mul_pow, inv_inv]
    congr 1
    ring
  rw [h3, curlyQFactorial_eq_mul_qFactorial, ← h2]
  ring

variable [Fintype I] [DecidableEq I]

/-- **Along a reduced word of the longest element the family is the quasi-R-matrix** of the quantum
group, for a Cartan datum of finite type and `q` not a root of unity. -/
theorem isQuasiRMatrix_quasiRMatrix (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I}
    (hw : C.IsLongestWord w) : Uq.IsQuasiRMatrix k q C (quasiRMatrix k q C w) := by
  have hC := hw.isFiniteType
  have hΘ := Uq.isQuasiRMatrix_quasiFamily (k := k) (q := q) hC hq
  have hσ := Uq.IsQuasiRMatrix.eq hC hq hΘ (isQuasiRMatrix_map_sigma hΘ)
  suffices h : quasiRMatrix k q C w = Uq.quasiFamily q C by rwa [h]
  funext ν
  have hmem : ∀ n, n ∈ Uq.pbwFiber C w ν ↔ ∑ r, n r • C.wordRoot w r = ν := fun n =>
    Uq.mem_pbwFiber hw.1
  have hsum : quasiRMatrix k q C w ν = ∑ n ∈ Uq.pbwFiber C w ν,
      (∏ r, (-1) ^ n r * (((q ^ C.d (w.get r)) ^ (-((n r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) (n r)) •
      (Uq.negDividedMonomial k q C w n ⊗ₜ[k] Uq.posDividedMonomial k q C w n) := by
    rw [quasiRMatrix, ← finsum_mem_coe_finset]
    simp only [Finset.mem_coe, hmem]
  rw [hsum]
  by_cases hν : ∃ l : Multiset I, Uq.multisetRoot C l = ν
  · obtain ⟨l, rfl⟩ := hν
    rw [hσ]
    dsimp only
    rw [Uq.quasiFamily_multisetRoot, Uq.quasiR_eq_sum_pbwFiber hC hq hw, map_smul, map_smul,
      map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_smul, map_smul, Algebra.TensorProduct.comm_tmul, TensorProduct.map_tmul,
      Uq.sigma_sigma, Uq.sigma_sigma]
    have hD := prod_pow_eq_smul_posDividedMonomial (C := C) hq w m
    have hω := Uq.negDividedMonomial_eq_smul_chevalleyHom (C := C) hC hq w m
    have hc := Uq.neg_one_pow_mul_inv_pbwNorm_mul (k := k) q ((hmem m).mp hm)
    have huu : ((∏ r : Fin w.length, ((-1) ^ (Uq.height (C.wordRoot w r) - 1) *
          q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ m r : kˣ) : k) *
        ((∏ r : Fin w.length, ((-1) ^ (Uq.height (C.wordRoot w r) - 1) *
          q ^ (C.dHeight (C.wordRoot w r) - (C.d (w.get r) : ℤ))) ^ m r : kˣ) : k) = 1 := by
      rw [← Units.val_mul, ← Finset.prod_mul_distrib, Finset.prod_eq_one, Units.val_one]
      intro r _
      rw [← mul_pow, mul_mul_mul_comm, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, one_mul,
        ← zpow_add, sub_add_sub_cancel, sub_self, zpow_zero, one_pow]
    have hf : (∏ r, (-1) ^ m r * (((q ^ C.d (w.get r)) ^ (-((m r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (w.get r)) (m r)) =
        (-1) ^ l.card * (Uq.pbwNorm q C w m)⁻¹ *
          ((∏ r : Fin w.length, ((-1) ^ (Uq.height (C.wordRoot w r) - 1) *
            q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r))) ^ m r : kˣ) : k) *
          ((∏ r, qFactorial (q ^ C.d (w.get r)) (m r)) *
            ∏ r, qFactorial (q ^ C.d (w.get r)) (m r)) := by
      rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← qExpCoeff_mul_qFactorial (q ^ C.d (w.get r)) (fun n hn h => by
        rw [← pow_mul] at h
        exact hq _ (Nat.mul_ne_zero (C.d_pos _).ne' hn) h), inv_pow]
    unfold Uq.posRootVector at hD
    rw [hD, hω, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [hf]
    linear_combination ((-1) ^ l.card * (Uq.pbwNorm q C w m)⁻¹ *
      (∏ r, qFactorial (q ^ C.d (w.get r)) (m r)) *
        ∏ r, qFactorial (q ^ C.d (w.get r)) (m r)) * huu
  · rw [Uq.quasiFamily_of_forall_ne fun m hm => hν ⟨m, hm⟩]
    refine Finset.sum_eq_zero fun m hm => absurd ?_ hν
    have h0 : (0 : I →₀ ℤ) ≤ ν := by
      rw [← (hmem m).mp hm]
      exact Finset.sum_nonneg fun r _ =>
        nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 r) _
    obtain ⟨l, hl⟩ := UhB.exists_multiset_count_eq h0
    exact ⟨l, Finsupp.ext fun i => by rw [Uq.multisetRoot_apply, hl]⟩

/-- The family does not depend on the reduced word of the longest element. -/
theorem quasiRMatrix_eq_quasiRMatrix (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    quasiRMatrix k q C w = quasiRMatrix k q C w' :=
  Uq.IsQuasiRMatrix.eq hw.isFiniteType hq (isQuasiRMatrix_quasiRMatrix hq hw)
    (isQuasiRMatrix_quasiRMatrix hq hw')

end LongestWord

section Values

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- Along the empty word the component of degree `0` is `1 ⊗ 1`. -/
theorem quasiRMatrix_nil : quasiRMatrix k q C [] 0 = 1 := by
  have h := finsum_unique (α := Fin 0 → ℕ) fun n => ∑ᶠ _ : ∑ r, n r • C.wordRoot [] r = 0,
    (∏ r : Fin 0, (-1) ^ n r *
      (((q ^ C.d (([] : List I).get r)) ^ (-((n r).choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ C.d (([] : List I).get r)) (n r)) •
      (Uq.negDividedMonomial k q C [] n ⊗ₜ[k] Uq.posDividedMonomial k q C [] n)
  refine h.trans ?_
  rw [finsum_eq_if, if_pos (Fin.sum_univ_zero _), Fin.prod_univ_zero, one_smul]
  rfl

/-- Along the empty word the other components vanish. -/
theorem quasiRMatrix_nil_of_ne {ν : I →₀ ℤ} (hν : ν ≠ 0) : quasiRMatrix k q C [] ν = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun n => ?_
  rw [finsum_eq_if, if_neg fun h => hν (h.symm.trans (Fin.sum_univ_zero _))]

/-- Along the word with the one letter `i` the component of degree `n α_i` is
`(-1) ^ n q_i ^ (-n (n - 1) / 2) {n}_i! F_i ^ (n) ⊗ E_i ^ (n)`. -/
theorem quasiRMatrix_singleton (i : I) (n : ℕ) :
    quasiRMatrix k q C [i] (Finsupp.single i (n : ℤ)) =
      ((-1) ^ n * (((q ^ C.d i) ^ (-(n.choose 2 : ℤ)) : kˣ) : k) *
          curlyQFactorial (q ^ C.d i) n) •
        (dividedPowerB (q ^ C.d i) (Uq.F k q (RootDatum.rootLattice C) i) n ⊗ₜ[k]
          dividedPowerB (q ^ C.d i) (Uq.E k q (RootDatum.rootLattice C) i) n) := by
  have hroot : ∀ m : Fin 1 → ℕ,
      ∑ r : Fin 1, m r • C.wordRoot [i] r = Finsupp.single i (m 0 : ℤ) := fun m => by
    rw [Fin.sum_univ_one]
    refine (congrArg (m 0 • ·) (C.wordRoot_zero i [])).trans ?_
    rw [Finsupp.smul_single, nsmul_eq_mul, mul_one]
  refine (finsum_eq_single _ (fun _ => n) fun m hm => ?_).trans ?_
  · rw [finsum_eq_if, if_neg fun h => hm (funext fun r => ?_)]
    have h1 := Finsupp.single_injective i ((hroot m).symm.trans h)
    rw [show r = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) r 0]
    exact_mod_cast h1
  · refine (finsum_eq_if.trans (if_pos (hroot fun _ => n))).trans ?_
    refine congrArg₂ (· • ·) (Fin.prod_univ_one _) (congrArg₂ _ ?_ ?_)
    · refine (mul_one _).trans (congrArg (dividedPowerB (q ^ C.d i) · n) ?_)
      exact rootVectorF_cons_zero _ _ _ _ _ _ i []
    · refine (mul_one _).trans (congrArg (dividedPowerB (q ^ C.d i) · n) ?_)
      exact rootVectorE_cons_zero _ _ _ _ _ _ i []

/-- Along the word with the one letter `i` the component of degree `α_i` is
`-(q_i - q_i⁻¹) F_i ⊗ E_i`. -/
theorem quasiRMatrix_singleton_root (i : I) :
    quasiRMatrix k q C [i] (Finsupp.single i 1) =
      -(((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) •
        (Uq.F k q (RootDatum.rootLattice C) i ⊗ₜ[k] Uq.E k q (RootDatum.rootLattice C) i) := by
  have h := quasiRMatrix_singleton k q C i 1
  rw [Nat.cast_one] at h
  rw [h, quasiR_coeff_one, dividedPowerB, dividedPowerB]
  simp

end Values

end Published3.QuasiRMatrixSanity
