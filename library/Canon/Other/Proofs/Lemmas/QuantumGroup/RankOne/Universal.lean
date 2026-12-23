import Canon.Other.Proofs.Lemmas.QuantumGroup.BinomialElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorWeight
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleRankOne

/-!
# The universal property of Weyl modules in rank one

At every parameter, in rank one the divided powers shift weights by twice their exponent, a highest
weight vector of a finite-dimensional module has a weight `n ≥ 0` and is killed by `F^(r)`, `r > n`,
and so it receives a map from the Weyl module of weight `n`.
-/

noncomputable section

open Finsupp

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace lusztigForm

open QuantumGroup

lemma T_smul_coe (i : I) (a : ℤ) (x : GenericQuantumGroup D) :
    (LaurentPolynomial.T ((D.d i : ℤ) * a) : LaurentPolynomial ℚ) • x =
      (((qVar ^ D.d i) ^ a : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x := by
  rw [laurent_smul_def, rationalLaurentHom_T, zpow_mul, zpow_natCast]

/-- Pascal's rule in the integral form. -/
lemma kBinom_add_one (i : I) (c : ℤ) (t : ℕ) :
    kBinom D i (c + 1) (t + 1) =
      (LaurentPolynomial.T ((D.d i : ℤ) * ((t : ℤ) + 1)) : LaurentPolynomial ℚ) •
          kBinom D i c (t + 1) +
        (LaurentPolynomial.T ((D.d i : ℤ) * ((t : ℤ) - c)) : LaurentPolynomial ℚ) •
          (kBinom D i c t * K D (-single i 1)) := by
  refine Subtype.ext ?_
  simp only [AddMemClass.coe_add, SetLike.val_smul, MulMemClass.coe_mul, T_smul_coe]
  exact QuantumGroup.kBinom_add_one i c t

lemma kBinom_mul_dividedF (i : I) (c : ℤ) (r t : ℕ) :
    kBinom D i c t * dividedF D i r = dividedF D i r * kBinom D i (c - 2 * r) t := by
  refine Subtype.ext ?_
  simp only [MulMemClass.coe_mul, kBinom, dividedF, QuantumGroup.dividedF,
    mul_smul_comm, smul_mul_assoc]
  congr 1
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, QuantumGroup.kBinom_mul_F, ← mul_assoc]
    push_cast
    ring_nf

lemma dividedE_mul_kBinom (i : I) (c : ℤ) (r t : ℕ) :
    dividedE D i r * kBinom D i c t = kBinom D i (c - 2 * r) t * dividedE D i r := by
  refine Subtype.ext ?_
  simp only [MulMemClass.coe_mul, kBinom, dividedE, QuantumGroup.dividedE,
    mul_smul_comm, smul_mul_assoc]
  congr 1
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, QuantumGroup.E_mul_kBinom, ← mul_assoc, ih, mul_assoc]
    push_cast
    ring_nf

lemma dividedE_mul_dividedF (i : I) (m r : ℕ) :
    dividedE D i m * dividedF D i r = ∑ j ∈ Finset.range (min m r + 1),
      dividedF D i (r - j) * kBinom D i (2 * (j : ℤ) - m - r) j * dividedE D i (m - j) := by
  refine Subtype.ext ?_
  simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum]
  exact QuantumGroup.dividedE_mul_dividedF m r

lemma dividedF_mul_dividedE (i : I) (m r : ℕ) :
    dividedF D i m * dividedE D i r = ∑ j ∈ Finset.range (min m r + 1),
      ((-1) ^ j : LaurentPolynomial ℚ) •
        (dividedE D i (r - j) * kBinom D i ((m : ℤ) + r - j - 1) j * dividedF D i (m - j)) := by
  refine Subtype.ext ?_
  simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    laurent_smul_def, map_pow, map_neg, map_one]
  exact QuantumGroup.dividedF_mul_dividedE i m r

lemma dividedF_mul_dividedF (i : I) (a b : ℕ) :
    dividedF D i a * dividedF D i b =
      qBinom (laurentQ ^ D.d i) (a + b) a • dividedF D i (a + b) := by
  refine Subtype.ext ?_
  simp only [MulMemClass.coe_mul, SetLike.val_smul, laurent_smul_def, map_qBinom, map_pow,
    map_laurentQ]
  exact QuantumGroup.dividedF_mul_dividedF i a b

@[simp] lemma dividedF_zero (i : I) : dividedF D i 0 = 1 :=
  Subtype.ext (by simp [dividedF, QuantumGroup.dividedF, qFactorial_zero])

@[simp] lemma dividedE_zero (i : I) : dividedE D i 0 = 1 :=
  Subtype.ext (by simp [dividedE, QuantumGroup.dividedE, qFactorial_zero])

lemma K_mul_K (γ δ : I →₀ ℤ) : K D γ * K D δ = K D (γ + δ) :=
  Subtype.ext (QuantumGroup.K_mul_K γ δ)

@[simp] lemma K_zero : K D 0 = 1 := Subtype.ext QuantumGroup.K_zero

lemma K_mul_dividedF (γ : I →₀ ℤ) (i : I) (r : ℕ) :
    K D γ * dividedF D i r = (LaurentPolynomial.T ((D.d i : ℤ) *
      (-(D.rootLattice.coroot i γ) * r)) : LaurentPolynomial ℚ) • (dividedF D i r * K D γ) := by
  refine Subtype.ext ?_
  simp only [MulMemClass.coe_mul, SetLike.val_smul, T_smul_coe]
  rw [← zpow_natCast qVar, ← zpow_mul]
  have e := QuantumGroup.K_mul_dividedF (R := D.rootLattice) γ i r
  rw [mul_assoc, ← mul_neg, ← neg_mul] at e
  exact e

lemma K_mul_dividedE (γ : I →₀ ℤ) (i : I) (r : ℕ) :
    K D γ * dividedE D i r = (LaurentPolynomial.T ((D.d i : ℤ) *
      (D.rootLattice.coroot i γ * r)) : LaurentPolynomial ℚ) • (dividedE D i r * K D γ) := by
  refine Subtype.ext ?_
  have e := congrArg QuantumGroup.exchange
    (congrArg Subtype.val (K_mul_dividedF (D := D) (-γ) i r))
  simpa [laurent_smul_def, QuantumGroup.exchange, K, dividedE, dividedF, QuantumGroup.dividedE,
    QuantumGroup.dividedF, zpow_mul] using e

end lusztigForm

namespace LusztigSpecialisation

open lusztigForm

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (LusztigSpecialisation D ζ) M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M]

lemma K_single_smul_of_mem {μ : I → ℤ} {v : M} (hv : v ∈ weightSpace D ζ M μ) (i : I) (a : ℤ) :
    ofForm D ζ (K D (single i a)) • v = (((ζ ^ D.d i) ^ (a * μ i) : kˣ) : k) • v := by
  rw [K_single_smul_of_weight hv, ← zpow_mul, mul_comm]

/-- Every binomial element acts on a weight vector as the Gaussian binomial. -/
lemma kBinom_smul_of_mem {μ : I → ℤ} {v : M} (hv : v ∈ weightSpace D ζ M μ) (i : I) (c : ℤ)
    (t : ℕ) : ofForm D ζ (kBinom D i c t) • v = qChoose (ζ ^ D.d i) (μ i + c) t • v := by
  have key : ∀ (c : ℤ) (t : ℕ),
      ofForm D ζ (kBinom D i (c + 1) (t + 1)) • v =
        (((ζ ^ D.d i) ^ ((t : ℤ) + 1) : kˣ) : k) • (ofForm D ζ (kBinom D i c (t + 1)) • v) +
          (((ζ ^ D.d i) ^ ((t : ℤ) - c - μ i) : kˣ) : k) • (ofForm D ζ (kBinom D i c t) • v) := by
    intro c t
    rw [kBinom_add_one, map_add, add_smul, ofForm_smul, ofForm_smul, smul_assoc, smul_assoc,
      map_mul, mul_smul, ← single_neg, K_single_smul_of_mem hv, smul_comm (ofForm D ζ _),
      evalLaurent_T, evalLaurent_T, smul_smul, ← Units.val_mul]
    simp only [zpow_mul, zpow_natCast]
    rw [← zpow_mul (ζ ^ D.d i), ← zpow_add]
    congr 5; ring
  induction t generalizing c with
  | zero => simp [show kBinom D i c 0 = 1 from rfl]
  | succ t ih =>
    have step : ∀ c : ℤ, (((ζ ^ D.d i) ^ ((t : ℤ) + 1) : kˣ) : k) *
        qChoose (ζ ^ D.d i) (μ i + c) (t + 1) +
          (((ζ ^ D.d i) ^ ((t : ℤ) - c - μ i) : kˣ) : k) * qChoose (ζ ^ D.d i) (μ i + c) t =
        qChoose (ζ ^ D.d i) (μ i + (c + 1)) (t + 1) := fun c => by
      rw [← add_assoc, qChoose_add_one, show (t : ℤ) - (μ i + c) = t - c - μ i by ring]
    induction c with
    | zero => rw [add_zero]; exact (mem_weightSpace.1 hv).2 i (t + 1)
    | succ c hc => rw [key, hc, ih, smul_smul, smul_smul, ← add_smul, step]
    | pred c hc =>
      have h := key (-(c : ℤ) - 1) t
      rw [sub_add_cancel, hc, ih, smul_smul] at h
      have h' := step (-(c : ℤ) - 1)
      rw [sub_add_cancel] at h'
      refine smul_right_injective M (Units.ne_zero ((ζ ^ D.d i) ^ ((t : ℤ) + 1))) ?_
      dsimp only
      rw [smul_smul, ← sub_eq_of_eq_add h, ← h', add_smul, add_sub_cancel_right]

variable [Subsingleton I]

omit [Subsingleton I] in
lemma coroot_single_self (i : I) : D.rootLattice.coroot i (single i 1) = 2 := by
  simp [CartanDatum.rootLattice, D.a_self]

/-- A divided power of `F` lowers the weight. -/
lemma dividedF_smul_mem_weightSpace (i : I) {μ : I → ℤ} {v : M}
    (hv : v ∈ weightSpace D ζ M μ) (r : ℕ) :
    ofForm D ζ (dividedF D i r) • v ∈ weightSpace D ζ M fun j => μ j - 2 * r := by
  refine mem_weightSpace.2 ⟨fun j => ?_, fun j t => ?_⟩ <;> obtain rfl := Subsingleton.elim i j
  · rw [← mul_smul, ← map_mul, lusztigForm.K_mul_dividedF, coroot_single_self, ofForm_smul,
      smul_assoc, map_mul, mul_smul, (mem_weightSpace.1 hv).1 i, smul_comm (ofForm D ζ _),
      evalLaurent_T, smul_smul, ← Units.val_mul, zpow_mul, zpow_natCast, ← zpow_add]
    congr 3; ring
  · have e := lusztigForm.kBinom_mul_dividedF (D := D) i 0 r t
    rw [← mul_smul, ← map_mul, e, map_mul, mul_smul, kBinom_smul_of_mem hv, smul_comm]
    congr 2; ring

/-- A divided power of `E` raises the weight. -/
lemma dividedE_smul_mem_weightSpace (i : I) {μ : I → ℤ} {v : M}
    (hv : v ∈ weightSpace D ζ M μ) (r : ℕ) :
    ofForm D ζ (dividedE D i r) • v ∈ weightSpace D ζ M fun j => μ j + 2 * r := by
  refine mem_weightSpace.2 ⟨fun j => ?_, fun j t => ?_⟩ <;> obtain rfl := Subsingleton.elim i j
  · rw [← mul_smul, ← map_mul, lusztigForm.K_mul_dividedE, coroot_single_self, ofForm_smul,
      smul_assoc, map_mul, mul_smul, (mem_weightSpace.1 hv).1 i, smul_comm (ofForm D ζ _),
      evalLaurent_T, smul_smul, ← Units.val_mul, zpow_mul, zpow_natCast, ← zpow_add]
    congr 3; ring
  · have e := lusztigForm.dividedE_mul_kBinom (D := D) i (2 * r) r t
    rw [sub_self] at e
    rw [← mul_smul, ← map_mul, ← e, map_mul, mul_smul, kBinom_smul_of_mem hv, smul_comm]

variable {i : I} {n : ℤ} {v : M}

omit [Subsingleton I] in

/-- `E^(a) F^(b)` on a vector of weight `n` killed by all `E^(r)`. -/
lemma dividedE_dividedF_smul (hv : v ∈ weightSpace D ζ M fun _ => n)
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) (a b : ℕ) :
    ofForm D ζ (dividedE D i a) • ofForm D ζ (dividedF D i b) • v =
      if a ≤ b then qChoose (ζ ^ D.d i) (n + a - b) a • ofForm D ζ (dividedF D i (b - a)) • v
      else 0 := by
  rw [← mul_smul, ← map_mul, lusztigForm.dividedE_mul_dividedF, map_sum, Finset.sum_smul]
  have h : ∀ j, j < a → ofForm D ζ (dividedF D i (b - j) *
      kBinom D i (2 * (j : ℤ) - a - b) j * dividedE D i (a - j)) • v = 0 := fun j hj => by
    rw [map_mul, mul_smul, hE _ (by omega), smul_zero]
  split_ifs with hab
  · rw [Finset.sum_eq_single a]
    · rw [Nat.sub_self, lusztigForm.dividedE_zero, mul_one, map_mul, mul_smul,
        kBinom_smul_of_mem hv, smul_comm]
      congr 2; ring
    · exact fun j hj hne => h j (by
        have := Finset.mem_range.1 hj; omega)
    · exact fun hne => absurd (Finset.mem_range.2 (by omega)) hne
  · exact Finset.sum_eq_zero fun j hj => h j (by have := Finset.mem_range.1 hj; omega)

variable [FiniteDimensional k M]

omit [FiniteDimensional k M] in
lemma eq_zero_of_forall_dividedE (hv : v ∈ weightSpace D ζ M fun _ => n)
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) {b : ℕ}
    (hb : ∀ r, b < r → ofForm D ζ (dividedF D i r) • v = 0) (hn : n < b) :
    ofForm D ζ (dividedF D i b) • v = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : ℕ, 2 * (b : ℤ) - n = p := ⟨(2 * (b : ℤ) - n).toNat, by omega⟩
  set u := ofForm D ζ (dividedF D i b) • v with hu
  have hw : u ∈ weightSpace D ζ M fun _ => -(p : ℤ) := by
    have h := dividedF_smul_mem_weightSpace (D := D) i hv b
    rw [show (-(p : ℤ)) = n - 2 * b by omega]; exact h
  have hEu : ofForm D ζ (dividedE D i p) • u = 0 := by
    rw [hu, dividedE_dividedF_smul hv hE, if_neg (by omega)]
  have hFu : ∀ r, r ≠ 0 → ofForm D ζ (dividedF D i r) • u = 0 := fun r hr => by
    rw [hu, ← mul_smul, ← map_mul, lusztigForm.dividedF_mul_dividedF, ofForm_smul, smul_assoc,
      hb _ (by omega), smul_zero]
  have e := congrArg (fun x => ofForm D ζ x • u) (lusztigForm.dividedF_mul_dividedE (D := D) i p p)
  simp only [map_mul, mul_smul, hEu, smul_zero, map_sum, Finset.sum_smul] at e
  rw [Finset.sum_eq_single p (fun j hj hne => ?_)
    (fun hne => absurd (Finset.mem_range.2 (by omega)) hne)] at e
  · rw [ofForm_smul, smul_assoc, map_mul, map_mul, mul_smul, mul_smul, Nat.sub_self,
      lusztigForm.dividedE_zero, lusztigForm.dividedF_zero, map_one, one_smul, one_smul,
      kBinom_smul_of_mem hw, smul_smul, show -(p : ℤ) + ((p : ℤ) + p - p - 1) = -1 by ring] at e
    rw [map_pow, map_neg, map_one, qChoose, if_neg (by omega),
      show ((p : ℤ) - -1 - 1).toNat = p by omega, qBinom_self, mul_one, ← mul_pow] at e
    simpa using e.symm
  · rw [ofForm_smul, smul_assoc, map_mul, mul_smul, hFu (p - j) (by
      have := Finset.mem_range.1 hj; omega), smul_zero, smul_zero]

/-- The weights of `F^(r) v` are distinct, so only finitely many are not zero. -/
lemma exists_forall_dividedF_smul_eq_zero (hv : v ∈ weightSpace D ζ M fun _ => n) :
    ∃ N, ∀ r, N < r → ofForm D ζ (dividedF D i r) • v = 0 := by
  have hfin : {r : ℕ | ofForm D ζ (dividedF D i r) • v ≠ 0}.Finite := by
    have hli := ((iSupIndep_weightSpace (D := D) (ζ := ζ) (V := M)).comp
      (f := fun r : {r : ℕ | ofForm D ζ (dividedF D i r) • v ≠ 0} =>
        fun _ : I => n - 2 * (r : ℤ))
      fun a b h => Subtype.ext
        (by have := congrFun h i; simp only at this; omega)).linearIndependent _
      (fun r => dividedF_smul_mem_weightSpace i hv r) fun r => r.2
    exact Set.finite_coe_iff.1 (LinearIndependent.finite hli)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  exact ⟨N, fun r hr => by_contra fun h => absurd (hN h) (by omega)⟩

/-- A highest weight vector of a finite-dimensional module is killed by `F^(r)` for `r` above its
weight. -/
lemma dividedF_smul_eq_zero (hv : v ∈ weightSpace D ζ M fun _ => n)
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) {r : ℕ} (hr : n < r) :
    ofForm D ζ (dividedF D i r) • v = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_dividedF_smul_eq_zero (i := i) hv
  suffices ∀ d b, N + 1 ≤ b + d → n < b → ofForm D ζ (dividedF D i b) • v = 0 from
    this (N + 1) r (by omega) hr
  intro d
  induction d with
  | zero => exact fun b hb _ => hN b (by omega)
  | succ d ih =>
    exact fun b hb hn => eq_zero_of_forall_dividedE hv hE
      (fun r hr' => ih r (by omega) (by omega)) hn

/-- A highest weight vector of negative weight is zero. -/
lemma eq_zero_of_neg (hv : v ∈ weightSpace D ζ M fun _ => n)
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) (hn : n < 0) : v = 0 := by
  simpa using dividedF_smul_eq_zero hv hE (r := 0) (by simpa using hn)

section Universal

open QuantumGroup (HighestWeightModule highestWeightVector)

variable (D ζ i) in
/-- The pairs of a vector of `M` and a vector of the generic module `V(n)` with a common integral
expansion in the `F^(r)`, `r ≤ n`, applied to `v` and to `v_n`. -/
def commonExpansions (n : I → ℕ) (v : M) : AddSubgroup (M × HighestWeightModule D n) :=
  AddSubgroup.closure (Set.range fun p : LaurentPolynomial ℚ × Fin (n i + 1) =>
    (evalLaurent ζ p.1 • ofForm D ζ (dividedF D i p.2) • v,
      rationalLaurentHom p.1 • (QuantumGroup.dividedF i p.2 : GenericQuantumGroup D) •
        highestWeightVector D n))

omit [Subsingleton I] [FiniteDimensional k M]
  [IsScalarTower k (LusztigSpecialisation D ζ) M] in
lemma smul_mem_commonExpansions {n : I → ℕ} {x : M × HighestWeightModule D n}
    (hx : x ∈ commonExpansions D ζ i n v) (c : LaurentPolynomial ℚ) :
    (evalLaurent ζ c • x.1, rationalLaurentHom c • x.2) ∈ commonExpansions D ζ i n v := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨(c * p.1, p.2), ?_⟩
    simp [map_mul, mul_smul]
  | zero => simp only [Prod.fst_zero, Prod.snd_zero, smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => simpa [smul_add] using add_mem ha hb
  | neg a _ ha => simpa [smul_neg] using neg_mem ha

variable {n : I → ℕ}

omit [FiniteDimensional k M] in
lemma mem_weightSpace_nat (hv : v ∈ weightSpace D ζ M fun l => (n l : ℤ)) :
    v ∈ weightSpace D ζ M fun _ => (n i : ℤ) := by
  convert hv using 2
  funext l
  rw [Subsingleton.elim l i]

/-- A multiple of `F^(r)` applied to both vectors has a common expansion, also for `r > n`. -/
lemma dividedF_mem_commonExpansions (hv : v ∈ weightSpace D ζ M fun l => (n l : ℤ))
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) (c : LaurentPolynomial ℚ) (r : ℕ) :
    (evalLaurent ζ c • ofForm D ζ (dividedF D i r) • v,
      rationalLaurentHom c • (QuantumGroup.dividedF i r : GenericQuantumGroup D) •
        highestWeightVector D n) ∈ commonExpansions D ζ i n v := by
  rcases lt_or_ge r (n i + 1) with hr | hr
  · exact AddSubgroup.subset_closure ⟨(c, ⟨r, hr⟩), rfl⟩
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [dividedF_smul_eq_zero (mem_weightSpace_nat (i := i) hv) hE (by omega), smul_zero,
      QuantumGroup.dividedF, smul_assoc, add_comm (n i + 1) s, pow_add, mul_smul,
      QuantumGroup.F_pow_smul_highestWeightVector, smul_zero, smul_zero, smul_zero]
    exact zero_mem _

omit [Subsingleton I] in
lemma dividedE_dividedF_smul_highestWeightVector (a b : ℕ) :
    (QuantumGroup.dividedE i a : GenericQuantumGroup D) •
      (QuantumGroup.dividedF i b : GenericQuantumGroup D) • highestWeightVector D n =
      if a ≤ b then qChoose (qVar ^ D.d i) ((n i : ℤ) + a - b) a •
        (QuantumGroup.dividedF i (b - a) : GenericQuantumGroup D) • highestWeightVector D n
      else 0 := by
  rw [← mul_smul (QuantumGroup.dividedE i a : GenericQuantumGroup D),
    QuantumGroup.dividedE_mul_dividedF, Finset.sum_smul]
  have h : ∀ j, j < a → (QuantumGroup.dividedF i (b - j) *
      QuantumGroup.kBinom i (2 * (j : ℤ) - a - b) j * QuantumGroup.dividedE i (a - j) :
        GenericQuantumGroup D) • highestWeightVector D n = 0 := fun j hj => by
    obtain ⟨s, hs⟩ : ∃ s, a - j = s + 1 := Nat.exists_eq_add_one.2 (by omega)
    simp [hs, QuantumGroup.dividedE, pow_succ, mul_smul, smul_assoc]
  split_ifs with hab
  · rw [Finset.sum_eq_single a]
    · rw [Nat.sub_self, show (QuantumGroup.dividedE i 0 : GenericQuantumGroup D) = 1 by
        simp [QuantumGroup.dividedE, qFactorial_zero], mul_one, mul_smul,
        QuantumGroup.kBinom_smul_of_Ki_smul (QuantumGroup.Ki_smul_highestWeightVector i),
        smul_comm]
      congr 2; ring
    · exact fun j hj hne => h j (by have := Finset.mem_range.1 hj; omega)
    · exact fun hne => absurd (Finset.mem_range.2 (by omega)) hne
  · exact Finset.sum_eq_zero fun j hj => h j (by have := Finset.mem_range.1 hj; omega)

/-- The integral form preserves common expansions. -/
lemma smul_dividedF_mem_commonExpansions (hv : v ∈ weightSpace D ζ M fun l => (n l : ℤ))
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) (u : lusztigForm D) :
    ∀ x ∈ commonExpansions D ζ i n v,
      (ofForm D ζ u • x.1, (u : GenericQuantumGroup D) • x.2) ∈ commonExpansions D ζ i n v := by
  suffices hgen : ∀ r : ℕ, (ofForm D ζ u • ofForm D ζ (dividedF D i r) • v,
      (u : GenericQuantumGroup D) • (QuantumGroup.dividedF i r : GenericQuantumGroup D) •
        highestWeightVector D n) ∈ commonExpansions D ζ i n v by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨c, r⟩, rfl⟩ := hx
      simp only
      rw [smul_comm (ofForm D ζ u), smul_comm (u : GenericQuantumGroup D) (rationalLaurentHom c)]
      exact smul_mem_commonExpansions (hgen r) c
    | zero => simp only [Prod.fst_zero, Prod.snd_zero, smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => simpa [smul_add] using add_mem ha hb
    | neg a _ ha => simpa [smul_neg] using neg_mem ha
  obtain ⟨u, hu⟩ := u
  induction hu using Algebra.adjoin_induction with
  | mem a ha =>
    intro r
    rcases ha with (⟨⟨j, a⟩, rfl⟩ | ⟨⟨j, a⟩, rfl⟩) | ⟨γ, rfl⟩
    · obtain rfl := Subsingleton.elim i j
      change (ofForm D ζ (dividedE D i a) • _, (QuantumGroup.dividedE i a : GenericQuantumGroup D) •
        _) ∈ _
      rw [dividedE_dividedF_smul (mem_weightSpace_nat (i := i) hv) hE,
        dividedE_dividedF_smul_highestWeightVector]
      split_ifs with h
      · have := dividedF_mem_commonExpansions hv hE
          (qChoose (laurentQ ^ D.d i) ((n i : ℤ) + a - r) a) (r - a)
        rwa [map_qChoose, map_qChoose, map_pow, map_pow, evalLaurent_map_laurentQ,
          map_laurentQ] at this
      · exact zero_mem _
    · obtain rfl := Subsingleton.elim i j
      change (ofForm D ζ (dividedF D i a) • _, (QuantumGroup.dividedF i a : GenericQuantumGroup D) •
        _) ∈ _
      rw [← mul_smul, ← map_mul, lusztigForm.dividedF_mul_dividedF, ofForm_smul, smul_assoc,
        ← mul_smul (QuantumGroup.dividedF i a : GenericQuantumGroup D),
        QuantumGroup.dividedF_mul_dividedF, smul_assoc]
      have := dividedF_mem_commonExpansions hv hE (qBinom (laurentQ ^ D.d i) (a + r) a) (a + r)
      simp only [map_qBinom, map_pow, map_laurentQ] at this ⊢
      exact this
    · change (ofForm D ζ (K D γ) • _, (QuantumGroup.K γ : GenericQuantumGroup D) • _) ∈ _
      have hγ : γ = single i (γ i) := by
        ext l; rw [Subsingleton.elim l i, single_eq_same]
      have e := K_smul_fVector (D := D) (n := n) γ [(i, r)]
      rw [fVector_cons, fVector_nil] at e
      rw [e, hγ, K_single_smul_of_mem (dividedF_smul_mem_weightSpace i hv r)]
      have := dividedF_mem_commonExpansions hv hE
        (LaurentPolynomial.T ((D.d i : ℤ) * (γ i * ((n i : ℤ) - 2 * r)))) r
      rw [evalLaurent_T, rationalLaurentHom_T, zpow_mul, zpow_natCast] at this
      convert this using 6
      simp [VermaModule.weightExp, linearCombination_single, fWeight_single]
      ring
  | algebraMap c =>
    intro r
    convert dividedF_mem_commonExpansions hv hE c r using 2
    · exact (congrArg (fun a => ofForm D ζ a • _) (Subtype.ext (Algebra.algebraMap_eq_smul_one c) :
        (⟨_, Subalgebra.algebraMap_mem _ c⟩ : lusztigForm D) = c • 1)).trans
          (by rw [ofForm_smul, map_one, smul_assoc, one_smul])
    · change (algebraMap (LaurentPolynomial ℚ) (GenericQuantumGroup D) c) • _ = _
      rw [RingHom.algebraMap_toAlgebra', RingHom.comp_apply, algebraMap_smul]
  | add a b ha' hb' ha hb =>
    intro r
    convert add_mem (ha r) (hb r) using 1
    rw [show (⟨a + b, _⟩ : lusztigForm D) = ⟨a, ha'⟩ + ⟨b, hb'⟩ from rfl, map_add]
    simp [add_smul]
  | mul a b ha' hb' ha hb =>
    intro r
    have key : ∀ x ∈ commonExpansions D ζ i n v,
        (ofForm D ζ ⟨a, ha'⟩ • x.1, (a : GenericQuantumGroup D) • x.2) ∈
          commonExpansions D ζ i n v := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨⟨c, r⟩, rfl⟩ := hx
        simp only
        rw [smul_comm (ofForm D ζ _), smul_comm a (rationalLaurentHom c)]
        exact smul_mem_commonExpansions (ha r) c
      | zero => simp only [Prod.fst_zero, Prod.snd_zero, smul_zero]; exact zero_mem _
      | add a b _ _ ha hb => simpa [smul_add] using add_mem ha hb
      | neg a _ ha => simpa [smul_neg] using neg_mem ha
    convert key _ (hb r) using 1
    rw [show (⟨a * b, _⟩ : lusztigForm D) = ⟨a, ha'⟩ * ⟨b, hb'⟩ from rfl, map_mul]
    simp [mul_smul]

/-- An element of the integral form that kills `v_n` at generic parameter kills every highest
weight vector of weight `n`. -/
lemma ofForm_smul_eq_zero (hv : v ∈ weightSpace D ζ M fun l => (n l : ℤ))
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) {u : lusztigForm D}
    (hu : (u : GenericQuantumGroup D) ∈ QuantumGroup.highestWeightIdeal D n) :
    ofForm D ζ u • v = 0 := by
  have h := smul_dividedF_mem_commonExpansions hv hE u _
    (dividedF_mem_commonExpansions hv hE 1 0)
  have e : (u : GenericQuantumGroup D) • highestWeightVector D n = 0 := by
    rw [← HighestWeightModule.mk_eq_smul, HighestWeightModule.mk_eq_zero hu]
  simp only [map_one, one_smul, lusztigForm.dividedF_zero, QuantumGroup.dividedF, pow_zero,
    qFactorial_zero, inv_one, e] at h
  obtain ⟨a, ha⟩ : ∃ a : Fin (n i + 1) → LaurentPolynomial ℚ,
      ofForm D ζ u • v = ∑ r, evalLaurent ζ (a r) • ofForm D ζ (dividedF D i r) • v ∧
        (0 : HighestWeightModule D n) = ∑ r, rationalLaurentHom (a r) •
          (QuantumGroup.dividedF i r : GenericQuantumGroup D) • highestWeightVector D n := by
    suffices key : ∀ p ∈ commonExpansions D ζ i n v, ∃ a : Fin (n i + 1) → LaurentPolynomial ℚ,
        p.1 = ∑ r, evalLaurent ζ (a r) • ofForm D ζ (dividedF D i r) • v ∧
          p.2 = ∑ r, rationalLaurentHom (a r) •
            (QuantumGroup.dividedF i r : GenericQuantumGroup D) • highestWeightVector D n from
      key _ h
    intro p h
    induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨c, r⟩, rfl⟩ := hx
      refine ⟨Pi.single r c, ?_, ?_⟩ <;> rw [Finset.sum_eq_single r] <;> simp +contextual
    | zero => exact ⟨0, by simp, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨f, hf, hf'⟩ := ha
      obtain ⟨g, hg, hg'⟩ := hb
      exact ⟨f + g, by simp [hf, hg, add_smul, Finset.sum_add_distrib],
        by simp [hf', hg', add_smul, Finset.sum_add_distrib]⟩
    | neg a _ ha =>
      obtain ⟨f, hf, hf'⟩ := ha
      exact ⟨-f, by simp [hf, Finset.sum_neg_distrib], by simp [hf', Finset.sum_neg_distrib]⟩
  have h0 := Fintype.linearIndependent_iff.1
    (QuantumGroup.linearIndependent_dividedF_smul_highestWeightVector (D := D) (n := n) i)
    _ ha.2.symm
  rw [ha.1]
  exact Finset.sum_eq_zero fun r _ => by
    rw [(map_eq_zero_iff _ rationalLaurentHom_injective).1 (h0 r), map_zero, zero_smul]

/-- The map from the Weyl module of weight `n` to a module with a highest weight vector of weight
`n`. -/
def weylDesc (hv : v ∈ weightSpace D ζ M fun l => (n l : ℤ))
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) :
    WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] M :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton _ M v) <| Submodule.span_le.2 <| by
    rintro _ ⟨u, hu, rfl⟩
    exact ofForm_smul_eq_zero hv hE hu

lemma weylDesc_weylVector (hv : v ∈ weightSpace D ζ M fun l => (n l : ℤ))
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) :
    weylDesc hv hE (weylVector D ζ n) = v :=
  one_smul _ v

lemma range_weylDesc (hv : v ∈ weightSpace D ζ M fun l => (n l : ℤ))
    (hE : ∀ r, r ≠ 0 → ofForm D ζ (dividedE D i r) • v = 0) :
    LinearMap.range (weylDesc hv hE) = Submodule.span (LusztigSpecialisation D ζ) {v} :=
  (Submodule.range_liftQ _ _ _).trans (LinearMap.range_toSpanSingleton _)

end Universal

end LusztigSpecialisation

end Canon

end
