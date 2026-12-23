import Canon.Published3.Hadic.PochhammerCompletion
import Canon.Hadic.Core
import Canon.Lemmas.HabiroRing.SeriesSum

/-!
# Tests for the completion of a lattice by the filtration `(q; q)_n`

* the completion contains the lattice, and the sum of every series `∑ (q; q)_n x_n`;
* it is preserved by linear maps, such as those of completed tensor powers, and by scalars that
  preserve the lattice;
* the completion of the Laurent polynomials in `q` is the Habiro ring, the example of the source;
* for the lattice `ℤ` in the power series over `ℤ`, with `q = 1 + h`, it contains `h` but not `h²`.
-/

namespace Published3.PochhammerCompletionSanity

open PowerSeries

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [AddCommGroup W]
  [Module k⟦X⟧ W]

/-- The lattice is contained in its completion. -/
theorem le_pochhammerCompletion (q : k⟦X⟧) (K : AddSubgroup V) :
    K ≤ pochhammerCompletion k q K := by
  intro x hx
  refine ⟨fun n => if n = 0 then x else 0, fun n => ?_, ?_⟩
  · beta_reduce
    split_ifs
    exacts [hx, zero_mem K]
  · have h := Hadic.hasSum_of_eq_zero k {0}
      (x := fun n => qPochhammerSelf q n • (if n = 0 then x else 0 : V)) fun n hn => by
        rw [if_neg (by simpa using hn), smul_zero]
    rwa [Finset.sum_singleton, if_pos rfl, qPochhammerSelf, Finset.Icc_eq_empty (by simp),
      Finset.prod_empty, one_smul] at h

/-- The product `(q; q)_n` is divisible by `hⁿ` if `q` has constant term `1`. -/
theorem X_pow_dvd_qPochhammerSelf {q : k⟦X⟧} (hq : constantCoeff q = 1) (n : ℕ) :
    X ^ n ∣ qPochhammerSelf q n := by
  have h : ∏ _i ∈ Finset.Icc 1 n, (X : k⟦X⟧) ∣ qPochhammerSelf q n :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by
      rw [X_dvd_iff, map_sub, map_one, map_pow, hq, one_pow, sub_self]
  simpa using h

/-- **Convergence**: in a complete module every series `∑ (q; q)_n x_n` with terms from the lattice
has a sum, and the sum is in the completion. -/
theorem exists_hasSum [IsPrecomplete (Ideal.span {(X : k⟦X⟧)}) V] {q : k⟦X⟧}
    (hq : constantCoeff q = 1) (K : AddSubgroup V) (a : ℕ → V) (ha : ∀ n, a n ∈ K) :
    ∃ x ∈ pochhammerCompletion k q K, Hadic.HasSum k (fun n => qPochhammerSelf q n • a n) x := by
  have h0 : Hadic.IsZeroConvergent k fun n => qPochhammerSelf q n • a n := fun N => by
    refine (Set.finite_lt_nat N).subset fun n hn => ?_
    by_contra h
    obtain ⟨c, hc⟩ := (pow_dvd_pow X (not_lt.1 h)).trans (X_pow_dvd_qPochhammerSelf hq n)
    exact hn ⟨c • a n, by rw [← mul_smul, ← hc]⟩
  obtain ⟨x, hx⟩ := h0.exists_hasSum k
  exact ⟨x, ⟨a, ha, hx⟩, hx⟩

/-- Linear maps preserve completions. -/
theorem map_mem (q : k⟦X⟧) {K : AddSubgroup V} {L : AddSubgroup W} (f : V →ₗ[k⟦X⟧] W)
    (hf : ∀ x ∈ K, f x ∈ L) {x : V} (hx : x ∈ pochhammerCompletion k q K) :
    f x ∈ pochhammerCompletion k q L := by
  obtain ⟨a, ha, hx⟩ := hx
  exact ⟨fun n => f (a n), fun n => hf _ (ha n), by simpa only [map_smul] using hx.map k f⟩

/-- The lattices of the source are in completed tensor powers of an algebra: the map of tensor
powers given by a linear map preserves their completions. -/
theorem completedPowerMap_mem {A A' : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring A'] [Algebra k⟦X⟧ A']
    (q : k⟦X⟧) (n : ℕ) {K : AddSubgroup (Hadic.completedPower k A n)}
    {L : AddSubgroup (Hadic.completedPower k A' n)} (f : A →ₗ[k⟦X⟧] A')
    (hf : ∀ x ∈ K, Hadic.completedPowerMap k n f x ∈ L) {x : Hadic.completedPower k A n}
    (hx : x ∈ pochhammerCompletion k q K) :
    Hadic.completedPowerMap k n f x ∈ pochhammerCompletion k q L :=
  map_mem q _ hf hx

/-- A scalar that preserves the lattice, such as `q` in the source, preserves its completion. -/
theorem smul_mem (q c : k⟦X⟧) {K : AddSubgroup V} (hc : ∀ x ∈ K, c • x ∈ K) {x : V}
    (hx : x ∈ pochhammerCompletion k q K) : c • x ∈ pochhammerCompletion k q K :=
  map_mem q (LinearMap.lsmul k⟦X⟧ V c) hc hx

/-- For the lattice `ℤ` in `ℤ⟦h⟧` and `q = 1 + h` the completion contains `h = -(q; q)_1`. -/
theorem X_mem :
    (X : ℤ⟦X⟧) ∈ pochhammerCompletion ℤ (1 + X) (AddSubgroup.zmultiples (1 : ℤ⟦X⟧)) := by
  refine ⟨fun n => if n = 1 then -1 else 0, fun n => ?_, ?_⟩
  · beta_reduce
    split_ifs
    exacts [neg_mem (AddSubgroup.mem_zmultiples 1), zero_mem _]
  · have h := Hadic.hasSum_of_eq_zero ℤ {1}
      (x := fun n => qPochhammerSelf (1 + X : ℤ⟦X⟧) n • (if n = 1 then -1 else 0 : ℤ⟦X⟧))
      fun n hn => by rw [if_neg (by simpa using hn), smul_zero]
    simpa [qPochhammerSelf] using h

/-- The coefficient of `h²` in `(q; q)_n` is even for `q = 1 + h`. -/
theorem two_dvd_coeff_qPochhammerSelf (n : ℕ) : 2 ∣ coeff 2 (qPochhammerSelf (1 + X : ℤ⟦X⟧) n) := by
  match n with
  | 0 => simp [qPochhammerSelf]
  | 1 => simp [qPochhammerSelf, coeff_X]
  | 2 =>
    have h : qPochhammerSelf (1 + X : ℤ⟦X⟧) 2 = C 2 * X ^ 2 + X ^ 3 := by
      rw [qPochhammerSelf, Finset.prod_Icc_succ_top (by norm_num), Finset.Icc_self,
        Finset.prod_singleton, map_ofNat]
      ring
    rw [h, map_add, coeff_C_mul, coeff_X_pow_self, coeff_X_pow, if_neg (by norm_num)]
    norm_num
  | n + 3 =>
    obtain ⟨c, hc⟩ := (pow_dvd_pow X (Nat.le_add_left 3 n)).trans
      (X_pow_dvd_qPochhammerSelf (q := (1 + X : ℤ⟦X⟧)) (by simp) (n + 3))
    rw [hc, coeff_X_pow_mul', if_neg (by norm_num)]
    exact dvd_zero 2

/-- For the lattice `ℤ` in `ℤ⟦h⟧` and `q = 1 + h` the completion does not contain `h²`: the
coefficient of `h²` in `∑ cₙ (q; q)_n` is `2 c₂`. -/
theorem X_sq_notMem :
    (X ^ 2 : ℤ⟦X⟧) ∉ pochhammerCompletion ℤ (1 + X) (AddSubgroup.zmultiples (1 : ℤ⟦X⟧)) := by
  rintro ⟨a, ha, hx⟩
  obtain ⟨F, hF⟩ := hx 3
  obtain ⟨y, hy⟩ := hF F subset_rfl
  obtain ⟨c, hc⟩ : (2 : ℤ) ∣ coeff 2 (∑ n ∈ F, qPochhammerSelf (1 + X : ℤ⟦X⟧) n • a n) := by
    rw [map_sum]
    refine Finset.dvd_sum fun n _ => ?_
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.1 (ha n)
    rw [← hc, smul_comm, smul_eq_mul, mul_one, map_zsmul]
    exact (two_dvd_coeff_qPochhammerSelf n).mul_left c
  have h := congrArg (coeff 2) hy
  rw [map_sub, coeff_X_pow_self, smul_eq_mul, coeff_X_pow_mul', if_neg (by norm_num), hc] at h
  omega

section HabiroRing

open HabiroRingB

/-- The Taylor expansion at `1` of the sum of a series in the Habiro ring is the sum of the
expansions of its terms. -/
theorem hasSum_taylor (x : ℕ → HabiroRingB) (hx : ∀ k n, n ≤ k → proj n (x k) = 0) :
    Hadic.HasSum ℤ (fun n => taylor (1 : ℤ) IsOfFinOrder.one (x n))
      (taylor (1 : ℤ) IsOfFinOrder.one (seriesSum x hx)) := by
  intro N
  refine ⟨Finset.range N, fun G hG => Hadic.exists_eq_X_pow_smul_iff.2 fun k hk => ?_⟩
  rw [← map_sum, ← map_sub]
  have h : proj (k + 1) (seriesSum x hx - ∑ i ∈ G, x i) = proj (k + 1) 0 := by
    rw [map_sub, proj_seriesSum_of_le x hx hk, ← Finset.sum_sdiff hG, map_add,
      map_sum _ _ (G \ _), Finset.sum_eq_zero fun i hi => hx i _ ?_, zero_add, sub_self, map_zero]
    have := (Finset.mem_sdiff.1 hi).2
    rw [Finset.mem_range] at this
    omega
  rw [coeff_taylor_congr _ (by rw [orderOf_one, mul_one]) h, map_zero, map_zero]

/-- The expansion of the variable `q`. -/
theorem taylor_X : taylor (1 : ℤ) IsOfFinOrder.one (ofPolynomial Polynomial.X) = 1 + X := by
  simp [taylor_ofPolynomial, add_comm]

/-- The expansion of the product `(q; q)_n`. -/
theorem taylor_qPochhammer (n : ℕ) :
    taylor (1 : ℤ) IsOfFinOrder.one (ofPolynomial (qPochhammer n)) =
      qPochhammerSelf (1 + X : ℤ⟦X⟧) n := by
  induction n with
  | zero =>
    rw [qPochhammer, qPochhammerSelf, Finset.prod_range_zero, map_one, map_one]
    rfl
  | succ n ih =>
    rw [qPochhammer_succ, map_mul, map_mul, ih, qPochhammerSelf, qPochhammerSelf,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), map_sub, map_sub, map_one, map_one, map_pow,
      map_pow, taylor_X]

/-- **The example of the source**: the completion of the lattice `ℤ[q, q⁻¹]` is the Habiro ring, for
`q = 1 + h`. -/
theorem pochhammerCompletion_laurent (u : ℤ⟦X⟧ˣ) (hu : (u : ℤ⟦X⟧) = 1 + X) :
    pochhammerCompletion ℤ (u : ℤ⟦X⟧)
        (AddSubgroup.closure (Set.range fun n : ℤ => ((u ^ n : ℤ⟦X⟧ˣ) : ℤ⟦X⟧))) =
      (taylor (1 : ℤ) IsOfFinOrder.one).range.toAddSubgroup := by
  have hv : Units.map (taylor (1 : ℤ) IsOfFinOrder.one).toMonoidHom
      isUnit_ofPolynomial_X.unit = u := Units.ext (taylor_X.trans hu.symm)
  refine le_antisymm ?_ ?_
  · rintro x ⟨a, ha, hx⟩
    have h : AddSubgroup.closure (Set.range fun n : ℤ => ((u ^ n : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) ≤
        (taylor (1 : ℤ) IsOfFinOrder.one).range.toAddSubgroup := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨n, rfl⟩
      exact ⟨_, congrArg Units.val ((map_zpow _ _ n).trans (congrArg (· ^ n) hv))⟩
    choose b hb using fun n => h (ha n)
    have h0 : ∀ k n, n ≤ k → proj n (ofPolynomial (qPochhammer k) * b k) = 0 := fun k n hn => by
      rw [map_mul, proj_ofPolynomial, Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mem_span_singleton.2 (qPochhammer_dvd_qPochhammer hn)), zero_mul]
    have h1 := hasSum_taylor _ h0
    simp only [map_mul, taylor_qPochhammer, hb, ← hu] at h1
    have := (Hadic.isHausdorff_span_iff (X : ℤ⟦X⟧) (M := ℤ⟦X⟧)).2 fun f hf =>
      Hadic.eq_zero_of_forall_exists_eq_X_pow_smul hf
    exact ⟨_, h1.unique ℤ hx⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨p, rfl⟩ := exists_eq_ofSeries f
    refine ⟨fun n => taylor (1 : ℤ) IsOfFinOrder.one (ofPolynomial (p n)), fun n => ?_, ?_⟩
    · beta_reduce
      induction p n using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
      | monomial i c =>
        have h1 : taylor (1 : ℤ) IsOfFinOrder.one (ofPolynomial (Polynomial.monomial i c)) =
            c • ((u ^ (i : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, taylor_X,
            ← hu, zpow_natCast, Units.val_pow_eq_pow_val, zsmul_eq_mul, ← Int.cast_id (n := c)]
          simp
        rw [h1]
        exact zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (i : ℤ))) c
    · have h0 : ∀ k n, n ≤ k → proj n (ofPolynomial (p k * qPochhammer k)) = 0 := fun k n hn => by
        rw [proj_ofPolynomial, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact (qPochhammer_dvd_qPochhammer hn).mul_left _
      have h1 := hasSum_taylor _ h0
      have h2 : ofSeries p = seriesSum _ h0 := ext fun n => by
        rw [proj_ofSeries, proj_seriesSum, map_sum, map_sum]
        rfl
      rw [h2]
      convert h1 using 2 with n
      rw [map_mul, map_mul, taylor_qPochhammer, hu, smul_eq_mul, mul_comm]

end HabiroRing

end Published3.PochhammerCompletionSanity
