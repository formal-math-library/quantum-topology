import Canon.RepresentationTheory.QuantumGroup.Forms.RankOne

noncomputable section

open TensorProduct Finset

namespace QuantumGroup.RankOneLusztig

open QuantumGroup.RankOneHopf

section Binomial

variable {K : Type*} [Field K] (t : Kˣ)

/-- The balanced integer `[n]_t` at a natural number `n`, as the sum `Σ_{j < n} t^{n − 1 − 2j}`.
The case `n = 0` is the empty sum; otherwise the sign of `n` is `1` and the definition unfolds.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedInt_natCast (n : ℕ) :
    balancedInt t (n : ℤ) = ∑ j ∈ range n, ((t ^ ((n : ℤ) - 1 - 2 * j) : Kˣ) : K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [balancedInt]
  · simp [balancedInt, Int.sign_natCast_of_ne_zero hn.ne']

/-- `[0]_t = 0`.
This follows directly from the definition of `balancedInt`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedInt_natCast_zero : balancedInt t ((0 : ℕ) : ℤ) = 0 := by
  simp [balancedInt]

/-- `[n + 1]_t = t^{-n} + t [n]_t`.
This recursion comes from splitting off the last term of the sum formula for `[n + 1]_t`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedInt_natCast_succ (n : ℕ) :
    balancedInt t ((n + 1 : ℕ) : ℤ) = (t : K)⁻¹ ^ n + (t : K) * balancedInt t (n : ℤ) := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  rw [balancedInt_natCast, balancedInt_natCast, sum_range_succ, mul_sum, add_comm]
  congr 1
  · rw [Units.val_zpow_eq_zpow_val, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
  · refine sum_congr rfl fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_one_add₀ ht]
    congr 1
    push_cast
    ring

/-- `t^b [a]_t + t^{-a} [b]_t = [a + b]_t`.
The proof is by induction on `b`, using the recursion for `[n + 1]_t`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedInt_add (a b : ℕ) :
    (t : K) ^ b * balancedInt t (a : ℤ) + (t : K)⁻¹ ^ a * balancedInt t (b : ℤ) =
      balancedInt t ((a + b : ℕ) : ℤ) := by
  induction b with
  | zero => rw [balancedInt_natCast_zero, Nat.add_zero, pow_zero, one_mul, mul_zero, add_zero]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 from rfl, balancedInt_natCast_succ,
      balancedInt_natCast_succ, ← ih]
    ring

/-- `(t − t⁻¹) [n]_t = t^n − t^{-n}`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem sub_inv_mul_balancedInt (n : ℕ) :
    ((t : K) - (t : K)⁻¹) * balancedInt t (n : ℤ) = (t : K) ^ n - (t : K)⁻¹ ^ n := by
  induction n with
  | zero => rw [balancedInt_natCast_zero, mul_zero, pow_zero, pow_zero, sub_self]
  | succ n ih =>
    rw [balancedInt_natCast_succ, mul_add, mul_left_comm, ih]
    ring

/-- `[n + 1]! = [n]! [n + 1]`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedFactorial_succ (n : ℕ) :
    balancedFactorial t (n + 1) = balancedFactorial t n * balancedInt t ((n + 1 : ℕ) : ℤ) := by
  rw [balancedFactorial, balancedFactorial, prod_range_succ, Nat.cast_succ]

/-- If no `[n + 1]_t` vanishes, no `[n]_t!` vanishes.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedFactorial_ne_zero (hne : ∀ n : ℕ, balancedInt t ((n + 1 : ℕ) : ℤ) ≠ 0)
    (n : ℕ) : balancedFactorial t n ≠ 0 := by
  induction n with
  | zero => simp [balancedFactorial]
  | succ n ih => rw [balancedFactorial_succ]; exact mul_ne_zero ih (hne n)

variable {B : Type*} [Ring B] [Algebra K B]

/-- If `Y X = c X Y` then `Y^b X = c^b X Y^b`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem pow_mul_of_mul_eq (X Y : B) (c : K) (h : Y * X = c • (X * Y)) (b : ℕ) :
    Y ^ b * X = c ^ b • (X * Y ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ', ← pow_succ]

/-- If `Y X = c X Y` then `(X Y)^n = c^m X^n Y^n` for some `m`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.3, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem exists_mul_pow (X Y : B) (c : K) (h : Y * X = c • (X * Y)) (n : ℕ) :
    ∃ m : ℕ, (X * Y) ^ n = c ^ m • (X ^ n * Y ^ n) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + n, ?_⟩
    rw [pow_succ, hm, smul_mul_assoc, mul_assoc, ← mul_assoc (Y ^ n), pow_mul_of_mul_eq X Y c h,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc, ← mul_assoc, ← pow_succ,
      mul_assoc, ← pow_succ]

/-- The divided `t`-binomial theorem: if `Y X = t² X Y` and no `[n + 1]_t` vanishes, then
`(X + Y)^r / [r]! = Σ_{a+b=r} t^{ab} X^a Y^b / ([a]! [b]!)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36, and §3.6.2 (the divided powers), pdf p. 42.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem add_pow_smul (hne : ∀ n : ℕ, balancedInt t ((n + 1 : ℕ) : ℤ) ≠ 0) (X Y : B)
    (h : Y * X = ((t : K) ^ 2) • (X * Y)) (r : ℕ) :
    (balancedFactorial t r)⁻¹ • (X + Y) ^ r = ∑ p ∈ antidiagonal r,
      ((t : K) ^ (p.1 * p.2) * (balancedFactorial t p.1)⁻¹ * (balancedFactorial t p.2)⁻¹) •
        (X ^ p.1 * Y ^ p.2) := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  have hf := balancedFactorial_ne_zero t hne
  set T : ℕ × ℕ → B := fun p =>
    ((t : K) ^ (p.1 * p.2) * (balancedFactorial t p.1)⁻¹ * (balancedFactorial t p.2)⁻¹) •
      (X ^ p.1 * Y ^ p.2) with hT
  induction r with
  | zero => simp [T, balancedFactorial]
  | succ r ih =>
    have hX : ∀ p ∈ antidiagonal r,
        T p * X = ((t : K) ^ p.2 * balancedInt t ((p.1 + 1 : ℕ) : ℤ)) • T (p.1 + 1, p.2) := by
      intro p _
      simp only [T]
      rw [smul_mul_assoc, mul_assoc (X ^ p.1), pow_mul_of_mul_eq X Y _ h, mul_smul_comm,
        ← mul_assoc, ← pow_succ, smul_smul, smul_smul]
      congr 1
      rw [balancedFactorial_succ]
      have h1 := hf p.1
      have h2 := hf p.2
      have h3 := hne p.1
      field_simp
      ring
    have hY : ∀ p ∈ antidiagonal r,
        T p * Y = ((t : K)⁻¹ ^ p.1 * balancedInt t ((p.2 + 1 : ℕ) : ℤ)) • T (p.1, p.2 + 1) := by
      intro p _
      simp only [T]
      rw [smul_mul_assoc, mul_assoc (X ^ p.1), ← pow_succ, smul_smul]
      congr 1
      rw [balancedFactorial_succ, inv_pow]
      have h1 := hf p.1
      have h2 := hf p.2
      have h3 := hne p.2
      have h4 : (t : K) ^ p.1 ≠ 0 := pow_ne_zero _ ht
      field_simp
      ring
    have hR : balancedInt t ((r + 1 : ℕ) : ℤ) • ∑ p ∈ antidiagonal (r + 1), T p =
        ∑ p ∈ antidiagonal (r + 1), ((t : K) ^ p.2 * balancedInt t (p.1 : ℤ)) • T p +
          ∑ p ∈ antidiagonal (r + 1), ((t : K)⁻¹ ^ p.1 * balancedInt t (p.2 : ℤ)) • T p := by
      rw [smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [← add_smul, balancedInt_add, mem_antidiagonal.mp hp]
    have key : (∑ p ∈ antidiagonal r, T p) * (X + Y) =
        balancedInt t ((r + 1 : ℕ) : ℤ) • ∑ p ∈ antidiagonal (r + 1), T p := by
      rw [hR, mul_add, sum_mul, sum_mul, sum_congr rfl hX, sum_congr rfl hY,
        Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
      simp only [balancedInt_natCast_zero, mul_zero, zero_smul, zero_add]
    calc (balancedFactorial t (r + 1))⁻¹ • (X + Y) ^ (r + 1)
        = (balancedInt t ((r + 1 : ℕ) : ℤ))⁻¹ •
            (((balancedFactorial t r)⁻¹ • (X + Y) ^ r) * (X + Y)) := by
          rw [balancedFactorial_succ, pow_succ, smul_mul_assoc, smul_smul, mul_inv, mul_comm]
      _ = (balancedInt t ((r + 1 : ℕ) : ℤ))⁻¹ • ((∑ p ∈ antidiagonal r, T p) * (X + Y)) := by
          rw [ih]
      _ = ∑ p ∈ antidiagonal (r + 1), T p := by
          rw [key, smul_smul, inv_mul_cancel₀ (hne r), one_smul]

end Binomial

variable {k : Type} [Field k] {I : Type} {A : Matrix I I ℤ} {d : I → ℕ}

/-- `[n + 1]_{v^m} ≠ 0` in `k(v)` for `m ≠ 0`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedInt_ratParam_ne_zero (m : ℕ) (hm : m ≠ 0) (n : ℕ) :
    balancedInt (ratParam k ^ m) ((n + 1 : ℕ) : ℤ) ≠ 0 := by
  intro h
  have h1 := sub_inv_mul_balancedInt (ratParam k ^ m) (n + 1)
  rw [h, mul_zero] at h1
  apply RankOneWeyl.ratParam_pow_sub_inv_ne_zero (k := k) (m * (n + 1)) (by positivity)
  rw [pow_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val (ratParam k ^ m) (n + 1),
    ← inv_pow]
  exact h1.symm

/-- The balanced binomials `[a + b]! / ([a]! [b]!)` at `v^m`, `m ≠ 0`, lie in `k[v, v⁻¹]` (the
`k`-subalgebra of `k(v)` generated by `v^{±1}`), by the recursion
`[a+b+2 choose a+1] = v^{m(b+1)} [a+b+1 choose a] + v^{−m(a+1)} [a+b+1 choose a+1]`. These are the
coefficients of the divided powers on the lattice of a Weyl module.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, §3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedBinomial_mem (m : ℕ) (hm : m ≠ 0) (a b : ℕ) :
    balancedFactorial (ratParam k ^ m) (a + b) * (balancedFactorial (ratParam k ^ m) a)⁻¹ *
        (balancedFactorial (ratParam k ^ m) b)⁻¹ ∈
      Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
  set t : (RatFunc k)ˣ := ratParam k ^ m
  have hne := balancedInt_ratParam_ne_zero (k := k) m hm
  have hf := balancedFactorial_ne_zero t hne
  have ht : (t : RatFunc k) = RatFunc.X ^ m := by
    simp only [t, Units.val_pow_eq_pow_val]
    rfl
  have hX : (RatFunc.X : RatFunc k) ∈
      Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hXi : (RatFunc.X⁻¹ : RatFunc k) ∈
      Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have h0 : balancedFactorial t 0 = 1 := by simp [balancedFactorial]
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add, h0, inv_one, mul_one, mul_inv_cancel₀ (hf b)]
    exact one_mem _
  | succ a iha =>
    induction b with
    | zero =>
      rw [Nat.add_zero, mul_inv_cancel₀ (hf (a + 1)), h0, inv_one, mul_one]
      exact one_mem _
    | succ b ihb =>
      have key : balancedFactorial t (a + 1 + (b + 1)) * (balancedFactorial t (a + 1))⁻¹ *
          (balancedFactorial t (b + 1))⁻¹ =
          (t : RatFunc k) ^ (b + 1) * (balancedFactorial t (a + (b + 1)) *
            (balancedFactorial t a)⁻¹ * (balancedFactorial t (b + 1))⁻¹) +
          (t : RatFunc k)⁻¹ ^ (a + 1) * (balancedFactorial t (a + 1 + b) *
            (balancedFactorial t (a + 1))⁻¹ * (balancedFactorial t b)⁻¹) := by
        have e1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        have e2 : a + (b + 1) = a + b + 1 := by omega
        have e3 : a + 1 + b = a + b + 1 := by omega
        have hadd := balancedInt_add t (a + 1) (b + 1)
        rw [show a + 1 + (b + 1) = (a + b + 1) + 1 by omega] at hadd
        rw [e1, e2, e3, balancedFactorial_succ t (a + b + 1), balancedFactorial_succ t a,
          balancedFactorial_succ t b, ← hadd]
        have h1 := hf a
        have h2 := hf b
        have h3 := hf (a + b + 1)
        have h4 : balancedInt t ((a + 1 : ℕ) : ℤ) ≠ 0 := hne a
        have h5 : balancedInt t ((b + 1 : ℕ) : ℤ) ≠ 0 := hne b
        have h6 : (t : RatFunc k) ≠ 0 := t.ne_zero
        field_simp
      rw [key]
      refine add_mem (mul_mem ?_ (iha (b + 1))) (mul_mem ?_ ihb)
      · rw [ht]; exact pow_mem (pow_mem hX _) _
      · rw [ht, ← inv_pow]; exact pow_mem (pow_mem hXi _) _

/-- `v^z ∈ U_R^L` for every integer `z`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem algebraMap_zpow_mem (z : ℤ) :
    algebraMap (RatFunc k) (Uvrat k A d) ((ratParam k ^ z : (RatFunc k)ˣ) : RatFunc k) ∈
      lusztigForm k A d := by
  have hX : algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X ∈ lusztigForm k A d :=
    Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _))
  have hXi : algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X⁻¹ ∈ lusztigForm k A d :=
    Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _ rfl))
  have hv : ((ratParam k : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X := rfl
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, hv, map_pow]
    exact pow_mem hX n
  | negSucc n =>
    rw [zpow_negSucc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, hv, ← inv_pow, map_pow]
    exact pow_mem hXi _

/-- `u • x ∈ U_R^L` for `x ∈ U_R^L` and `u` a power of `v`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem smul_mem {u : (RatFunc k)ˣ} (hu : u ∈ Subgroup.zpowers (ratParam k)) {x : Uvrat k A d}
    (hx : x ∈ lusztigForm k A d) : (u : RatFunc k) • x ∈ lusztigForm k A d := by
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  rw [Algebra.smul_def]
  exact mul_mem (algebraMap_zpow_mem z) hx

/-- The divided powers `E^{(n)}`, `F^{(n)}` and the powers `K^{±n}` lie in `U_R^L`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem dividedPower_mem (g : Gen I) (n : ℕ) :
    Uvrat.dividedPower k A d g n ∈ lusztigForm k A d :=
  Algebra.subset_adjoin (Or.inr ⟨(g, n), rfl⟩)

variable [Subsingleton I]

omit [Subsingleton I] in
/-- `F_i K_i⁻¹ = q_i^{-a_ii} K_i⁻¹ F_i` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem F_mul_Kinv {K : Type} [CommRing K] {q : Kˣ} (i : I) :
    UqAt.gen A d q (.F i) * UqAt.gen A d q (.Kinv i) =
      (((q ^ d i) ^ (-A i i) : Kˣ) : K) • (UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.F i)) := by
  calc UqAt.gen A d q (.F i) * UqAt.gen A d q (.Kinv i) =
        UqAt.gen A d q (.Kinv i) * (UqAt.gen A d q (.K i) * UqAt.gen A d q (.F i)) *
          UqAt.gen A d q (.Kinv i) := by
        rw [← mul_assoc, Kinv_mul_K, one_mul]
    _ = _ := by
        rw [K_mul_F, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

omit [Subsingleton I] in
/-- `K_i⁻¹ F_i = q_i^{a_ii} F_i K_i⁻¹` in `U_q(g)`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kinv_mul_F {K : Type} [CommRing K] {q : Kˣ} (i : I) :
    UqAt.gen A d q (.Kinv i) * UqAt.gen A d q (.F i) =
      (((q ^ d i) ^ A i i : Kˣ) : K) • (UqAt.gen A d q (.F i) * UqAt.gen A d q (.Kinv i)) := by
  rw [F_mul_Kinv, smul_smul, scalar_mul_neg, one_smul]

omit [Subsingleton I] in
/-- With `a_ii = 2`, the scalar `q_i^{a_ii}` is `(q^{d_i})²`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.5, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem scalar_eq_sq {K : Type} [CommRing K] (q : Kˣ) (i : I) (hA : A i i = 2) :
    (((q ^ d i) ^ A i i : Kˣ) : K) = ((q ^ d i : Kˣ) : K) ^ 2 := by
  rw [hA, ← Units.val_pow_eq_pow_val]
  rfl

/-- The coproduct of a divided power `E^{(r)}` of the rational form in rank one (`a_ii = 2`,
`d_i ≠ 0`), in Lusztig's convention: `Δ E^{(r)} = Σ_{a+b=r} v_i^{ab} E^{(a)} K^b ⊗ E^{(b)}`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119 (the closure); for the
convention of the coproduct, Habiro–Lê, Unified quantum invariants for integral homology spheres
associated with simple Lie algebras, 3.1.4, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_dividedPower_E (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (r : ℕ) :
    Coalgebra.comul (R := RatFunc k) (Uvrat.dividedPower k A d (.E i) r) =
      ∑ p ∈ antidiagonal r, (((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) ^ (p.1 * p.2)) •
        ((Uvrat.dividedPower k A d (.E i) p.1 * Uvrat.dividedPower k A d (.K i) p.2) ⊗ₜ[RatFunc k]
          Uvrat.dividedPower k A d (.E i) p.2) := by
  set t : (RatFunc k)ˣ := ratParam k ^ d i
  set E := UqAt.gen A d (ratParam k) (.E i)
  set Kg := UqAt.gen A d (ratParam k) (.K i)
  set X : UqAt A d (ratParam k) ⊗[RatFunc k] UqAt A d (ratParam k) := E ⊗ₜ[RatFunc k] 1
  set Y : UqAt A d (ratParam k) ⊗[RatFunc k] UqAt A d (ratParam k) := Kg ⊗ₜ[RatFunc k] E
  have hYX : Y * X = ((t : RatFunc k) ^ 2) • (X * Y) := by
    simp only [X, Y]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      scalar_eq_sq _ i hA, mul_one, one_mul, smul_tmul']
  show comulAlgHom A d (ratParam k)
    ((balancedFactorial t r)⁻¹ • E ^ r) = _
  rw [map_smul, map_pow, comulAlgHom_gen]
  change (balancedFactorial t r)⁻¹ • (X + Y) ^ r = _
  refine (add_pow_smul t (balancedInt_ratParam_ne_zero (d i) hd) X Y hYX r).trans
    (sum_congr rfl fun p _ => ?_)
  simp only [X, Y, Uvrat.dividedPower, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc]
  rw [← smul_tmul', tmul_smul, smul_smul, smul_smul]

/-- The coproduct of a divided power `F^{(r)}` of the rational form in rank one (`a_ii = 2`,
`d_i ≠ 0`), in Lusztig's convention: `Δ F^{(r)} = Σ_{a+b=r} v_i^{ab} F^{(b)} ⊗ F^{(a)} K^{-b}`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119 (the closure); for the
convention of the coproduct, Habiro–Lê, Unified quantum invariants for integral homology spheres
associated with simple Lie algebras, 3.1.4, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_dividedPower_F (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (r : ℕ) :
    Coalgebra.comul (R := RatFunc k) (Uvrat.dividedPower k A d (.F i) r) =
      ∑ p ∈ antidiagonal r, (((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) ^ (p.1 * p.2)) •
        (Uvrat.dividedPower k A d (.F i) p.2 ⊗ₜ[RatFunc k]
          (Uvrat.dividedPower k A d (.F i) p.1 * Uvrat.dividedPower k A d (.Kinv i) p.2)) := by
  set t : (RatFunc k)ˣ := ratParam k ^ d i
  set F := UqAt.gen A d (ratParam k) (.F i)
  set Ki := UqAt.gen A d (ratParam k) (.Kinv i)
  set X : UqAt A d (ratParam k) ⊗[RatFunc k] UqAt A d (ratParam k) := 1 ⊗ₜ[RatFunc k] F
  set Y : UqAt A d (ratParam k) ⊗[RatFunc k] UqAt A d (ratParam k) := F ⊗ₜ[RatFunc k] Ki
  have hYX : Y * X = ((t : RatFunc k) ^ 2) • (X * Y) := by
    simp only [X, Y]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, Kinv_mul_F,
      scalar_eq_sq _ i hA, mul_one, one_mul, tmul_smul]
  show comulAlgHom A d (ratParam k)
    ((balancedFactorial t r)⁻¹ • F ^ r) = _
  rw [map_smul, map_pow, comulAlgHom_gen]
  change (balancedFactorial t r)⁻¹ • (Y + X) ^ r = _
  rw [add_comm]
  refine (add_pow_smul t (balancedInt_ratParam_ne_zero (d i) hd) X Y hYX r).trans
    (sum_congr rfl fun p _ => ?_)
  simp only [X, Y, Uvrat.dividedPower, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc]
  rw [← smul_tmul', tmul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- `Δ E^{(r)}` lies in the `k`-span of the tensors `x ⊗ y` with `x, y ∈ U_R^L` (rank one,
`a_ii = 2`, `d_i ≠ 0`): Lusztig's form is closed under the coproduct on this generator.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_dividedPower_E_mem (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (r : ℕ) :
    Coalgebra.comul (R := RatFunc k) (Uvrat.dividedPower k A d (.E i) r) ∈
      Submodule.span k (Set.image2 (fun x y : Uvrat k A d => x ⊗ₜ[RatFunc k] y)
        (lusztigForm k A d) (lusztigForm k A d)) := by
  rw [comul_dividedPower_E i hA hd]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [smul_tmul']
  refine Submodule.subset_span ⟨_, ?_, _, dividedPower_mem _ _, rfl⟩
  rw [← Units.val_pow_eq_pow_val]
  exact smul_mem (Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _)
    (mul_mem (dividedPower_mem _ _) (dividedPower_mem _ _))

/-- `Δ F^{(r)}` lies in the `k`-span of the tensors `x ⊗ y` with `x, y ∈ U_R^L` (rank one,
`a_ii = 2`, `d_i ≠ 0`): Lusztig's form is closed under the coproduct on this generator.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_dividedPower_F_mem (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (r : ℕ) :
    Coalgebra.comul (R := RatFunc k) (Uvrat.dividedPower k A d (.F i) r) ∈
      Submodule.span k (Set.image2 (fun x y : Uvrat k A d => x ⊗ₜ[RatFunc k] y)
        (lusztigForm k A d) (lusztigForm k A d)) := by
  rw [comul_dividedPower_F i hA hd]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [smul_tmul']
  refine Submodule.subset_span ⟨_, ?_, _, mul_mem (dividedPower_mem _ _) (dividedPower_mem _ _),
    rfl⟩
  rw [← Units.val_pow_eq_pow_val]
  exact smul_mem (Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _)
    (dividedPower_mem _ _)

/-- The antipode of the rational form respects powers: `S(x^n) = S(x)^n`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.4, p. 37.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipodeLin_pow {K : Type} [CommRing K] {q : Kˣ} (x : UqAt A d q) (n : ℕ) :
    antipodeLin A d q (x ^ n) = antipodeLin A d q x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, antipodeLin_one]
  | succ n ih => rw [pow_succ, antipodeLin_mul, ih, ← pow_succ']

/-- The antipode of the rational form maps Lusztig's form `U_R^L` into itself (rank one):
`S(E^{(n)}) = (−1)^n v^{…} K^{−n} E^{(n)}`, `S(F^{(n)}) = (−1)^n v^{…} F^{(n)} K^n`,
`S(K^{±n}) = K^{∓n}`, and `S` reverses products.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem antipode_mem {x : Uvrat k A d} (hx : x ∈ lusztigForm k A d) :
    HopfAlgebra.antipode (RatFunc k) x ∈ lusztigForm k A d := by
  show antipodeLin A d (ratParam k) x ∈ lusztigForm k A d
  have hS1 (c : RatFunc k) : antipodeLin A d (ratParam k) (algebraMap (RatFunc k) _ c) =
      algebraMap (RatFunc k) _ c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, antipodeLin_one]
  have hneg : (-1 : Uvrat k A d) ∈ lusztigForm k A d := neg_mem (one_mem _)
  have hnp (y : UqAt A d (ratParam k)) (n : ℕ) : (-y) ^ n = (-1) ^ n * y ^ n := neg_pow y n
  have hs (i : I) (m : ℕ) : ((((ratParam k ^ d i) ^ A i i) ^ m : (RatFunc k)ˣ)) ∈
      Subgroup.zpowers (ratParam k) :=
    Subgroup.pow_mem _ (Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _) _
  have hs' (i : I) (m : ℕ) : ((((ratParam k ^ d i) ^ (-A i i)) ^ m : (RatFunc k)ˣ)) ∈
      Subgroup.zpowers (ratParam k) :=
    Subgroup.pow_mem _ (Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _) _
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (rfl | rfl) | ⟨⟨g, n⟩, rfl⟩
    · rw [hS1]; exact Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _))
    · rw [hS1]; exact Algebra.subset_adjoin (Or.inl (Set.mem_insert_of_mem _ rfl))
    · cases g with
      | E i =>
        obtain ⟨m, hm⟩ := exists_mul_pow (UqAt.gen A d (ratParam k) (.Kinv i))
          (UqAt.gen A d (ratParam k) (.E i)) _ (E_mul_Kinv i) n
        simp only [Uvrat.dividedPower]
        rw [map_smul, antipodeLin_pow, antipodeLin_gen]
        simp only [antipodeGen, MulOpposite.unop_op]
        rw [hnp, hm]
        have e : (balancedFactorial (ratParam k ^ d i) n)⁻¹ •
            ((-1 : Uvrat k A d) ^ n * ((((ratParam k ^ d i) ^ A i i : (RatFunc k)ˣ) :
              RatFunc k) ^ m • (UqAt.gen A d (ratParam k) (.Kinv i) ^ n *
                UqAt.gen A d (ratParam k) (.E i) ^ n))) =
            (-1 : Uvrat k A d) ^ n * ((((ratParam k ^ d i) ^ A i i : (RatFunc k)ˣ) :
              RatFunc k) ^ m • (UqAt.gen A d (ratParam k) (.Kinv i) ^ n *
                ((balancedFactorial (ratParam k ^ d i) n)⁻¹ •
                  UqAt.gen A d (ratParam k) (.E i) ^ n))) := by
          simp only [mul_smul_comm, smul_smul, mul_comm]
        rw [e, ← Units.val_pow_eq_pow_val]
        exact mul_mem (pow_mem hneg n) (smul_mem (hs i m)
          (mul_mem (dividedPower_mem (.Kinv i) n) (dividedPower_mem (.E i) n)))
      | F i =>
        obtain ⟨m, hm⟩ := exists_mul_pow (UqAt.gen A d (ratParam k) (.F i))
          (UqAt.gen A d (ratParam k) (.K i)) _ (K_mul_F i) n
        simp only [Uvrat.dividedPower]
        rw [map_smul, antipodeLin_pow, antipodeLin_gen]
        simp only [antipodeGen, MulOpposite.unop_op]
        rw [hnp, hm]
        have e : (balancedFactorial (ratParam k ^ d i) n)⁻¹ •
            ((-1 : Uvrat k A d) ^ n * ((((ratParam k ^ d i) ^ (-A i i) : (RatFunc k)ˣ) :
              RatFunc k) ^ m • (UqAt.gen A d (ratParam k) (.F i) ^ n *
                UqAt.gen A d (ratParam k) (.K i) ^ n))) =
            (-1 : Uvrat k A d) ^ n * ((((ratParam k ^ d i) ^ (-A i i) : (RatFunc k)ˣ) :
              RatFunc k) ^ m • (((balancedFactorial (ratParam k ^ d i) n)⁻¹ •
                UqAt.gen A d (ratParam k) (.F i) ^ n) * UqAt.gen A d (ratParam k) (.K i) ^ n)) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
        rw [e, ← Units.val_pow_eq_pow_val]
        exact mul_mem (pow_mem hneg n) (smul_mem (hs' i m)
          (mul_mem (dividedPower_mem (.F i) n) (dividedPower_mem (.K i) n)))
      | K i =>
        simp only [Uvrat.dividedPower]
        rw [antipodeLin_pow, antipodeLin_gen]
        exact dividedPower_mem (.Kinv i) n
      | Kinv i =>
        simp only [Uvrat.dividedPower]
        rw [antipodeLin_pow, antipodeLin_gen]
        exact dividedPower_mem (.K i) n
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply k (RatFunc k), hS1]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [antipodeLin_mul]; exact mul_mem hy hx

omit [Subsingleton I] in
/-- The `k`-span of the tensors `x ⊗ y`, `x, y ∈ U_R^L`, is closed under multiplication.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem span_mul_mem {a b : UqAt A d (ratParam k) ⊗[RatFunc k] UqAt A d (ratParam k)}
    (ha : a ∈ Submodule.span k (Set.image2 (fun x y : Uvrat k A d => x ⊗ₜ[RatFunc k] y)
      (lusztigForm k A d) (lusztigForm k A d)))
    (hb : b ∈ Submodule.span k (Set.image2 (fun x y : Uvrat k A d => x ⊗ₜ[RatFunc k] y)
      (lusztigForm k A d) (lusztigForm k A d))) :
    a * b ∈ Submodule.span k (Set.image2 (fun x y : Uvrat k A d => x ⊗ₜ[RatFunc k] y)
      (lusztigForm k A d) (lusztigForm k A d)) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨x, hx, y, hy, rfl⟩ := ha
      obtain ⟨x', hx', y', hy', rfl⟩ := hb
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.subset_span ⟨_, mul_mem hx hx', _, mul_mem hy hy', rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add a a' _ _ ha ha' => rw [add_mul]; exact add_mem ha ha'
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- Lusztig's form is closed under the coproduct in rank one (`a_ii = 2`, `d_i ≠ 0`): for every
`x ∈ U_R^L`, `Δ x` lies in the `k`-span of the tensors `x' ⊗ x''` with `x', x'' ∈ U_R^L`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem comul_mem_span (hA : ∀ i, A i i = 2) (hd : ∀ i, d i ≠ 0) {x : Uvrat k A d}
    (hx : x ∈ lusztigForm k A d) :
    Coalgebra.comul (R := RatFunc k) x ∈
      Submodule.span k (Set.image2 (fun x y : Uvrat k A d => x ⊗ₜ[RatFunc k] y)
        (lusztigForm k A d) (lusztigForm k A d)) := by
  show comulAlgHom A d (ratParam k) x ∈ _
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (rfl | rfl) | ⟨⟨g, n⟩, rfl⟩
    · rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
      exact Submodule.subset_span ⟨_, Algebra.subset_adjoin (Or.inl (Set.mem_insert _ _)), 1,
        one_mem _, rfl⟩
    · rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
      exact Submodule.subset_span ⟨_, Algebra.subset_adjoin
        (Or.inl (Set.mem_insert_of_mem _ rfl)), 1, one_mem _, rfl⟩
    · cases g with
      | E i => exact comul_dividedPower_E_mem i (hA i) (hd i) n
      | F i => exact comul_dividedPower_F_mem i (hA i) (hd i) n
      | K i =>
        simp only [Uvrat.dividedPower]
        rw [map_pow, comulAlgHom_gen]
        simp only [comulGen]
        rw [Algebra.TensorProduct.tmul_pow]
        exact Submodule.subset_span ⟨_, dividedPower_mem (.K i) n, _, dividedPower_mem (.K i) n,
          rfl⟩
      | Kinv i =>
        simp only [Uvrat.dividedPower]
        rw [map_pow, comulAlgHom_gen]
        simp only [comulGen]
        rw [Algebra.TensorProduct.tmul_pow]
        exact Submodule.subset_span ⟨_, dividedPower_mem (.Kinv i) n, _,
          dividedPower_mem (.Kinv i) n, rfl⟩
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply k (RatFunc k), AlgHom.commutes,
      Algebra.TensorProduct.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact Submodule.subset_span ⟨_, Subalgebra.algebraMap_mem _ r, 1, one_mem _, rfl⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact span_mul_mem hx hy

/-- The counit maps Lusztig's form into `k[v, v⁻¹] ⊆ k(v)` (the `k`-subalgebra generated by
`v^{±1}`), in rank one: `ε(E^{(n)}) = ε(F^{(n)}) = 0` for `n ≥ 1`, `ε(K^{±n}) = 1`, `ε(v) = v`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem counit_mem {x : Uvrat k A d} (hx : x ∈ lusztigForm k A d) :
    Coalgebra.counit (R := RatFunc k) x ∈
      Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
  show counitAlgHom A d (ratParam k) x ∈ _
  have hE (i : I) (g : Gen I) (n : ℕ) (hg : counitGen g = (0 : RatFunc k)) :
      counitAlgHom A d (ratParam k)
        ((balancedFactorial (ratParam k ^ d i) n)⁻¹ • UqAt.gen A d (ratParam k) g ^ n) ∈
        Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
    rw [map_smul, map_pow, counitAlgHom_gen, hg]
    cases n with
    | zero =>
      simp only [pow_zero, balancedFactorial, prod_range_zero, inv_one, one_smul]
      exact one_mem _
    | succ n => rw [zero_pow n.succ_ne_zero, smul_zero]; exact zero_mem _
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (rfl | rfl) | ⟨⟨g, n⟩, rfl⟩
    · rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    · cases g with
      | E i => exact hE i (.E i) n rfl
      | F i => exact hE i (.F i) n rfl
      | K i =>
        simp only [Uvrat.dividedPower]
        rw [map_pow, counitAlgHom_gen]
        exact pow_mem (one_mem _) n
      | Kinv i =>
        simp only [Uvrat.dividedPower]
        rw [map_pow, counitAlgHom_gen]
        exact pow_mem (one_mem _) n
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply k (RatFunc k), AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

omit [Subsingleton I] in
/-- `F^r e_j = e_{j+r}` in the representation `V_n` for `j + r ≤ n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Fop_pow_single (n j r : ℕ) (h : j + r < n + 1) :
    (RankOneWeylRep.Fop (k := k) n ^ r) (Pi.single ⟨j, by omega⟩ 1) =
      Pi.single ⟨j + r, h⟩ 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), RankOneWeylRep.Fop_single n (j + r) h]
    rfl

/-- On the lattice vectors `f_j = e_j / [j]!` of the representation `V_n` (rank one, `a_ii = 2`,
`d_i ≠ 0`, `t = v^{d_i}`), the divided power `F^{(r)}` acts by a balanced binomial:
`F^{(r)} f_j = ([j + r]! / ([j]! [r]!)) f_{j+r}` for `j + r ≤ n`, a coefficient in `k[v, v⁻¹]`
(`balancedBinomial_mem`).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_dividedPower_F (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (n j r : ℕ)
    (h : j + r < n + 1) :
    RankOneWeylRep.rep A d i hA hd n (Uvrat.dividedPower k A d (.F i) r)
        ((balancedFactorial (ratParam k ^ d i) j)⁻¹ • Pi.single ⟨j, by omega⟩ 1) =
      (balancedFactorial (ratParam k ^ d i) (j + r) * (balancedFactorial (ratParam k ^ d i) j)⁻¹ *
          (balancedFactorial (ratParam k ^ d i) r)⁻¹) •
        ((balancedFactorial (ratParam k ^ d i) (j + r))⁻¹ • Pi.single ⟨j + r, h⟩ 1) := by
  have hf := balancedFactorial_ne_zero _ (balancedInt_ratParam_ne_zero (k := k) (d i) hd)
  simp only [Uvrat.dividedPower]
  rw [map_smul, map_smul, map_pow, RankOneWeylRep.rep_gen i hA hd n (.F i), LinearMap.smul_apply]
  simp only [RankOneWeylRep.opGen]
  rw [Fop_pow_single n j r h, smul_smul, smul_smul]
  congr 1
  have h1 := hf (j + r)
  have h2 := hf j
  have h3 := hf r
  field_simp

/-- `[j]! · Π_{s < r} [j + s + 1] = [j + r]!`.

See more: Habiro–Lê, Unified quantum invariants for integral homology spheres associated with simple
Lie algebras, 3.1.2, p. 36.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem balancedFactorial_mul_prod {K : Type*} [Field K] (t : Kˣ) (j r : ℕ) :
    balancedFactorial t j * ∏ s ∈ range r, balancedInt t ((j + s + 1 : ℕ) : ℤ) =
      balancedFactorial t (j + r) := by
  induction r with
  | zero => rw [prod_range_zero, mul_one, Nat.add_zero]
  | succ r ih => rw [prod_range_succ, ← mul_assoc, ih, ← balancedFactorial_succ]; rfl

/-- `E e_{j+1} = ecoef t n j · e_j` (`[j+1][n−j]` when `t − t⁻¹ ≠ 0`, `ecoef_eq`)
in `V_n` for `j < n` (the coefficient `ecoef`).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Eop_single (t : RatFunc k) (n j : ℕ) (hj : j + 1 < n + 1) :
    RankOneWeylRep.Eop t n (Pi.single ⟨j + 1, hj⟩ 1) =
      RankOneWeylRep.ecoef t n j • Pi.single ⟨j, by omega⟩ 1 := by
  funext x
  rw [RankOneWeylRep.Eop_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : (x : ℕ) = j
  · obtain ⟨x, hxn⟩ := x
    simp only at hx
    subst hx
    rw [dif_pos (by simp only; omega)]
    simp
  · rw [Pi.single_eq_of_ne (fun h => hx (by rw [h])), mul_zero]
    split_ifs with h
    · rw [Pi.single_eq_of_ne (fun h' => hx (by
        have := congrArg Fin.val h'; simp only at this; omega)), mul_zero]
    · rfl

/-- `E^r e_{j+r} = (Π_{s<r} ecoef t n (j+s)) · e_j`
(`Π_{s<r} [j+s+1][n−j−s]` when `t − t⁻¹ ≠ 0`, `ecoef_eq`) in `V_n` for `j + r ≤ n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Eop_pow_single (t : RatFunc k) (n j r : ℕ) (h : j + r < n + 1) :
    (RankOneWeylRep.Eop t n ^ r) (Pi.single ⟨j + r, h⟩ 1) =
      (∏ s ∈ range r, RankOneWeylRep.ecoef t n (j + s)) • Pi.single ⟨j, by omega⟩ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Module.End.mul_apply]
    have e : (⟨j + (r + 1), h⟩ : Fin (n + 1)) = ⟨j + r + 1, by omega⟩ := rfl
    rw [e, Eop_single t n (j + r) (by omega), map_smul, ih (by omega), smul_smul,
      prod_range_succ, mul_comm]

/-- The coefficient of `E` on `V_n` is a product of balanced integers:
`ecoef t n j = [j + 1]_t [n − j]_t` (for `t − t⁻¹ ≠ 0`).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem ecoef_eq (u : (RatFunc k)ˣ) (hs : (u : RatFunc k) - (u : RatFunc k)⁻¹ ≠ 0) (n j : ℕ) :
    RankOneWeylRep.ecoef (u : RatFunc k) n j =
      balancedInt u ((j + 1 : ℕ) : ℤ) * balancedInt u ((n - j : ℕ) : ℤ) := by
  have h1 := sub_inv_mul_balancedInt u (j + 1)
  have h2 := sub_inv_mul_balancedInt u (n - j)
  have hs2 : (u : RatFunc k) ^ 2 - 1 ≠ 0 := by
    intro h; apply hs; field_simp; linear_combination h
  unfold RankOneWeylRep.ecoef
  rw [← inv_pow, ← inv_pow, ← h1, ← h2]
  field_simp

/-- On the lattice vectors `f_j = e_j / [j]!` of the representation `V_n`, `n = j + r + m` (rank
one, `a_ii = 2`, `d_i ≠ 0`, `t = v^{d_i}`), the divided power `E^{(r)}` acts by a balanced
binomial: `E^{(r)} f_{j+r} = ([m + r]! / ([m]! [r]!)) f_j`, a coefficient in `k[v, v⁻¹]`
(`balancedBinomial_mem`).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_dividedPower_E (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (j r m : ℕ) :
    RankOneWeylRep.rep A d i hA hd (j + r + m) (Uvrat.dividedPower k A d (.E i) r)
        ((balancedFactorial (ratParam k ^ d i) (j + r))⁻¹ • Pi.single ⟨j + r, by omega⟩ 1) =
      (balancedFactorial (ratParam k ^ d i) (m + r) * (balancedFactorial (ratParam k ^ d i) m)⁻¹ *
          (balancedFactorial (ratParam k ^ d i) r)⁻¹) •
        ((balancedFactorial (ratParam k ^ d i) j)⁻¹ • Pi.single ⟨j, by omega⟩ 1) := by
  have hf := balancedFactorial_ne_zero (ratParam k ^ d i)
    (balancedInt_ratParam_ne_zero (k := k) (d i) hd)
  have hs : ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) -
      ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k)⁻¹ ≠ 0 := by
    have := RankOneWeyl.ratParam_pow_sub_inv_ne_zero (k := k) (d i) hd
    rwa [Units.val_inv_eq_inv_val] at this
  simp only [Uvrat.dividedPower]
  rw [map_smul, map_smul, map_pow, RankOneWeylRep.rep_gen i hA hd _ (.E i), LinearMap.smul_apply]
  simp only [RankOneWeylRep.opGen]
  rw [Eop_pow_single _ _ j r (by omega)]
  simp only [smul_smul]
  congr 1
  have hP : ∏ s ∈ range r,
      RankOneWeylRep.ecoef ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) (j + r + m) (j + s) =
      (∏ s ∈ range r, balancedInt (ratParam k ^ d i) ((j + s + 1 : ℕ) : ℤ)) *
        ∏ s ∈ range r, balancedInt (ratParam k ^ d i) ((m + s + 1 : ℕ) : ℤ) := by
    rw [← prod_range_reflect (fun s => balancedInt (ratParam k ^ d i) ((m + s + 1 : ℕ) : ℤ)) r,
      ← prod_mul_distrib]
    refine prod_congr rfl fun s hs' => ?_
    rw [mem_range] at hs'
    rw [ecoef_eq _ hs]
    congr 3
    omega
  have hP1 := balancedFactorial_mul_prod (ratParam k ^ d i) j r
  have hP2 := balancedFactorial_mul_prod (ratParam k ^ d i) m r
  have hQ : ∏ s ∈ range r, balancedInt (ratParam k ^ d i) ((j + s + 1 : ℕ) : ℤ) ≠ 0 := fun h =>
    hf (j + r) (by rw [← hP1, h, mul_zero])
  rw [hP, ← hP1, ← hP2]
  have h1 := hf j
  have h2 := hf m
  have h3 := hf r
  field_simp

omit [Subsingleton I] in
/-- `F^r e_j = 0` in `V_n` once `j + r > n` (the lowest weight vector `e_n` is killed by `F`).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Fop_pow_single_eq_zero (n j r : ℕ) (hj : j < n + 1) (h : n < j + r) :
    (RankOneWeylRep.Fop (k := k) n ^ r) (Pi.single ⟨j, hj⟩ 1) = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 + (n - j) := ⟨r - 1 - (n - j), by omega⟩
  rw [pow_add, Module.End.mul_apply, Fop_pow_single n j (n - j) (by omega)]
  have e : (⟨j + (n - j), by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext (by simp; omega)
  rw [e, pow_succ, Module.End.mul_apply, RankOneWeylRep.Fop_single_last, map_zero]

omit [Subsingleton I] in
/-- `E e_0 = 0` in `V_n` (the highest weight vector is killed by `E`).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Eop_single_zero (t : RatFunc k) (n : ℕ) :
    RankOneWeylRep.Eop t n (Pi.single 0 1) = 0 := by
  funext x
  rw [RankOneWeylRep.Eop_apply, Pi.zero_apply]
  split_ifs with h
  · rw [Pi.single_eq_of_ne (fun h' => by
      have := congrArg Fin.val h'; simp at this), mul_zero]
  · rfl

omit [Subsingleton I] in
/-- `E^r e_j = 0` in `V_n` once `r > j`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Eop_pow_single_eq_zero (t : RatFunc k) (n j r : ℕ) (hj : j < n + 1) (h : j < r) :
    (RankOneWeylRep.Eop t n ^ r) (Pi.single ⟨j, hj⟩ 1) = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 + j := ⟨r - 1 - j, by omega⟩
  have e : (⟨j, hj⟩ : Fin (n + 1)) = ⟨0 + j, by omega⟩ := Fin.ext (by simp)
  rw [e, pow_add, Module.End.mul_apply, Eop_pow_single t n 0 j (by omega), map_smul, pow_succ,
    Module.End.mul_apply]
  have e0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
  rw [e0, Eop_single_zero, map_zero, smul_zero]

/-- In `V_n`, `F^{(r)} f_j = 0` once `j + r > n` (`f_j = e_j / [j]!`).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_dividedPower_F_eq_zero (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (n j r : ℕ)
    (hj : j < n + 1) (h : n < j + r) :
    RankOneWeylRep.rep A d i hA hd n (Uvrat.dividedPower k A d (.F i) r)
        ((balancedFactorial (ratParam k ^ d i) j)⁻¹ • Pi.single ⟨j, hj⟩ 1) = 0 := by
  simp only [Uvrat.dividedPower]
  rw [map_smul, map_smul, map_pow, RankOneWeylRep.rep_gen i hA hd _ (.F i), LinearMap.smul_apply]
  simp only [RankOneWeylRep.opGen]
  rw [Fop_pow_single_eq_zero n j r hj h, smul_zero, smul_zero]

/-- In `V_n`, `E^{(r)} f_j = 0` once `r > j` (`f_j = e_j / [j]!`).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_dividedPower_E_eq_zero (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (n j r : ℕ)
    (hj : j < n + 1) (h : j < r) :
    RankOneWeylRep.rep A d i hA hd n (Uvrat.dividedPower k A d (.E i) r)
        ((balancedFactorial (ratParam k ^ d i) j)⁻¹ • Pi.single ⟨j, hj⟩ 1) = 0 := by
  simp only [Uvrat.dividedPower]
  rw [map_smul, map_smul, map_pow, RankOneWeylRep.rep_gen i hA hd _ (.E i), LinearMap.smul_apply]
  simp only [RankOneWeylRep.opGen]
  rw [Eop_pow_single_eq_zero _ n j r hj h, smul_zero, smul_zero]

/-- A `k`-submodule of `V_n` stable under `v` and `v⁻¹` is stable under `k[v, v⁻¹]`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem adjoin_smul_mem {n : ℕ} {Λ : Submodule k (Fin (n + 1) → RatFunc k)}
    (hX : ∀ w ∈ Λ, (RatFunc.X : RatFunc k) • w ∈ Λ)
    (hXi : ∀ w ∈ Λ, (RatFunc.X⁻¹ : RatFunc k) • w ∈ Λ)
    {c : RatFunc k} (hc : c ∈ Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)))
    {w : Fin (n + 1) → RatFunc k} (hw : w ∈ Λ) : c • w ∈ Λ := by
  induction hc using Algebra.adjoin_induction generalizing w with
  | mem c hc =>
    rcases hc with rfl | rfl
    · exact hX w hw
    · exact hXi w hw
  | algebraMap r => rw [algebraMap_smul]; exact Λ.smul_mem r hw
  | add c c' _ _ hc hc' => rw [add_smul]; exact Λ.add_mem (hc hw) (hc' hw)
  | mul c c' _ _ hc hc' => rw [mul_smul]; exact hc (hc' hw)

/-- The powers of `v^m` and of `v^{-m}` lie in `k[v, v⁻¹]`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.6, pdf p. 119.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem ratParam_pow_mem (m s : ℕ) :
    ((ratParam k ^ m : (RatFunc k)ˣ) : RatFunc k) ^ s ∈
        Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) ∧
      ((ratParam k ^ m : (RatFunc k)ˣ) : RatFunc k)⁻¹ ^ s ∈
        Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
  have hv : ((ratParam k ^ m : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X ^ m := by
    simp [ratParam]
  have hX : (RatFunc.X : RatFunc k) ∈
      Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  have hXi : (RatFunc.X⁻¹ : RatFunc k) ∈
      Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  rw [hv, ← inv_pow]
  exact ⟨pow_mem (pow_mem hX _) _, pow_mem (pow_mem hXi _) _⟩

/-- `K e_j = t^{n−2j} e_j` in `V_n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kop_single (t : RatFunc k) (n : ℕ) (j : Fin (n + 1)) :
    RankOneWeylRep.Kop t n (Pi.single j 1) = RankOneWeylRep.wt t n j • Pi.single j 1 := by
  funext x
  rw [RankOneWeylRep.Kop_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = j
  · subst hx; simp
  · rw [Pi.single_eq_of_ne hx, mul_zero, mul_zero]

/-- `K⁻¹ e_j = t^{2j−n} e_j` in `V_n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kinvop_single (t : RatFunc k) (n : ℕ) (j : Fin (n + 1)) :
    RankOneWeylRep.Kinvop t n (Pi.single j 1) =
      (RankOneWeylRep.wt t n j)⁻¹ • Pi.single j 1 := by
  funext x
  rw [RankOneWeylRep.Kinvop_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x = j
  · subst hx; simp
  · rw [Pi.single_eq_of_ne hx, mul_zero, mul_zero]

/-- `K^s e_j = t^{s(n−2j)} e_j` in `V_n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kop_pow_single (t : RatFunc k) (n s : ℕ) (j : Fin (n + 1)) :
    (RankOneWeylRep.Kop t n ^ s) (Pi.single j 1) =
      RankOneWeylRep.wt t n j ^ s • Pi.single j 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, Kop_single, smul_smul, ← pow_succ]

/-- `K^{−s} e_j = t^{s(2j−n)} e_j` in `V_n`.

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem Kinvop_pow_single (t : RatFunc k) (n s : ℕ) (j : Fin (n + 1)) :
    (RankOneWeylRep.Kinvop t n ^ s) (Pi.single j 1) =
      (RankOneWeylRep.wt t n j)⁻¹ ^ s • Pi.single j 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, Kinvop_single, smul_smul, ← pow_succ]

/-- The `k[v, v⁻¹]`-lattice `Λ = Σ_{z ∈ ℤ, j ≤ n} k · v^z f_j` of `V_n` (`f_j = e_j / [j]!`, rank
one, `a_ii = 2`, `d_i ≠ 0`) is stable under Lusztig's form: `x · w ∈ Λ` for `x ∈ U_R^L`, `w ∈ Λ`
(the model of Sawin's `W^λ_A = U^res_A · v`; `f_0 = e_0` is the highest weight vector).

See more: Sawin, Quantum groups at roots of unity and modularity, §1, pdf p. 6.
Catalogue: qt-con-semisimplified-representation-category-of-u-q-sl2-at-a-root. -/
theorem rep_mem_lattice (i : I) (hA : A i i = 2) (hd : d i ≠ 0) (n : ℕ) {x : Uvrat k A d}
    (hx : x ∈ lusztigForm k A d) {w : Fin (n + 1) → RatFunc k}
    (hw : w ∈ Submodule.span k (Set.range fun p : ℤ × Fin (n + 1) =>
      ((ratParam k ^ p.1 : (RatFunc k)ˣ) : RatFunc k) •
        ((balancedFactorial (ratParam k ^ d i) (p.2 : ℕ))⁻¹ • Pi.single p.2 (1 : RatFunc k)))) :
    RankOneWeylRep.rep A d i hA hd n x w ∈ Submodule.span k (Set.range fun p : ℤ × Fin (n + 1) =>
      ((ratParam k ^ p.1 : (RatFunc k)ˣ) : RatFunc k) •
        ((balancedFactorial (ratParam k ^ d i) (p.2 : ℕ))⁻¹ • Pi.single p.2 (1 : RatFunc k))) := by
  set Λ := Submodule.span k (Set.range fun p : ℤ × Fin (n + 1) =>
      ((ratParam k ^ p.1 : (RatFunc k)ˣ) : RatFunc k) •
        ((balancedFactorial (ratParam k ^ d i) (p.2 : ℕ))⁻¹ • Pi.single p.2 (1 : RatFunc k)))
    with hΛ
  have hgen (z : ℤ) (j : Fin (n + 1)) : ((ratParam k ^ z : (RatFunc k)ˣ) : RatFunc k) •
      ((balancedFactorial (ratParam k ^ d i) (j : ℕ))⁻¹ • Pi.single j (1 : RatFunc k)) ∈ Λ :=
    Submodule.subset_span ⟨(z, j), rfl⟩
  have hgen0 (j : Fin (n + 1)) :
      (balancedFactorial (ratParam k ^ d i) (j : ℕ))⁻¹ • Pi.single j (1 : RatFunc k) ∈ Λ := by
    have := hgen 0 j
    rwa [zpow_zero, Units.val_one, one_smul] at this
  have hZ (z : ℤ) : ∀ w ∈ Λ, ((ratParam k ^ z : (RatFunc k)ˣ) : RatFunc k) • w ∈ Λ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨z', j⟩, rfl⟩ := hw
      rw [smul_smul, ← Units.val_mul, ← zpow_add]
      exact hgen _ _
    | zero => rw [smul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_comm]; exact Λ.smul_mem c ha
  have hX : ∀ w ∈ Λ, (RatFunc.X : RatFunc k) • w ∈ Λ := by
    intro w hw
    have := hZ 1 w hw
    rwa [zpow_one] at this
  have hXi : ∀ w ∈ Λ, (RatFunc.X⁻¹ : RatFunc k) • w ∈ Λ := by
    intro w hw
    have := hZ (-1) w hw
    rwa [zpow_neg_one, Units.val_inv_eq_inv_val] at this
  have hc {c : RatFunc k}
      (hc : c ∈ Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k))) :
      ∀ w ∈ Λ, c • w ∈ Λ := fun w hw => adjoin_smul_mem hX hXi hc hw
  have hext (y : Uvrat k A d) (hy : ∀ j : Fin (n + 1), RankOneWeylRep.rep A d i hA hd n y
      ((balancedFactorial (ratParam k ^ d i) (j : ℕ))⁻¹ • Pi.single j (1 : RatFunc k)) ∈ Λ) :
      ∀ w ∈ Λ, RankOneWeylRep.rep A d i hA hd n y w ∈ Λ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨z, j⟩, rfl⟩ := hw
      rw [map_smul]
      exact hZ z _ (hy j)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [← algebraMap_smul (RatFunc k) c a, map_smul, algebraMap_smul]
      exact Λ.smul_mem c ha
  have ht (m : ℕ) := ratParam_pow_mem (k := k) (d i) m
  induction hx using Algebra.adjoin_induction generalizing w with
  | mem x hx =>
    rcases hx with (rfl | rfl) | ⟨⟨g, m⟩, rfl⟩
    · rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact hX w hw
    · rw [AlgHom.commutes, Module.algebraMap_end_apply]; exact hXi w hw
    · refine hext _ (fun ⟨j, hj⟩ => ?_) w hw
      cases g with
      | E i' =>
        obtain rfl : i' = i := Subsingleton.elim _ _
        by_cases hjm : j < m
        · rw [rep_dividedPower_E_eq_zero i' hA hd n j m hj hjm]; exact zero_mem _
        · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
          obtain ⟨m', rfl⟩ : ∃ m', n = j' + m + m' := ⟨n - (j' + m), by omega⟩
          rw [rep_dividedPower_E i' hA hd j' m m']
          exact hc (balancedBinomial_mem (d i') hd m' m) _ (hgen0 ⟨j', by omega⟩)
      | F i' =>
        obtain rfl : i' = i := Subsingleton.elim _ _
        by_cases hjm : n < j + m
        · rw [rep_dividedPower_F_eq_zero i' hA hd n j m hj hjm]; exact zero_mem _
        · rw [rep_dividedPower_F i' hA hd n j m (by omega)]
          exact hc (balancedBinomial_mem (d i') hd j m) _ (hgen0 ⟨j + m, by omega⟩)
      | K i' =>
        obtain rfl : i' = i := Subsingleton.elim _ _
        simp only [Uvrat.dividedPower]
        rw [map_pow, RankOneWeylRep.rep_gen i' hA hd n (.K i')]
        simp only [RankOneWeylRep.opGen]
        rw [map_smul, Kop_pow_single, smul_comm]
        have hw' : RankOneWeylRep.wt ((ratParam k ^ d i' : (RatFunc k)ˣ) : RatFunc k) n j ∈
            Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
          rw [RankOneWeylRep.wt, div_eq_mul_inv, ← inv_pow]
          exact mul_mem (ht n).1 (ht (2 * j)).2
        exact hc (pow_mem hw' m) _ (hgen0 ⟨j, hj⟩)
      | Kinv i' =>
        obtain rfl : i' = i := Subsingleton.elim _ _
        simp only [Uvrat.dividedPower]
        rw [map_pow, RankOneWeylRep.rep_gen i' hA hd n (.Kinv i')]
        simp only [RankOneWeylRep.opGen]
        rw [map_smul, Kinvop_pow_single, smul_comm]
        have hw' : (RankOneWeylRep.wt ((ratParam k ^ d i' : (RatFunc k)ˣ) : RatFunc k) n j)⁻¹ ∈
            Algebra.adjoin k ({RatFunc.X, RatFunc.X⁻¹} : Set (RatFunc k)) := by
          rw [RankOneWeylRep.wt, inv_div, div_eq_mul_inv, ← inv_pow]
          exact mul_mem (ht (2 * j)).1 (ht n).2
        exact hc (pow_mem hw' m) _ (hgen0 ⟨j, hj⟩)
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply k (RatFunc k), AlgHom.commutes,
      Module.algebraMap_end_apply, algebraMap_smul]
    exact Λ.smul_mem r hw
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem (hx hw) (hy hw)
  | mul x y _ _ hx hy => rw [map_mul, Module.End.mul_apply]; exact hx (hy hw)

end QuantumGroup.RankOneLusztig
