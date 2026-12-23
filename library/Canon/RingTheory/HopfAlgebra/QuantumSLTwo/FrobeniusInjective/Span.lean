import Canon.RingTheory.HopfAlgebra.QuantumSLTwo.FrobeniusInjective.Claims

universe u

namespace QuantumSLTwoBasis

open QuantumSLTwo

variable {k : Type u} [CommRing k] {q : kˣ}

/-- Induction over the generators of `O_q[SL₂]`: a property that holds on scalars and on the
four generators and is stable under sums and products holds everywhere. -/
theorem induction_gen {P : QuantumSLTwo k q → Prop} (h0 : ∀ r : k, P (algebraMap k _ r))
    (h1 : ∀ i j : Fin 2, P (gen i j)) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmul : ∀ x y, P x → P y → P (x * y)) (x : QuantumSLTwo k q) : P x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact h0 r
  | grade1 ij => exact h1 ij.1 ij.2
  | mul x y hx hy => rw [map_mul]; exact hmul _ _ hx hy
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

variable (k q) in
/-- The `k`-span of the normal monomials. -/
def normalSpan : Submodule k (QuantumSLTwo k q) :=
  Submodule.span k (Set.range (monomial k q))

/-- Every normal monomial lies in the span. -/
theorem monomial_mem (w : NormalWord) : monomial k q w ∈ normalSpan k q :=
  Submodule.subset_span ⟨w, rfl⟩

/-- `a^i b^j c^l` lies in the span. -/
theorem abc_mem (i j l : ℕ) :
    (gen 0 0 ^ i * gen 0 1 ^ j * gen 1 0 ^ l : QuantumSLTwo k q) ∈ normalSpan k q :=
  monomial_mem (.inl (i, j, l))

/-- `b^j c^l d^n` lies in the span, for every `n`. -/
theorem bcd_mem (j l n : ℕ) :
    (gen 0 1 ^ j * gen 1 0 ^ l * gen 1 1 ^ n : QuantumSLTwo k q) ∈ normalSpan k q := by
  cases n with
  | zero => simpa using abc_mem (q := q) 0 j l
  | succ m => exact monomial_mem (.inr (j, l, m))

/-- `b^j c^l (bc) = b^(j+1) c^(l+1)`. -/
theorem bc_shift (j l : ℕ) :
    (gen 0 1 ^ j * gen 1 0 ^ l * (gen 0 1 * gen 1 0) : QuantumSLTwo k q) =
      gen 0 1 ^ (j + 1) * gen 1 0 ^ (l + 1) := by
  rw [← mul_assoc, mul_assoc (gen 0 1 ^ j), cpow_b, ← mul_assoc, ← pow_succ, mul_assoc,
    ← pow_succ]

/-- `(bc) b^j c^l = b^(j+1) c^(l+1)`. -/
theorem bc_shift' (j l : ℕ) :
    (gen 0 1 * gen 1 0 * (gen 0 1 ^ j * gen 1 0 ^ l) : QuantumSLTwo k q) =
      gen 0 1 ^ (j + 1) * gen 1 0 ^ (l + 1) := by
  rw [← mul_assoc, mul_assoc (gen 0 1),
    (Commute.pow_right (a := (gen 1 0 : QuantumSLTwo k q)) (b := gen 0 1) rel_cb j).eq,
    ← mul_assoc, ← pow_succ', mul_assoc, ← pow_succ']

/-- A normal monomial times `a` lies in the span. -/
theorem monomial_mul_a (w : NormalWord) : monomial k q w * gen 0 0 ∈ normalSpan k q := by
  rcases w with ⟨i, j, l⟩ | ⟨j, l, m⟩
  · have : (gen 0 0 ^ i * gen 0 1 ^ j * gen 1 0 ^ l * gen 0 0 : QuantumSLTwo k q) =
        ((q : k) ^ l * (q : k) ^ j) • (gen 0 0 ^ (i + 1) * gen 0 1 ^ j * gen 1 0 ^ l) := by
      rw [mul_assoc, cpow_a, mul_smul_comm, ← mul_assoc, mul_assoc (gen 0 0 ^ i), bpow_a,
        mul_smul_comm, smul_mul_assoc, smul_smul, ← mul_assoc, ← pow_succ]
    simp only [monomial]
    rw [this]
    exact Submodule.smul_mem _ _ (abc_mem _ _ _)
  · simp only [monomial]
    rw [mul_assoc, dpow_succ_a, mul_add, mul_smul_comm,
      ← mul_assoc (gen 0 1 ^ j * gen 1 0 ^ l) (gen 0 1 * gen 1 0), bc_shift]
    exact Submodule.add_mem _ (bcd_mem _ _ _) (Submodule.smul_mem _ _ (bcd_mem _ _ _))

/-- A normal monomial times `b` lies in the span. -/
theorem monomial_mul_b (w : NormalWord) : monomial k q w * gen 0 1 ∈ normalSpan k q := by
  rcases w with ⟨i, j, l⟩ | ⟨j, l, m⟩
  · simp only [monomial]
    rw [mul_assoc, cpow_b, ← mul_assoc, mul_assoc (gen 0 0 ^ i), ← pow_succ]
    exact abc_mem _ _ _
  · simp only [monomial]
    rw [mul_assoc, dpow_b, mul_smul_comm, ← mul_assoc, mul_assoc (gen 0 1 ^ j), cpow_b,
      ← mul_assoc, ← pow_succ]
    exact Submodule.smul_mem _ _ (bcd_mem _ _ _)

/-- A normal monomial times `c` lies in the span. -/
theorem monomial_mul_c (w : NormalWord) : monomial k q w * gen 1 0 ∈ normalSpan k q := by
  rcases w with ⟨i, j, l⟩ | ⟨j, l, m⟩
  · simp only [monomial]
    rw [mul_assoc, ← pow_succ]
    exact abc_mem _ _ _
  · simp only [monomial]
    rw [mul_assoc, dpow_c, mul_smul_comm, ← mul_assoc, mul_assoc (gen 0 1 ^ j), ← pow_succ]
    exact Submodule.smul_mem _ _ (bcd_mem _ _ _)

/-- A normal monomial times `d` lies in the span. -/
theorem monomial_mul_d (w : NormalWord) : monomial k q w * gen 1 1 ∈ normalSpan k q := by
  rcases w with ⟨_ | i, j, l⟩ | ⟨j, l, m⟩
  · simp only [monomial, pow_zero, one_mul]
    simpa using bcd_mem (q := q) j l 1
  · simp only [monomial]
    rw [mul_assoc, cpow_d, mul_smul_comm, ← mul_assoc, mul_assoc (gen 0 0 ^ (i + 1)), bpow_d,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc, apow_succ_d, add_mul, smul_mul_assoc,
      add_mul, smul_mul_assoc, mul_assoc (gen 0 0 ^ i * (gen 0 1 * gen 1 0)) (gen 0 1 ^ j),
      mul_assoc (gen 0 0 ^ i) (gen 0 1 * gen 1 0), bc_shift', ← mul_assoc (gen 0 0 ^ i)]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_))
    · exact abc_mem _ _ _
    · exact Submodule.smul_mem _ _ (abc_mem _ _ _)
  · simp only [monomial]
    rw [mul_assoc, ← pow_succ]
    exact monomial_mem (.inr (j, l, m + 1))

/-- The span is closed under right multiplication by each generator. -/
theorem mul_gen_mem {x : QuantumSLTwo k q} (hx : x ∈ normalSpan k q) (i j : Fin 2) :
    x * gen i j ∈ normalSpan k q := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    fin_cases i <;> fin_cases j
    · exact monomial_mul_a w
    · exact monomial_mul_b w
    · exact monomial_mul_c w
    · exact monomial_mul_d w
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy

/-- `1` lies in the span. -/
theorem one_mem_normalSpan : (1 : QuantumSLTwo k q) ∈ normalSpan k q := by
  simpa using abc_mem (q := q) 0 0 0

/-- The span is closed under right multiplication by everything. -/
theorem mul_mem_normalSpan (y : QuantumSLTwo k q) :
    ∀ x ∈ normalSpan k q, x * y ∈ normalSpan k q := by
  induction y using induction_gen with
  | h0 r =>
    intro x hx
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx
  | h1 i j => exact fun x hx => mul_gen_mem hx i j
  | hadd y z hy hz =>
    exact fun x hx => by rw [mul_add]; exact Submodule.add_mem _ (hy x hx) (hz x hx)
  | hmul y z hy hz => exact fun x hx => by rw [← mul_assoc]; exact hz _ (hy x hx)

/-- The normal monomials of `O_q[SL₂]` span it over `k`. -/
theorem spanStatement : SpanStatement k q := by
  refine eq_top_iff.2 fun y _ => ?_
  change y ∈ normalSpan k q
  simpa using mul_mem_normalSpan y 1 one_mem_normalSpan

/-- The proposition proved, unfolded. -/
example : SpanStatement k q ↔ Submodule.span k (Set.range (monomial k q)) = ⊤ := Iff.rfl

end QuantumSLTwoBasis

namespace QuantumSLTwoBasis

open QuantumSLTwo

variable {k : Type u} [CommRing k] {q : kˣ}

/-- `q⁻¹ q = 1` in `k`. -/
theorem inv_mul_q : ((q⁻¹ : kˣ) : k) * (q : k) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- `d a^(n+1) = a^n + q^(2n+1) a^n bc`. -/
theorem d_apow_succ (n : ℕ) :
    (gen 1 1 * gen 0 0 ^ (n + 1) : QuantumSLTwo k q) =
      gen 0 0 ^ n + (q : k) ^ (2 * n + 1) • (gen 0 0 ^ n * (gen 0 1 * gen 1 0)) := by
  rw [pow_succ', ← mul_assoc, rel_da, add_mul, one_mul, smul_mul_assoc,
    mul_pow_of_comm bc_a n, smul_smul]
  congr 2
  ring

/-- The commutator `d a^(n+1) − a^(n+1) d = q⁻¹ (q^(2(n+1)) − 1) a^n bc`. -/
theorem d_apow_comm (n : ℕ) :
    (gen 1 1 * gen 0 0 ^ (n + 1) - gen 0 0 ^ (n + 1) * gen 1 1 : QuantumSLTwo k q) =
      (((q⁻¹ : kˣ) : k) * ((q : k) ^ (2 * (n + 1)) - 1)) •
        (gen 0 0 ^ n * (gen 0 1 * gen 1 0)) := by
  rw [d_apow_succ, apow_succ_d, add_sub_add_left_eq_sub, Algebra.smul_def, Algebra.smul_def,
    Algebra.smul_def, ← sub_mul, ← map_sub]
  congr 2
  linear_combination (-(q : k) ^ (2 * n + 1)) * inv_mul_q (q := q)

/-- `a d^(n+1) = d^n + q⁻¹ bc d^n`. -/
theorem a_dpow_succ (n : ℕ) :
    (gen 0 0 * gen 1 1 ^ (n + 1) : QuantumSLTwo k q) =
      gen 1 1 ^ n + ((q⁻¹ : kˣ) : k) • (gen 0 1 * gen 1 0 * gen 1 1 ^ n) := by
  rw [pow_succ', ← mul_assoc, rel_ad, add_mul, one_mul, smul_mul_assoc]

/-- If `y x = r x y` and `r^N = 1`, then `y^N` commutes with `x`. -/
theorem commute_pow_left {x y : QuantumSLTwo k q} {r : k} (h : y * x = r • (x * y)) {N : ℕ}
    (hr : r ^ N = 1) : Commute (y ^ N) x := by
  change y ^ N * x = x * y ^ N
  rw [pow_mul_of_comm h, hr, one_smul]

/-- If `y x = r x y` and `r^N = 1`, then `x^N` commutes with `y`. -/
theorem commute_pow_right {x y : QuantumSLTwo k q} {r : k} (h : y * x = r • (x * y)) {N : ℕ}
    (hr : r ^ N = 1) : Commute (x ^ N) y := by
  change x ^ N * y = y * x ^ N
  rw [mul_pow_of_comm h, hr, one_smul]

/-- When `q^N = 1` and `0 < N`, `a^N` commutes with `d`. -/
theorem commute_apow_d {N : ℕ} (hN : (q : k) ^ N = 1) (hN0 : 0 < N) :
    Commute (gen 0 0 ^ N : QuantumSLTwo k q) (gen 1 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := d_apow_comm (q := q) n
  rw [mul_comm 2, pow_mul, hN, one_pow, sub_self, mul_zero, zero_smul, sub_eq_zero] at h
  exact h.symm

/-- When `q^N = 1` and `0 < N`, `d^N` commutes with `a`. -/
theorem commute_dpow_a {N : ℕ} (hN : (q : k) ^ N = 1) (hN0 : 0 < N) :
    Commute (gen 1 1 ^ N : QuantumSLTwo k q) (gen 0 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  change _ * _ = _ * _
  rw [dpow_succ_a, a_dpow_succ]
  congr 2
  linear_combination (-(q : k) ^ (2 * n + 1)) * inv_mul_q (q := q) +
    ((q⁻¹ : kˣ) : k) * ((q : k) ^ (n + 1) + 1) * hN

/-- When `q^N = 1` and `0 < N`, each `gen i j ^ N` commutes with each generator. -/
theorem commute_genpow_gen {N : ℕ} (hN : (q : k) ^ N = 1) (hN0 : 0 < N) (i j i' j' : Fin 2) :
    Commute (gen i j ^ N : QuantumSLTwo k q) (gen i' j') := by
  have cb : Commute (gen 1 0 : QuantumSLTwo k q) (gen 0 1) := rel_cb
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j'
  · exact (Commute.refl _).pow_left N
  · exact commute_pow_right rel_ba hN
  · exact commute_pow_right rel_ca hN
  · exact commute_apow_d hN hN0
  · exact commute_pow_left rel_ba hN
  · exact (Commute.refl _).pow_left N
  · exact cb.symm.pow_left N
  · exact commute_pow_right rel_db hN
  · exact commute_pow_left rel_ca hN
  · exact cb.pow_left N
  · exact (Commute.refl _).pow_left N
  · exact commute_pow_right rel_dc hN
  · exact commute_dpow_a hN hN0
  · exact commute_pow_left rel_db hN
  · exact commute_pow_left rel_dc hN
  · exact (Commute.refl _).pow_left N

/-- When `q^N = 1` and `0 < N`, each `gen i j ^ N` is central. -/
theorem commute_genpow {N : ℕ} (hN : (q : k) ^ N = 1) (hN0 : 0 < N) (i j : Fin 2)
    (y : QuantumSLTwo k q) : Commute (gen i j ^ N) y := by
  induction y using induction_gen with
  | h0 r => exact Algebra.commute_algebraMap_right r _
  | h1 i' j' => exact commute_genpow_gen hN hN0 i j i' j'
  | hadd y z hy hz => exact hy.add_right hz
  | hmul y z hy hz => exact hy.mul_right hz

/-- When `q^N = 1` and `0 < N`, the image of a Frobenius morphism is central. -/
theorem frobenius_commute {N : ℕ} (hN : (q : k) ^ N = 1) (hN0 : 0 < N) (F : Frobenius k q N)
    (x : QuantumSLTwo k 1) (y : QuantumSLTwo k q) : Commute (F.toAlgHom x) y := by
  induction x using induction_gen with
  | h0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r y
  | h1 i j => rw [F.map_gen]; exact commute_genpow hN hN0 i j y
  | hadd x z hx hz => rw [map_add]; exact hx.add_left hz
  | hmul x z hx hz => rw [map_mul]; exact hx.mul_left hz

/-- In the source's regime (`q` a primitive `N`-th root of unity, `N` odd) the image of every
Frobenius morphism is central.
See more: karuo-korinman-semi-weight, Definition 8.3(3). -/
theorem frobeniusCentral (N : ℕ) : FrobeniusCentralStatement k q N := by
  intro hq hodd F x y
  have hN : (q : k) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, hq.pow_eq_one, Units.val_one]
  exact frobenius_commute hN hodd.pos F x y

/-- The proposition proved, unfolded. -/
example (N : ℕ) : FrobeniusCentralStatement k q N ↔
    (IsPrimitiveRoot q N → Odd N → ∀ (F : Frobenius k q N) (x : QuantumSLTwo k 1)
      (y : QuantumSLTwo k q), Commute (F.toAlgHom x) y) := Iff.rfl

end QuantumSLTwoBasis
