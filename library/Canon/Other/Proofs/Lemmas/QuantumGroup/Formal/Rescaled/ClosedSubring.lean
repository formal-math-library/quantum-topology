import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Antipode
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.MonomialLift
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutator
import Mathlib.Algebra.Ring.Subring.MulOpposite

/-!
# Subrings containing the rescaled generators

Let `f` map the series in the symbols to a ring. A subring that contains the images of the scalar
series and of `ℏ E i`, `ℏ F i`, `ℏ H i`, is closed `ℏ`-adically and with `x`, `y` contains every
`z` with `x y - y x = ℏ z`, contains the images of `ℏ ^ ‖J‖ e(J)` for all PBW monomials `e(J)` of
every word. No relation is used: the symmetries `T_i` and the antipode, given on the symbols, send
the rescaled generators into every such subring.

These subrings play the role of the quantized formal series Hopf algebra inside `U_ℏ`
(Habiro–Lê, section 4.1).

## Main results

* `Canon.FormalQuantumGroup.IsRescaledSubring.comp_braidSymmetry`,
  `Canon.FormalQuantumGroup.IsRescaledSubring.op_comp_antipodeSeries`: invariance under `T_i` and
  the antipode.
* `Canon.FormalQuantumGroup.IsRescaledSubring.pbwLift_mem`, `mem_of_hasAdicSum`: the rescaled
  monomials and their sums.
* `Canon.FormalQuantumGroup.IsRescaledSubring.lie_symbol_mem`, `adjoint_E_mem`, `adjoint_F_mem`:
  stability under the adjoint action of the generators.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {B : Type*} [Ring B]

/-- `P` contains the images under `f` of the scalar series and of the symbols times `ℏ`, is closed
adically for `f ℏ`, which is central, and contains the quotients by `ℏ` of its commutators. -/
structure IsRescaledSubring (f : PowerSeries (Free I k) →+* B) (P : Subring B) : Prop where
  /-- The image of `ℏ` is central. -/
  central_X : ∀ z, Commute (f X) z
  /-- The scalar series are in it. -/
  scalar_mem : ∀ s : PowerSeries k, f (scalarSeries s) ∈ P
  /-- It is closed adically. -/
  closed : ∀ x, (∀ N, ∃ y ∈ P, ∃ z, x - y = f X ^ N * z) → x ∈ P
  /-- Commutators may be divided by `ℏ`. -/
  div_mem : ∀ x ∈ P, ∀ y ∈ P, ∀ z, x * y - y * x = f X * z → z ∈ P
  /-- The rescaled symbols are in it. -/
  symbol_mem : ∀ s : I ⊕ I ⊕ I, f (X * C (FreeAlgebra.ι k s)) ∈ P

/-- A series with constant term one is `1` plus a multiple of `ℏ`. -/
private theorem eq_one_add_X_mul {A : Type*} [Ring A] {u : PowerSeries A}
    (hu : constantCoeff u = 1) : u = 1 + X * divX u := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | n
  · simp [hu]
  · simp [coeff_succ_X_mul, divX, coeff_one]

omit [Algebra ℚ k] in
/-- The scalar series `ℏ` is `ℏ`. -/
private theorem scalarSeries_X {A : Type*} [Ring A] [Algebra k A] :
    scalarSeries (A := A) (X : PowerSeries k) = X := by
  simp [scalarSeries, PowerSeries.map_X]

omit [Algebra ℚ k] in
/-- A constant times a power of `ℏ a` has one coefficient. -/
private theorem scalarSeries_C_mul_pow {A : Type*} [Ring A] [Algebra k A] (c : k) (a : A)
    (n : ℕ) : scalarSeries (A := A) (C c) * (X * C a) ^ n = X ^ n * C (c • a ^ n) := by
  rw [show scalarSeries (A := A) (C c) = C (algebraMap k A c) from PowerSeries.map_C _ _,
    (PowerSeries.commute_X (C a)).symm.mul_pow, ← mul_assoc,
    ((PowerSeries.commute_X (C (algebraMap k A c))).pow_right n).eq, mul_assoc, ← map_pow,
    ← map_mul, ← Algebra.smul_def]

namespace IsRescaledSubring

variable {f : PowerSeries (Free I k) →+* B} {P : Subring B}

omit [Algebra ℚ k] in
/-- Composition with an endomorphism that fixes the scalar series and keeps the rescaled symbols
in the subring. -/
theorem comp (h : IsRescaledSubring f P) (g : PowerSeries (Free I k) →+* PowerSeries (Free I k))
    (hs : ∀ s : PowerSeries k, g (scalarSeries s) = scalarSeries s)
    (hg : ∀ s, f (g (X * C (FreeAlgebra.ι k s))) ∈ P) : IsRescaledSubring (f.comp g) P := by
  have hX : f (g X) = f X :=
    congrArg f (by simpa [scalarSeries_X] using hs X)
  refine ⟨fun z ↦ ?_, fun s ↦ ?_, fun x hx ↦ h.closed x fun N ↦ ?_,
    fun x hx y hy z e ↦ h.div_mem x hx y hy z ?_, hg⟩
  · simpa [hX] using h.central_X z
  · simpa [hs] using h.scalar_mem s
  · simpa [hX] using hx N
  · simpa [hX] using e

omit [Algebra ℚ k] in
/-- The image of `ℏ` is in it. -/
theorem X_mem (h : IsRescaledSubring f P) : f X ∈ P := by
  simpa [scalarSeries_X] using h.scalar_mem X

omit [Algebra ℚ k] in
/-- Multiples by scalar series stay in it. -/
theorem scalarSeries_mul_mem (h : IsRescaledSubring f P) (s : PowerSeries k)
    {u : PowerSeries (Free I k)} (hu : f u ∈ P) : f (scalarSeries s * u) ∈ P := by
  rw [map_mul]
  exact mul_mem (h.scalar_mem s) hu

omit [Algebra ℚ k] in
/-- Rescaled multiples of rescaled elements stay in it. -/
theorem X_mul_C_smul_mem (h : IsRescaledSubring f P) (c : k) {a : Free I k}
    (ha : f (X * C a) ∈ P) : f (X * C (c • a)) ∈ P := by
  have e : X * C (c • a) = scalarSeries (PowerSeries.C c) * (X * C a) := by
    simpa using (scalarSeries_C_mul_pow c a 1).symm
  rw [e]
  exact h.scalarSeries_mul_mem _ ha

omit [Algebra ℚ k] in
/-- Rescaled combinations of the symbols `H i` are in it. -/
theorem X_mul_C_sum_H_mem (h : IsRescaledSubring f P) (s : Finset I) (c : I → k) :
    f (X * C (∑ i ∈ s, c i • freeH (k := k) i)) ∈ P := by
  rw [map_sum, Finset.mul_sum, map_sum]
  exact sum_mem fun i _ ↦ h.X_mul_C_smul_mem _ (h.symbol_mem (Sum.inl i))

/-- The exponential of a rescaled element is in it. -/
theorem expSeries_mem (h : IsRescaledSubring f P) {a : Free I k} (ha : f (X * C a) ∈ P) :
    f (expSeries (k := k) a) ∈ P := by
  refine h.closed _ fun N ↦ ?_
  set c : ℕ → k := fun n ↦ algebraMap ℚ k ((n.factorial : ℚ)⁻¹)
  refine ⟨f (∑ n ∈ Finset.range N, scalarSeries (PowerSeries.C (c n)) * (X * C a) ^ n), ?_,
    f (.mk fun m ↦ coeff (m + N) (expSeries (k := k) a)), ?_⟩
  · rw [map_sum]
    exact sum_mem fun n _ ↦ h.scalarSeries_mul_mem _ (by rw [map_pow]; exact pow_mem ha n)
  · rw [← map_sub, ← map_pow, ← map_mul]
    refine congrArg f (PowerSeries.ext fun m ↦ ?_)
    simp only [scalarSeries_C_mul_pow, map_sub, map_sum, coeff_X_pow_mul', coeff_mk, coeff_C]
    by_cases hm : N ≤ m
    · rw [if_pos hm, Nat.sub_add_cancel hm, Finset.sum_eq_zero fun n hn ↦ ?_, sub_zero]
      have := Finset.mem_range.1 hn
      split_ifs <;> first | rfl | omega
    · rw [if_neg hm, Finset.sum_eq_single m]
      · simp [expSeries, c]
      · intro n _ hnm
        split_ifs <;> first | rfl | omega
      · intro hm'
        exact absurd (Finset.mem_range.2 (not_le.1 hm)) hm'

/-- The series `K i ^ ±1` and their relatives are in it. -/
theorem kSeries_mem (h : IsRescaledSubring f P) (d : I → kˣ) (i : I) {a : Free I k}
    (ha : f (X * C a) ∈ P) : f (kSeries d i a) ∈ P :=
  h.expSeries_mem (h.X_mul_C_smul_mem _ ha)

omit [Algebra ℚ k] in
/-- The rescaled bracket with a rescaled element. -/
theorem X_mul_lie_mem (h : IsRescaledSubring f P) {a : Free I k} {u : PowerSeries (Free I k)}
    (ha : f (X * C a) ∈ P) (hu : f (X * u) ∈ P) : f (X * (C a * u - u * C a)) ∈ P := by
  refine h.div_mem _ ha _ hu _ ?_
  simp only [← map_mul, ← map_sub]
  congr 1
  rw [mul_sub X, mul_sub X, mul_assoc X (C a), mul_assoc X u, ← mul_assoc (C a) X u,
    (PowerSeries.commute_X (C a)).eq, ← mul_assoc u X, (PowerSeries.commute_X u).eq, mul_assoc X,
    mul_assoc X]

omit [Algebra ℚ k] in
/-- The rescaled twisted bracket with a rescaled element, for a twist congruent to one. -/
theorem X_mul_twisted_mem (h : IsRescaledSubring f P) {a : Free I k} {u : PowerSeries (Free I k)}
    {c : PowerSeries k} (hc : constantCoeff c = 1) (ha : f (X * C a) ∈ P)
    (hu : f (X * u) ∈ P) : f (X * (C a * u - scalarSeries c * (u * C a))) ∈ P := by
  set c' : PowerSeries k := divX c
  have e : X * (C a * u - scalarSeries c * (u * C a)) =
      X * (C a * u - u * C a) - scalarSeries c' * (X * u * (X * C a)) := by
    have h1 : X * u * (X * C a) = X * (X * (u * C a)) := by
      rw [mul_assoc, ← mul_assoc u X, (PowerSeries.commute_X u).eq, mul_assoc]
    rw [h1, eq_one_add_X_mul hc, map_add, map_one, map_mul, scalarSeries_X, ← mul_assoc
      (scalarSeries c') X, (PowerSeries.commute_X _).eq, mul_assoc X (scalarSeries c'), ← mul_assoc
      (scalarSeries c') X, (PowerSeries.commute_X _).eq, mul_assoc X (scalarSeries c')]
    simp only [add_mul, one_mul, mul_sub, mul_add, mul_assoc]
    abel
  rw [e, map_sub]
  refine sub_mem (h.X_mul_lie_mem ha hu) (h.scalarSeries_mul_mem _ ?_)
  rw [map_mul]
  exact mul_mem hu ha

/-- The constant term of an integral power of `q_i` is one. -/
private theorem constantCoeff_q_zpow (d : I → kˣ) (i : I) (z : ℤ) :
    constantCoeff ((q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
  have := congrArg (fun u : kˣ ↦ (u : k)) (map_zpow
    (Units.map ((PowerSeries.constantCoeff (R := k)) : PowerSeries k →* k)) (q d i) z)
  rw [Classical.constantCoeff_q, one_zpow, Units.coe_map, Units.val_one] at this
  exact this

/-- The divided-power expression `∑ (-1) ^ s q_i ^ (-s) a ^ (r - s) b a ^ s / [r - s]! [s]!` of two
rescaled elements, rescaled. -/
theorem X_mul_sum_divided_mem (h : IsRescaledSubring f P) (d : I → kˣ) (i : I) {a b : Free I k}
    (ha : f (X * C a) ∈ P) (hb : f (X * C b) ∈ P) (r : ℕ) :
    f (X * ∑ s ∈ Finset.range (r + 1),
      scalarSeries ((-1) ^ s * ((q d i ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
          (invFactorial d i (r - s) * invFactorial d i s)) *
        C (a ^ (r - s) * b * a ^ s)) ∈ P := by
  let _ : Algebra (PowerSeries k) (PowerSeries (Free I k)) :=
    scalarSeries.toAlgebra' fun s x ↦ (scalarSeries_commute s x).eq
  have hiter : ∀ m, f (X * qCommIter (q d i) (-(r : ℤ)) (C a) (C b) m) ∈ P := fun m ↦ by
    induction m with
    | zero => exact hb
    | succ m ih =>
      rw [qCommIter_succ, Algebra.smul_def]
      exact h.X_mul_twisted_mem (constantCoeff_q_zpow d i _) ha ih
  have hu : ∀ n, IsUnit (qFactorial (q d i) n) := fun n ↦ by
    rw [isUnit_iff_constantCoeff, map_qFactorial, Classical.constantCoeff_q, qFactorial_unit_one,
      ← map_natCast (algebraMap ℚ k)]
    exact (isUnit_iff_ne_zero.2 (by exact_mod_cast n.factorial_ne_zero)).map _
  have key : ∑ s ∈ Finset.range (r + 1),
      scalarSeries ((-1) ^ s * ((q d i ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
          (invFactorial d i (r - s) * invFactorial d i s)) * C (a ^ (r - s) * b * a ^ s) =
      scalarSeries (invFactorial d i r) * qCommIter (q d i) (-(r : ℤ)) (C a) (C b) r := by
    rw [qCommIter_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨t, rfl⟩ : ∃ t, r = s + t :=
      ⟨r - s, (Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hs))).symm⟩
    have hbin : invFactorial d i (s + t) * qBinom (q d i) (s + t) s =
        invFactorial d i t * invFactorial d i s := by
      have hm := qBinom_mul_qFactorial (q := q d i) s t
      rw [invFactorial, invFactorial, invFactorial, ← (hu t).mul_left_inj,
        ← (hu s).mul_left_inj, ← (hu (s + t)).mul_left_inj]
      linear_combination (Ring.inverse_mul_cancel _ (hu (s + t))) *
          (qBinom (q d i) (s + t) s * qFactorial (q d i) s * qFactorial (q d i) t) + hm -
        qFactorial (q d i) (s + t) * (Ring.inverse_mul_cancel _ (hu s)) *
          (Ring.inverse (qFactorial (q d i) t) * qFactorial (q d i) t) -
        qFactorial (q d i) (s + t) * (Ring.inverse_mul_cancel _ (hu t))
    have he : (s : ℤ) * (-((s + t : ℕ) : ℤ) + ((s + t : ℕ) : ℤ) - 1) = -(s : ℤ) := by ring
    rw [he, Algebra.smul_def, RingHom.algebraMap_toAlgebra',
      ← mul_assoc (scalarSeries (invFactorial d i (s + t))), ← map_mul scalarSeries,
      ← map_pow, ← map_pow, ← map_mul C, ← map_mul C, Nat.add_sub_cancel_left, ← hbin]
    congr 2
    ring
  rw [key, ← mul_assoc, ← (PowerSeries.commute_X _).eq, mul_assoc]
  exact h.scalarSeries_mul_mem _ (hiter r)

/-- The symmetry `T_i` keeps the rescaled symbols in the subring. -/
theorem braidSymmetry_mem [DecidableEq I] (h : IsRescaledSubring f P) (a : I → I → ℤ)
    (d : I → kˣ) (i : I) (s : I ⊕ I ⊕ I) :
    f (X * braidSymmetry a d i (FreeAlgebra.ι k s)) ∈ P := by
  have hK : ∀ c : k, f (kSeries d i (c • freeH i)) ∈ P := fun c ↦
    h.kSeries_mem d i (h.X_mul_C_smul_mem _ (h.symbol_mem (Sum.inl i)))
  have hE : ∀ j, f (X * C (freeE (k := k) j)) ∈ P := fun j ↦ h.symbol_mem (.inr (.inl j))
  have hF : ∀ j, f (X * C (freeF (k := k) j)) ∈ P := fun j ↦ h.symbol_mem (.inr (.inr j))
  rcases s with j | j | j
  · simp only [braidSymmetry, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_sub, mul_sub]
    exact sub_mem (h.symbol_mem (.inl j)) (h.X_mul_C_smul_mem _ (h.symbol_mem (.inl i)))
  · simp only [braidSymmetry, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    split_ifs with hj
    · rw [mul_neg, map_neg, ← mul_assoc, map_mul]
      exact neg_mem (mul_mem (hF i) (by simpa using hK 1))
    · exact h.X_mul_sum_divided_mem d i (hE i) (hE j) _
  · simp only [braidSymmetry, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
    split_ifs with hj
    · rw [mul_neg, map_neg, ← mul_assoc, (PowerSeries.commute_X _).symm.eq, mul_assoc, map_mul]
      exact neg_mem (mul_mem (by simpa using hK (-1)) (hE i))
    · set r := (-a i j).toNat
      have hq : ∀ t ≤ r, ((q d i ^ ((r - t : ℕ) : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) =
          ((q d i ^ (r : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) *
            ((q d i ^ (-(t : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) := fun t ht ↦ by
        rw [← Units.val_mul, ← zpow_add, Nat.cast_sub ht, sub_eq_add_neg]
      have hone : ∀ t ≤ r, (-1 : PowerSeries k) ^ (r - t) = (-1) ^ r * (-1) ^ t := fun t ht ↦ by
        rw [← pow_add, show r + t = r - t + 2 * t by omega, pow_add _ (r - t), pow_mul]
        simp
      rw [← Finset.sum_range_reflect]
      rw [Finset.sum_congr rfl (g := fun t : ℕ ↦
        scalarSeries ((-1) ^ r * ((q d i ^ (r : ℤ) : (PowerSeries k)ˣ) : PowerSeries k)) *
          (scalarSeries ((-1) ^ t * ((q d i ^ (-(t : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
              (invFactorial d i (r - t) * invFactorial d i t)) *
            C (freeF i ^ (r - t) * freeF j * freeF i ^ t))) fun t ht ↦ ?_,
        ← Finset.mul_sum, ← mul_assoc, ← (PowerSeries.commute_X _).eq, mul_assoc]
      · exact h.scalarSeries_mul_mem _ (h.X_mul_sum_divided_mem d i (hF i) (hF j) r)
      · have ht' : t ≤ r := Nat.le_of_lt_succ (Finset.mem_range.1 ht)
        rw [show r + 1 - 1 - t = r - t by omega, Nat.sub_sub_self ht', hq t ht', hone t ht',
          ← mul_assoc (scalarSeries ((-1) ^ r * _)), ← map_mul scalarSeries]
        congr 2
        ring

/-- The subring is again one for `f` after the extension of a symmetry `T_i`. -/
theorem comp_braidSymmetry [DecidableEq I] (h : IsRescaledSubring f P) (a : I → I → ℤ)
    (d : I → kˣ) (i : I) :
    IsRescaledSubring (f.comp (HAdic.extend (braidSymmetry a d i)).toRingHom) P :=
  h.comp _ (HAdic.extend_scalarSeries _) fun s ↦ by
    simpa [HAdic.extend_X, HAdic.extend_apply_C] using h.braidSymmetry_mem a d i s

/-- The rescaled images of the symbols under a composite of symmetries are in it. -/
theorem braidWord_mem [DecidableEq I] (h : IsRescaledSubring f P) (a : I → I → ℤ) (d : I → kˣ)
    (w : List I) (s : I ⊕ I ⊕ I) : f (X * braidWord a d w (FreeAlgebra.ι k s)) ∈ P := by
  induction w generalizing f with
  | nil => exact h.symbol_mem s
  | cons i w ih =>
    have := ih (h.comp_braidSymmetry a d i)
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul (HAdic.extend _),
      HAdic.extend_X] at this
    exact this

omit [Algebra ℚ k] in
/-- Products add degrees. -/
theorem X_pow_mul_mul_mem (_h : IsRescaledSubring f P) {m n : ℕ} {u v : PowerSeries (Free I k)}
    (hu : f (X ^ m * u) ∈ P) (hv : f (X ^ n * v) ∈ P) : f (X ^ (m + n) * (u * v)) ∈ P := by
  rw [pow_add, mul_assoc, ← mul_assoc (X ^ n) u, ← ((PowerSeries.commute_X u).pow_right n).eq,
    mul_assoc u,
    ← mul_assoc, map_mul]
  exact mul_mem hu hv

omit [Algebra ℚ k] in
/-- Lists of factors add degrees. -/
theorem X_pow_mul_list_prod_mem (h : IsRescaledSubring f P) {ι : Type*} (deg : ι → ℕ)
    (u : ι → PowerSeries (Free I k)) :
    ∀ l : List ι, (∀ i ∈ l, f (X ^ deg i * u i) ∈ P) →
      f (X ^ (l.map deg).sum * (l.map u).prod) ∈ P
  | [], _ => by simp [one_mem]
  | i :: l, hl => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact h.X_pow_mul_mul_mem (hl i List.mem_cons_self)
      (h.X_pow_mul_list_prod_mem deg u l fun j hj ↦ hl j (List.mem_cons_of_mem _ hj))

omit [Algebra ℚ k] in
/-- Powers of a rescaled element. -/
theorem X_pow_mul_pow_mem (_h : IsRescaledSubring f P) {u : PowerSeries (Free I k)}
    (hu : f (X * u) ∈ P) (n : ℕ) : f (X ^ n * u ^ n) ∈ P := by
  rw [← (PowerSeries.commute_X u).symm.mul_pow, map_pow]
  exact pow_mem hu n

omit [Algebra ℚ k] in
/-- The products of divided powers of rescaled elements, the last factor first. -/
theorem X_pow_mul_ofFn_reverse_mem (h : IsRescaledSubring f P) {t : ℕ}
    (c : Fin t → PowerSeries k) (u : Fin t → PowerSeries (Free I k))
    (hu : ∀ r, f (X * u r) ∈ P) (n : Fin t → ℕ) :
    f (X ^ (∑ r, n r) *
      (List.ofFn fun r ↦ scalarSeries (c r) * u r ^ n r).reverse.prod) ∈ P := by
  have := h.X_pow_mul_list_prod_mem n (fun r ↦ scalarSeries (c r) * u r ^ n r)
    (List.finRange t).reverse fun r _ ↦ by
      rw [← mul_assoc, ← ((PowerSeries.commute_X (scalarSeries (c r))).pow_right _).eq, mul_assoc]
      exact h.scalarSeries_mul_mem _ (h.X_pow_mul_pow_mem (hu r) _)
  rwa [List.map_reverse, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map,
    ← List.ofFn_eq_map, List.sum_ofFn] at this

/-- The rescaled PBW monomials of any word are in it. -/
theorem pbwLift_mem [Fintype I] [DecidableEq I] {D : CartanDatum I} (h : IsRescaledSubring f P)
    (d : I → kˣ) (w : List I) (p : PBWIndex w) :
    f (X ^ p.degree * pbwLift D d w p) ∈ P := by
  have hK : f (X ^ 0 * expSeries (k := k)
      (∑ i, (((∑ r, p.1 r • D.wordRoot w r) i : k) * half d i) • freeH i)) ∈ P := by
    rw [pow_zero, one_mul]
    exact h.expSeries_mem (h.X_mul_C_sum_H_mem _ _)
  have hH : f (X ^ (∑ i, p.2.1 i) *
      (Finset.univ.toList.map fun j => C ((d j : k) • freeH (k := k) j) ^ p.2.1 j).prod) ∈ P := by
    rw [← Finset.sum_map_toList Finset.univ]
    exact h.X_pow_mul_list_prod_mem _ _ _ fun j _ ↦
      h.X_pow_mul_pow_mem (h.X_mul_C_smul_mem _ (h.symbol_mem (.inl j))) _
  have := h.X_pow_mul_mul_mem (h.X_pow_mul_mul_mem
    (h.X_pow_mul_mul_mem (h.X_pow_mul_ofFn_reverse_mem
      (fun r ↦ invFactorial d (w.get r) (p.1 r)) _
      (fun r ↦ h.braidWord_mem D.a d (w.take r) (.inr (.inr (w.get r)))) p.1) hK) hH)
    (h.X_pow_mul_ofFn_reverse_mem (fun r ↦ invFactorial d (w.get r) (p.2.2 r)) _
      (fun r ↦ h.braidWord_mem D.a d (w.take r) (.inr (.inl (w.get r)))) p.2.2)
  rw [add_zero] at this
  exact this

omit [Algebra ℚ k] in
/-- The bracket of a symbol with an element of the subring. -/
theorem lie_symbol_mem (h : IsRescaledSubring f P) (s : I ⊕ I ⊕ I) {x : B} (hx : x ∈ P) :
    f (C (FreeAlgebra.ι k s)) * x - x * f (C (FreeAlgebra.ι k s)) ∈ P := by
  refine h.div_mem _ (h.symbol_mem s) _ hx _ ?_
  rw [map_mul, mul_sub, mul_assoc, ← mul_assoc x, ← (h.central_X x).eq, mul_assoc]

/-- The adjoint action `E i x - K i x K i⁻¹ E i` of `E i`. -/
theorem adjoint_E_mem (h : IsRescaledSubring f P) (d : I → kˣ) (i : I) {x : B} (hx : x ∈ P) :
    f (C (freeE i)) * x -
      f (kSeries d i (freeH i)) * x * f (kSeries d i (-freeH i)) * f (C (freeE i)) ∈ P := by
  have hH := h.symbol_mem (Sum.inl i)
  have hK : f (kSeries d i (freeH i)) ∈ P := h.kSeries_mem d i hH
  have hK' : f (kSeries d i (-freeH i)) ∈ P :=
    h.kSeries_mem d i (a := -freeH i) (by rw [map_neg, mul_neg, map_neg]; exact neg_mem hH)
  have hinv : f (kSeries d i (freeH i)) * f (kSeries d i (-freeH i)) = 1 := by
    rw [← map_mul]
    simp only [kSeries, smul_neg, expSeries_mul_neg, map_one]
  set K := kSeries d i (freeH (k := k) i)
  set z := f (divX K) * x - x * f (divX K) with hzdef
  have hz : f K * x - x * f K = f X * z := by
    have hc : constantCoeff K = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [K, kSeries, expSeries]
    conv_lhs => rw [eq_one_add_X_mul hc, map_add, map_one, map_mul]
    rw [add_mul, mul_add, one_mul, mul_one, ← mul_assoc x, ← (h.central_X x).eq, mul_sub,
      mul_assoc, mul_assoc]
    abel
  have e : f (C (freeE i)) * x -
      f K * x * f (kSeries d i (-freeH i)) * f (C (freeE i)) =
      (f (C (freeE i)) * x - x * f (C (freeE i))) -
        z * (f (kSeries d i (-freeH i)) * f (X * C (freeE i))) := by
    have h1 : z * (f (kSeries d i (-freeH i)) * f (X * C (freeE i))) =
        f X * z * f (kSeries d i (-freeH i)) * f (C (freeE i)) := by
      rw [map_mul f X, ← mul_assoc (f (kSeries d i (-freeH i))), ← (h.central_X _).eq,
        mul_assoc (f X) (f (kSeries d i (-freeH i))), ← mul_assoc z, ← (h.central_X z).eq,
        mul_assoc, mul_assoc, mul_assoc]
    rw [h1, ← hz, sub_mul, sub_mul, mul_assoc x (f K), hinv, mul_one]
    abel
  rw [e]
  exact sub_mem (h.lie_symbol_mem (.inr (.inl i)) hx)
    (mul_mem (h.div_mem _ hK _ hx z hz) (mul_mem hK' (h.symbol_mem (.inr (.inl i)))))

/-- The adjoint action `F i x K i - x F i K i` of `F i`. -/
theorem adjoint_F_mem (h : IsRescaledSubring f P) (d : I → kˣ) (i : I) {x : B} (hx : x ∈ P) :
    (f (C (freeF i)) * x - x * f (C (freeF i))) * f (kSeries d i (freeH i)) ∈ P :=
  mul_mem (h.lie_symbol_mem (.inr (.inr i)) hx)
    (h.kSeries_mem d i (h.symbol_mem (Sum.inl i)))

/-- The subring of the opposite ring is one for `f` after the antipode. -/
theorem op_comp_antipodeSeries (h : IsRescaledSubring f P) (d : I → kˣ) :
    IsRescaledSubring (f.op.comp (antipodeSeries d).toRingHom) P.op := by
  have hs : ∀ s : PowerSeries k, (antipodeSeries d (scalarSeries s)).unop = scalarSeries s :=
    fun s ↦ by rw [antipodeSeries_scalarSeries, MulOpposite.unop_op]
  have hX : (antipodeSeries d X).unop = X := by
    rw [← scalarSeries_X (k := k), hs]
  refine ⟨fun z ↦ ?_, fun s ↦ ?_, fun x hx ↦ h.closed x.unop fun N ↦ ?_,
    fun x hx y hy z e ↦ h.div_mem y.unop hy x.unop hx z.unop ?_, fun s ↦ ?_⟩
  · exact MulOpposite.unop_injective (by simpa [hX] using (h.central_X z.unop).eq.symm)
  · simpa [Subring.mem_op, hs] using h.scalar_mem s
  · obtain ⟨y, hy, z, e⟩ := hx N
    refine ⟨y.unop, hy, z.unop, ?_⟩
    have := congrArg MulOpposite.unop e
    simpa [hX, ((h.central_X z.unop).pow_left N).eq] using this
  · have := congrArg MulOpposite.unop e
    simpa [hX, (h.central_X z.unop).eq] using this
  · have hK : ∀ i, ∀ c : k, f (kSeries d i (c • freeH i)) ∈ P := fun i c ↦
      h.kSeries_mem d i (h.X_mul_C_smul_mem _ (h.symbol_mem (Sum.inl i)))
    rw [Subring.mem_op]
    simp only [RingHom.comp_apply, RingHom.op_apply_apply,
      MulOpposite.unop_op, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul (antipodeSeries d),
      MulOpposite.unop_mul, hX]
    rcases s with i | i | i
    · rw [← freeH, antipodeSeries_H, neg_mul, (PowerSeries.commute_X _).eq, map_neg]
      exact neg_mem (h.symbol_mem (Sum.inl i))
    · rw [← freeE, antipodeSeries_E, neg_mul, mul_assoc, (PowerSeries.commute_X _).eq, map_neg,
        map_mul]
      exact neg_mem (mul_mem (by simpa using hK i (-1)) (h.symbol_mem _))
    · rw [← freeF, antipodeSeries_F, neg_mul, (PowerSeries.commute_X _).eq, ← mul_assoc, map_neg,
        map_mul]
      exact neg_mem (mul_mem (h.symbol_mem _) (by simpa using hK i 1))

omit [Algebra ℚ k] in
/-- The inverse image under a ring map out of the target of `f`, in which `f ℏ` is central. -/
theorem comap {B' : Type*} [Ring B'] {g : B →+* B'} {P' : Subring B'}
    (h : IsRescaledSubring (g.comp f) P') (hX : ∀ z, Commute (f X) z) :
    IsRescaledSubring f (P'.comap g) := by
  refine ⟨hX, h.scalar_mem, fun x hx ↦ h.closed (g x) fun N ↦ ?_,
    fun x hx y hy z e ↦ h.div_mem (g x) hx (g y) hy (g z) ?_, h.symbol_mem⟩
  · obtain ⟨y, hy, z, e⟩ := hx N
    exact ⟨g y, hy, g z, by rw [← map_sub, e, map_mul, map_pow]; rfl⟩
  · rw [← map_mul, ← map_mul, ← map_sub, e, map_mul]
    rfl

section QuantumGroup

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}
  {P : Subring (FormalQuantumGroup D.a d)}

/-- The multiples `ℏ ^ ‖J‖ e(J)` of the PBW monomials lie in every such subring of `U_ℏ`. -/
theorem X_pow_smul_pbwMonomial_mem
    (h : IsRescaledSubring (FormalQuantumGroup.mk D.a d).toRingHom P) (J : PBWIndex w) :
    (X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2 ∈ P := by
  have hp := h.pbwLift_mem (D := D) d w J
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, mk_pbwLift, map_pow] at hp
  rw [Algebra.smul_def, map_pow, show algebraMap (PowerSeries k) (FormalQuantumGroup D.a d) X =
    FormalQuantumGroup.mk D.a d X from congrArg (FormalQuantumGroup.mk D.a d) scalarSeries_X]
  exact hp

/-- The sums of the rescaled monomials lie in every such subring of `U_ℏ`. -/
theorem mem_of_hasAdicSum
    (h : IsRescaledSubring (FormalQuantumGroup.mk D.a d).toRingHom P)
    {c : PBWIndex w → PowerSeries k} {x : FormalQuantumGroup D.a d}
    (hx : HasAdicSum (X : PowerSeries k)
      (fun J ↦ (c J * X ^ J.degree) • pbwMonomial D d w J.1 J.2.1 J.2.2) x) : x ∈ P := by
  have hsmul : ∀ (r : PowerSeries k), ∀ y ∈ P, r • y ∈ P := fun r y hy ↦ by
    rw [Algebra.smul_def]
    exact mul_mem (h.scalar_mem r) hy
  refine h.closed x fun N ↦ ?_
  obtain ⟨s, hs⟩ := hx N
  obtain ⟨z, hz⟩ := hs s subset_rfl
  refine ⟨_, sum_mem fun J (_ : J ∈ s) ↦ ?_, z, hz.trans ?_⟩
  · rw [mul_smul]
    exact hsmul _ _ (h.X_pow_smul_pbwMonomial_mem J)
  · rw [Algebra.smul_def, map_pow]
    exact congrArg (· ^ N * z) (congrArg (FormalQuantumGroup.mk D.a d) scalarSeries_X)

end QuantumGroup

end IsRescaledSubring

end Canon.FormalQuantumGroup

end
