import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Canon.RepresentationTheory.QuantumGroup.Yangian

noncomputable section

open TensorProduct

namespace YangianSanity

section JPresentation

variable {k : Type*} [Field k] {a : Type*} [LieRing a] [LieAlgebra k a]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Bf : LinearMap.BilinForm k a} {hB : Bf.Nondegenerate} {b : Module.Basis ι k a}

local notation "𝕐" => Yangian k Bf hB b

/-- `a → Y(a)` is a Lie algebra map: `[x, y] = [x, y]_a` in `Y(a)`. -/
theorem ofLie_bracket (x y : a) :
    ⁅(Yangian.ofLie x : 𝕐), (Yangian.ofLie y : 𝕐)⁆ = (Yangian.ofLie ⁅x, y⁆ : 𝕐) := by
  have h := RingQuot.mkAlgHom_rel k (s := Yangian.Rel k Bf hB b) (Yangian.Rel.lie x y)
  simp only [Ring.lie_def, map_sub, map_mul] at h ⊢
  exact h

/-- `J` is `a`-equivariant: `[x, J(y)] = J([x, y])` in `Y(a)`. -/
theorem ofLie_J (x y : a) :
    ⁅(Yangian.ofLie x : 𝕐), (Yangian.J y : 𝕐)⁆ = (Yangian.J ⁅x, y⁆ : 𝕐) := by
  have h := RingQuot.mkAlgHom_rel k (s := Yangian.Rel k Bf hB b) (Yangian.Rel.equivariant x y)
  simp only [Ring.lie_def, map_sub, map_mul] at h ⊢
  exact h

/-- Characterisation: `x ↦ [x, -]` is a Lie action of `a` on `J(a) ⊂ Y(a)`:
`[x, [y, J z]] - [y, [x, J z]] = [[x, y], J z]` (uses (12), (13) and the Jacobi identity of `a`). -/
theorem ofLie_action_J (x y z : a) :
    ⁅(Yangian.ofLie x : 𝕐), ⁅(Yangian.ofLie y : 𝕐), (Yangian.J z : 𝕐)⁆⁆ -
        ⁅(Yangian.ofLie y : 𝕐), ⁅(Yangian.ofLie x : 𝕐), (Yangian.J z : 𝕐)⁆⁆ =
      ⁅(Yangian.ofLie ⁅x, y⁆ : 𝕐), (Yangian.J z : 𝕐)⁆ := by
  simp only [ofLie_J]
  rw [lie_lie, map_sub]

/-- Characterisation: the coproduct respects relation (12): `Δ([x, y]) = [Δx, Δy]` on `a`. -/
theorem freeComul_lie (x y : a) :
    (Yangian.freeComul (Bf := Bf) (hB := hB) (b := b))
        ⁅TensorAlgebra.ι k ((x, 0) : a × a), TensorAlgebra.ι k ((y, 0) : a × a)⁆ =
      Yangian.freeComul (TensorAlgebra.ι k ((⁅x, y⁆, 0) : a × a)) := by
  simp only [Ring.lie_def, map_sub, map_mul, Yangian.freeComul, TensorAlgebra.lift_ι_apply,
    LinearMap.coprod_apply, map_zero, add_zero, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [← ofLie_bracket]
  simp only [Ring.lie_def, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    sub_tmul, tmul_sub]
  abel

/-- The value of `T_λ` on the generators. -/
theorem freeShift_ι (c : k) (u v : a) :
    (Yangian.freeShift (Bf := Bf) (hB := hB) (b := b) c) (TensorAlgebra.ι k (u, v)) =
      Yangian.ofLie u + (Yangian.J v + c • Yangian.ofLie v) := by
  simp [Yangian.freeShift]

/-- Test (the source's formula): `T_λ(J(y)) = J(y) + λ y`. -/
theorem freeShift_J (c : k) (y : a) :
    (Yangian.freeShift (Bf := Bf) (hB := hB) (b := b) c) (TensorAlgebra.ι k ((0, y) : a × a)) =
      Yangian.J y + c • Yangian.ofLie y := by
  rw [freeShift_ι, map_zero, zero_add]

/-- Degenerate: `T_0` is the quotient map (the identity of `Y(a)` on generators). -/
theorem freeShift_zero :
    Yangian.freeShift (Bf := Bf) (hB := hB) (b := b) (0 : k) = RingQuot.mkAlgHom k _ := by
  apply TensorAlgebra.hom_ext
  refine LinearMap.ext fun ⟨u, v⟩ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, freeShift_ι, zero_smul, add_zero,
    Yangian.ofLie, Yangian.J, LinearMap.inl_apply, LinearMap.inr_apply]
  rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- Characterisation: `T_λ` respects relation (13): `T_λ[x, J(y)] = T_λ J([x, y])`. -/
theorem freeShift_equivariant (c : k) (x y : a) :
    (Yangian.freeShift (Bf := Bf) (hB := hB) (b := b) c)
        ⁅TensorAlgebra.ι k ((x, 0) : a × a), TensorAlgebra.ι k ((0, y) : a × a)⁆ =
      Yangian.freeShift c (TensorAlgebra.ι k ((0, ⁅x, y⁆) : a × a)) := by
  rw [Ring.lie_def, map_sub, map_mul, map_mul, freeShift_ι, freeShift_ι, freeShift_ι]
  simp only [map_zero, smul_zero, add_zero, zero_add]
  rw [← ofLie_J, ← ofLie_bracket]
  simp only [Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
  abel

/-- The counit `ε : Y(a) → k`, all generators to `0`. -/
def counit : Yangian k Bf hB b →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k 0, fun x y h => by
    cases h <;> simp [Ring.lie_def, Yangian.symmetrizedProduct]⟩

/-- Degenerate: for the trivial R-matrix and every `R̃(λ)` with coefficients `y ⊗ 1`, the Bethe
subalgebra is the scalars. -/
theorem betheSubalgebra_tmul_one (y : Yangian k Bf hB b) :
    Yangian.betheSubalgebra (fun _ : ℕ => y ⊗ₜ[k] (1 : Yangian k Bf hB b)) = ⊥ := by
  unfold Yangian.betheSubalgebra Subalgebra.traceSlice
  rw [eq_bot_iff, Algebra.adjoin_le_iff]
  rintro _ ⟨l, -, r, ⟨m, rfl⟩, rfl⟩
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _

/-- Characterisation: the coefficients are sliced in the FIRST leg: for `R̃` with coefficients
`1 ⊗ y`, `y` lies in the Bethe subalgebra (slice by the cyclic functional `ε`). -/
theorem mem_betheSubalgebra_one_tmul (y : Yangian k Bf hB b) :
    y ∈ Yangian.betheSubalgebra (fun _ : ℕ => (1 : Yangian k Bf hB b) ⊗ₜ[k] y) := by
  unfold Yangian.betheSubalgebra Subalgebra.traceSlice
  apply Algebra.subset_adjoin
  refine ⟨counit.toLinearMap, fun x z => by simp [mul_comm], _, ⟨0, rfl⟩, ?_⟩
  simp

end JPresentation

/-- The matrix unit `E₁₂ ∈ M₂(ℚ)`. -/
def E12 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1

/-- A cyclic functional on `M₂(ℚ)` kills `E₁₂ = E₁₁E₁₂ - E₁₂E₁₁`. -/
theorem cyclic_E12 (l : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ) (hl : ∀ x z, l (x * z) = l (z * x)) :
    l E12 = 0 := by
  have h := hl (Matrix.single 0 0 1) E12
  rw [E12] at h ⊢
  rw [Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne (i := (0 : Fin 2)) (j := (1 : Fin 2)) (k := (0 : Fin 2))
      (h := by decide), one_mul] at h
  simpa using h

/-- Non-instance: slicing `E₁₂ ⊗ E₁₂` by cyclic functionals gives only scalars. -/
theorem traceSlice_E12 : Subalgebra.traceSlice {E12 ⊗ₜ[ℚ] E12} = ⊥ := by
  rw [Subalgebra.traceSlice, eq_bot_iff, Algebra.adjoin_le_iff]
  rintro _ ⟨l, hl, r, hr, rfl⟩
  rw [Set.mem_singleton_iff] at hr
  subst hr
  have h0 : TensorProduct.lid ℚ _ (l.rTensor _ (E12 ⊗ₜ[ℚ] E12)) = 0 := by
    rw [LinearMap.rTensor_tmul, cyclic_E12 l hl, zero_tmul, map_zero]
  rw [h0]
  exact (⊥ : Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)).zero_mem

/-- Slicing `1 ⊗ E₁₂` by the trace gives `tr(1) E₁₂ = 2E₁₂`, so `E₁₂`
lies in the trace slice (the first leg is sliced). -/
theorem E12_mem_traceSlice :
    E12 ∈ Subalgebra.traceSlice {(1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ] E12} := by
  have hmem :
      (2 : ℚ) • E12 ∈ Subalgebra.traceSlice {(1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ] E12} := by
    apply Algebra.subset_adjoin
    refine ⟨Matrix.traceLinearMap (Fin 2) ℚ ℚ, fun x z => Matrix.trace_mul_comm x z, _,
      Set.mem_singleton _, ?_⟩
    simp [Matrix.trace_one]
  have := Subalgebra.smul_mem _ hmem (1 / 2 : ℚ)
  rwa [smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul] at this

/-- Degenerate: on the empty lattice (`N = 0`) the monodromy is `1`. -/
theorem monodromy_zero {R H V : Type*} [CommRing R] [Ring H] [Algebra R H] [AddCommGroup V]
    [Module R V] (L : H ⊗[R] Module.End R V) : HopfAlgebra.monodromy L 0 = 1 := by
  simp [HopfAlgebra.monodromy]

/-- Non-instance: with `L = E₁₂ ⊗ f` on one site, the observables are the scalars, since every
cyclic functional kills `E₁₂` (an arbitrary functional need not). -/
theorem qismObservables_E12 {V : Type*} [AddCommGroup V] [Module ℚ V] (f : Module.End ℚ V) :
    HopfAlgebra.qismObservables (E12 ⊗ₜ[ℚ] f) 1 = ⊥ := by
  rw [HopfAlgebra.qismObservables, eq_bot_iff, Algebra.adjoin_le_iff]
  rintro _ ⟨l, hl, rfl⟩
  have h0 : HopfAlgebra.transferMatrix (E12 ⊗ₜ[ℚ] f) 1 l = 0 := by
    simp only [HopfAlgebra.transferMatrix, HopfAlgebra.monodromy, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      LinearMap.rTensor_tmul, cyclic_E12 l hl, zero_tmul, map_zero]
  rw [h0]
  exact Subalgebra.zero_mem _

section Plumbing

open Finset

variable {R : Type*} [CommRing R]

/-- `{i}_{q,n+1} = {i}_{q,n} {i - n}_q`. -/
theorem qFallingProd_succ (q : Rˣ) (i : ℤ) (n : ℕ) :
    qFallingProd q i (n + 1) = qFallingProd q i n * qNum q (i - n) := by
  rw [qFallingProd, qFallingProd, prod_range_succ]

/-- `{i + 1}_{q,n+1} = {i + 1}_q {i}_{q,n}`. -/
theorem qFallingProd_add_one_succ (q : Rˣ) (i : ℤ) (n : ℕ) :
    qFallingProd q (i + 1) (n + 1) = qNum q (i + 1) * qFallingProd q i n := by
  rw [qFallingProd, prod_range_succ', mul_comm, qFallingProd]
  congr 1
  · simp
  · refine prod_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring

/-- `[m choose n]_q {n}_q! = {m}_{q,n}` for `m : ℕ` (q-Pascal induction). -/
theorem qBinomialNat_mul_qFallingProd (q : Rˣ) (m n : ℕ) :
    qBinomialNat q m n * qFallingProd q n n = qFallingProd q m n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [qBinomialNat, qFallingProd]
    | succ k =>
      rw [qBinomialNat, zero_mul, qFallingProd, prod_range_succ']
      simp [qNum]
  | succ m ih =>
    cases n with
    | zero => simp [qBinomialNat, qFallingProd]
    | succ k =>
      have e1 := ih k
      have e2 := ih (k + 1)
      rw [Nat.cast_succ, qFallingProd_add_one_succ, qFallingProd_succ] at e2
      have hc : ((q ^ (k + 1) : Rˣ) : R) = ((q ^ ((k : ℤ) + 1) : Rˣ) : R) := by
        rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      have hm : ((q ^ ((k : ℤ) + 1) : Rˣ) : R) * ((q ^ ((m : ℤ) - k) : Rˣ) : R) =
          ((q ^ ((m : ℤ) + 1) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        ring
      have key : qNum q ((k : ℤ) + 1) + ((q ^ (k + 1) : Rˣ) : R) * qNum q ((m : ℤ) - k) =
          qNum q ((m : ℤ) + 1) := by
        unfold qNum
        rw [hc]
        linear_combination hm
      rw [qBinomialNat, Nat.cast_succ, Nat.cast_succ, qFallingProd_add_one_succ,
        qFallingProd_add_one_succ]
      linear_combination qNum q ((k : ℤ) + 1) * e1 + ((q ^ (k + 1) : Rˣ) : R) * e2 +
        qFallingProd q m k * key

/-- `{-(m+1)}_{q,n} = (-1)^n q^{-(n(m+1) + n(n-1)/2)} {m+n}_{q,n}`. -/
theorem qFallingProd_negSucc (q : Rˣ) (m n : ℕ) :
    qFallingProd q (Int.negSucc m) n = (-1) ^ n *
      ((q ^ (-((n * (m + 1) + n.choose 2 : ℕ) : ℤ)) : Rˣ) : R) *
        qFallingProd q ((m + n : ℕ) : ℤ) n := by
  induction n with
  | zero => simp [qFallingProd]
  | succ n ih =>
    have hch : (n + 1).choose 2 = n + n.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
    have hu : ((q ^ (-(((n + 1) * (m + 1) + (n + 1).choose 2 : ℕ) : ℤ)) : Rˣ) : R) =
        ((q ^ (-((n * (m + 1) + n.choose 2 : ℕ) : ℤ)) : Rˣ) : R) *
          ((q ^ (-((m : ℤ) + n + 1)) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add, hch]
      congr 2
      push_cast
      ring
    have hw : ((q ^ (-((m : ℤ) + n + 1)) : Rˣ) : R) * ((q ^ ((m : ℤ) + n + 1) : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    rw [qFallingProd_succ, ih, hu, show ((m + (n + 1) : ℕ) : ℤ) = ((m + n : ℕ) : ℤ) + 1 by
      push_cast; ring, qFallingProd_add_one_succ]
    unfold qNum
    rw [show Int.negSucc m - (n : ℤ) = -((m : ℤ) + n + 1) by rw [Int.negSucc_eq]; ring,
      show ((m + n : ℕ) : ℤ) + 1 = (m : ℤ) + n + 1 by push_cast; ring]
    linear_combination ((-1) ^ n * ((q ^ (-((n * (m + 1) + n.choose 2 : ℕ) : ℤ)) : Rˣ) : R) *
      qFallingProd q ((m + n : ℕ) : ℤ) n) * hw

/-- `[i choose n]_q {n}_q! = {i}_{q,n}` for every `i : ℤ`. -/
theorem qBinomial_mul_qFallingProd (q : Rˣ) (i : ℤ) (n : ℕ) :
    qBinomial q i n * qFallingProd q n n = qFallingProd q i n := by
  cases i with
  | ofNat m => exact qBinomialNat_mul_qFallingProd q m n
  | negSucc m =>
    rw [qBinomial, qFallingProd_negSucc, ← qBinomialNat_mul_qFallingProd q (m + n) n]
    ring

/-- `{i}_n = (∏_{k<n} v^{-(i-k)}) {i}_{v²,n}`: `v^j - v^{-j} = v^{-j} ((v²)^j - 1)`. -/
theorem balancedFallingProd_eq (v : Rˣ) (i : ℤ) (n : ℕ) :
    balancedFallingProd v i n =
      ((∏ k ∈ range n, v ^ (-(i - k)) : Rˣ) : R) * qFallingProd (v ^ 2) i n := by
  have h : ∀ j : ℤ, balancedNum v j = ((v ^ (-j) : Rˣ) : R) * qNum (v ^ 2) j := by
    intro j
    have hv : v ^ (-j) * (v ^ 2) ^ j = v ^ j := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [balancedNum, qNum, mul_sub, mul_one, ← Units.val_mul, hv]
  simp only [balancedFallingProd, qFallingProd, h, prod_mul_distrib, Units.coe_prod]

/-- `∏_{k<n} v^{-(i-k)} = v^{-n(i-n)} ∏_{k<n} v^{-(n-k)}`. -/
theorem prod_zpow_neg_sub (v : Rˣ) (i : ℤ) (n : ℕ) :
    ∏ k ∈ range n, v ^ (-(i - k)) =
      v ^ (-((n : ℤ) * (i - n))) * ∏ k ∈ range n, v ^ (-((n : ℤ) - k)) := by
  calc ∏ k ∈ range n, v ^ (-(i - k))
      = ∏ k ∈ range n, (v ^ (-(i - n)) * v ^ (-((n : ℤ) - k))) :=
        prod_congr rfl fun k _ => by rw [← zpow_add]; congr 1; ring
    _ = _ := by
        rw [prod_mul_distrib, prod_const, card_range, ← zpow_natCast, ← zpow_mul]
        congr 2
        ring

end Plumbing

/-- Agreement with the source's
`[[i, n]] = ∏_{a=0}^{n-1} (v^{i-a} - v^{a-i}) / ∏_{a=1}^n (v^a - v^{-a})`
(Rouquier, §2.1), cleared of denominators: `balancedBinomial v i n · {n}! = {i}_n` for every
`i : ℤ`, `n : ℕ`, where `{i}_n = ∏_{a<n} (v^{i-a} - v^{a-i})` and `{n}! = {n}_n`.
Catalogue: qt-not-gaussian-binomial-coefficient-2. -/
theorem balancedBinomial_mul_balancedFallingProd {R : Type*} [CommRing R] (v : Rˣ) (i : ℤ)
    (n : ℕ) : balancedBinomial v i n * balancedFallingProd v n n = balancedFallingProd v i n := by
  rw [balancedFallingProd_eq, balancedFallingProd_eq, balancedBinomial,
    prod_zpow_neg_sub v i n, ← qBinomial_mul_qFallingProd (v ^ 2) i n, Units.val_mul]
  ring

end YangianSanity
