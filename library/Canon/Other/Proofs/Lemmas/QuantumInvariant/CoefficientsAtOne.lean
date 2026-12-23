import Canon.Other.Proofs.QuantumInvariant.YangBaxter
import Canon.Other.Proofs.Lemmas.Algebra.RegularAtOne
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace

/-!
# Vanishing at one of operators on a lattice

For a basis of a vector space over `ℚ(s)`, the vectors with coordinates divisible by `(s - 1) ^ j`
in the local ring at one, and the operators that send the basis to such vectors. These operators
multiply additively in `j`, their traces are divisible alike, and so are the operators they give
on tensor powers.
-/

noncomputable section

open TensorProduct

namespace Canon

namespace regularAtOne

/-- The rational functions divisible by `(s - 1) ^ j` at one. -/
def multiples (j : ℕ) : AddSubgroup (RatFunc ℚ) :=
  regularAtOne.toSubring.toAddSubgroup.map (AddMonoidHom.mulLeft (uniformizer ^ j))

lemma mem_multiples {j : ℕ} {x : RatFunc ℚ} :
    x ∈ multiples j ↔ ∃ y ∈ regularAtOne, uniformizer ^ j * y = x := Iff.rfl

lemma mem_multiples_zero {x : RatFunc ℚ} : x ∈ multiples 0 ↔ x ∈ regularAtOne :=
  ⟨fun ⟨y, hy, e⟩ => by simpa using e ▸ (show uniformizer ^ 0 * y ∈ regularAtOne by simpa using hy),
    fun h => ⟨x, h, by simp⟩⟩

lemma mul_mem_multiples {i j : ℕ} {x y : RatFunc ℚ} (hx : x ∈ multiples i) (hy : y ∈ multiples j) :
    x * y ∈ multiples (i + j) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, regularAtOne.mul_mem ha hb, by
    simp only [AddMonoidHom.coe_mulLeft, pow_add]
    ring⟩

lemma multiples_antitone {i j : ℕ} (h : i ≤ j) : multiples j ≤ multiples i := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨uniformizer ^ r * y, regularAtOne.mul_mem (pow_mem uniformizer_mem r) hy, by
    simp only [AddMonoidHom.coe_mulLeft, pow_add, mul_assoc]⟩

lemma uniformizer_mul_mem_multiples {j : ℕ} {x : RatFunc ℚ}
    (h : uniformizer * x ∈ multiples (j + 1)) : x ∈ multiples j := by
  obtain ⟨a, ha, e⟩ := h
  exact ⟨a, ha, mul_left_cancel₀ uniformizer_ne_zero (by
    rw [← e]
    simp only [AddMonoidHom.coe_mulLeft, pow_succ]
    ring)⟩

lemma zpow_qVar_sub_one_mem (n : ℤ) :
    ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) - 1 ∈ multiples 1 := by
  obtain ⟨y, hy, e⟩ := zpow_qVar_sub_one n
  exact ⟨y, hy, by rw [e]; simp⟩

/-- Every rational function becomes regular at one times a power of `s - 1`. -/
lemma exists_uniformizer_pow_mul_mem (x : RatFunc ℚ) :
    ∃ t : ℕ, ∀ t' ≥ t, uniformizer ^ t' * x ∈ regularAtOne := by
  obtain ⟨q, hq, hndvd⟩ :=
    x.denom.exists_eq_pow_rootMultiplicity_mul_and_not_dvd x.denom_ne_zero 1
  refine ⟨x.denom.rootMultiplicity 1, fun t ht => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add, mul_right_comm, mul_comm]
  refine mul_mem (pow_mem uniformizer_mem r) (mem_iff.2 ⟨x.num, q,
    fun h => hndvd (Polynomial.dvd_iff_isRoot.2 h), ?_⟩)
  have hd : algebraMap (Polynomial ℚ) (RatFunc ℚ) x.denom =
      uniformizer ^ x.denom.rootMultiplicity 1 * algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
    conv_lhs => rw [hq]
    simp [uniformizer]
  calc _ = uniformizer ^ x.denom.rootMultiplicity 1 * (algebraMap (Polynomial ℚ) (RatFunc ℚ) x.num /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) x.denom) := by rw [RatFunc.num_div_denom]
    _ = _ := by
      rw [hd, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ uniformizer_ne_zero),
        div_eq_mul_inv]

end regularAtOne

open regularAtOne

variable {ι κ W X : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W] [AddCommGroup X]
  [Module (RatFunc ℚ) X] (B : Module.Basis ι (RatFunc ℚ) W) (C : Module.Basis κ (RatFunc ℚ) X)

/-- The vectors whose coordinates are divisible by `(s - 1) ^ j` at one. -/
def latticeMultiples (j : ℕ) : AddSubgroup X where
  carrier := {x | ∀ a, C.repr x a ∈ multiples j}
  zero_mem' a := by simp
  add_mem' hx hy a := by simpa using add_mem (hx a) (hy a)
  neg_mem' hx a := by simpa using neg_mem (hx a)

/-- The operators sending the basis to vectors divisible by `(s - 1) ^ j` at one. -/
def operatorMultiples (j : ℕ) : AddSubgroup (W →ₗ[RatFunc ℚ] X) where
  carrier := {f | ∀ a, f (B a) ∈ latticeMultiples C j}
  zero_mem' a := by simp
  add_mem' hf hg a := by simpa using add_mem (hf a) (hg a)
  neg_mem' hf a := by simpa using neg_mem (hf a)

lemma mem_latticeMultiples {j : ℕ} {x : X} :
    x ∈ latticeMultiples C j ↔ ∀ a, C.repr x a ∈ multiples j := Iff.rfl

lemma mem_operatorMultiples {j : ℕ} {f : W →ₗ[RatFunc ℚ] X} :
    f ∈ operatorMultiples B C j ↔ ∀ a, f (B a) ∈ latticeMultiples C j := Iff.rfl

lemma operatorMultiples_antitone {i j : ℕ} (h : i ≤ j) :
    operatorMultiples B C j ≤ operatorMultiples B C i :=
  fun _ hf a c => multiples_antitone h (hf a c)

lemma smul_mem_latticeMultiples {i j : ℕ} {c : RatFunc ℚ} {x : X} (hc : c ∈ multiples i)
    (hx : x ∈ latticeMultiples C j) : c • x ∈ latticeMultiples C (i + j) :=
  (mem_latticeMultiples C).2 fun a => by
    simpa using mul_mem_multiples hc ((mem_latticeMultiples C).1 hx a)

lemma basis_mem_latticeMultiples (a : κ) : C a ∈ latticeMultiples C 0 := by
  classical
  refine (mem_latticeMultiples C).2 fun b => mem_multiples_zero.2 ?_
  rw [C.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

lemma mem_latticeMultiples_of_mem_span {x : X}
    (hx : x ∈ Submodule.span regularAtOne (Set.range C)) : x ∈ latticeMultiples C 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact basis_mem_latticeMultiples C a
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact smul_mem_latticeMultiples C (i := 0) (j := 0) (mem_multiples_zero.2 c.2) hx

/-- A pure tensor of vectors integral at one is integral. -/
lemma tmul_mem_latticeMultiples {i j : ℕ} {x : W} {y : X} (hx : x ∈ latticeMultiples B i)
    (hy : y ∈ latticeMultiples C j) : x ⊗ₜ y ∈ latticeMultiples (B.tensorProduct C) (i + j) :=
  (mem_latticeMultiples _).2 fun ⟨a, b⟩ => by
    rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
    exact mul_mem_multiples ((mem_latticeMultiples B).1 hx a) ((mem_latticeMultiples C).1 hy b)

variable {ν : Type*} [Fintype ν]

lemma tprod_mem_latticeMultiples {v : ν → W} (hv : ∀ l, v l ∈ latticeMultiples B 0) :
    PiTensorProduct.tprod (RatFunc ℚ) v ∈
      latticeMultiples (Basis.piTensorProduct fun _ : ν => B) 0 :=
  (mem_latticeMultiples _).2 fun p => by
    rw [Basis.piTensorProduct_repr_tprod_apply]
    exact mem_multiples_zero.2
      (prod_mem fun l _ => mem_multiples_zero.1 ((mem_latticeMultiples B).1 (hv l) (p l)))

variable [Fintype ι]

/-- An operator divisible by `(s - 1) ^ i` on the basis moves divisibility up by `i`. -/
lemma apply_mem_latticeMultiples {i j : ℕ} {f : W →ₗ[RatFunc ℚ] X}
    (hf : f ∈ operatorMultiples B C i) {x : W} (hx : x ∈ latticeMultiples B j) :
    f x ∈ latticeMultiples C (j + i) := by
  rw [← B.sum_repr x, map_sum]
  refine sum_mem fun a _ => ?_
  rw [map_smul]
  exact smul_mem_latticeMultiples C ((mem_latticeMultiples B).1 hx a)
    ((mem_operatorMultiples B C).1 hf a)

lemma mul_mem_operatorMultiples {i j : ℕ} {f g : Module.End (RatFunc ℚ) W}
    (hf : f ∈ operatorMultiples B B i) (hg : g ∈ operatorMultiples B B j) :
    f * g ∈ operatorMultiples B B (i + j) :=
  (mem_operatorMultiples B B).2 fun a => by
    rw [add_comm i]
    exact apply_mem_latticeMultiples B B hf ((mem_operatorMultiples B B).1 hg a)

omit [Fintype ι] in
lemma one_mem_operatorMultiples : (1 : Module.End (RatFunc ℚ) W) ∈ operatorMultiples B B 0 :=
  (mem_operatorMultiples B B).2 fun a => basis_mem_latticeMultiples B a

omit [Fintype ι] in
lemma smul_mem_operatorMultiples {i j : ℕ} {c : RatFunc ℚ} {f : W →ₗ[RatFunc ℚ] X}
    (hc : c ∈ multiples i) (hf : f ∈ operatorMultiples B C j) :
    c • f ∈ operatorMultiples B C (i + j) :=
  (mem_operatorMultiples B C).2 fun a =>
    smul_mem_latticeMultiples C hc ((mem_operatorMultiples B C).1 hf a)

lemma trace_mem_multiples {j : ℕ} {f : Module.End (RatFunc ℚ) W}
    (hf : f ∈ operatorMultiples B B j) : LinearMap.trace (RatFunc ℚ) W f ∈ multiples j := by
  classical
  rw [LinearMap.trace_eq_matrix_trace (RatFunc ℚ) B, Matrix.trace]
  refine sum_mem fun a _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply]
  exact (mem_latticeMultiples B).1 ((mem_operatorMultiples B B).1 hf a) a

/-- An operator with a right inverse `P + N`, with `P` an integral involution and `N` vanishing at
one, is integral and agrees with `P` at one. -/
lemma sub_mem_operatorMultiples_of_mul_eq_one {P N X' : Module.End (RatFunc ℚ) W}
    (hP : P ∈ operatorMultiples B B 0) (hPP : P * P = 1) (hN : N ∈ operatorMultiples B B 1)
    (h : X' * (P + N) = 1) :
    X' ∈ operatorMultiples B B 0 ∧ X' - P ∈ operatorMultiples B B 1 := by
  classical
  have key : X' = P - X' * (N * P) := by
    have := congrArg (· * P) h
    simp only [mul_add, add_mul, mul_assoc, hPP, mul_one, one_mul] at this
    exact eq_sub_of_add_eq this
  have hex : ∃ t : ℕ, uniformizer ^ t • X' ∈ operatorMultiples B B 0 := by
    choose t ht using fun p : ι × ι =>
      exists_uniformizer_pow_mul_mem (B.repr (X' (B p.1)) p.2)
    refine ⟨Finset.univ.sup t, (mem_operatorMultiples B B).2 fun a => (mem_latticeMultiples B).2
      fun b => mem_multiples_zero.2 ?_⟩
    simpa using ht (a, b) _ (Finset.le_sup (Finset.mem_univ (a, b)))
  have hX : X' ∈ operatorMultiples B B 0 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · simpa [h0] using Nat.find_spec hex
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine absurd ?_ (Nat.find_min hex (show t < Nat.find hex by omega))
    have h1 : uniformizer ^ (t + 1) • X' ∈ operatorMultiples B B 1 := by
      rw [key, smul_sub, ← smul_mul_assoc]
      refine sub_mem ?_ ?_
      · exact smul_mem_operatorMultiples B B (i := 1) (j := 0) (c := uniformizer ^ (t + 1))
          (mem_multiples.2 ⟨uniformizer ^ t, pow_mem uniformizer_mem t, by simp [pow_succ']⟩) hP
      · exact mul_mem_operatorMultiples B (i := 0) (j := 1)
          (by simpa [ht] using Nat.find_spec hex)
          (mul_mem_operatorMultiples B (i := 1) (j := 0) hN hP)
    refine (mem_operatorMultiples B B).2 fun a => (mem_latticeMultiples B).2 fun b =>
      uniformizer_mul_mem_multiples ?_
    simpa [pow_succ', mul_assoc] using
      (mem_latticeMultiples B).1 ((mem_operatorMultiples B B).1 h1 a) b
  refine ⟨hX, ?_⟩
  rw [key, sub_sub, add_comm, ← sub_sub, sub_self, zero_sub]
  exact neg_mem (mul_mem_operatorMultiples B (i := 0) (j := 1) hX
    (mul_mem_operatorMultiples B (i := 1) (j := 0) hN hP))

/-- An operator on two places of a tensor power is as divisible at one as the operator on the
square. -/
lemma pairMap_mem_operatorMultiples [DecidableEq ν] {j : ℕ}
    {T : Module.End (RatFunc ℚ) (W ⊗[RatFunc ℚ] W)}
    (hT : T ∈ operatorMultiples (B.tensorProduct B) (B.tensorProduct B) j) {a b : ν} (h : a ≠ b) :
    pairMap T h ∈ operatorMultiples (Basis.piTensorProduct fun _ : ν => B)
      (Basis.piTensorProduct fun _ : ν => B) j := by
  refine (mem_operatorMultiples _ _).2 fun p => ?_
  rw [Basis.piTensorProduct_apply, pairMap_tprod]
  have hins : insertPair h (fun l => B (p l)) ∈ operatorMultiples (B.tensorProduct B)
      (Basis.piTensorProduct fun _ : ν => B) 0 :=
    (mem_operatorMultiples _ _).2 fun ⟨c, d⟩ => by
      rw [Module.Basis.tensorProduct_apply, insertPair_tmul]
      refine tprod_mem_latticeMultiples B fun l => ?_
      rcases eq_or_ne l b with rfl | hb
      · rw [Function.update_self]; exact basis_mem_latticeMultiples B d
      rw [Function.update_of_ne hb]
      rcases eq_or_ne l a with rfl | ha
      · rw [Function.update_self]; exact basis_mem_latticeMultiples B c
      · rw [Function.update_of_ne ha]; exact basis_mem_latticeMultiples B _
  have := apply_mem_latticeMultiples _ _ hins ((mem_operatorMultiples _ _).1 hT (p a, p b))
  simpa using this

omit [Fintype ι] in
lemma map_mem_operatorMultiples {f : Module.End (RatFunc ℚ) W}
    (hf : f ∈ operatorMultiples B B 0) :
    PiTensorProduct.map (fun _ : ν => f) ∈ operatorMultiples (Basis.piTensorProduct fun _ => B)
      (Basis.piTensorProduct fun _ : ν => B) 0 := by
  refine (mem_operatorMultiples _ _).2 fun p => ?_
  rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  exact tprod_mem_latticeMultiples B fun l => (mem_operatorMultiples B B).1 hf (p l)

end Canon

end
