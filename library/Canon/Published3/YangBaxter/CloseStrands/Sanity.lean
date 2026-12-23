import Canon.Published3.YangBaxter.CloseStrands
import Canon.Lemmas.YangBaxter.PartialTraceBasis
import Canon.YangBaxter.BraidWord
import Canon.YangBaxter.Enhanced
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the closing of strands

The operator left after closing is the partial trace of `f ∘ (id ⊗ μ₁ ⊗ ⋯ ⊗ μ_k)`; closing nothing
changes nothing, and closing all strands gives the trace; strands are closed one after the other;
operators on the open strands come out; the values on a tensor product and on the flip of two
strands; the partial trace `YangBaxter.partialTraceRight` of linear maps, the condition on an
enhanced Yang–Baxter operator, and the operator of a closed braid word with one open strand.
-/

namespace Published3.YangBaxter.CloseStrandsSanity

variable {R I : Type*} [CommSemiring R] {n k : ℕ}

/-- The tensor product of a matrix on the first `n` strands and a matrix on the last `k` strands. -/
def tensorMatrix (g : Matrix (Fin n → I) (Fin n → I) R) (h : Matrix (Fin k → I) (Fin k → I) R) :
    Matrix (Fin (n + k) → I) (Fin (n + k) → I) R :=
  Matrix.of fun p q => g (fun i => p (Fin.castAdd k i)) (fun i => q (Fin.castAdd k i)) *
    h (fun t => p (Fin.natAdd n t)) (fun t => q (Fin.natAdd n t))

/-- The tensor product of matrices on single strands. -/
def piMatrix (μ : Fin k → Matrix I I R) : Matrix (Fin k → I) (Fin k → I) R :=
  Matrix.of fun p q => ∏ t, μ t (p t) (q t)

/-- The entries of a tensor product of matrices. -/
theorem tensorMatrix_append (g : Matrix (Fin n → I) (Fin n → I) R)
    (h : Matrix (Fin k → I) (Fin k → I) R) (a b : Fin n → I) (x y : Fin k → I) :
    tensorMatrix g h (Fin.append a x) (Fin.append b y) = g a b * h x y := by
  simp [tensorMatrix]

variable [Fintype I]

/-- A sum over the labels of `n + k` strands is a double sum. -/
theorem sum_append {M : Type*} [AddCommMonoid M] (F : (Fin (n + k) → I) → M) :
    ∑ p, F p = ∑ a : Fin n → I, ∑ x : Fin k → I, F (Fin.append a x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv n k) _ _ fun _ => rfl).symm

variable [DecidableEq I]

/-- The formula of the source: closing strands is the partial trace of `f ∘ (id ⊗ μ₁ ⊗ ⋯ ⊗ μ_k)`
over the last `k` factors. -/
theorem closeStrands_eq_partialTrace (μ : Fin k → Matrix I I R)
    (f : Matrix (Fin (n + k) → I) (Fin (n + k) → I) R) (a b : Fin n → I) :
    closeStrands μ f a b = ∑ x : Fin k → I,
      (f * tensorMatrix (1 : Matrix (Fin n → I) (Fin n → I) R) (piMatrix μ))
        (Fin.append a x) (Fin.append b x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply, sum_append, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [tensorMatrix_append, Matrix.one_apply_eq, one_mul]
    rfl
  · intro c _ hc
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [tensorMatrix_append, Matrix.one_apply_ne hc, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- When all strands are closed the trace of `f ∘ (μ₁ ⊗ ⋯ ⊗ μ_k)` is left. -/
theorem closeStrands_all (μ : Fin k → Matrix I I R)
    (f : Matrix (Fin (0 + k) → I) (Fin (0 + k) → I) R) (a b : Fin 0 → I) :
    closeStrands μ f a b = (f * tensorMatrix 1 (piMatrix μ)).trace := by
  rw [closeStrands_eq_partialTrace, Matrix.trace, sum_append,
    Finset.univ_unique (α := Fin 0 → I), Finset.sum_singleton, Subsingleton.elim a default,
    Subsingleton.elim b default]
  rfl

/-- Operators after `f` that act on the open strands alone come out. -/
theorem closeStrands_tensorMatrix_mul (μ : Fin k → Matrix I I R)
    (g : Matrix (Fin n → I) (Fin n → I) R) (f : Matrix (Fin (n + k) → I) (Fin (n + k) → I) R) :
    closeStrands μ (tensorMatrix g 1 * f) = g * closeStrands μ f := by
  have h : ∀ a x q, (tensorMatrix g (1 : Matrix (Fin k → I) (Fin k → I) R) * f)
      (Fin.append a x) q = ∑ c, g a c * f (Fin.append c x) q := by
    intro a x q
    rw [Matrix.mul_apply, sum_append]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [tensorMatrix_append, Matrix.one_apply_eq, mul_one]
    · intro y _ hy
      rw [tensorMatrix_append, Matrix.one_apply_ne hy.symm, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  ext a b
  simp only [closeStrands, Matrix.of_apply, h, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

/-- Operators before `f` that act on the open strands alone come out. -/
theorem closeStrands_mul_tensorMatrix (μ : Fin k → Matrix I I R)
    (g : Matrix (Fin n → I) (Fin n → I) R) (f : Matrix (Fin (n + k) → I) (Fin (n + k) → I) R) :
    closeStrands μ (f * tensorMatrix g 1) = closeStrands μ f * g := by
  have h : ∀ p b y, (f * tensorMatrix g (1 : Matrix (Fin k → I) (Fin k → I) R)) p
      (Fin.append b y) = ∑ d, f p (Fin.append d y) * g d b := by
    intro p b y
    rw [Matrix.mul_apply, sum_append]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [tensorMatrix_append, Matrix.one_apply_eq, mul_one]
    · intro x _ hx
      rw [tensorMatrix_append, Matrix.one_apply_ne hx, mul_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  ext a b
  simp only [closeStrands, Matrix.of_apply, h, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => mul_right_comm _ _ _

omit [DecidableEq I]

/-- When no strand is closed the operator stays. -/
theorem closeStrands_none (μ : Fin 0 → Matrix I I R) (f : Matrix (Fin n → I) (Fin n → I) R) :
    closeStrands (k := 0) μ f = f := by
  ext a b
  have key : ∀ (c : Fin n → I) (x : Fin 0 → I), Fin.append c x = c := fun c x => by
    funext i
    exact Fin.append_left c x i
  simp [closeStrands, key]

/-- Closing the last strands of a tensor product `g ⊗ h` leaves the multiple of `g` by the trace of
`h ∘ (μ₁ ⊗ ⋯ ⊗ μ_k)`. -/
theorem closeStrands_tensorMatrix (μ : Fin k → Matrix I I R)
    (g : Matrix (Fin n → I) (Fin n → I) R) (h : Matrix (Fin k → I) (Fin k → I) R) :
    closeStrands μ (tensorMatrix g h) = (h * piMatrix μ).trace • g := by
  ext a b
  simp only [closeStrands, Matrix.of_apply, tensorMatrix_append, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, piMatrix, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Strands are closed one after the other: first the last one, then the others. -/
theorem closeStrands_succ (μ : Fin (k + 1) → Matrix I I R)
    (f : Matrix (Fin (n + (k + 1)) → I) (Fin (n + (k + 1)) → I) R) :
    closeStrands μ f = closeStrands (n := n) (fun t => μ t.castSucc)
      (closeStrands (n := n + k) (k := 1) (fun _ => μ (Fin.last k)) f) := by
  have key : ∀ (c : Fin n → I) (x : Fin k → I) (u : Fin 1 → I),
      Fin.append c (Fin.append x u : Fin (k + 1) → I) = Fin.append (Fin.append c x) u :=
    fun c x u => (Fin.append_assoc c x u).symm
  have last : ∀ (x : Fin k → I) (u : Fin 1 → I),
      (Fin.append x u : Fin (k + 1) → I) (Fin.last k) = u 0 :=
    fun x u => Fin.append_right x u 0
  have init : ∀ (x : Fin k → I) (u : Fin 1 → I) (t : Fin k),
      (Fin.append x u : Fin (k + 1) → I) t.castSucc = x t :=
    fun x u t => Fin.append_left x u t
  have prod : ∀ g : Fin (k + 1) → R, ∏ t, g t = (∏ t : Fin k, g t.castSucc) * g (Fin.last k) :=
    Fin.prod_univ_castSucc
  ext a b
  simp only [closeStrands, Matrix.of_apply, sum_append (n := k) (k := 1), key, prod, last, init,
    Fin.prod_univ_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  ring

/-- A sum over the labels of one strand. -/
theorem sum_one {M : Type*} [AddCommMonoid M] (F : (Fin 1 → I) → M) :
    ∑ x, F x = ∑ i, F fun _ => i :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ fun x => congrArg F (by
    funext t
    rw [Subsingleton.elim t 0]
    rfl)

/-- Closing one of two strands that are exchanged leaves a single strand, which passes through
`μ`. -/
theorem closeStrands_flip [DecidableEq I] (m : Matrix I I R) (i j : I) :
    closeStrands (n := 1) (k := 1) (fun _ => m)
        (Matrix.of fun p q => if p 0 = q 1 ∧ p 1 = q 0 then 1 else 0) (fun _ => i) (fun _ => j) =
      m i j := by
  have e0 : ∀ a x : Fin 1 → I, Fin.append a x 0 = a 0 := fun a x => Fin.append_left a x 0
  have e1 : ∀ a x : Fin 1 → I, Fin.append a x 1 = x 0 := fun a x => Fin.append_right a x 0
  simp only [closeStrands, Matrix.of_apply, e0, e1, Fin.prod_univ_one, sum_one, ite_and, ite_mul,
    one_mul, zero_mul]
  simp

section LinearMaps

open TensorProduct

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] [DecidableEq I]

/-- For linear maps: closing the second strand of an endomorphism `X` of `V ⊗ V` with `m` is the
partial trace of `X ∘ (id ⊗ m)`. -/
theorem closeStrands_eq_partialTraceRight [Module.Free K V] [Module.Finite K V]
    (b : Module.Basis I K V) (m : Module.End K V) (X : Module.End K (V ⊗[K] V)) (i j : I) :
    closeStrands (n := 1) (k := 1) (fun _ => LinearMap.toMatrix b b m)
        (Matrix.of fun p q => LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) X
          (p 0, p 1) (q 0, q 1)) (fun _ => i) (fun _ => j) =
      LinearMap.toMatrix b b
        (YangBaxter.partialTraceRight K V V (X ∘ₗ LinearMap.lTensor V m)) i j := by
  have e0 : ∀ a x : Fin 1 → I, Fin.append a x 0 = a 0 := fun a x => Fin.append_left a x 0
  have e1 : ∀ a x : Fin 1 → I, Fin.append a x 1 = x 0 := fun a x => Fin.append_right a x 0
  rw [YangBaxter.toMatrix_partialTraceRight b b]
  simp only [closeStrands, Matrix.of_apply, e0, e1, Fin.prod_univ_one, sum_one]
  refine Finset.sum_congr rfl fun x _ => Eq.symm ?_
  rw [LinearMap.toMatrix_comp _ (b.tensorProduct b), Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [LinearMap.lTensor, TensorProduct.toMatrix_map, Matrix.kroneckerMap_apply,
      LinearMap.toMatrix_id, Matrix.one_apply_eq, one_mul]
  · intro l _ hl
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [LinearMap.lTensor, TensorProduct.toMatrix_map, Matrix.kroneckerMap_apply,
      LinearMap.toMatrix_id, Matrix.one_apply_ne hl, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For an enhanced Yang–Baxter operator `(R, μ, α, β)`, closing the second of two strands that
cross by `R` leaves `α β` times the identity of a strand. -/
theorem closeStrands_enhanced {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (b : Module.Basis I ℂ V) (E : YangBaxter.EnhancedYangBaxterOperator V) (i j : I) :
    closeStrands (n := 1) (k := 1) (fun _ => LinearMap.toMatrix b b E.μ.toLinearMap)
        (Matrix.of fun p q => LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)
          E.R.toLinearMap (p 0, p 1) (q 0, q 1)) (fun _ => i) (fun _ => j) =
      if i = j then (E.a : ℂ) * E.b else 0 := by
  rw [closeStrands_eq_partialTraceRight, E.trace_R, map_smul, LinearMap.toMatrix_id,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

end LinearMaps

/-- The operator of a braid word on `1 + k` strands whose strands are closed but for the first one
is `YangBaxter.oneTangle`. -/
theorem closeStrands_wordMatrix {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) R)
    (m : Matrix (Fin N) (Fin N) R) (w : List (Fin (1 + k - 1) × Bool)) (i j : Fin N) :
    closeStrands (n := 1) (fun _ : Fin k => m) (YangBaxter.wordMatrix A B (1 + k) w)
        (fun _ => i) (fun _ => j) = YangBaxter.oneTangle A B m (1 + k) w i j := by
  have hz : ∀ t : Fin k, ((Fin.natAdd 1 t : Fin (1 + k)) : ℕ) ≠ 0 := fun t => by simp
  have hc : ∀ (a b : Fin 1 → Fin N) (x y : Fin k → Fin N),
      (∀ t : Fin (1 + k), t.val = 0 → Fin.append a x t = i ∧ Fin.append b y t = j) ↔
        a 0 = i ∧ b 0 = j := by
    intro a b x y
    constructor
    · intro h
      have h0 := h (Fin.castAdd k 0) rfl
      rwa [Fin.append_left, Fin.append_left] at h0
    · intro h t ht
      have : t = Fin.castAdd k 0 := Fin.ext ht
      rw [this, Fin.append_left, Fin.append_left]
      exact h
  unfold YangBaxter.oneTangle
  simp only [sum_append (n := 1), sum_one, hc, Fin.prod_univ_add, Fin.prod_univ_one,
    Fin.append_right, hz, if_false]
  simp [ite_and, closeStrands]

end Published3.YangBaxter.CloseStrandsSanity
