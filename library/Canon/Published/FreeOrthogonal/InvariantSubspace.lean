import Canon.Lemmas.QuantumGroup.FreeOrthogonal.CorepFrames
import Canon.Published.FreeOrthogonal.IrreducibleSubspace
import Canon.QuantumGroup.FreeOrthogonal

/-!
# Tensor powers preserve the irreducible subspaces

Let `u` be a unitary matrix over a `*`-algebra with `u F = F ū`, `F ∈ GL_n(ℂ)`.  Its tensor square
fixes the vector `t_F = ∑ a, e_a ⊗ F e_a` and the pairing with this vector.  Therefore the `k`-th
tensor power of `u` and its adjoint preserve the tensors that all contractions with `t_F` kill, and
the projection onto these tensors commutes with the tensor power.

## Main definitions

* `irreducibleFrame F k`: the matrix of the isometry `irreducibleEmbedding F k`.
-/

noncomputable section

open Matrix Function CompactMatrixQuantumGroup

namespace Published.FreeOrthogonal

variable {n : ℕ}

/-- Ordered products over `Fin k` are bilinear in two adjacent factors. -/
theorem exists_prod_ofFn_update {A : Type*} [Monoid A] {k : ℕ} (f : Fin k → A) {i j : Fin k}
    (hij : (i : ℕ) + 1 = j) : ∃ x y : A, ∀ p q : A,
      (List.ofFn (update (update f i p) j q)).prod = x * (p * q) * y := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by rintro rfl; simp at hij)
    cases i using Fin.cases with
    | zero =>
      cases k with
      | zero => exact j.elim0
      | succ k =>
        obtain rfl : j = 0 := by ext; simpa using hij.symm
        refine ⟨1, (List.ofFn fun l => f l.succ.succ).prod, fun p q => ?_⟩
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, one_mul, mul_assoc]
        congr 2
    | succ i =>
      obtain ⟨x, y, h⟩ := ih (fun l => f l.succ) (i := i) (j := j) (by simpa using hij)
      refine ⟨f 0 * x, y, fun p q => ?_⟩
      have h0 : update (update f i.succ p) j.succ q 0 = f 0 := by
        simp [(Fin.succ_ne_zero _).symm]
      have h1 : (fun l : Fin k => update (update f i.succ p) j.succ q l.succ) =
          update (update (fun l => f l.succ) i p) j q := by
        funext l
        simp [update_apply]
      rw [List.ofFn_succ, List.prod_cons, h0, h1, h, mul_assoc (f 0), mul_assoc (f 0)]

/-- A sum over words vanishes if it does so over the letters in two places. -/
theorem sum_word_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {k : ℕ} (i j : Fin k)
    (g : (Fin k → Fin n) → M)
    (h : ∀ w, ∑ a, ∑ b, g (update (update w i a) j b) = 0) : ∑ w, g w = 0 := by
  have key (i : Fin k) (g : (Fin k → Fin n) → M) : ∑ w, ∑ a, g (update w i a) = n • ∑ w, g w := by
    have e : Involutive fun p : (Fin k → Fin n) × Fin n => (update p.1 i p.2, p.1 i) := fun p => by
      simp
    have h1 := Equiv.sum_comp e.toPerm fun p => g p.1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
    refine h1.trans ?_
    simp [Finset.smul_sum]
  have h2 : n • n • ∑ w, g w = 0 := by
    rw [← key j, ← key i fun w => ∑ a, g (update w j a)]
    exact Finset.sum_eq_zero fun w _ => h w
  cases n with
  | zero => exact Finset.sum_eq_zero fun w _ => (w i).elim0
  | succ n =>
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero, smul_eq_zero] at h2
    simpa [Nat.cast_add_one_ne_zero n] using h2

section Letters

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (F : GL (Fin n) ℂ)
  {u : Matrix (Fin n) (Fin n) A}

/-- The pairing with the vector `∑ a, e_a ⊗ F e_a` is invariant under the tensor square of `u`. -/
theorem sum_star_smul_mul [StarModule ℂ A] (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    (hF : u * FreeOrthogonal.scalar F A = FreeOrthogonal.scalar F A * u.map star) (c d : Fin n) :
    ∑ a, ∑ b, star (F b a : ℂ) • (u a c * u b d) = algebraMap ℂ A (star (F d c : ℂ)) := by
  have h1 (b : Fin n) : ∑ a, star (F b a : ℂ) • u a c = ∑ a, star (F a c : ℂ) • star (u b a) := by
    have h := congrArg star (congrFun (congrFun hF b) c)
    simp only [Matrix.mul_apply, star_sum, star_mul, CompactMatrixQuantumGroup.FreeOrthogonal.scalar,
      Matrix.map_apply, star_star, ← algebraMap_star_comm] at h
    simp only [Algebra.smul_def]
    rw [h]
    exact Finset.sum_congr rfl fun a _ => Algebra.commutes _ _
  have h2 (a : Fin n) : ∑ b, star (u b a) * u b d = if a = d then 1 else 0 := by
    have h := congrFun (congrFun (Unitary.mem_iff.1 hu).1 a) d
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  rw [Finset.sum_comm]
  calc ∑ b, ∑ a, star (F b a : ℂ) • (u a c * u b d)
      = ∑ b, (∑ a, star (F b a : ℂ) • u a c) * u b d := by
        simp only [Finset.sum_mul, smul_mul_assoc]
    _ = ∑ a, star (F a c : ℂ) • ∑ b, star (u b a) * u b d := by
        simp only [h1, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
        exact Finset.sum_comm
    _ = _ := by simp [h2, Algebra.algebraMap_eq_smul_one]

/-- The vector `∑ a, e_a ⊗ F e_a` is invariant under the tensor square of `u`. -/
theorem sum_smul_mul (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    (hF : u * FreeOrthogonal.scalar F A = FreeOrthogonal.scalar F A * u.map star) (c d : Fin n) :
    ∑ a, ∑ b, (F b a : ℂ) • (u c a * u d b) = algebraMap ℂ A (F d c : ℂ) := by
  have h1 (a : Fin n) : ∑ b, (F b a : ℂ) • u d b = ∑ b, (F d b : ℂ) • star (u b a) := by
    have h := congrFun (congrFun hF d) a
    simp only [Matrix.mul_apply, CompactMatrixQuantumGroup.FreeOrthogonal.scalar,
      Matrix.map_apply] at h
    simp only [Algebra.smul_def]
    rw [← h]
    exact Finset.sum_congr rfl fun b _ => Algebra.commutes _ _
  have h2 (b : Fin n) : ∑ a, u c a * star (u b a) = if c = b then 1 else 0 := by
    have h := congrFun (congrFun (Unitary.mem_iff.1 hu).2 c) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc ∑ a, ∑ b, (F b a : ℂ) • (u c a * u d b)
      = ∑ a, u c a * ∑ b, (F b a : ℂ) • u d b := by
        simp only [Finset.mul_sum, mul_smul_comm]
    _ = ∑ b, (F d b : ℂ) • ∑ a, u c a * star (u b a) := by
        simp only [h1, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
        exact Finset.sum_comm
    _ = _ := by simp [h2, Algebra.algebraMap_eq_smul_one]

/-- If the pairing with `∑ a, e_a ⊗ F e_a` is invariant under the tensor square of a matrix `m`,
the tensor powers of `m` preserve the tensors that every contraction with this vector kills. -/
theorem sum_contraction {B : Type*} [Ring B] [Algebra ℂ B] {m : Matrix (Fin n) (Fin n) B}
    {F : Matrix (Fin n) (Fin n) ℂ} (hm : ∀ c d, ∑ a, ∑ b, star (F b a) • (m a c * m b d) =
      algebraMap ℂ B (star (F d c))) {k : ℕ} {v : EuclideanSpace ℂ (Fin k → Fin n)}
    (hv : v ∈ irreducibleSubspace F k) {i j : Fin k} (hij : (i : ℕ) + 1 = j) (w : Fin k → Fin n) :
    ∑ a, ∑ b, star (F b a) •
      ∑ J, v J • (List.ofFn fun l => m (update (update w i a) j b l) (J l)).prod = 0 := by
  have hne : i ≠ j := by rintro rfl; omega
  have h1 : ∑ a, ∑ b, star (F b a) •
      ∑ J, v J • (List.ofFn fun l => m (update (update w i a) j b l) (J l)).prod =
      ∑ J, v J • ∑ a, ∑ b, star (F b a) •
        (List.ofFn fun l => m (update (update w i a) j b l) (J l)).prod := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => smul_comm _ _ _
  rw [h1]
  refine sum_word_eq_zero i j _ fun J => ?_
  obtain ⟨x, y, hxy⟩ := exists_prod_ofFn_update (fun l => m (w l) (J l)) hij
  have h2 (a b c d : Fin n) : (List.ofFn fun l => m (update (update w i a) j b l)
      (update (update J i c) j d l)).prod = x * (m a c * m b d) * y := by
    rw [← hxy]
    congr 2
    funext l
    rcases eq_or_ne l j with rfl | hj
    · simp
    rcases eq_or_ne l i with rfl | hi
    · simp [hj]
    · simp [hi, hj]
  have h3 (c d : Fin n) : ∑ a, ∑ b, star (F b a) • (x * (m a c * m b d) * y) =
      star (F d c) • (x * y) := by
    calc ∑ a, ∑ b, star (F b a) • (x * (m a c * m b d) * y)
        = x * (∑ a, ∑ b, star (F b a) • (m a c * m b d)) * y := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      _ = star (F d c) • (x * y) := by
          rw [hm, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
  simp only [h2, h3, smul_smul]
  simp only [← Finset.sum_smul, mul_comm _ (star _)]
  rw [hv i j hij J, zero_smul]

end Letters

/-- The matrix of the isometry onto the space of the `k`-th irreducible corepresentation. -/
def irreducibleFrame (F : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    Matrix (Fin k → Fin n) (Fin (irreducibleDim F k)) ℂ :=
  Matrix.of fun a p => irreducibleEmbedding F k (EuclideanSpace.single p 1) a

theorem conjTranspose_mul_irreducibleFrame (F : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (irreducibleFrame F k)ᴴ * irreducibleFrame F k = 1 := by
  ext p q
  have h := (irreducibleEmbedding F k).inner_map_map (EuclideanSpace.single p 1)
    (EuclideanSpace.single q 1)
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
  simpa [Matrix.mul_apply, irreducibleFrame, Matrix.one_apply, mul_comm] using h

theorem irreducibleFrame_mulVec (F : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    (x : EuclideanSpace ℂ (Fin (irreducibleDim F k))) :
    irreducibleFrame F k *ᵥ x = irreducibleEmbedding F k x := by
  funext a
  conv_rhs => rw [← (EuclideanSpace.basisFun _ ℂ).sum_repr x, map_sum]
  simp [Matrix.mulVec, dotProduct, irreducibleFrame, mul_comm]

/-- A family of vectors that satisfies the equations of the irreducible subspace is fixed by the
projection onto this subspace. -/
theorem sum_irreducibleFrame_smul {A : Type*} [AddCommGroup A] [Module ℂ A]
    {F : Matrix (Fin n) (Fin n) ℂ} {k : ℕ} (η : (Fin k → Fin n) → A)
    (h : ∀ i j : Fin k, (i : ℕ) + 1 = j → ∀ w : Fin k → Fin n,
      ∑ a, ∑ b, star (F b a) • η (update (update w i a) j b) = 0) (I : Fin k → Fin n) :
    ∑ J, (irreducibleFrame F k * (irreducibleFrame F k)ᴴ) I J • η J = η I := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  have hv : WithLp.toLp 2 (fun J => φ (η J)) ∈ irreducibleSubspace F k := by
    intro i j hij w
    have := congrArg φ (h i j hij w)
    simpa [map_sum] using this
  rw [← range_irreducibleEmbedding] at hv
  obtain ⟨x, hx⟩ := hv
  have hx' : irreducibleFrame F k *ᵥ x = fun J => φ (η J) := by
    rw [irreducibleFrame_mulVec]
    exact congrArg WithLp.ofLp hx
  have h1 : (irreducibleFrame F k * (irreducibleFrame F k)ᴴ) *ᵥ (fun J => φ (η J)) =
      fun J => φ (η J) := by
    rw [← hx', Matrix.mulVec_mulVec, Matrix.mul_assoc, conjTranspose_mul_irreducibleFrame,
      Matrix.mul_one]
  rw [map_sub, map_sum, sub_eq_zero, ← congrFun h1 I]
  simp [Matrix.mulVec, dotProduct]

/-- The columns of the isometry lie in the irreducible subspace. -/
theorem irreducibleFrame_mem (F : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (p : Fin (irreducibleDim F k)) :
    WithLp.toLp 2 (fun a => irreducibleFrame F k a p) ∈ irreducibleSubspace F k := by
  rw [← range_irreducibleEmbedding]
  exact ⟨EuclideanSpace.single p 1, rfl⟩

/-- The projection onto the irreducible subspace commutes with the tensor power. -/
theorem mul_conjTranspose_mem_intertwiners {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (F : GL (Fin n) ℂ) {u : Matrix (Fin n) (Fin n) A}
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    (hF : u * FreeOrthogonal.scalar F A = FreeOrthogonal.scalar F A * u.map star) (k : ℕ) :
    irreducibleFrame (F : Matrix (Fin n) (Fin n) ℂ) k * (irreducibleFrame F k)ᴴ ∈
      FreeOrth.intertwiners (FreeOrth.wordPow u k) (FreeOrth.wordPow u k) := by
  set V := irreducibleFrame (F : Matrix (Fin n) (Fin n) ℂ) k
  set w := FreeOrth.wordPow u k
  have e (x : Matrix (Fin k → Fin n) (Fin k → Fin n) A) (I : Fin k → Fin n)
      (p : Fin (irreducibleDim (F : Matrix (Fin n) (Fin n) ℂ) k)) :
      (x * FreeOrth.scalarMat A V) I p = ∑ J, V J p • x I J := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun J _ => by
      rw [FreeOrth.scalarMat_apply, ← Algebra.commutes, ← Algebra.smul_def]
  have key (x : Matrix (Fin k → Fin n) (Fin k → Fin n) A)
      (hx : ∀ p, ∀ i j : Fin k, (i : ℕ) + 1 = j → ∀ w : Fin k → Fin n,
        ∑ a, ∑ b, star (F b a : ℂ) • ∑ J, V J p • x (update (update w i a) j b) J = 0) :
      FreeOrth.scalarMat A (V * Vᴴ) * (x * FreeOrth.scalarMat A V) =
        x * FreeOrth.scalarMat A V := by
    ext I p
    rw [e, ← sum_irreducibleFrame_smul (fun I => ∑ J, V J p • x I J) (hx p) I, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun J _ => by
      rw [FreeOrth.scalarMat_apply, ← Algebra.smul_def, e]
  have h1 := key w fun p i j hij v =>
    sum_contraction (sum_star_smul_mul F hu hF) (irreducibleFrame_mem _ k p) hij v
  have h2 := key wᴴ fun p i j hij v => by
    have hm (c d : Fin n) : ∑ a, ∑ b, star (F b a : ℂ) •
        ((Matrix.of fun a c => MulOpposite.op (star (u c a))) a c *
          (Matrix.of fun a c => MulOpposite.op (star (u c a))) b d) =
        algebraMap ℂ Aᵐᵒᵖ (star (F d c : ℂ)) := by
      have h := congrArg (fun x => MulOpposite.op (star x)) (sum_smul_mul F hu hF c d)
      simp only [star_sum, star_smul, star_mul, ← algebraMap_star_comm] at h
      simpa [Finset.op_sum, MulOpposite.algebraMap_apply] using h
    have h := congrArg MulOpposite.unop
      (sum_contraction hm (irreducibleFrame_mem _ k p) hij v)
    have hw (I J : Fin k → Fin n) : wᴴ I J = MulOpposite.unop (List.ofFn fun l =>
        (Matrix.of fun a c => MulOpposite.op (star (u c a))) (I l) (J l)).prod := by
      have h := map_list_prod (starMulEquiv (R := A)) (List.ofFn fun l => u (J l) (I l))
      rw [List.map_ofFn] at h
      exact congrArg MulOpposite.unop h
    simp only [hw]
    simpa [Finset.unop_sum] using h
  set P := FreeOrth.scalarMat A (V * Vᴴ) with hP
  have hS : FreeOrth.scalarMat A V * FreeOrth.scalarMat A Vᴴ = P :=
    (FreeOrth.scalarMat_mul _ _).symm
  have hPP : Pᴴ = P := by
    rw [hP, ← FreeOrth.scalarMat_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have h3 : P * w * P = w * P := by
    have h := congrArg (· * FreeOrth.scalarMat A Vᴴ) h1
    simpa only [Matrix.mul_assoc, hS] using h
  have h4 : P * w * P = P * w := by
    have h := congrArg (fun x => (x * FreeOrth.scalarMat A Vᴴ)ᴴ) h2
    simpa only [Matrix.mul_assoc, hS, conjTranspose_mul, conjTranspose_conjTranspose, hPP] using h
  exact h4.symm.trans h3

/-- The entries of the compression of a tensor power. -/
theorem compress_wordPow {A : Type*} [Ring A] [Algebra ℂ A] {k m : ℕ}
    (V : Matrix (Fin k → Fin n) (Fin m) ℂ) (u : Matrix (Fin n) (Fin n) A) :
    FreeOrth.compress V (FreeOrth.wordPow u k) = Matrix.of fun p q => ∑ a, ∑ b,
      (star (V a p) * V b q) • (List.ofFn fun l => u (a l) (b l)).prod := by
  ext p q
  rw [FreeOrth.compress, Matrix.mul_apply, Matrix.of_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FreeOrth.scalarMat_apply, FreeOrth.scalarMat_apply, ← Algebra.commutes, ← mul_assoc,
    ← map_mul, ← Algebra.smul_def, mul_comm]
  rfl

end Published.FreeOrthogonal
