import Canon.Lemmas.FurtherNotions.NilpotentSlice.JacobsonMorozov
import Canon.Lemmas.FurtherProofs.SeidelSmith.DoubleLocus
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularValues
import Canon.Lemmas.Symplectic.NilpotentSlice.Charpoly
import Canon.Lemmas.Symplectic.NilpotentSlice.Homogeneity
import Canon.Lemmas.Symplectic.NilpotentSlice.Kernel
import Canon.Lemmas.Symplectic.NilpotentSlice.Regular
import Canon.SymplecticKhovanov.Slice
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests of the slice

For one block the slice is `sl₂`, with the adjoint quotient `a ↦ det a = -a² - b c` and the
singular point at the origin.  In general it is a homogeneous slice at the nilpotent matrix with
two equal Jordan blocks, isomorphic to the Jacobson–Morozov slice; its eigenspaces have dimension
at most two, and its part with two-dimensional kernel is the slice of one block less.  The fibres
over distinct eigenvalues are regular, with volume forms that give the volume form of the slice.
-/

noncomputable section

namespace SymplecticKhovanov.SliceSanity

open Polynomial Matrix SymplecticKhovanov Symplectic.NilpotentSlice FurtherNotions.NilpotentSlice

variable {n : ℕ}

/-- The traceless matrix with the entries `a`, `b`, `c` as a point of the slice for one block. -/
def point (a b c : ℂ) : Slice 1 :=
  ⟨WithLp.toLp 2 fun p => if p.2 = (0, 0) then a else if p.2 = (0, 1) then b
    else if p.2 = (1, 0) then c else -a, fun i _ => by simp⟩

theorem exists_point (y : Slice 1) : ∃ a b c, y = point a b c := by
  refine ⟨y.1 (0, 0, 0), y.1 (0, 0, 1), y.1 (0, 1, 0), ?_⟩
  refine Subtype.ext (PiLp.ext fun p => ?_)
  obtain ⟨i, s, t⟩ := p
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h := y.2 0 rfl
  fin_cases s <;> fin_cases t <;> simp [point]
  linear_combination h

theorem sliceMatrix_point (a b c : ℂ) :
    sliceMatrix (point a b c) (0, 0) (0, 0) = a ∧ sliceMatrix (point a b c) (0, 0) (0, 1) = b ∧
      sliceMatrix (point a b c) (0, 1) (0, 0) = c ∧
      sliceMatrix (point a b c) (0, 1) (0, 1) = -a := by
  simp [sliceMatrix, point]

/-- For one block the quotient is the determinant. -/
theorem charpoly_point (a b c : ℂ) :
    (sliceMatrix (point a b c)).charpoly = X ^ 2 + C (-a ^ 2 - b * c) := by
  rw [← Matrix.charpoly_reindex (Equiv.uniqueProd (Fin 2) (Fin 1)), Matrix.charpoly_fin_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [sliceMatrix, point]
  ring

theorem adjointQuotient_point (a b c : ℂ) :
    adjointQuotient 1 (point a b c) 0 = -a ^ 2 - b * c := by
  simp [adjointQuotient, slAdjointQuotient, charpoly_point, coeff_zero_eq_eval_zero]

theorem adjointQuotient_det (y : Slice 1) : adjointQuotient 1 y 0 = (sliceMatrix y).det := by
  rw [Matrix.det_eq_sign_charpoly_coeff]
  simp [adjointQuotient, slAdjointQuotient]

/-- For `sl₂` the adjoint quotient is the determinant. -/
theorem slAdjointQuotient_two (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    slAdjointQuotient A = fun _ => A.val.det := by
  funext k
  have hk : k.val = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_eq k.2 (by simp))
  rw [slAdjointQuotient, hk, Matrix.det_eq_sign_charpoly_coeff]
  simp

/-- The adjoint quotient determines the characteristic polynomial, so the eigenvalues with their
multiplicities, and nothing more. -/
theorem slAdjointQuotient_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : LieAlgebra.SpecialLinear.sl ι ℂ) :
    slAdjointQuotient A = slAdjointQuotient B ↔ A.val.charpoly = B.val.charpoly := by
  refine ⟨fun h => ?_, fun h => funext fun k => by rw [slAdjointQuotient, slAdjointQuotient, h]⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Matrix.charpoly, Matrix.det_isEmpty]
  refine Polynomial.ext fun k => ?_
  rcases lt_trichotomy k (Fintype.card ι - 1) with hk | rfl | hk
  · exact congrFun h ⟨k, hk⟩
  · have hA : A.val.trace = 0 := A.2
    have hB : B.val.trace = 0 := B.2
    rw [Matrix.trace_eq_neg_charpoly_coeff, neg_eq_zero] at hA hB
    rw [hA, hB]
  · rcases Nat.lt_or_ge (Fintype.card ι) k with hk' | hk'
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt] <;>
        rwa [Matrix.charpoly_natDegree_eq_dim]
    · obtain rfl : k = Fintype.card ι := by omega
      have h1 : ∀ M : Matrix ι ι ℂ, M.charpoly.coeff (Fintype.card ι) = 1 := fun M => by
        rw [← M.charpoly_natDegree_eq_dim, coeff_natDegree, M.charpoly_monic.leadingCoeff]
      rw [h1, h1]

/-- On the slice at a single Jordan block the adjoint quotient is the identity: its coordinates are
the entries of the first column, from the bottom and with the sign changed. -/
theorem slAdjointQuotient_jordan (c : Fin n → ℂ) (A : LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℂ)
    (h0 : A.1 0 0 = 0) (h1 : ∀ k : Fin n, A.1 k.rev.succ 0 = -c k)
    (h2 : ∀ i j : Fin (n + 1), j ≠ 0 → A.1 i j = if i.val + 1 = j then 1 else 0) :
    slAdjointQuotient A = c ∘ Fin.cast (by simp) := by
  let e := Equiv.prodUnique (Fin (n + 1)) (Fin 1)
  have h := charpoly_eq_det_matrixPolynomial (A.1.reindex e.symm e.symm) fun i j a b hj => by
    simpa [e, Subsingleton.elim a b] using h2 i j (Fin.val_ne_zero_iff.1 hj)
  rw [Matrix.charpoly_reindex, Matrix.det_unique] at h
  funext k
  have hk : (k : ℕ) < n := by simpa using k.2
  have hsum : (∑ i : Fin n, if (k : ℕ) = n - (i + 1) then A.1 i.succ 0 else 0) = -c ⟨k, hk⟩ := by
    rw [Finset.sum_eq_single (Fin.rev ⟨k, hk⟩), if_pos (by simp; omega), h1]
    · exact fun i _ hi => if_neg fun h => hi (Fin.ext (by simp; omega))
    · simp
  rw [slAdjointQuotient, h]
  simp [Fin.sum_univ_succ, h0, e, hsum, show (k : ℕ) ≠ n + 1 by omega]
  rfl

/-- Over eigenvalues of sum zero the fibre is that of the characteristic polynomial with these
roots. -/
theorem mem_fibre_iff {μ : Fin (2 * n) → ℂ} (h : ∑ k, μ k = 0) (y : Slice n) :
    y ∈ fibre n μ ↔ (sliceMatrix y).charpoly = ∏ k, (X - C (μ k)) := by
  simp [fibre, h]

/-- The fibre over eigenvalues of sum zero is that of the adjoint quotient. -/
theorem mem_fibre_iff_adjointQuotient {μ : Fin (2 * n) → ℂ} (h : ∑ k, μ k = 0) (y : Slice n) :
    y ∈ fibre n μ ↔ ∀ k, adjointQuotient n y k = (∏ j, (X - C (μ j))).coeff k := by
  have hc : Fintype.card (Fin n × Fin 2) = 2 * n := by simp [mul_comm]
  let e : Fin n × Fin 2 ≃ Fin (2 * n) := Fintype.equivFinOfCardEq hc
  let D : LieAlgebra.SpecialLinear.sl (Fin n × Fin 2) ℂ :=
    ⟨Matrix.diagonal (μ ∘ e), (Matrix.trace_diagonal _).trans ((e.sum_comp μ).trans h)⟩
  have hD : D.val.charpoly = ∏ j, (X - C (μ j)) :=
    (Matrix.charpoly_diagonal _).trans (e.prod_comp fun j => X - C (μ j))
  rw [mem_fibre_iff h, ← hD]
  exact (slAdjointQuotient_eq_iff ⟨_, sliceMatrix_mem_sl y⟩ D).symm.trans
    (funext_iff.trans (finCongr (by rw [hc])).forall_congr_right.symm)

theorem mem_fibre_one (a b c t : ℂ) :
    point a b c ∈ fibre 1 ![t, -t] ↔ a ^ 2 + b * c = t ^ 2 := by
  have h : (∏ k : Fin (2 * 1), (X - C ((![t, -t] : Fin 2 → ℂ) k))) = X ^ 2 + C (-t ^ 2) := by
    rw [Fin.prod_univ_two]; simp; ring
  rw [mem_fibre_iff (by simp), charpoly_point, h, add_right_inj, C_inj]
  constructor <;> intro e <;> linear_combination -e

/-- A fibre only depends on the normalised configuration: translations do not change it. -/
theorem fibre_translate (μ : Fin (2 * (n + 1)) → ℂ) (t : ℂ) :
    fibre (n + 1) (fun k => μ k + t) = fibre (n + 1) μ := by
  have h : (2 * ((n + 1 : ℕ) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
  refine Set.ext fun y => iff_of_eq (congrArg (fun p => (sliceMatrix y).charpoly = p)
    (Finset.prod_congr rfl fun k _ => ?_))
  congr 2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_div, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ h]
  ring

/-- The configuration `2, 0` has the fibre of `1, -1`, the quadric `a² + b c = 1`. -/
theorem mem_fibre_two_zero (a b c : ℂ) :
    point a b c ∈ fibre 1 ![2, 0] ↔ a ^ 2 + b * c = 1 := by
  have h := fibre_translate (n := 0) (![1, -1] : Fin 2 → ℂ) 1
  rw [show (fun k : Fin (2 * (0 + 1)) => (![1, -1] : Fin 2 → ℂ) k + 1) = ![2, 0] by
    funext k; fin_cases k <;> norm_num] at h
  rw [h, mem_fibre_one, one_pow]

/-- The slice lies in the Lie algebra of the matrices of trace zero. -/
theorem trace_sliceMatrix (y : Slice n) : (sliceMatrix y).trace = 0 :=
  sliceMatrix_mem_sl y

theorem sliceDirection_mem :
    EuclideanSpace.single ((1 : Fin 2), (0 : Fin 2), (0 : Fin 2)) (1 : ℂ) ∈ sliceDirection 2 ∧
      EuclideanSpace.single ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)) (1 : ℂ) ∉ sliceDirection 2 := by
  refine ⟨fun i hi => ?_, fun h => ?_⟩
  · obtain rfl : i = 0 := Fin.ext hi
    simp
  · simpa using h 0 rfl

/-- The identity matrix may stand in every block of a direction but the top one. -/
theorem identity_mem_sliceDirection_iff (i : Fin n) :
    (WithLp.toLp 2 fun p => if p.1 = i ∧ p.2.1 = p.2.2 then 1 else 0 :
      EuclideanSpace ℂ (Fin n × Fin 2 × Fin 2)) ∈ sliceDirection n ↔ i.val ≠ 0 := by
  constructor
  · intro h hi
    have := h i hi
    norm_num at this
  · intro hi j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [hji]

/-- The metric is that of the entries. -/
theorem norm_sq_point (a b c : ℂ) :
    ‖point a b c‖ ^ 2 = 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  rw [Submodule.coe_norm, EuclideanSpace.norm_sq_eq]
  simp [point, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The nilpotent matrix is orthogonal to the direction, whose metric is that of the matrices. -/
theorem sum_norm_sq_sliceMatrix (y : Slice n) :
    ∑ p, ∑ q, ‖sliceMatrix y p q‖ ^ 2 =
      ‖y‖ ^ 2 + ∑ p, ∑ q, ‖sliceMatrix (0 : Slice n) p q‖ ^ 2 := by
  have h (p q : Fin n × Fin 2) : ‖sliceMatrix y p q‖ ^ 2 =
      (if q.1.val = 0 then ‖y.1 (p.1, p.2, q.2)‖ ^ 2 else 0) +
        ‖sliceMatrix (0 : Slice n) p q‖ ^ 2 := by
    by_cases hq : q.1.val = 0 <;> simp [sliceMatrix, hq]
  rcases n with _ | n
  · simp [Subsingleton.elim y 0]
  simp only [h, Finset.sum_add_distrib]
  rw [Submodule.coe_norm, EuclideanSpace.norm_sq_eq]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ]

section Induction

theorem doubleLocus_zero : doubleLocus 0 0 ![] = ({0} : Set (Slice 1)) := by
  have hp : (0 : Slice 1) = point 0 0 0 := by
    refine Subtype.ext (PiLp.ext fun p => ?_)
    simp [point]
  rw [hp]
  refine Set.ext fun y => ⟨fun ⟨hy, hk⟩ => ?_, ?_⟩
  · obtain ⟨a, b, c, rfl⟩ := exists_point y
    have hker : LinearMap.ker (Matrix.toLin'
        ((0 : ℂ) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) -
          sliceMatrix (point a b c))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (le_trans (by simp) hk))
    have h0 := (LinearMap.ker_eq_top.1 hker)
    have hz : sliceMatrix (point a b c) = 0 := by
      have := congrArg LinearMap.toMatrix' h0
      simpa using this
    obtain ⟨h1, h2, h3, -⟩ := sliceMatrix_point a b c
    rw [hz] at h1 h2 h3
    simp [← h1, ← h2, ← h3]
  · rintro rfl
    have hz : sliceMatrix (point 0 0 0) = 0 := by
      ext ⟨i, s⟩ ⟨j, t⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      fin_cases s <;> fin_cases t <;> simp [sliceMatrix, point]
    refine ⟨?_, ?_⟩
    · rw [charpoly_point]; simp
    · rw [hz, zero_smul, sub_zero, map_zero, LinearMap.ker_zero, finrank_top]
      simp

/-- A nilpotent matrix of rank one has a double eigenvalue but a line as its kernel. -/
theorem nilpotent_notMem_doubleLocus :
    (sliceMatrix (point 0 1 0)).charpoly = X ^ 2 ∧ point 0 1 0 ∉ doubleLocus 0 0 ![] := by
  refine ⟨by rw [charpoly_point]; simp, fun h => ?_⟩
  rw [doubleLocus_zero, Set.mem_singleton_iff] at h
  have := congrArg (fun y : Slice 1 => y.1 (0, 0, 1)) h
  simp [point] at this

theorem doubleLocus_trace : doubleLocus 0 1 ![] = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun y ⟨hy, _⟩ => ?_
  obtain ⟨a, b, c, rfl⟩ := exists_point y
  rw [charpoly_point] at hy
  have h := congrArg (fun p : ℂ[X] => p.coeff 1) hy
  simp [sq, sub_mul, mul_sub, coeff_X, coeff_one] at h
  norm_num at h

theorem companion (y : Slice n) : ∀ (i j : Fin n) (a b : Fin 2), (j : ℕ) ≠ 0 →
    sliceMatrix y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0 :=
  fun i j a b hj => by simp [sliceMatrix, hj]

/-- The image of a point keeps it as the corner formed by the first blocks. -/
theorem submatrix_extendByZero (y : Slice (n + 1)) :
    (sliceMatrix (extendByZero (n + 1) y)).submatrix
      (fun p : Fin (n + 1) × Fin 2 => (p.1.castSucc, p.2)) (fun p => (p.1.castSucc, p.2)) =
        sliceMatrix y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [sliceMatrix, extendByZero, Fin.is_le]

/-- The slice of one block less is embedded with its metric into the matrices with
two-dimensional kernel, two zero eigenvalues being added. -/
theorem extendByZero_mem (y : Slice (n + 1)) (others : Fin (2 * (n + 1)) → ℂ)
    (hs : ∑ k, others k = 0) (hy : y ∈ fibre (n + 1) others) :
    extendByZero (n + 1) y ∈ doubleLocus (n + 1) 0 others := by
  have hlast := sliceMatrix_extendByZero_last (n + 1) y
  have hsub := submatrix_extendByZero y
  refine ⟨?_, ?_⟩
  · rw [charpoly_eq_X_pow_mul_of_last_eq_zero _ (companion _) hlast, hsub,
      (mem_fibre_iff hs y).1 hy]
    simp
  · rw [zero_smul, zero_sub, map_neg, LinearMap.ker_neg]
    obtain ⟨e, -⟩ := exists_kernel_equiv (sliceMatrix (extendByZero (n + 1) y)) (companion _)
    have hA : (Matrix.of fun a b => sliceMatrix (extendByZero (n + 1) y)
        (Fin.last (n + 1), a) (0, b)) = (0 : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.ext hlast
    have h := e.finrank_eq
    rw [hA] at h
    rw [Matrix.toLin'_apply']
    rw [h, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top]
    simp

theorem norm_extendByZero (y : Slice n) : ‖extendByZero n y‖ = ‖y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [Submodule.coe_norm, Submodule.coe_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp [extendByZero]

theorem extendByZero_injective : Function.Injective (extendByZero n) := by
  intro y z h
  refine Subtype.ext (PiLp.ext fun p => ?_)
  have := congrArg (fun w : Slice (n + 1) => w.1 (p.1.castSucc, p.2.1, p.2.2)) h
  simpa [extendByZero] using this

/-- An eigenvector is determined by its first two entries. -/
theorem eigenvector_eq_zero (y : Slice (n + 1)) (μ : ℂ) (v : Fin (n + 1) × Fin 2 → ℂ)
    (hv : sliceMatrix y *ᵥ v = μ • v) (h0 : ∀ a, v (0, a) = 0) : v = 0 :=
  eq_zero_of_eigenvector_of_head_eq_zero _ (companion y) μ v hv h0

/-- No eigenspace has dimension more than two. -/
theorem finrank_eigenspace_le (y : Slice (n + 1)) (μ : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (sliceMatrix y)) μ) ≤ 2 := by
  let f : Module.End.eigenspace (Matrix.toLin' (sliceMatrix y)) μ →ₗ[ℂ] (Fin 2 → ℂ) :=
    (LinearMap.funLeft ℂ ℂ fun a : Fin 2 => ((0 : Fin (n + 1)), a)).comp (Submodule.subtype _)
  refine le_trans (LinearMap.finrank_le_finrank_of_injective (f := f) ?_) (by simp)
  refine (injective_iff_map_eq_zero f).2 fun v hv => Subtype.ext ?_
  exact eigenvector_eq_zero y μ v.1 (Module.End.mem_eigenspace_iff.1 v.2) fun a => congrFun hv a

/-- The embedded slice of one block less consists exactly of the matrices with two-dimensional
kernel, those whose last block of the first column vanishes. -/
theorem range_extendByZero (n : ℕ) : Set.range (extendByZero n) =
    {y : Slice (n + 1) | Module.finrank ℂ (LinearMap.ker (sliceMatrix y).mulVecLin) = 2} := by
  ext y
  obtain ⟨e, -⟩ := exists_kernel_equiv (sliceMatrix y) (companion y)
  rw [Set.mem_ofPred_eq, e.finrank_eq]
  constructor
  · rintro ⟨x, rfl⟩
    rw [show (Matrix.of fun a b => sliceMatrix (extendByZero n x) (Fin.last n, a) (0, b)) =
      (0 : Matrix (Fin 2) (Fin 2) ℂ) from Matrix.ext (sliceMatrix_extendByZero_last n x)]
    rw [Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top]
    simp
  · intro h
    have htop := Submodule.eq_top_of_finrank_eq (h.trans (by simp :
      2 = Module.finrank ℂ (Fin 2 → ℂ)))
    have hA : ∀ a b, y.1 (Fin.last n, a, b) = 0 := fun a b => by
      have := congrFun (LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top :
        (Pi.single b 1 : Fin 2 → ℂ) ∈ LinearMap.ker _)) a
      simpa [sliceMatrix] using this
    refine ⟨⟨WithLp.toLp 2 fun p => y.1 (p.1.castSucc, p.2.1, p.2.2),
      fun i hi => y.2 i.castSucc hi⟩, Subtype.ext (PiLp.ext fun p => ?_)⟩
    obtain ⟨i, a, b⟩ := p
    induction i using Fin.lastCases with
    | last => simpa [extendByZero] using (hA a b).symm
    | cast i => simp [extendByZero]

/-- The matrices with the double eigenvalue `0`, two-dimensional kernel and the further eigenvalues
`others` are identified with the fibre over `others` of the slice of one block less. -/
theorem image_extendByZero_fibre {others : Fin (2 * n) → ℂ} (hs : ∑ k, others k = 0) :
    extendByZero n '' fibre n others = doubleLocus n 0 others := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases n with _ | n
    · rw [show others = ![] from funext fun k => Fin.elim0 k, doubleLocus_zero]
      exact Subtype.ext (PiLp.ext fun p => by simp [extendByZero])
    · exact extendByZero_mem z others hs hz
  · rintro ⟨hy, hk⟩
    rw [zero_smul, zero_sub, map_neg, LinearMap.ker_neg, Matrix.toLin'_apply'] at hk
    have h2 := finrank_eigenspace_le y 0
    rw [Module.End.eigenspace_zero, Matrix.toLin'_apply'] at h2
    obtain ⟨z, rfl⟩ := (range_extendByZero n).symm.subset (le_antisymm h2 hk)
    refine ⟨z, ?_, rfl⟩
    rcases n with _ | n
    · simp [fibre, Matrix.charpoly, Matrix.det_isEmpty]
    · rw [charpoly_eq_X_pow_mul_of_last_eq_zero _ (companion _)
        (sliceMatrix_extendByZero_last (n + 1) z), submatrix_extendByZero] at hy
      refine (mem_fibre_iff hs z).2 (mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) ?_)
      simpa using hy

open FurtherProofs.SeidelSmith in
/-- The double eigenvalue need not be `0`: with the blocks `diag (1, -1)` and `diag (0, 2)` in the
first column the eigenvalue `1` has a plane of eigenvectors. -/
theorem doubleLocus_one_nonempty : (doubleLocus 1 1 ![0, -2]).Nonempty := by
  let y : Slice 2 := ⟨WithLp.toLp 2 fun p => if p = (0, 0, 0) then 1 else if p = (0, 1, 1) then -1
    else if p = (1, 1, 1) then 2 else 0, fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      simp⟩
  have h2 : (C 2 : ℂ[X]) = 2 := map_ofNat C 2
  have h : blockPolynomial y = !![X ^ 2 - X, 0; 0, X ^ 2 + X - 2] := by
    ext1 a b
    fin_cases a <;> fin_cases b <;>
      simp [blockPolynomial, tail, y, Fin.sum_univ_two, monomial_one_one_eq_X, h2]
    ring
  refine ⟨y, ?_, (two_le_finrank_ker_iff _ _).2 fun a b => ?_⟩
  · rw [FurtherProofs.SeidelSmith.charpoly_sliceMatrix, h, Matrix.det_fin_two_of]
    simp [Fin.prod_univ_two, h2]
    ring
  · rw [h]
    fin_cases a <;> fin_cases b <;> norm_num

open FurtherProofs.SeidelSmith in
/-- For every double eigenvalue `d` the locus consists of the critical points of the adjoint quotient
in the fibre where the two eigenvalues have come together. -/
theorem doubleLocus_eq_critical {d : ℂ} {others : Fin (2 * n) → ℂ} (hs : 2 * d + ∑ k, others k = 0)
    (ho : Function.Injective others) :
    doubleLocus n d others = {y : Slice (n + 1) |
      y ∈ fibre (n + 1) (Fin.cons d (Fin.cons d others : Fin (2 * n + 1) → ℂ)) ∧
        ¬ Function.Surjective (fderiv ℂ (adjointQuotient (n + 1)) y)} := by
  ext y
  have hsum : ∑ k, (Fin.cons d (Fin.cons d others : Fin (2 * n + 1) → ℂ) :
      Fin (2 * (n + 1)) → ℂ) k = 0 := by
    refine (Fin.sum_univ_succ (n := 2 * n + 1) _).trans ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    linear_combination hs
  have hfib : y ∈ fibre (n + 1) (Fin.cons d (Fin.cons d others : Fin (2 * n + 1) → ℂ)) ↔
      (sliceMatrix y).charpoly = (X - C d) ^ 2 * ∏ k, (X - C (others k)) := by
    rw [SliceSanity.mem_fibre_iff hsum]
    refine Eq.congr_right ((Fin.prod_univ_succ (n := 2 * n + 1) fun k => X - C
      ((Fin.cons d (Fin.cons d others : Fin (2 * n + 1) → ℂ) : Fin (2 * (n + 1)) → ℂ) k)).trans ?_)
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  rw [Set.mem_ofPred_eq, hfib, surjective_fderiv_adjointQuotient_iff (Nat.le_add_left 1 n)]
  refine and_congr_right fun hy => (two_le_finrank_ker_iff y d).trans ⟨fun h h' => ?_, fun h => ?_⟩
  · obtain ⟨a, b, hab⟩ := h' d
    exact hab (h a b)
  · push Not at h
    obtain ⟨z, hz⟩ := h
    suffices z = d from this ▸ hz
    by_contra hzd
    have h1 : ∀ a b, X - C z ∣ blockPolynomial y a b := fun a b => dvd_iff_isRoot.2 (hz a b)
    have h2 : (X - C z) * (X - C z) ∣ (sliceMatrix y).charpoly := by
      rw [FurtherProofs.SeidelSmith.charpoly_sliceMatrix, Matrix.det_fin_two]
      exact dvd_sub (mul_dvd_mul (h1 _ _) (h1 _ _)) (mul_dvd_mul (h1 _ _) (h1 _ _))
    rw [hy, ← sq] at h2
    have h3 := (IsCoprime.pow (pairwise_coprime_X_sub_C Function.injective_id hzd :
      IsCoprime (X - C z) (X - C d))).dvd_of_dvd_mul_left h2
    rw [sq] at h3
    exact not_isUnit_X_sub_C z ((separable_prod_X_sub_C_iff.2 ho).squarefree _ h3)

end Induction

section JacobsonMorozov

/-- The lowering matrix `n⁻` of the standard `sl₂`-triple, with the blocks `i (n - i)` just below
the diagonal. -/
def lowering (n : ℕ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if q.1.val + 1 = p.1.val ∧ q.2 = p.2 then (p.1.val : ℂ) * (n - p.1.val) else 0

private theorem sliceMatrix_zero (n : ℕ) : sliceMatrix (0 : Slice n) = shift n (Fin 2) := by
  ext p q
  simp [sliceMatrix, shift_apply]

/-- The nilpotent matrix of the slice and the lowering matrix belong to an `sl₂`-triple. -/
theorem exists_triple (hn : 2 ≤ n) : ∃ h : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ, h ≠ 0 ∧
    sliceMatrix (0 : Slice n) * lowering n - lowering n * sliceMatrix (0 : Slice n) = h ∧
      h * sliceMatrix (0 : Slice n) - sliceMatrix (0 : Slice n) * h =
        2 • sliceMatrix (0 : Slice n) ∧
          h * lowering n - lowering n * h = -(2 • lowering n) := by
  let _ := LieRing.ofAssociativeRing (A := Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
  have h := isSl2Triple (β := Fin 2) hn
  rw [sliceMatrix_zero]
  exact ⟨_, h.h_ne_zero, h.lie_e_f, h.lie_h_e_nsmul, h.lie_h_f_nsmul⟩

theorem mul_lowering_eq_zero_iff (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    M * lowering n = 0 ↔ M ∈ firstColumn n (Fin 2) := by
  refine ⟨fun h p ⟨j, b⟩ hj => ?_, fun h => Matrix.ext fun p q => ?_⟩
  · obtain ⟨i, hi⟩ := j
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    have h1 := mul_lowering_apply M p ⟨i, by omega⟩ b hi
    rw [show M * FurtherNotions.NilpotentSlice.lowering n (Fin 2) = 0 from h, Matrix.zero_apply] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (coefficient_ne_zero hi)
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [lowering, Matrix.of_apply]
    split
    next h1 => rw [h p r (by omega), zero_mul]
    next => rw [mul_zero]

/-- The slice is `n⁺ + ker (z ↦ z n⁻)` within the matrices of trace zero. -/
theorem range_sliceMatrix (n : ℕ) : Set.range (sliceMatrix (n := n)) =
    {M | M.trace = 0 ∧ (M - sliceMatrix (0 : Slice n)) * lowering n = 0} := by
  ext M
  rw [Set.mem_ofPred_eq, mul_lowering_eq_zero_iff, sliceMatrix_zero]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨sliceMatrix_mem_sl y, fun p q h => ?_⟩
    simp [sliceMatrix, shift_apply, h]
  · rintro ⟨ht, hM⟩
    have hM' : ∀ p q : Fin n × Fin 2, q.1.val ≠ 0 → M p q = shift n (Fin 2) p q := fun p q h =>
      sub_eq_zero.1 (hM p q h)
    rcases n with _ | m
    · exact ⟨0, Matrix.ext fun p => p.1.elim0⟩
    refine ⟨⟨WithLp.toLp 2 fun p => M (p.1, p.2.1) (0, p.2.2), fun i hi => ?_⟩, ?_⟩
    · obtain rfl : i = 0 := Fin.ext hi
      rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_two] at ht
      have h0 : ∀ (k : Fin m) a, M (k.succ, a) (k.succ, a) = 0 := fun k a => by
        rw [hM' _ _ (by simp), shift_apply, if_neg (by simp)]
      simp only [Matrix.diag_apply, h0, Finset.sum_const_zero, add_zero] at ht
      simpa using ht
    · ext p ⟨j, b⟩
      by_cases hj : j = 0
      · simp [sliceMatrix, hj]
      · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [sliceMatrix, shift_apply, hj', hM' p (j, b) hj']

/-- The slice is isomorphic to the Jacobson–Morozov slice `n⁺ + ker (z ↦ [n⁻, z])`: by a map that is
polynomial in both directions and moves every matrix within its adjoint orbit. -/
theorem exists_jacobsonMorozov_isomorphism (n : ℕ) :
    ∃ f g : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ,
      (∀ p q, ∃ F G : MvPolynomial ((Fin n × Fin 2) × (Fin n × Fin 2)) ℂ, ∀ M,
        f M p q = F.eval (fun e => M e.1 e.2) ∧ g M p q = G.eval fun e => M e.1 e.2) ∧
      Set.BijOn f (Set.range (sliceMatrix (n := n))) {M | M.trace = 0 ∧
        lowering n * (M - sliceMatrix (0 : Slice n)) =
          (M - sliceMatrix (0 : Slice n)) * lowering n} ∧
      ∀ y : Slice n, g (f (sliceMatrix y)) = sliceMatrix y ∧
        ∃ a : (Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)ˣ,
          f (sliceMatrix y) = a.val * sliceMatrix y * a⁻¹.val := by
  obtain ⟨f, g, hf, hg, h1, h2, h3⟩ := exists_isomorphism_jacobsonMorozov n (Fin 2)
  have hr := range_sliceMatrix n
  simp only [mul_lowering_eq_zero_iff, sliceMatrix_zero] at hr
  have hy : ∀ y : Slice n, sliceMatrix y - shift n (Fin 2) ∈ firstColumn n (Fin 2) := fun y =>
    (hr.subset ⟨y, rfl⟩).2
  refine ⟨f, g, fun p q => ?_, ?_, fun y => ⟨h2.1 (hy y), (h3 _ (hy y)).2.1⟩⟩
  · obtain ⟨F, hF⟩ := hf p q
    obtain ⟨G, hG⟩ := hg p q
    exact ⟨F, G, fun M => ⟨hF M, hG M⟩⟩
  · rw [hr, sliceMatrix_zero]
    exact ⟨fun M hM => ⟨(h3 M hM.2).1.trans hM.1, h1.mapsTo hM.2⟩,
      h1.injOn.mono fun M hM => hM.2, fun M hM => (h1.surjOn hM.2).imp fun M' h =>
        ⟨⟨by rw [← (h3 M' h.1).1, h.2, hM.1], h.1⟩, h.2⟩⟩

/-- The nilpotent matrix has two Jordan blocks of size `n`. -/
theorem finrank_ker_pow {k : ℕ} (hk : k ≤ n) :
    Module.finrank ℂ (LinearMap.ker (sliceMatrix (0 : Slice n) ^ k).mulVecLin) = 2 * k := by
  have h0 : ∀ (v : Fin n × Fin 2 → ℂ) (i : Fin n) (a : Fin 2),
      (sliceMatrix (0 : Slice n) *ᵥ v) (i, a) =
        if h : i.val + 1 < n then v (⟨i.val + 1, h⟩, a) else 0 := by
    intro v i a
    rw [Matrix.mulVec, dotProduct]
    split
    next h =>
      rw [Finset.sum_eq_single (⟨i.val + 1, h⟩, a)] <;>
        simp +contextual [sliceMatrix, Fin.ext_iff, eq_comm]
    next h =>
      refine Finset.sum_eq_zero fun q _ => ?_
      have := q.1.isLt
      simp [sliceMatrix, show i.val + 1 ≠ q.1.val by omega]
  have h1 : ∀ (k : ℕ) (v : Fin n × Fin 2 → ℂ) (i : Fin n) (a : Fin 2),
      (sliceMatrix (0 : Slice n) ^ k *ᵥ v) (i, a) =
        if h : i.val + k < n then v (⟨i.val + k, h⟩, a) else 0 := by
    intro k
    induction k with
    | zero => intro v i a; simp
    | succ k ih =>
      intro v i a
      rw [pow_succ, ← Matrix.mulVec_mulVec, ih]
      simp only [h0, add_assoc]
      by_cases h : i.val + (k + 1) < n
      · rw [dif_pos (by omega), dif_pos h]
      · simp [h]
  have h2 : LinearMap.ker (sliceMatrix (0 : Slice n) ^ k).mulVecLin =
      ⨅ q ∈ {q : Fin n × Fin 2 | k ≤ q.1.val},
        LinearMap.ker (LinearMap.proj q : (Fin n × Fin 2 → ℂ) →ₗ[ℂ] ℂ) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, LinearMap.proj_apply, Matrix.mulVecLin_apply]
    refine ⟨fun h q hq => ?_, fun h => funext fun q => ?_⟩
    · have := congrFun h (⟨q.1.val - k, by omega⟩, q.2)
      have hq' : q.1.val - k + k = q.1.val := Nat.sub_add_cancel hq
      rwa [h1, dif_pos (by simp [hq']), show (⟨q.1.val - k + k, _⟩ : Fin n) = q.1 from
        Fin.ext hq'] at this
    · rw [h1]
      split
      · exact h _ (Nat.le_add_left _ _)
      · rfl
  rw [h2, (LinearMap.iInfKerProjEquiv ℂ (fun _ : Fin n × Fin 2 => ℂ)
    (I := {q | q.1.val < k}) (J := {q | k ≤ q.1.val}) ?_ ?_).finrank_eq]
  · let e : {q : Fin n × Fin 2 | q.1.val < k} ≃ Fin k × Fin 2 :=
      { toFun := fun q => (⟨q.1.1, q.2⟩, q.1.2)
        invFun := fun q => ⟨(q.1.castLE hk, q.2), q.1.2⟩
        left_inv := fun q => rfl
        right_inv := fun q => rfl }
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr e]
    simp [mul_comm]
  · exact Set.disjoint_left.2 fun q (h1 : q.1.val < k) (h2 : k ≤ q.1.val) => absurd h1 (not_lt.2 h2)
  · exact fun q _ => lt_or_ge q.1.val k

end JacobsonMorozov

section Homogeneous

/-- The slice has dimension `4 n - 1`. -/
theorem finrank_slice_general (hn : 1 ≤ n) : Module.finrank ℂ (Slice n) = 4 * n - 1 := by
  rw [finrank_slice]
  omega

/-- Values: the direction of the slice has dimension `3` for one block and `7` for two. -/
theorem finrank_sliceDirection :
    Module.finrank ℂ (sliceDirection 1) = 3 ∧ Module.finrank ℂ (sliceDirection 2) = 7 :=
  ⟨finrank_slice 1, finrank_slice 2⟩

/-- Off the first block column a matrix minus the nilpotent one vanishes. -/
theorem sliceMatrix_sub_zero (v : Slice n) (p q : Fin n × Fin 2) :
    (sliceMatrix v - sliceMatrix (0 : Slice n)) p q =
      if q.1.val = 0 then v.1 (p.1, p.2, q.2) else 0 := by
  simp [sliceMatrix]

/-- The direction of the slice is the kernel of `z ↦ z n⁻` in the matrices of trace zero: its
vectors are the first block columns of these matrices, whose other columns vanish. -/
theorem image_sliceDirection (n : ℕ) :
    (fun v : EuclideanSpace ℂ (Fin n × Fin 2 × Fin 2) => Matrix.of fun p q : Fin n × Fin 2 =>
      if q.1.val = 0 then v (p.1, p.2, q.2) else 0) '' sliceDirection n =
        {z | z.trace = 0 ∧ z * lowering n = 0} := by
  ext z
  have h := Set.ext_iff.1 (range_sliceMatrix n) (z + sliceMatrix (0 : Slice n))
  rw [Set.mem_ofPred_eq, add_sub_cancel_right, Matrix.trace_add, trace_sliceMatrix, add_zero] at h
  rw [Set.mem_ofPred_eq, ← h]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, Matrix.ext fun p q => eq_add_of_sub_eq (sliceMatrix_sub_zero ⟨v, hv⟩ p q)⟩
  · rintro ⟨v, hv⟩
    refine ⟨v.1, v.2, Matrix.ext fun p q => (sliceMatrix_sub_zero v p q).symm.trans ?_⟩
    rw [hv, add_sub_cancel_right]

/-- The slice is transverse to the orbit of the nilpotent matrix: every trace-zero matrix is a
commutator with it plus a direction of the slice. -/
theorem exists_commutator_add_direction
    (z : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (hz : z.trace = 0) :
    ∃ u, ∃ v : Slice n, z = (u * sliceMatrix (0 : Slice n) - sliceMatrix (0 : Slice n) * u) +
      (sliceMatrix v - sliceMatrix (0 : Slice n)) := by
  obtain ⟨u, ht, hu⟩ := exists_traceless_sub_commutator_supported
    (sliceMatrix (0 : Slice n)) (companion _) z hz
  rcases n with _ | m
  · exact ⟨u, 0, Matrix.ext fun p => p.1.elim0⟩
  set r := z - (u * sliceMatrix (0 : Slice (m + 1)) - sliceMatrix (0 : Slice (m + 1)) * u) with hr
  refine ⟨u, ⟨WithLp.toLp 2 fun p => r (p.1, p.2.1) (0, p.2.2), fun i hi => ?_⟩,
    eq_add_of_sub_eq' (Matrix.ext fun p q => ?_)⟩
  · obtain rfl : i = 0 := Fin.ext hi
    rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_two] at ht
    have h0 : ∀ (k : Fin m) a, r (k.succ, a) (k.succ, a) = 0 := fun k a => hu _ _ _ (by simp)
    simp only [Matrix.diag_apply, h0, Finset.sum_const_zero, add_zero] at ht
    simpa using ht
  · rw [sliceMatrix_sub_zero]
    split
    next h =>
      obtain ⟨i, b⟩ := q
      obtain rfl : i = 0 := Fin.ext h
      rfl
    next h => exact hu p q.1 q.2 h

/-- The orbit and the slice meet transversally in the nilpotent matrix only: a direction of the
slice that is a commutator with it is zero. -/
theorem direction_eq_zero_of_commutator (u : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)
    (v : Slice n) (h : u * sliceMatrix (0 : Slice n) - sliceMatrix (0 : Slice n) * u =
      sliceMatrix v - sliceMatrix (0 : Slice n)) : v = 0 := by
  have hN : ∀ (i j : Fin n) a b, sliceMatrix (0 : Slice n) (i, a) (j, b) =
      if (i : ℕ) + 1 = (j : ℕ) ∧ a = b then 1 else 0 := fun i j a b => by simp [sliceMatrix]
  have h0 := commutator_eq_zero_of_supported _ hN u fun p j b hj => by
    rw [h, sliceMatrix_sub_zero, if_neg hj]
  rw [h] at h0
  refine Subtype.ext (PiLp.ext fun p => ?_)
  obtain ⟨i, a, b⟩ := p
  have := congrFun (congrFun h0 (i, a)) (⟨0, i.pos⟩, b)
  rw [sliceMatrix_sub_zero, if_pos rfl] at this
  simpa using this

/-- The action that gives the block in the row `i`, counted from `1`, the weight `i` keeps the
slice and scales the eigenvalues. -/
theorem exists_scale_mem_fibre {r : ℂ} (hr : r ≠ 0) {μ : Fin (2 * n) → ℂ} {y : Slice n}
    (hy : y ∈ fibre n μ) : ∃ y' : Slice n,
      (∀ p, y'.1 p = r ^ (p.1.val + 1) * y.1 p) ∧ y' ∈ fibre n fun k => r * μ k := by
  refine ⟨⟨WithLp.toLp 2 fun p => r ^ (p.1.val + 1) * y.1 p,
    fun i hi => by simp only [hi]; linear_combination r * y.2 i hi⟩, fun p => rfl, ?_⟩
  refine Polynomial.funext fun x => ?_
  have hM : sliceMatrix (⟨WithLp.toLp 2 fun p => r ^ (p.1.val + 1) * y.1 p,
      fun i hi => by simp only [hi]; linear_combination r * y.2 i hi⟩ : Slice n) =
      Matrix.of fun p q : Fin n × Fin 2 =>
        if (q.1 : ℕ) = 0 then r ^ ((p.1 : ℕ) + 1) * sliceMatrix y p q else sliceMatrix y p q := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hj : (j : ℕ) = 0 <;> simp [sliceMatrix, hj]
  have hc : Fintype.card (Fin n × Fin 2) = 2 * n := by simp [mul_comm]
  rw [hM, show x = r * (x / r) by field_simp,
    eval_charpoly_weightedScale _ (companion y) hr,
    show (sliceMatrix y).charpoly = _ from hy, hc, eval_prod, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [← Finset.mul_sum, mul_div_assoc]
  simp only [← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

end Homogeneous

section Volume

/-- An entry of the first block column. -/
def entry (p : Fin n × Fin 2 × Fin 2) : Slice n →L[ℂ] ℂ :=
  (EuclideanSpace.proj p).comp (sliceDirection n).subtypeL

/-- The adjoint quotient is polynomial in the entries. -/
theorem differentiable_adjointQuotient (n : ℕ) : Differentiable ℂ (adjointQuotient n) := by
  refine differentiable_pi.2 fun k y => ?_
  have h : (fun y : Slice n => adjointQuotient n y k) = fun y =>
      MvPolynomial.aeval (fun e : (Fin n × Fin 2) × (Fin n × Fin 2) => sliceMatrix y e.1 e.2)
        ((Matrix.charpoly.univ ℂ (Fin n × Fin 2)).coeff k) := funext fun y =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n × Fin 2) (algebraMap ℂ ℂ)
      (fun e => sliceMatrix y e.1 e.2) k).symm
  rw [h]
  refine (AnalyticAt.aeval_mvPolynomial (fun e => AnalyticAt.add ?_ analyticAt_const)
    _).differentiableAt
  split
  · exact (entry (e.1.1, e.1.2, e.2.2)).analyticAt y
  · exact analyticAt_const

/-- Over distinct eigenvalues the fibre is regular: the differential of the adjoint quotient is onto
at each of its points. -/
theorem surjective_fderiv_adjointQuotient {μ : Fin (2 * n) → ℂ} (hμ : Function.Injective μ)
    {y : Slice n} (hy : y ∈ fibre n μ) :
    Function.Surjective (fderiv ℂ (adjointQuotient n) y) := by
  rcases n with _ | n
  · exact fun z => ⟨0, funext fun k => k.elim0⟩
  intro z
  have hc : Fintype.card (Fin (n + 1) × Fin 2) = 2 * (n + 1) := by simp [mul_comm]
  let e : Fin (n + 1) × Fin 2 ≃ Fin (2 * (n + 1)) := Fintype.equivFinOfCardEq hc
  let π := (degreeLTEquiv ℂ (2 * (n + 1) - 1)).symm z
  have hπ : ∀ m, 2 * (n + 1) - 1 ≤ m → π.1.coeff m = 0 := fun m hm =>
    coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 π.2).trans_le (by exact_mod_cast hm))
  obtain ⟨M, ht, hM, hd⟩ := exists_supported_hasDerivAt_coeff (companion y)
    (μ := fun k => μ (e k) - (∑ j, μ j) / (2 * ↑(n + 1)))
    (fun i j h => e.injective (hμ (by simpa using h)))
    ((show (sliceMatrix y).charpoly = _ from hy).trans
      (e.prod_comp fun k => X - C (μ k - (∑ j, μ j) / (2 * ↑(n + 1)))).symm) π
    ((degree_lt_iff_coeff_zero _ _).2 fun m hm => hπ m (by omega)) (hπ _ (by omega))
  refine ⟨⟨WithLp.toLp 2 fun p => M (p.1, p.2.1) (0, p.2.2), fun i hi => ?_⟩, ?_⟩
  · obtain rfl : i = 0 := Fin.ext hi
    rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_two] at ht
    have h0 : ∀ (k : Fin n) a, M (k.succ, a) (k.succ, a) = 0 := fun k a => hM _ _ _ (by simp)
    simp only [Matrix.diag_apply, h0, Finset.sum_const_zero, add_zero] at ht
    simpa using ht
  · set v : Slice (n + 1) := ⟨WithLp.toLp 2 fun p => M (p.1, p.2.1) (0, p.2.2), _⟩ with hv
    have hs : ∀ s : ℂ, sliceMatrix (y + s • v) = sliceMatrix y + s • M := fun s => by
      ext p ⟨j, b⟩
      by_cases hj : j = 0
      · simp [sliceMatrix, hj, hv]
      · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [sliceMatrix, hj', hM p j b hj']
    funext k
    exact (hasDerivAt_pi.1 ((differentiable_adjointQuotient _ y).hasFDerivAt.hasLineDerivAt v)
      k).unique (((hd k).congr_deriv (congrFun ((degreeLTEquiv ℂ _).apply_symm_apply z)
        k)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
          congrArg (fun A : Matrix _ _ ℂ => A.charpoly.coeff k) (hs s)))

/-- The volume form of the slice is the product of that of the fibre with the standard one of the
base. -/
theorem det_mul_fibreVolume {y : Slice n}
    (hy : Function.Surjective (fderiv ℂ (adjointQuotient n) y)) {v : Fin (2 * n) → Slice n}
    (hv : ∀ i, fderiv ℂ (adjointQuotient n) y (v i) = 0) (w : Fin (2 * n - 1) → Slice n) :
    (Matrix.of fun k => fderiv ℂ (adjointQuotient n) y (w k)).det * fibreVolume n y v =
      (Module.finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)).det (Fin.append v w) := by
  set A := (fderiv ℂ (adjointQuotient n) y).toLinearMap with hA
  set B := Module.finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)
  let E := Pi.basisFun ℂ (Fin (2 * n - 1))
  let w' : Fin (2 * n - 1) → Slice n := fun k => (hy (Pi.single k 1)).choose
  have hw' : ∀ k, A (w' k) = Pi.single k 1 := fun k => (hy (Pi.single k 1)).choose_spec
  let N : (Fin (2 * n - 1) → ℂ) →ₗ[ℂ] Slice n := E.constr ℂ fun k => w k - w' k
  have hN : ∀ k, N (Pi.single k 1) = w k - w' k := fun k => by
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
  have h1 : ⇑(1 + A ∘ₗ N) ∘ E = A ∘ w := funext fun k => by simp [E, hN, hw']
  have h2 : LinearMap.det (1 + N ∘ₗ A) = (Matrix.of fun k => A (w k)).det := by
    have h3 : (Matrix.of fun k => A (w k)).det = E.det (A ∘ w) := by
      rw [Module.Basis.det_apply, ← Matrix.det_transpose]
      rfl
    rw [h3, ← h1, E.det_comp, E.det_self, mul_one, ← LinearMap.det_toMatrix B, map_add,
      LinearMap.toMatrix_one, LinearMap.toMatrix_comp _ E, Matrix.det_one_add_mul_comm,
      ← LinearMap.toMatrix_comp, ← LinearMap.det_toMatrix E, map_add, LinearMap.toMatrix_one]
  rw [fibreVolume, dif_pos hy]
  change _ * B.det (Fin.append v w') = _
  refine (congrArg (· * _) h2.symm).trans ((B.det_comp _ _).symm.trans ?_)
  refine congrArg _ (funext fun i => Fin.addCases (fun i => ?_) (fun k => ?_) i)
  · simp [show A (v i) = 0 from hv i]
  · simp [hw', hN]

/-- Another volume form of the slice multiplies the forms of all fibres by one constant. -/
theorem exists_mul_fibreVolume (b : Module.Basis (Fin (2 * n + (2 * n - 1))) ℂ (Slice n)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y : Slice n, Function.Surjective (fderiv ℂ (adjointQuotient n) y) →
      ∀ v : Fin (2 * n) → Slice n, (∀ i, fderiv ℂ (adjointQuotient n) y (v i) = 0) →
        ∀ w : Fin (2 * n - 1) → Slice n,
          (Matrix.of fun k => fderiv ℂ (adjointQuotient n) y (w k)).det * (c * fibreVolume n y v) =
            b.det (Fin.append v w) := by
  let B := Module.finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)
  refine ⟨b.det B, (b.isUnit_det B).ne_zero, fun y hy v hv w => ?_⟩
  rw [mul_left_comm, det_mul_fibreVolume hy hv w]
  exact (congrArg (fun f => f (Fin.append v w)) (b.det.eq_smul_basis_det B)).symm

/-- On a regular fibre the form is a volume form: of vectors tangent to the fibre it vanishes on the
dependent ones only. -/
theorem fibreVolume_eq_zero_iff {μ : Fin (2 * n) → ℂ} (hμ : Function.Injective μ) {y : Slice n}
    (hy : y ∈ fibre n μ) {v : Fin (2 * n) → Slice n}
    (hv : ∀ i, fderiv ℂ (adjointQuotient n) y (v i) = 0) :
    fibreVolume n y v = 0 ↔ ¬LinearIndependent ℂ v := by
  refine ⟨fun h hli => ?_, (fibreVolume n y).map_linearDependent v⟩
  have hs := surjective_fderiv_adjointQuotient hμ hy
  choose w hw using fun k => hs (Pi.single k 1)
  have h1 := det_mul_fibreVolume hs hv w
  rw [h, mul_zero] at h1
  have h2 : LinearIndependent ℂ (Fin.append v w) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hg
    have h1 : ∀ k, g (Fin.natAdd _ k) = 0 := fun k => by
      have h2 := congrFun (congrArg (fderiv ℂ (adjointQuotient n) y) hg) k
      simpa [hv, hw, Finset.sum_apply, Pi.single_apply] using h2
    exact Fin.addCases (Fintype.linearIndependent_iff.1 hli _ (by simpa [h1] using hg)) h1
  exact ((Module.finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)).is_basis_iff_det.1
    ⟨h2, h2.span_eq_top_of_card_eq_finrank' (by rw [finrank_slice, Fintype.card_fin])⟩).ne_zero
      h1.symm

/-- The differential of the adjoint quotient for one block. -/
theorem fderiv_adjointQuotient_point (a b c a' b' c' : ℂ) :
    fderiv ℂ (adjointQuotient 1) (point a b c) (point a' b' c') =
      fun _ => -(2 * a * a' + b * c' + c * b') := by
  have h1 : adjointQuotient 1 = fun y : Slice 1 => fun _ : Fin 1 =>
      -entry (0, 0, 0) y ^ 2 - entry (0, 0, 1) y * entry (0, 1, 0) y := by
    funext y k
    obtain ⟨a, b, c, rfl⟩ := exists_point y
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [adjointQuotient_point]
    simp [entry, point]
  have h2 : HasFDerivAt (adjointQuotient 1) (ContinuousLinearMap.pi fun _ : Fin 1 => _)
      (point a b c) := h1 ▸ hasFDerivAt_pi.2 fun _ : Fin 1 =>
    ((entry (0, 0, 0)).hasFDerivAt.pow 2).neg.sub
      ((entry (0, 0, 1)).hasFDerivAt.mul (entry (0, 1, 0)).hasFDerivAt)
  rw [h2.fderiv]
  funext k
  simp [entry, point]
  ring

/-- At the singular point of `sl₂` the form is the default. -/
theorem fibreVolume_singular (v : Fin (2 * 1) → Slice 1) :
    fibreVolume 1 (point 0 0 0) v = 0 := by
  rw [fibreVolume, dif_neg]
  · rfl
  intro h
  obtain ⟨w, hw⟩ := h 1
  obtain ⟨a, b, c, rfl⟩ := exists_point w
  rw [fderiv_adjointQuotient_point] at hw
  simpa using congrFun hw 0

/-- The points with the coordinates in which the fibres for one block are quadrics. -/
def quadric (z : Fin 3 → ℂ) : Slice 1 :=
  point (z 0) (z 1 + Complex.I * z 2) (z 1 - Complex.I * z 2)

theorem adjointQuotient_quadric (z : Fin 3 → ℂ) : adjointQuotient 1 (quadric z) 0 = -(z ⬝ᵥ z) := by
  rw [quadric, adjointQuotient_point, dotProduct, Fin.sum_univ_three]
  linear_combination z 2 ^ 2 * Complex.I_sq

/-- In these coordinates the volume form is `det (z, u, v) / (z · z)` up to a constant. -/
theorem exists_fibreVolume_quadric : ∃ C : ℂ, C ≠ 0 ∧ ∀ z u v : Fin 3 → ℂ,
    z ⬝ᵥ u = 0 → z ⬝ᵥ v = 0 →
      z ⬝ᵥ z * fibreVolume 1 (quadric z) ![quadric u, quadric v] =
        C * (Matrix.of ![z, u, v]).det := by
  let B : Module.Basis (Fin 3) ℂ (Slice 1) :=
    Module.finBasisOfFinrankEq ℂ (Slice 1) (finrank_slice 1)
  let Q : (Fin 3 → ℂ) →ₗ[ℂ] Slice 1 :=
    { toFun := quadric
      map_add' := fun u v => Subtype.ext (PiLp.ext fun p => by
        simp only [quadric, point, Submodule.coe_add, PiLp.add_apply, Pi.add_apply]
        split_ifs <;> ring)
      map_smul' := fun c u => Subtype.ext (PiLp.ext fun p => by
        simp only [quadric, point, Submodule.coe_smul, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring) }
  have hQ : Function.Injective Q := fun u v h => by
    have h1 := fun p => congrArg (fun y : Slice 1 => y.1 p) h
    have h2 := h1 (0, 0, 0)
    have h3 := h1 (0, 0, 1)
    have h4 := h1 (0, 1, 0)
    simp only [Q, quadric, point, LinearMap.coe_mk, AddHom.coe_mk] at h2 h3 h4
    simp at h2 h3 h4
    funext i
    fin_cases i
    · exact h2
    · simp; linear_combination (h3 + h4) / 2
    · simp; refine mul_left_cancel₀ Complex.I_ne_zero ?_; linear_combination (h3 - h4) / 2
  let b := (Pi.basisFun ℂ (Fin 3)).map (Q.linearEquivOfInjective hQ (by
    rw [finrank_slice]; simp))
  have h1 : ∀ u v w : Fin 3 → ℂ, B.det ![quadric u, quadric v, quadric w] =
      B.det b * (Matrix.of ![w, u, v]).det := by
    intro u v w
    have h2 := congrArg (fun f : (Fin 3 → ℂ) [⋀^Fin 3]→ₗ[ℂ] ℂ => f ![u, v, w])
      ((B.det.compLinearMap Q).eq_smul_basis_det (Pi.basisFun ℂ (Fin 3)))
    refine Eq.trans (congrArg B.det ?_) (h2.trans ?_)
    · funext i; fin_cases i <;> rfl
    refine congrArg₂ (· * ·) (congrArg B.det (funext fun i => ?_)) ?_
    · simp [b]
    · change (Pi.basisFun ℂ (Fin 3)).det ![u, v, w] = _
      rw [Module.Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
      simp [Module.Basis.toMatrix_apply]
      ring
  have hb : B.det b ≠ 0 := (B.isUnit_det b).ne_zero
  refine ⟨-B.det b / 2, by simpa using hb, fun z u v hu hv => ?_⟩
  have hd : ∀ w : Fin 3 → ℂ, fderiv ℂ (adjointQuotient 1) (quadric z) (quadric w) =
      fun _ => -2 * (z ⬝ᵥ w) := fun w => by
    rw [quadric, quadric, fderiv_adjointQuotient_point, dotProduct, Fin.sum_univ_three]
    funext
    linear_combination 2 * z 2 * w 2 * Complex.I_sq
  by_cases hz : z = 0
  · subst hz
    simp [Matrix.det_fin_three]
  have hs : Function.Surjective (fderiv ℂ (adjointQuotient 1) (quadric z)) := fun t => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    refine ⟨quadric (Pi.single i (-t 0 / (2 * z i))), (hd _).trans (funext fun k => ?_)⟩
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [dotProduct_single]
    field_simp [show z i ≠ 0 from hi]
  have h2 := det_mul_fibreVolume hs (v := ![quadric u, quadric v]) (fun i => by
    fin_cases i
    · exact (hd u).trans (funext fun _ => by simp [hu])
    · exact (hd v).trans (funext fun _ => by simp [hv])) fun _ => quadric z
  have h3 : (Matrix.of fun _ : Fin (2 * 1 - 1) =>
      fderiv ℂ (adjointQuotient 1) (quadric z) (quadric z)).det = -2 * (z ⬝ᵥ z) := by
    rw [hd]
    exact Matrix.det_fin_one _
  rw [h3] at h2
  have h4 := h2.trans ((congrArg B.det (by funext i; fin_cases i <;> rfl)).trans (h1 u v z))
  linear_combination -h4 / 2

/-- The vanishing sphere over the eigenvalues `s` and `-s` has the squared phase `s² / |s²|`, up to
one constant for all `s`. -/
theorem exists_phase_sphere : ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ (s : ℂ) (x u v : Fin 3 → ℝ), s ≠ 0 →
    Matrix.of ![x, u, v] ∈ Matrix.orthogonalGroup (Fin 3) ℝ →
      ∀ η, η = fibreVolume 1 (quadric fun i => s * x i)
        ![quadric fun i => s * u i, quadric fun i => s * v i] →
          η ^ 2 / ‖η‖ ^ 2 = α * (s ^ 2 / ‖s‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_fibreVolume_quadric
  refine ⟨C ^ 2 / ‖C‖ ^ 2, by simp [hC], fun s x u v hs hA η hη => ?_⟩
  have hA' := (Matrix.mem_orthogonalGroup_iff _ _).1 hA
  have hx : x ⬝ᵥ x = 1 := congrFun (congrFun hA' 0) 0
  have hu : x ⬝ᵥ u = 0 := congrFun (congrFun hA' 0) 1
  have hv : x ⬝ᵥ v = 0 := congrFun (congrFun hA' 0) 2
  have hd : (Matrix.of ![x, u, v]).det ^ 2 = 1 := by
    rw [sq]
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hA'
  have hdot : ∀ a b : Fin 3 → ℝ, (fun i => s * (a i : ℂ)) ⬝ᵥ (fun i => s * (b i : ℂ)) =
      s ^ 2 * (a ⬝ᵥ b : ℝ) := fun a b => by
    rw [dotProduct, dotProduct, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h1 := h (fun i => s * x i) (fun i => s * u i) (fun i => s * v i)
    (by rw [hdot, hu]; simp) (by rw [hdot, hv]; simp)
  have h2 : η = C * s * ((Matrix.of ![x, u, v]).det : ℝ) := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hs) ?_
    rw [hdot, hx, ← hη, Complex.ofReal_one, mul_one] at h1
    rw [h1, Matrix.det_fin_three, Matrix.det_fin_three]
    simp
    ring
  have h3 : η ^ 2 = C ^ 2 * s ^ 2 := by
    rw [h2, mul_pow, mul_pow, ← Complex.ofReal_pow, hd, Complex.ofReal_one, mul_one]
  have h4 : (‖η‖ : ℂ) ^ 2 = ‖C‖ ^ 2 * ‖s‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← norm_pow, h3]
    simp
  rw [h3, h4, mul_div_mul_comm]

end Volume

end SymplecticKhovanov.SliceSanity

end
