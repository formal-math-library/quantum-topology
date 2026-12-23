import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic

/-!
# The quantum coordinate algebra of SL(n)

For a unit `q` of a commutative ring `R`, the bialgebra `O_q(SL(n))` of Faddeev, Reshetikhin and
Takhtajan: the algebra on the entries of an `n × n` matrix `X` in which `X ⊗ X` commutes with the
`R`-matrix and `X^{⊗ n}` fixes the `q`-antisymmetric tensor, with matrix multiplication as
comultiplication. For `n = 2` it is `Canon.CoordinateSL2`. Its canonical homomorphism to the
group algebra of `ℤ/n`, which is dual to the inclusion of the centre, is also defined.
-/

noncomputable section

open TensorProduct Finset

namespace Canon

namespace CoordinateSL

variable {R : Type*} [CommRing R] {n : ℕ} {A B : Type*} [Ring A] [Algebra R A] [Ring B]
    [Algebra R B]

/-- The number of pairs `a < b` with `m b < m a`. -/
def inversions {r : ℕ} (m : Fin r → Fin n) : ℕ :=
  (univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ m p.2 < m p.1).card

/-- The `q`-sign of a tuple, the coefficient of the `q`-antisymmetric tensor: `(-q⁻¹)` to the
number of inversions on a permutation, and `0` on a tuple with a repetition.


-/
def qSign (q : Rˣ) (m : Fin n → Fin n) : R :=
  if Function.Injective m then (-((q⁻¹ : Rˣ) : R)) ^ inversions m else 0

/-- The `R`-matrix on two copies of the vector representation: `e_j ⊗ e_i ↦ e_i ⊗ e_j` for
`i ≠ j` up to the diagonal term `q - q⁻¹` on one side, and `q` on `e_i ⊗ e_i`. -/
def rMatrix (q : Rˣ) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun x y =>
    (if x.1 = y.2 ∧ x.2 = y.1 then (if x.1 = x.2 then (q : R) else 1) else 0) +
      if x = y ∧ x.2 < x.1 then (q : R) - ((q⁻¹ : Rˣ) : R) else 0

/-- The matrix `X ⊗ X` of products of pairs of entries, in the order of the factors. -/
def doubleMatrix (X : Matrix (Fin n) (Fin n) A) : Matrix (Fin n × Fin n) (Fin n × Fin n) A :=
  Matrix.of fun x y => X x.1 y.1 * X x.2 y.2

/-- The product `X (i 0) (m 0) ⋯ X (i (r-1)) (m (r-1))`, in this order. -/
def word {r : ℕ} (X : Matrix (Fin n) (Fin n) A) (i m : Fin r → Fin n) : A :=
  (List.ofFn fun a => X (i a) (m a)).prod

variable (R) in
/-- A matrix over an algebra is a quantum matrix of determinant one: `X ⊗ X` commutes with the
`R`-matrix and `X^{⊗ n}` fixes the `q`-antisymmetric tensor.


-/
structure IsQuantumSLMatrix (q : Rˣ) (X : Matrix (Fin n) (Fin n) A) : Prop where
  /-- The quadratic relations. -/
  rMatrix_comm : (rMatrix q).map (algebraMap R A) * doubleMatrix X =
    doubleMatrix X * (rMatrix q).map (algebraMap R A)
  /-- The quantum determinant relations. -/
  antisymmetrizer_fixed : ∀ i : Fin n → Fin n,
    ∑ m, qSign q m • word X i m = qSign q i • 1

theorem word_succ {r : ℕ} (X : Matrix (Fin n) (Fin n) A) (i m : Fin (r + 1) → Fin n) :
    word X i m = X (i 0) (m 0) * word X (fun a => i a.succ) (fun a => m a.succ) := by
  simp [word, List.ofFn_succ]

theorem map_word (f : A →ₐ[R] B) (X : Matrix (Fin n) (Fin n) A) {r : ℕ} (i m : Fin r → Fin n) :
    f (word X i m) = word (X.map f) i m := by
  simp [word, map_list_prod, List.map_ofFn, Function.comp_def]

theorem IsQuantumSLMatrix.map {q : Rˣ} {X : Matrix (Fin n) (Fin n) A}
    (h : IsQuantumSLMatrix R q X) (f : A →ₐ[R] B) : IsQuantumSLMatrix R q (X.map f) where
  rMatrix_comm := by
    have e := congrArg (fun M : Matrix (Fin n × Fin n) (Fin n × Fin n) A => M.map f) h.rMatrix_comm
    simp only [Matrix.map_mul] at e
    have h₁ : ((rMatrix q).map (algebraMap R A) : Matrix (Fin n × Fin n) (Fin n × Fin n) A).map f =
        (rMatrix q).map (algebraMap R B) := by
      ext; simp
    have h₂ : (doubleMatrix X).map f = doubleMatrix (X.map f) := by
      ext; simp [doubleMatrix]
    rwa [h₁, h₂] at e
  antisymmetrizer_fixed i := by
    simpa [map_word] using congrArg f (h.antisymmetrizer_fixed i)

/-- The word of a product of two matrices with commuting entries. -/
theorem word_mul (X Y : Matrix (Fin n) (Fin n) A) (hc : ∀ a b c d, Commute (Y a b) (X c d))
    {r : ℕ} (i c : Fin r → Fin n) :
    word (X * Y) i c = ∑ m : Fin r → Fin n, word X i m * word Y m c := by
  induction r with
  | zero => simp [word]
  | succ r ih =>
    rw [word_succ, ih, Matrix.mul_apply, sum_mul, ← (Fin.consEquiv fun _ => Fin n).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [Fin.consEquiv_apply, word_succ, Fin.cons_zero, Fin.cons_succ]
    have hy : Commute (Y a (c 0)) (word X (fun b => i b.succ) p) :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hx
        exact hc _ _ _ _
    rw [mul_assoc (X _ _), ← mul_assoc (Y a (c 0)), hy.eq]
    simp [mul_assoc]

/-- A product of two quantum matrices with commuting entries is a quantum matrix. -/
theorem IsQuantumSLMatrix.mul {q : Rˣ} {X Y : Matrix (Fin n) (Fin n) A}
    (hX : IsQuantumSLMatrix R q X) (hY : IsQuantumSLMatrix R q Y)
    (hc : ∀ a b c d, Commute (Y a b) (X c d)) : IsQuantumSLMatrix R q (X * Y) where
  rMatrix_comm := by
    have h : doubleMatrix (X * Y) = doubleMatrix X * doubleMatrix Y := by
      ext x y
      simp only [doubleMatrix, Matrix.of_apply, Matrix.mul_apply, sum_mul_sum,
        Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [mul_assoc, ← mul_assoc (Y a y.1), (hc a y.1 x.2 b).eq]
      simp [mul_assoc]
    rw [h, ← Matrix.mul_assoc, hX.rMatrix_comm, Matrix.mul_assoc, hY.rMatrix_comm,
      Matrix.mul_assoc]
  antisymmetrizer_fixed i := by
    simp only [word_mul X Y hc, smul_sum]
    rw [sum_comm]
    simp_rw [← mul_smul_comm, ← mul_sum, hY.antisymmetrizer_fixed, mul_smul_comm, mul_one]
    exact hX.antisymmetrizer_fixed i

/-- A scalar matrix whose scalar is an `n`-th root of one is a quantum matrix. -/
theorem isQuantumSLMatrix_diagonal (q : Rˣ) {z : A} (hz : z ^ n = 1) :
    IsQuantumSLMatrix R q (Matrix.diagonal fun _ : Fin n => z) where
  rMatrix_comm := by
    have h : doubleMatrix (Matrix.diagonal fun _ : Fin n => z) =
        Matrix.diagonal fun _ : Fin n × Fin n => z * z := by
      ext ⟨a, b⟩ ⟨c, d⟩
      by_cases h₁ : a = c <;> by_cases h₂ : b = d <;> simp [doubleMatrix, h₁, h₂]
    rw [h]
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    exact (Algebra.commutes _ _)
  antisymmetrizer_fixed i := by
    have h : ∀ m, word (Matrix.diagonal fun _ : Fin n => z) i m = if m = i then 1 else 0 := by
      intro m
      split_ifs with hm
      · subst hm
        simp [word, List.ofFn_const, hz]
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp hm
        exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨a, Matrix.diagonal_apply_ne _ (Ne.symm ha)⟩)
    simp [h, sum_ite_eq']

/-- The matrix of free generators. -/
def freeMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (Fin n × Fin n)) :=
  Matrix.of fun i j => FreeAlgebra.ι R (i, j)

/-- The defining relations on the free algebra: the two conditions of `IsQuantumSLMatrix` for the
matrix of free generators. -/
def freeRel (q : Rˣ) (u v : FreeAlgebra R (Fin n × Fin n)) : Prop :=
  (∃ x y : Fin n × Fin n,
      ((rMatrix q).map (algebraMap R _) * doubleMatrix (freeMatrix R n) :
          Matrix (Fin n × Fin n) (Fin n × Fin n) (FreeAlgebra R (Fin n × Fin n))) x y = u ∧
        (doubleMatrix (freeMatrix R n) * (rMatrix q).map (algebraMap R _) :
          Matrix (Fin n × Fin n) (Fin n × Fin n) (FreeAlgebra R (Fin n × Fin n))) x y = v) ∨
    ∃ i : Fin n → Fin n,
      ∑ m, qSign q m • word (freeMatrix R n) i m = u ∧ qSign q i • 1 = v

end CoordinateSL

open CoordinateSL

/-- The quantum coordinate algebra `O_q(SL(n))`: the algebra on the entries of an `n × n` matrix
subject to the conditions of `CoordinateSL.IsQuantumSLMatrix`, namely the quadratic relations and
quantum determinant one.


-/
def CoordinateSL {R : Type*} [CommRing R] (n : ℕ) (q : Rˣ) : Type _ :=
  RingQuot (freeRel (n := n) q)

namespace CoordinateSL

variable {R : Type*} [CommRing R] {n : ℕ} {q : Rˣ} {A : Type*} [Ring A] [Algebra R A]

instance : Ring (CoordinateSL n q) := inferInstanceAs (Ring (RingQuot (freeRel (n := n) q)))

instance : Algebra R (CoordinateSL n q) :=
  inferInstanceAs (Algebra R (RingQuot (freeRel (n := n) q)))

/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra R (Fin n × Fin n) →ₐ[R] CoordinateSL n q :=
  RingQuot.mkAlgHom R (freeRel q)

variable (n q) in
/-- The matrix of generators. -/
def gen : Matrix (Fin n) (Fin n) (CoordinateSL n q) :=
  (freeMatrix R n).map mk

theorem isQuantumSLMatrix_gen : IsQuantumSLMatrix R q (gen n q) := by
  constructor
  · ext x y
    have := RingQuot.mkAlgHom_rel R (s := freeRel (n := n) q) (Or.inl ⟨x, y, rfl, rfl⟩)
    change mk _ = mk _ at this
    simpa [Matrix.mul_apply, doubleMatrix, gen] using this
  · intro i
    have := RingQuot.mkAlgHom_rel R (s := freeRel (n := n) q) (Or.inr ⟨i, rfl, rfl⟩)
    change mk _ = mk _ at this
    simp only [map_sum, map_smul, map_one, map_word] at this
    exact this

/-- A quantum matrix of determinant one gives a homomorphism out of `O_q(SL(n))`. -/
def lift (X : Matrix (Fin n) (Fin n) A) (hX : IsQuantumSLMatrix R q X) :
    CoordinateSL n q →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p => X p.1 p.2, fun x y h => by
    have e : (freeMatrix R n).map (FreeAlgebra.lift R fun p => X p.1 p.2) = X := by
      ext i j; simp [freeMatrix]
    rcases h with ⟨a, b, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · have h' := congrFun (congrFun hX.rMatrix_comm a) b
      simpa [Matrix.mul_apply, doubleMatrix, freeMatrix] using h'
    · simp only [map_sum, map_smul, map_one, map_word, e]
      exact hX.antisymmetrizer_fixed i⟩

@[simp]
theorem lift_gen (X : Matrix (Fin n) (Fin n) A) (hX : IsQuantumSLMatrix R q X) (i j : Fin n) :
    lift X hX (gen n q i j) = X i j :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem algHom_ext {B : Type*} [Semiring B] [Algebra R B] {f g : CoordinateSL n q →ₐ[R] B}
    (h : ∀ i j, f (gen n q i j) = g (gen n q i j)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext fun p => h p.1 p.2))

variable (n q) in
/-- The comultiplication, matrix multiplication on the generators.

-/
def comul : CoordinateSL n q →ₐ[R] CoordinateSL n q ⊗[R] CoordinateSL n q :=
  let l : CoordinateSL n q →ₐ[R] CoordinateSL n q ⊗[R] CoordinateSL n q :=
    Algebra.TensorProduct.includeLeft
  let r : CoordinateSL n q →ₐ[R] CoordinateSL n q ⊗[R] CoordinateSL n q :=
    Algebra.TensorProduct.includeRight
  lift ((gen n q).map l * (gen n q).map r)
    ((isQuantumSLMatrix_gen.map l).mul (isQuantumSLMatrix_gen.map r) fun a b c d => by
        simp [l, r, Commute, SemiconjBy])

theorem comul_gen (i j : Fin n) :
    comul n q (gen n q i j) = ∑ m, gen n q i m ⊗ₜ[R] gen n q m j := by
  simp [comul, Matrix.mul_apply]

variable (n q) in
/-- The counit, the identity matrix on the generators. -/
def counit : CoordinateSL n q →ₐ[R] R :=
  lift (Matrix.diagonal fun _ => 1) (isQuantumSLMatrix_diagonal q (one_pow n))

theorem counit_gen (i j : Fin n) : counit n q (gen n q i j) = if i = j then 1 else 0 := by
  simp [counit, Matrix.one_apply]

/-- `O_q(SL(n))` is a bialgebra. -/
instance : Bialgebra R (CoordinateSL n q) :=
  Bialgebra.ofAlgHom (comul n q) (counit n q)
    (algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, comul_gen, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]
      simp only [comul_gen, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      rw [sum_comm]
      rfl)
    (algHom_ext fun i j => by
      simp [comul_gen, counit_gen, TensorProduct.ite_tmul, sum_ite_eq])
    (algHom_ext fun i j => by
      simp [comul_gen, counit_gen, TensorProduct.tmul_ite, sum_ite_eq'])

section Centre

variable (n q)

/-- For `n ≥ 1`, the homomorphism to the group algebra of `ℤ/n` sending `x_{ij}` to `δ_{ij}` times
the generator. Dually, it is the inclusion of the centre of `SL(n)`, the scalar matrices.


-/
def centralCharacter [NeZero n] :
    CoordinateSL n q →ₐ[R] MonoidAlgebra R (Multiplicative (ZMod n)) :=
  lift (Matrix.diagonal fun _ => MonoidAlgebra.of R _ (Multiplicative.ofAdd 1))
    (isQuantumSLMatrix_diagonal q (by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]))

theorem centralCharacter_gen [NeZero n] (i j : Fin n) :
    centralCharacter n q (gen n q i j) =
      if i = j then MonoidAlgebra.of R _ (Multiplicative.ofAdd 1) else 0 := by
  simp [centralCharacter, Matrix.diagonal_apply]

/-- The homomorphism to the group algebra of the centre is central. -/
theorem centralCharacter_central [NeZero n] :
    (Algebra.TensorProduct.map (centralCharacter n q) (AlgHom.id R _)).comp (comul n q) =
      ((Algebra.TensorProduct.comm R _ _).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id R _) (centralCharacter n q))).comp (comul n q) :=
  algHom_ext fun i j => by
    simp [comul_gen, centralCharacter_gen, TensorProduct.ite_tmul, TensorProduct.tmul_ite,
      apply_ite, sum_ite_eq, sum_ite_eq']

end Centre

end CoordinateSL

end Canon

end
