import Canon.AlgebraicTopology.TQFT.OpenClosed.Cardy
import Canon.AlgebraicTopology.TQFT.OpenClosed.Cardy.Sanity
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace

open DirectSum OpenClosedTFT OpenClosedCardySanity

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Cardy

/-- A purely even grading of a complex vector space. -/
def evenGrading (V : Type*) [AddCommGroup V] [Module ℂ V] : ZMod 2 → Submodule ℂ V :=
  fun i => if i = 0 then ⊤ else ⊥

section Even

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A homogeneous element of a purely even space is even or zero. -/
lemma evenGrading_cases {i : ZMod 2} {x : V} (hx : x ∈ evenGrading V i) : i = 0 ∨ x = 0 := by
  rcases zmod_two_cases i with rfl | rfl
  · exact Or.inl rfl
  · right; simpa [evenGrading] using hx

/-- Every element is even. -/
lemma mem_evenGrading_zero (x : V) : x ∈ evenGrading V 0 := by simp [evenGrading]

/-- `evenGrading` is a decomposition. -/
lemma evenGrading_isInternal : IsInternal (evenGrading V) := by
  have hu : (Set.univ : Set (ZMod 2)) = {0, 1} := by
    ext i; rcases zmod_two_cases i with rfl | rfl <;> simp
  exact (isInternal_submodule_iff_isCompl (evenGrading V) zero_ne_one hu).2
    (by simpa [evenGrading] using isCompl_top_bot)

noncomputable instance : Decomposition (evenGrading V) :=
  evenGrading_isInternal.chooseDecomposition

/-- `(-1)^F` is the identity on a purely even space. -/
lemma fermionParity_evenGrading : fermionParity (evenGrading V) = LinearMap.id :=
  LinearMap.ext fun x => fermionParity_of_mem_zero _ (mem_evenGrading_zero x)

end Even

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The coordinates of the standard basis of matrices are the entries. -/
lemma stdBasis_repr_apply (X : Matrix m n ℂ) (i : m) (j : n) :
    (Matrix.stdBasis ℂ m n).repr X (i, j) = X i j := by
  simp [Matrix.stdBasis]

/-- The trace of `X ↦ A X B` on `Mat_{m × n}` is `tr A · tr B`. -/
lemma trace_mulLeft_mulRight [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    LinearMap.trace ℂ (Matrix m n ℂ)
      ((mulLinearMap ℂ).flip B ∘ₗ mulLinearMap ℂ A) = A.trace * B.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ m n), Matrix.trace,
    Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, stdBasis_repr_apply,
    Matrix.stdBasis_eq_single]
  simp [Matrix.mul_apply, Matrix.single, ite_and]

/-- The trace form `(x, y) ↦ tr(xy)` on `Mat_{m × n} × Mat_{n × m}`. -/
def traceForm : Matrix m n ℂ →ₗ[ℂ] Matrix n m ℂ →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => (x * y).trace)
    (fun _ _ _ => by rw [Matrix.add_mul, Matrix.trace_add])
    (fun _ _ _ => by rw [Matrix.smul_mul, Matrix.trace_smul])
    (fun _ _ _ => by rw [Matrix.mul_add, Matrix.trace_add])
    (fun _ _ _ => by rw [Matrix.mul_smul, Matrix.trace_smul])

/-- Unfolding `traceForm`. -/
@[simp] lemma traceForm_apply (x : Matrix m n ℂ) (y : Matrix n m ℂ) :
    traceForm x y = (x * y).trace := rfl

end Matrix

/-- The rank `a + 1` of the Chan–Paton space `V_a = ℂ^{a+1}` of the label `a : Fin 2`. -/
def cpRank (a : Fin 2) : ℕ := a.val + 1

/-- The sector `H_ab = Hom(V_b, V_a) = Mat_{(a+1) × (b+1)}(ℂ)`. -/
abbrev cpSector (a b : Fin 2) : Type := Matrix (Fin (cpRank a)) (Fin (cpRank b)) ℂ

/-- The Chan–Paton boundary data over the bulk `ℂ`: two labels with `V_0 = ℂ`, `V_1 = ℂ²`,
sectors `H_ab = Mat_{(a+1) × (b+1)}(ℂ)` (purely even), matrix multiplication as boundary product,
the trace form `ρ(x, y) = tr(xy)` (even) as boundary metric, identity matrices as boundary units
and `e(a)φ = φ · 1`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.7, p. 28;
Moore–Segal's Chan–Paton boundary conditions of the bulk `ℂ`. -/
def cpBD : BoundaryData (L := Fin 2) (H := cpSector)
    (fun a b => evenGrading (cpSector a b)) evenLine (LinearMap.mul ℂ ℂ) 1 where
  B _ _ _ := mulLinearMap ℂ
  ρ _ _ := traceForm
  e _ := LinearMap.smulRight LinearMap.id 1
  vacuum _ := 1
  ρDeg _ _ := 0
  B_mem := by
    intro _ _ _ i j x y hx hy
    rcases evenGrading_cases hx with rfl | rfl <;> rcases evenGrading_cases hy with rfl | rfl <;>
      simp [evenGrading]
  B_assoc := by intro _ _ _ _ x y z; simp [Matrix.mul_assoc]
  vacuum_mul := by intro _ _ x; simp
  mul_vacuum := by intro _ _ x; simp
  ρ_nondegenerate _ _ :=
    ⟨fun x hx => by
      ext i j
      simpa [Matrix.trace_mul_single] using hx (Matrix.single j i 1),
    fun y hy => by
      ext i j
      simpa [Matrix.trace_single_mul] using hy (Matrix.single j i 1)⟩
  ρ_eq_zero := by
    intro _ _ i j x y hx hy hij
    rcases evenGrading_cases hx with rfl | rfl <;> rcases evenGrading_cases hy with rfl | rfl <;>
      simp_all
  ρ_comm := by
    intro _ _ i j x y hx _
    have key : (x * y).trace = (y * x).trace := Matrix.trace_mul_comm x y
    rcases evenGrading_cases hx with rfl | rfl
    · simp [key]
    · simp
  ρ_cyclic := by
    intro _ _ _ i j k x y z hx _ _
    have key : (x * (y * z)).trace = (y * (z * x)).trace := by
      rw [Matrix.trace_mul_comm x, Matrix.mul_assoc]
    rcases evenGrading_cases hx with rfl | rfl
    · simp [key]
    · simp
  e_mem := by
    intro _ i φ hφ
    rcases evenLine_cases hφ with rfl | rfl
    · exact mem_evenGrading_zero _
    · simp
  e_one _ := by simp
  e_mul := by intro _ x y; simp [smul_smul, mul_comm]
  e_comm := by
    intro _ _ i j φ x hφ hx
    rcases evenLine_cases hφ with rfl | rfl <;> rcases evenGrading_cases hx with rfl | rfl <;>
      simp

/-- The Chan–Paton open-closed TFT over the bulk Frobenius algebra `(ℂ, ·, η(φ₁, φ₂) = φ₁φ₂)`:
the boundary data `cpBD` (labels `0, 1`, `V_0 = ℂ`, `V_1 = ℂ²`,
`H_ab = Mat_{(a+1) × (b+1)}(ℂ)`), boundary-bulk maps `f(a) = tr`, adjoint to `e(a)φ = φ · 1`; the
Cardy constraint reads `tr_{H_ab}(ψ ↦ ψ₁ ψ ψ₂) = tr ψ₁ · tr ψ₂`, and `η(|a⟩_B, |b⟩_B) = dim V_a ·
dim V_b`.
See more: Lazaroiu, On the structure of open-closed TFT in two dimensions, §4.8 Summary, p. 28-29;
Moore–Segal's Chan–Paton boundary conditions of the bulk `ℂ`. -/
def cpAD : AlgebraicData (L := Fin 2) (H := cpSector)
    (fun a b => evenGrading (cpSector a b)) evenLine (LinearMap.mul ℂ ℂ) 1
    (LinearMap.mul ℂ ℂ) where
  toBoundaryData := cpBD
  ηDeg := 0
  C_mem := unitAlgebraicData.C_mem
  C_assoc := unitAlgebraicData.C_assoc
  one_mul := unitAlgebraicData.one_mul
  mul_one := unitAlgebraicData.mul_one
  C_comm := unitAlgebraicData.C_comm
  η_nondegenerate := unitAlgebraicData.η_nondegenerate
  η_eq_zero := unitAlgebraicData.η_eq_zero
  η_comm := unitAlgebraicData.η_comm
  η_invariant := unitAlgebraicData.η_invariant
  finiteDimensionalBulk := inferInstance
  finiteDimensional _ _ := inferInstance
  f a := Matrix.traceLinearMap (Fin (cpRank a)) ℂ ℂ
  f_adjoint := by intro _ φ ψ; simp [cpBD]
  cardy := by
    intro a b ψ₁ ψ₂
    simp only [cpBD, fermionParity_evenGrading, LinearMap.id_comp,
      trace_mulLeft_mulRight, LinearMap.mul_apply', Matrix.traceLinearMap_apply]

/-- The boundary states of `cpAD` pair to the products of the ranks:
`η(|a⟩_B, |b⟩_B) = (a + 1)(b + 1)`. -/
theorem cpAD_boundaryState (a b : Fin 2) :
    LinearMap.mul ℂ ℂ (cpAD.f a (cpAD.vacuum a))
      (cpAD.f b (cpAD.vacuum b)) =
      (cpRank a * cpRank b : ℕ) := by
  simp [cpAD, cpBD]

end QT.Witnesses.AlgebraicTopology.TQFT.OpenClosed.Cardy

end

