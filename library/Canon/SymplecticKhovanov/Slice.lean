/-
The transverse slice at a nilpotent matrix with two equal Jordan blocks.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The slice `S_n` and its adjoint quotient

A matrix of the slice `S_n ⊂ sl_{2n}(ℂ)` is made of `2 × 2` blocks: the first block column is
arbitrary with a traceless top block, the blocks above the diagonal are identities, and all
others vanish.  The slice is the affine space through the nilpotent matrix `N` of the identity
blocks with the free first column as its direction, which is Hermitian orthogonal to `N`; so it
is identified with that direction, and the restricted Kähler form and radial primitive are those
of the direction as a Hermitian vector space.

## Main definitions

* `SymplecticKhovanov.sliceDirection n`, `SymplecticKhovanov.sliceMatrix y`.
* `SymplecticKhovanov.slAdjointQuotient`, its restriction `SymplecticKhovanov.adjointQuotient n`
  to the slice, `SymplecticKhovanov.fibre n μ`.
* `SymplecticKhovanov.doubleLocus n d others`, `SymplecticKhovanov.extendByZero n`.
* `SymplecticKhovanov.fibreVolume n`: the holomorphic volume forms of the regular fibres.
-/

open Polynomial

noncomputable section

namespace SymplecticKhovanov

/-- The direction of the slice `S_n`: the first block columns `y_{1,1}, …, y_{n,1}` of `2 × 2`
blocks, the first of trace zero, with the Hermitian inner product `∑ conj(a) b` of their entries.

See more: seidel-smith-link-invariant-symplectic p.15
Convention: blocks are numbered from `0`; the entry `(a, b)` of block `i` has the index `(i, a, b)`. -/
def sliceDirection (n : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin n × Fin 2 × Fin 2)) where
  carrier := {v | ∀ i : Fin n, i.val = 0 → v (i, 0, 0) + v (i, 1, 1) = 0}
  add_mem' := fun {a b} ha hb i hi => by
    simp only [WithLp.ofLp_add, Pi.add_apply]
    linear_combination ha i hi + hb i hi
  zero_mem' := fun i _ => by simp
  smul_mem' := fun c a ha i hi => by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination c * ha i hi

/-- The slice `S_n` as a Hermitian vector space: a point stands for the sum of the nilpotent
matrix `N` and a vector of the direction of the slice.

See more: seidel-smith-link-invariant-symplectic p.15
Convention: the origin is `N`, which is orthogonal to the direction; the form and radial primitive restricted from the matrices are those of this space. -/
abbrev Slice (n : ℕ) : Type := ↥(sliceDirection n)

variable {n : ℕ}

/-- The matrix of a point of the slice: its first block column is that of the point, the blocks
just above the diagonal are identity matrices and all other entries are zero.

See more: seidel-smith-link-invariant-symplectic p.15
Convention: the basis vector `(i, a)` is the `a`-th of the `i`-th summand `ℂ²`, both counted from `0`. -/
def sliceMatrix (y : Slice n) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  fun p q =>
    (if q.1.val = 0 then y.1 (p.1, p.2, q.2) else 0) +
      if p.1.val + 1 = q.1.val ∧ p.2 = q.2 then 1 else 0

/-- The adjoint quotient `χ : sl_N(ℂ) → ℂ^{N-1}`: a matrix of trace zero goes to the coefficients
of `X⁰, …, X^{N-2}` of its characteristic polynomial, those that are neither leading nor the
vanishing trace.

See more: seidel-smith-link-invariant-symplectic p.6
Convention: `N` is the number of elements of the index type; the coefficients are those of `det (X - A)`, in increasing degree. -/
def slAdjointQuotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : LieAlgebra.SpecialLinear.sl ι ℂ) : Fin (Fintype.card ι - 1) → ℂ :=
  fun k => A.val.charpoly.coeff k

/-- The matrices of the slice have trace zero. -/
theorem sliceMatrix_mem_sl (y : Slice n) :
    sliceMatrix y ∈ LieAlgebra.SpecialLinear.sl (Fin n × Fin 2) ℂ := by
  change (sliceMatrix y).trace = 0
  rcases n with _ | m
  · simp [Matrix.trace]
  · simp [Matrix.trace, sliceMatrix, Fintype.sum_prod_type, Fin.sum_univ_succ]
    exact y.2 0 rfl

/-- The restriction `χ|S_n : S_n → ℂ^{2n-1}` of the adjoint quotient `slAdjointQuotient` to the
slice `S_n ⊂ sl_{2n}(ℂ)`.

See more: seidel-smith-link-invariant-symplectic p.36; abouzaid-smith-khovanov-homology-floer p.3 -/
def adjointQuotient (n : ℕ) (y : Slice n) : Fin (2 * n - 1) → ℂ :=
  fun k => slAdjointQuotient ⟨sliceMatrix y, sliceMatrix_mem_sl y⟩
    (k.cast (by simp [mul_comm]))

/-- The fibre `Y_{n,μ}` of the slice over the normalised configuration of the eigenvalues `μ`,
the configuration less its mean `c`: the matrices of the slice with characteristic polynomial
`∏ (X - (μ_k - c))`.  For `∑ μ_k = 0` it is the fibre over `μ` itself.

See more: seidel-smith-link-invariant-symplectic p.36
Convention: the fibre depends on the eigenvalues as an unordered tuple, which may have repetitions; for `n = 0` it is the one point of the slice. -/
def fibre (n : ℕ) (μ : Fin (2 * n) → ℂ) : Set (Slice n) :=
  {y | (sliceMatrix y).charpoly = ∏ k, (X - C (μ k - (∑ j, μ j) / (2 * n)))}

/-- The part of `S_{n+1}` where the eigenvalue `d` is double with a two-dimensional eigenspace
and the other eigenvalues are `others`: the fibre of the critical set fibration.

See more: seidel-smith-link-invariant-symplectic p.38
Convention: `others` is meant to avoid `d` and to sum to `-2 d`. -/
def doubleLocus (n : ℕ) (d : ℂ) (others : Fin (2 * n) → ℂ) : Set (Slice (n + 1)) :=
  {y | (sliceMatrix y).charpoly = (X - C d) ^ 2 * ∏ k, (X - C (others k)) ∧
    2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin'
      (d • (1 : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) ℂ) - sliceMatrix y)))}

/-- The embedding of `S_n` into `S_{n+1}` as the matrices with two-dimensional kernel: a zero
block is put at the bottom of the first block column.

See more: seidel-smith-link-invariant-symplectic p.16 -/
def extendByZero (n : ℕ) (y : Slice n) : Slice (n + 1) :=
  ⟨WithLp.toLp 2 fun p => if h : p.1.val < n then y.1 (⟨p.1.val, h⟩, p.2.1, p.2.2) else 0,
    fun i hi => by
      by_cases h : i.val < n
      · simpa [h] using y.2 ⟨i.val, h⟩ hi
      · simp [h]⟩

/-- The bottom block of the first block column of an image of `extendByZero` is zero. -/
theorem sliceMatrix_extendByZero_last (n : ℕ) (y : Slice n) (a b : Fin 2) :
    sliceMatrix (extendByZero n y) (Fin.last n, a) (0, b) = 0 := by
  simp [sliceMatrix, extendByZero]

/-- The slice has dimension `4 n - 1`. -/
theorem finrank_slice (n : ℕ) : Module.finrank ℂ (Slice n) = 2 * n + (2 * n - 1) := by
  rcases n with _ | m
  · exact Module.finrank_zero_of_subsingleton
  let f : EuclideanSpace ℂ (Fin (m + 1) × Fin 2 × Fin 2) →ₗ[ℂ] ℂ :=
    { toFun := fun v => v (0, 0, 0) + v (0, 1, 1)
      map_add' := fun a b => by simp only [WithLp.ofLp_add, Pi.add_apply]; ring
      map_smul' := fun c a => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hf : sliceDirection (m + 1) = LinearMap.ker f := by
    ext v
    refine ⟨fun h => h 0 rfl, fun h i hi => ?_⟩
    obtain rfl : i = 0 := Fin.ext hi
    exact h
  have hsurj : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.2 fun z =>
      ⟨EuclideanSpace.single ((0 : Fin (m + 1)), (0 : Fin 2), (0 : Fin 2)) z, by simp [f]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  change Module.finrank ℂ ↥(sliceDirection (m + 1)) = _
  rw [hf]
  omega

/-- An alternating form with its last `q` arguments fixed, as an alternating form in the first `p`. -/
def fixLast {V : Type*} [AddCommGroup V] [Module ℂ V] {p q : ℕ}
    (f : V [⋀^Fin (p + q)]→ₗ[ℂ] ℂ) (w : Fin q → V) : V [⋀^Fin p]→ₗ[ℂ] ℂ where
  toFun v := f (Fin.append v w)
  map_update_add' v i a b := by
    have h : ∀ x, Fin.append (Function.update v i x) w =
        Function.update (Fin.append v w) (Fin.castAdd q i) x := fun x => by
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [Function.update_apply]
      · simp [Function.update_apply, Fin.ext_iff]
        omega
    simp only [h, AlternatingMap.map_update_add]
  map_update_smul' v i c a := by
    have h : ∀ x, Fin.append (Function.update v i x) w =
        Function.update (Fin.append v w) (Fin.castAdd q i) x := fun x => by
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [Function.update_apply]
      · simp [Function.update_apply, Fin.ext_iff]
        omega
    simp only [h, AlternatingMap.map_update_smul]
  map_eq_zero_of_eq' v i j hv hij :=
    f.map_eq_zero_of_eq (Fin.append v w) (i := Fin.castAdd q i) (j := Fin.castAdd q j)
      (by simpa using hv) (by simpa [Fin.ext_iff] using hij)

open Classical in
/-- The holomorphic volume form of the fibre of the adjoint quotient through the point `y`, as an
alternating form in `2n` vectors `v`: their determinant together with preimages under the
differential of the adjoint quotient of the standard basis of the base.

See more: seidel-smith-link-invariant-symplectic p.46
Convention: the volume form of the slice is the determinant in one basis; another multiplies every form by one constant, which does not change degrees. Outside the source's domain: the value is `0` where the differential is not onto, and vectors not tangent to the fibre get that of chosen preimages. -/
def fibreVolume (n : ℕ) (y : Slice n) : Slice n [⋀^Fin (2 * n)]→ₗ[ℂ] ℂ :=
  if h : Function.Surjective (fderiv ℂ (adjointQuotient n) y) then
    fixLast (Module.finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)).det
      fun k => (h (Pi.single k 1)).choose
  else 0

end SymplecticKhovanov
