import Canon.Published.Codes.SubfieldImage
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Trace.Basic

/-!
# Tests for the image of a code over a subfield

The expanded matrix acts on expanded vectors as the matrix does on vectors, so it is a check matrix
of the image of a code. Products are expanded to products. In dual bases for the trace form the
entries are traces, and the expansion of the transpose is the transpose of the expansion. The images
of a complex number over the reals and of a generator of the field with four elements over the field
with two elements are written out.
-/

namespace Published.Codes.SubfieldImageSanity

variable {K F ι κ l m n : Type*} [Field K] [Field F] [Algebra K F]

/-- The expansion of a vector forgets nothing. -/
theorem subfieldVector_injective (c : Module.Basis κ K F) :
    Function.Injective (subfieldVector (n := n) c) := fun _ _ h =>
  funext fun s => c.repr.injective (Finsupp.ext fun j => congrFun h (s, j))

/-- The expanded matrix maps the image of `x` to the image of `H x`. -/
theorem subfieldMatrix_mulVec [Fintype n] [Fintype κ] (b : Module.Basis ι K F)
    (c : Module.Basis κ K F) (H : Matrix m n F) (x : n → F) :
    (subfieldMatrix b c H).mulVec (subfieldVector c x) = subfieldVector b (H.mulVec x) := by
  ext r
  have : ∀ s : n, H r.1 s * x s = ∑ j, c.repr (x s) j • (H r.1 s * c j) := fun s => by
    conv_lhs => rw [← c.sum_repr (x s)]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
  simp only [subfieldVector, subfieldMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, this,
    map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The expansion of a check matrix is a check matrix of the image of the code. -/
theorem subfieldMatrix_mulVec_eq_zero_iff [Fintype n] [Fintype κ] (b : Module.Basis ι K F)
    (c : Module.Basis κ K F) (H : Matrix m n F) (x : n → F) :
    (subfieldMatrix b c H).mulVec (subfieldVector c x) = 0 ↔ H.mulVec x = 0 := by
  rw [subfieldMatrix_mulVec]
  refine Iff.trans ?_ (subfieldVector_injective b).eq_iff
  rw [show subfieldVector b (0 : m → F) = 0 by ext; simp [subfieldVector]]

/-- Products of matrices are expanded to products, in matching bases. -/
theorem subfieldMatrix_mul {μ : Type*} [Fintype m] [Fintype ι] (a : Module.Basis μ K F)
    (b : Module.Basis ι K F) (c : Module.Basis κ K F) (G : Matrix l m F) (H : Matrix m n F) :
    subfieldMatrix a b G * subfieldMatrix b c H = subfieldMatrix a c (G * H) := by
  ext r s
  have := congrFun (subfieldMatrix_mulVec a b G fun i => H i s.1 * c s.2) r
  simp only [Matrix.mul_apply, subfieldMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct,
    subfieldVector] at this ⊢
  rw [this, Finset.sum_mul]
  simp only [mul_assoc]

/-- In the basis dual to `b` for the trace form, the entries are traces. -/
theorem subfieldMatrix_dualBasis [Finite ι] [DecidableEq ι] [FiniteDimensional K F]
    [Algebra.IsSeparable K F] (b : Module.Basis ι K F) (c : Module.Basis κ K F) (H : Matrix m n F)
    (r : m × ι) (s : n × κ) :
    subfieldMatrix ((Algebra.traceForm K F).dualBasis (traceForm_nondegenerate K F) b) c H r s =
      Algebra.trace K F (b r.2 * H r.1 s.1 * c s.2) := by
  rw [subfieldMatrix, Matrix.of_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, mul_comm, mul_assoc]

/-- The transpose is expanded to the transpose, in the dual bases. -/
theorem subfieldMatrix_transpose [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] (b : Module.Basis ι K F)
    (c : Module.Basis κ K F) (H : Matrix m n F) :
    (subfieldMatrix ((Algebra.traceForm K F).dualBasis (traceForm_nondegenerate K F) b) c
        H).transpose =
      subfieldMatrix ((Algebra.traceForm K F).dualBasis (traceForm_nondegenerate K F) c) b
        H.transpose := by
  ext s r
  rw [Matrix.transpose_apply, subfieldMatrix_dualBasis, subfieldMatrix_dualBasis,
    Matrix.transpose_apply]
  congr 1
  ring

/-- The image over the reals of a complex vector lists the real and imaginary parts. -/
theorem subfieldVector_basisOneI (x : Fin 2 → ℂ) (i j : Fin 2) :
    subfieldVector Complex.basisOneI x (i, j) = ![(x i).re, (x i).im] j := by
  fin_cases j <;> simp [subfieldVector]

/-- The image over the reals of a complex number is the matrix of a rotation and a dilation. -/
theorem subfieldMatrix_basisOneI (z : ℂ) (i j : Fin 2) :
    subfieldMatrix Complex.basisOneI Complex.basisOneI !![z] (0, i) (0, j) =
      !![z.re, -z.im; z.im, z.re] i j := by
  fin_cases i <;> fin_cases j <;> simp [subfieldMatrix]

/-- The field with four elements has a basis `1`, `ω` over the field with two elements in which the
binary image of `ω` is the companion matrix of `X ^ 2 + X + 1`. -/
theorem exists_subfieldMatrix_galoisField :
    ∃ b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2), b 0 = 1 ∧
      ∀ i j, subfieldMatrix b b !![b 1] (0, i) (0, j) = !![0, 1; 1, 1] i j := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨ω, hω⟩ : ∃ ω : GaloisField 2 2, ω ∉ ({0, 1} : Set (GaloisField 2 2)) := by
    by_contra! h
    have := Set.ncard_le_ncard (fun x _ => h x : (Set.univ : Set (GaloisField 2 2)) ⊆ {0, 1})
    rw [Set.ncard_univ, hcard, Set.ncard_pair zero_ne_one] at this
    omega
  obtain ⟨h0, h1⟩ : ω ≠ 0 ∧ ω ≠ 1 := by simpa using hω
  have hsq : ω * ω = 1 + ω := by
    have h4 : ω ^ 4 = ω := by
      conv_rhs => rw [← FiniteField.pow_card ω, ← Nat.card_eq_fintype_card, hcard]
    have h2 : (2 : GaloisField 2 2) = 0 := CharTwo.two_eq_zero
    have : ω * (ω - 1) * (ω * ω + ω + 1) = 0 := by linear_combination h4
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero h0 (sub_ne_zero.2 h1))
    linear_combination this - (1 + ω) * h2
  have hli : LinearIndependent (ZMod 2) ![1, ω] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) s with rfl | rfl <;>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t with rfl | rfl <;> simp at hst ⊢
    · exact h0 hst
    · exact h1 (by rw [← CharTwo.add_eq_zero.1 hst])
  let b := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [GaloisField.finrank 2 two_ne_zero, Fintype.card_fin])
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = ω := by simp [b]
  refine ⟨b, hb0, fun i j => ?_⟩
  rw [subfieldMatrix]
  fin_cases j
  · change b.repr (b 1 * b 0) i = _
    rw [hb0, mul_one, b.repr_self]
    fin_cases i <;> simp
  · change b.repr (b 1 * b 1) i = _
    rw [hb1, hsq, ← hb0, ← hb1, map_add, b.repr_self, b.repr_self]
    fin_cases i <;> simp

end Published.Codes.SubfieldImageSanity
