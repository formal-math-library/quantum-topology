import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Coordinates in which inner products are standard

Orthonormalising the standard basis, one vector after the other, gives for each inner product of
some coordinates a basis orthonormal for it, by one map which is smooth in the inner product.  So
coordinates in which the inner products of a smooth family are standard are chosen at each
parameter from the inner product there alone, and they are smooth.

## Main definitions

* `TangleGeneral.Higher.orthoBasis G`: the orthonormal basis, as the columns of a matrix.
* `TangleGeneral.Higher.orthoRead G`, `orthoLift G`: the coordinates and their inverse.

## Main results

* `TangleGeneral.Higher.transpose_orthoBasis_mul_mul`: the basis is orthonormal.
* `TangleGeneral.Higher.orthoRead_dotProduct`: in the coordinates the product is standard.
* `TangleGeneral.Higher.contDiff_orthoRead`: smoothness.
-/

open Matrix Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {d : ℕ}

/-- Orthonormal vectors on the first coordinates, smooth in the inner product. -/
theorem exists_contDiffOn_orthonormal :
    ∀ m ≤ d, ∃ q : Fin m → (Fin d → Fin d → ℝ) → Fin d → ℝ,
      (∀ a, ContDiffOn ℝ ∞ (q a) {G | (Matrix.of G).PosDef}) ∧
      (∀ a G (r : Fin d), m ≤ (r : ℕ) → q a G r = 0) ∧
      ∀ G, (Matrix.of G).PosDef → ∀ a b, q a G ⬝ᵥ Matrix.of G *ᵥ q b G =
        if a = b then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun _ _ a ↦ a.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨q, hq, hq₀, hqo⟩ := ih (by omega)
    set O := {G : Fin d → Fin d → ℝ | (Matrix.of G).PosDef}
    have hdot : ∀ {u v : (Fin d → Fin d → ℝ) → Fin d → ℝ}, ContDiffOn ℝ ∞ u O →
        ContDiffOn ℝ ∞ v O → ContDiffOn ℝ ∞ (fun G ↦ u G ⬝ᵥ Matrix.of G *ᵥ v G) O := by
      intro u v hu hv
      simp only [dotProduct, mulVec, Matrix.of_apply]
      exact ContDiffOn.sum fun a _ ↦ ((contDiff_apply ℝ ℝ a).comp_contDiffOn hu).mul
        (ContDiffOn.sum fun b _ ↦ (contDiff_apply_apply ℝ ℝ a b).contDiffOn.mul
          ((contDiff_apply ℝ ℝ b).comp_contDiffOn hv))
    set e : Fin d → ℝ := Pi.single ⟨m, hm⟩ 1 with he
    set v : (Fin d → Fin d → ℝ) → Fin d → ℝ := fun G ↦
      e - ∑ a, (q a G ⬝ᵥ Matrix.of G *ᵥ e) • q a G with hv
    have hvs : ContDiffOn ℝ ∞ v O := contDiffOn_const.sub (ContDiffOn.sum fun a _ ↦
      (hdot (hq a) contDiffOn_const).smul (hq a))
    have hne : ∀ G, v G ≠ 0 := fun G h ↦ by
      have := congrFun h ⟨m, hm⟩
      simp [hv, he, fun a ↦ hq₀ a G ⟨m, hm⟩ le_rfl] at this
    have horth : ∀ G, (Matrix.of G).PosDef → ∀ a,
        q a G ⬝ᵥ Matrix.of G *ᵥ v G = 0 ∧ v G ⬝ᵥ Matrix.of G *ᵥ q a G = 0 := by
      intro G hG a
      have h : q a G ⬝ᵥ Matrix.of G *ᵥ v G = 0 := by
        simp [hv, mulVec_sub, mulVec_sum, mulVec_smul, dotProduct_sub, dotProduct_sum, hqo G hG]
      refine ⟨h, ?_⟩
      have hs : (Matrix.of G)ᵀ = Matrix.of G := by
        simpa [conjTranspose_eq_transpose_of_trivial] using hG.1.eq
      rwa [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
    have hpos : ∀ G, (Matrix.of G).PosDef → 0 < v G ⬝ᵥ Matrix.of G *ᵥ v G :=
      fun G hG ↦ by simpa using hG.dotProduct_mulVec_pos (hne G)
    refine ⟨Fin.snoc q fun G ↦ (√(v G ⬝ᵥ Matrix.of G *ᵥ v G))⁻¹ • v G, fun a ↦ ?_,
      fun a G r hr ↦ ?_, fun G hG a b ↦ ?_⟩
    · induction a using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact (((hdot hvs hvs).sqrt fun G hG ↦ (hpos G hG).ne').inv fun G hG ↦
          (Real.sqrt_pos.2 (hpos G hG)).ne').smul hvs
      | cast a => simpa using hq a
    · induction a using Fin.lastCases with
      | last =>
        have hne' : r ≠ ⟨m, hm⟩ := fun h ↦ by subst h; simp at hr
        simp [hv, he, Pi.single_eq_of_ne hne', fun a ↦ hq₀ a G r (by omega)]
      | cast a => simpa using hq₀ a G r (by omega)
    · induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            if_pos]
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos G hG).le,
            inv_mul_cancel₀ (hpos G hG).ne']
        | cast b => simp [(horth G hG b).2, (Fin.castSucc_lt_last b).ne']
      | cast a =>
        induction b using Fin.lastCases with
        | last => simp [mulVec_smul, (horth G hG a).1, (Fin.castSucc_lt_last a).ne]
        | cast b => simp [hqo G hG, Fin.castSucc_inj]

/-- **A basis orthonormal for an inner product**, as the columns of a matrix. -/
def orthoBasis (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r a ↦ (exists_contDiffOn_orthonormal d le_rfl).choose a (Matrix.of.symm G) r

/-- **It is orthonormal.** -/
theorem transpose_orthoBasis_mul_mul {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    (orthoBasis G)ᵀ * G * orthoBasis G = 1 := by
  obtain ⟨-, -, ho⟩ := (exists_contDiffOn_orthonormal (d := d) d le_rfl).choose_spec
  ext a b
  rw [one_apply, ← ho (Matrix.of.symm G) (by simpa using hG) a b]
  simp only [orthoBasis, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, Matrix.of_symm_apply]
  exact Finset.sum_comm

/-- It is smooth in the inner product. -/
theorem contDiff_orthoBasis {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : P → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ a b, ContDiff ℝ ∞ fun u ↦ G u a b)
    (hpos : ∀ u, (G u).PosDef) (r a : Fin d) :
    ContDiff ℝ ∞ fun u ↦ orthoBasis (G u) r a := by
  obtain ⟨hq, -, -⟩ := (exists_contDiffOn_orthonormal (d := d) d le_rfl).choose_spec
  exact (contDiff_apply ℝ ℝ r).comp ((hq a).comp_contDiff
    (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ hG i j) fun u ↦ by simpa using hpos u)

/-- **The coordinates in the basis.** -/
def orthoRead (G : Matrix (Fin d) (Fin d) ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap ((orthoBasis G)ᵀ * G).mulVecLin

/-- **The vectors with given coordinates.** -/
def orthoLift (G : Matrix (Fin d) (Fin d) ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (orthoBasis G).mulVecLin

section Pointwise

variable {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef)
include hG

/-- The coordinates of a vector with given coordinates. -/
theorem orthoRead_orthoLift (x : Fin d → ℝ) : orthoRead G (orthoLift G x) = x := by
  show ((orthoBasis G)ᵀ * G) *ᵥ (orthoBasis G *ᵥ x) = x
  rw [mulVec_mulVec, transpose_orthoBasis_mul_mul hG, one_mulVec]

/-- A vector is that with its coordinates. -/
theorem orthoLift_orthoRead (y : Fin d → ℝ) : orthoLift G (orthoRead G y) = y := by
  show orthoBasis G *ᵥ (((orthoBasis G)ᵀ * G) *ᵥ y) = y
  rw [mulVec_mulVec, mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul hG), one_mulVec]

/-- **In the coordinates the product is standard.** -/
theorem orthoRead_dotProduct (u w : Fin d → ℝ) :
    orthoRead G u ⬝ᵥ orthoRead G w = u ⬝ᵥ G *ᵥ w := by
  have hs : Gᵀ = G := by simpa [conjTranspose_eq_transpose_of_trivial] using hG.1.eq
  show ((orthoBasis G)ᵀ * G) *ᵥ u ⬝ᵥ ((orthoBasis G)ᵀ * G) *ᵥ w = _
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_mul, transpose_transpose,
    hs, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc (orthoBasis G),
    show orthoBasis G * (orthoBasis G)ᵀ * G = 1 by
      rw [Matrix.mul_assoc]; exact mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul hG),
    Matrix.mul_one, dotProduct_comm]

end Pointwise

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A map given by a matrix with smooth entries is smooth. -/
theorem contDiff_toContinuousLinearMap_mulVecLin {m : ℕ} {M : P → Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ a b, ContDiff ℝ ∞ fun u ↦ M u a b) :
    ContDiff ℝ ∞ fun u ↦ LinearMap.toContinuousLinearMap (M u).mulVecLin := by
  refine contDiff_clm_apply_iff.2 fun x ↦ contDiff_pi.2 fun a ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, mulVec, dotProduct]
  exact ContDiff.sum fun b _ ↦ (hM a b).mul contDiff_const

variable {G : P → Matrix (Fin d) (Fin d) ℝ} (hG : ∀ a b, ContDiff ℝ ∞ fun u ↦ G u a b)
  (hpos : ∀ u, (G u).PosDef)
include hG hpos

/-- **The coordinates are smooth** in the inner product. -/
theorem contDiff_orthoRead : ContDiff ℝ ∞ fun u ↦ orthoRead (G u) := by
  refine contDiff_toContinuousLinearMap_mulVecLin fun a b ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply]
  exact ContDiff.sum fun r _ ↦ (contDiff_orthoBasis hG hpos r a).mul (hG r b)

end TangleGeneral.Higher
