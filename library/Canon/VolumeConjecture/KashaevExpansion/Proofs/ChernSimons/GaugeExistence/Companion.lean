/-
The second column of a gauge from its first column.
-/
import Canon.Hyperbolic.ChernSimons
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Canon.Lemmas.Hyperbolic.SpinLift.Transport

/-!
# The companion of a vector at a point of the half-space

At a point of hyperbolic space carried from the base point by the matrix `A`, the companion of a
vector `u` is `A R (A⁻¹ u)`, where `R (a, b) = (-b̄, ā)`, divided by `|A⁻¹ u|²`.  It does not
depend on `A`, it makes a matrix of determinant one with `u`, and it commutes with the action
of `SL(2, ℂ)`.

## Main definitions

* `VolumeConjecture.Expansion.companionForm`, `VolumeConjecture.Expansion.companion`

## Main results

* `VolumeConjecture.Expansion.companion_moebius`
* `VolumeConjecture.Expansion.contDiffAt_companion`
* `VolumeConjecture.Expansion.det_companion`
-/

noncomputable section

open Matrix
open scoped MatrixGroups ContDiff ComplexConjugate

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The squared length `|A⁻¹ u|²` at the point with coordinates `y`. -/
def companionForm (y : ℂ × ℝ) (u : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (u 0 - y.1 * u 1) / y.2 + y.2 * Complex.normSq (u 1)

/-- The vector that completes `u` at the point with coordinates `y`. -/
def companion (y : ℂ × ℝ) (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ((companionForm y u)⁻¹ : ℂ) •
    ![-(y.2 : ℂ) * conj (u 1) + y.1 * conj (u 0 - y.1 * u 1) / y.2,
      conj (u 0 - y.1 * u 1) / y.2]

/-- The squared length of a nonzero vector is positive. -/
theorem companionForm_pos {y : ℂ × ℝ} (hy : 0 < y.2) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    0 < companionForm y u := by
  rcases eq_or_ne (u 1) 0 with h | h
  · have h0 : u 0 ≠ 0 := fun h0 => hu (funext fun i => by fin_cases i <;> assumption)
    simp only [companionForm, h, mul_zero, sub_zero, map_zero, add_zero]
    exact div_pos (Complex.normSq_pos.2 h0) hy
  · exact add_pos_of_nonneg_of_pos (div_nonneg (Complex.normSq_nonneg _) hy.le)
      (mul_pos hy (Complex.normSq_pos.2 h))

/-- A vector and its companion have determinant one. -/
theorem det_companion {y : ℂ × ℝ} (hy : 0 < y.2) {u : Fin 2 → ℂ} (hu : u ≠ 0) :
    u 0 * companion y u 1 - companion y u 0 * u 1 = 1 := by
  have hN : (companionForm y u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (companionForm_pos hy hu).ne'
  have ht : (y.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  simp only [companion, Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one]
  field_simp
  simp only [companionForm, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    ← Complex.mul_conj]
  field_simp
  ring

/-- The rotation `(a, b) ↦ (-b̄, ā)`. -/
def rotateVec (w : Fin 2 → ℂ) : Fin 2 → ℂ := ![-conj (w 1), conj (w 0)]

/-- A product of two matrices of `SL(2, ℂ)` acts on vectors one factor after the other. -/
theorem coe_mul_mulVec (A B : SL(2, ℂ)) (w : Fin 2 → ℂ) :
    ((A * B : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w =
      (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) :=
  (mulVec_mulVec _ _ _).symm

/-- A matrix that fixes the base point commutes with the rotation and keeps the length. -/
theorem rotateVec_mulVec (U : SL(2, ℂ)) (hU : moebius U basePoint = basePoint) (w : Fin 2 → ℂ) :
    rotateVec ((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) =
        (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rotateVec w ∧
      (Complex.normSq (((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) 0) : ℂ) +
          Complex.normSq (((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) 1) =
        Complex.normSq (w 0) + Complex.normSq (w 1) := by
  obtain ⟨hu, -⟩ := mem_specialUnitaryGroup_iff.1 ((moebius_basePoint_eq_iff U).1 hU)
  have hdet : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
    have := U.det_coe
    rwa [det_fin_two] at this
  rw [mem_unitaryGroup_iff'] at hu
  have e00 := congrFun (congrFun hu 0) 0
  have e01 := congrFun (congrFun hu 0) 1
  have e11 := congrFun (congrFun hu 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.star_def,
    Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at e00 e01 e11
  have h11 : U 1 1 = conj (U 0 0) := by
    linear_combination conj (U 0 0) * hdet + (U 1 0) * e01 - (U 1 1) * e00
  have h10 : U 1 0 = -conj (U 0 1) := by
    have h01 : U 0 1 = -conj (U 1 0) := by
      linear_combination -conj (U 1 0) * hdet + (U 0 0) * e01 - (U 0 1) * e00
    rw [h01, map_neg, Complex.conj_conj, neg_neg]
  refine ⟨funext fun i => ?_, ?_⟩
  · fin_cases i <;> simp [rotateVec, mulVec, dotProduct, Fin.sum_univ_two, h11, h10]
    ring
  · have hd : U 0 0 * conj (U 0 0) + U 0 1 * conj (U 0 1) = 1 := by
      rw [h11, h10] at hdet
      linear_combination hdet
    simp only [← Complex.mul_conj, mulVec, dotProduct, Fin.sum_univ_two, h11, h10, map_add,
      map_mul, map_neg, Complex.conj_conj]
    linear_combination (w 0 * conj (w 0) + w 1 * conj (w 1)) * hd

/-- The companion from any matrix that carries the base point to the point. -/
theorem companion_eq_of_moebius (A : SL(2, ℂ)) {u w : Fin 2 → ℂ}
    (hAw : (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = u) :
    companion (coords (moebius A basePoint)) u =
      ((Complex.normSq (w 0) : ℂ) + Complex.normSq (w 1))⁻¹ •
        ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ rotateVec w) := by
  set p := moebius A basePoint with hp
  set T := toPointMatrix p with hT
  obtain ⟨U, hA⟩ : ∃ U, A = T * U := ⟨T⁻¹ * A, (mul_inv_cancel_left T A).symm⟩
  have hU : moebius U basePoint = basePoint := by
    refine (moebius T).injective ?_
    show moebius T (moebius U basePoint) = moebius T basePoint
    rw [moebius_toPointMatrix, hp, hA, map_mul]
    rfl
  rw [hA, coe_mul_mulVec] at hAw ⊢
  obtain ⟨hr, hn⟩ := rotateVec_mulVec U hU w
  rw [← hr, ← hn]
  generalize (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = x at hAw ⊢
  subst hAw
  set s : ℂ := (Real.sqrt p.t : ℂ) with hsdef
  have hs0 : s ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p.t_pos).ne'
  have hs2 : (p.t : ℂ) = s * s := by
    rw [hsdef, ← Complex.ofReal_mul, Real.mul_self_sqrt p.t_pos.le]
  have hconjs : conj s = s := Complex.conj_ofReal _
  have hu0 : ((T : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) 0 = s * x 0 + p.z / s * x 1 := by
    simp [hT, toPointMatrix, mulVec, dotProduct, Fin.sum_univ_two, ← hsdef]
  have hu1 : ((T : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) 1 = s⁻¹ * x 1 := by
    simp [hT, toPointMatrix, mulVec, dotProduct, Fin.sum_univ_two, ← hsdef]
  have hq : ((T : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) 0 -
      p.z * ((T : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) 1 = s * x 0 := by
    rw [hu0, hu1]
    field_simp
    ring
  have hform : (companionForm (coords p) ((T : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x) : ℂ) =
      Complex.normSq (x 0) + Complex.normSq (x 1) := by
    simp only [companionForm, coords, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      ← Complex.mul_conj]
    rw [hq, hu1, hs2]
    simp only [map_mul, map_inv₀, hconjs]
    field_simp
  simp only [companion, hform]
  congr 1
  funext i
  fin_cases i <;>
    simp [hT, toPointMatrix, rotateVec, mulVec, dotProduct, Fin.sum_univ_two, ← hsdef, coords,
      hs2, hconjs] <;>
    field_simp <;> ring

/-- The companion commutes with the action of `SL(2, ℂ)`. -/
theorem companion_moebius (B : SL(2, ℂ)) (p : UpperHalfSpace) (u : Fin 2 → ℂ) :
    companion (coords (moebius B p)) ((B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) =
      (B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ companion (coords p) u := by
  set T := toPointMatrix p
  obtain ⟨w, rfl⟩ : ∃ w, (T : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = u :=
    ⟨(↑(T⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u, by
      rw [← coe_mul_mulVec, mul_inv_cancel]
      exact one_mulVec u⟩
  rw [← moebius_toPointMatrix p,
    show moebius B (moebius T basePoint) = moebius (B * T) basePoint by rw [map_mul]; rfl,
    companion_eq_of_moebius T (rfl : _ = _), mulVec_smul,
    companion_eq_of_moebius (B * T) (w := w)
      (coe_mul_mulVec B T w), coe_mul_mulVec]

/-- The companion of a smooth nowhere vanishing field is smooth. -/
theorem contDiffAt_companion {v : ℂ × ℝ → Fin 2 → ℂ} {y : ℂ × ℝ} (hy : 0 < y.2)
    (hv : ContDiffAt ℝ ∞ v y) (h0 : v y ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => companion x (v x)) y := by
  have hc : ∀ {f : ℂ × ℝ → ℂ}, ContDiffAt ℝ ∞ f y → ContDiffAt ℝ ∞ (fun x => conj (f x)) y :=
    fun hf => Complex.conjCLE.contDiff.contDiffAt.comp y hf
  have hn : ∀ {f : ℂ × ℝ → ℂ}, ContDiffAt ℝ ∞ f y →
      ContDiffAt ℝ ∞ (fun x => Complex.normSq (f x)) y := fun {f} hf => by
    simp only [Complex.normSq_apply]
    have hr := Complex.reCLM.contDiff.contDiffAt.comp y hf
    have hi := Complex.imCLM.contDiff.contDiffAt.comp y hf
    exact (hr.mul hr).add (hi.mul hi)
  have hv' := contDiffAt_pi.1 hv
  have ht : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ => (x.2 : ℂ)) y :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffAt
  have hz : ContDiffAt ℝ ∞ (fun x : ℂ × ℝ => x.1) y := contDiff_fst.contDiffAt
  have htne : (y.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  have hq := (hv' 0).sub (hz.mul (hv' 1))
  have hN : ContDiffAt ℝ ∞ (fun x => ((companionForm x (v x) : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      (((hn hq).div contDiff_snd.contDiffAt hy.ne').add
        (contDiff_snd.contDiffAt.mul (hn (hv' 1))))
  refine contDiffAt_pi.2 fun i => ?_
  simp only [companion, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  refine (hN.inv (Complex.ofReal_ne_zero.2 (companionForm_pos hy h0).ne')).mul ?_
  fin_cases i
  · exact (ht.neg.mul (hc (hv' 1))).add ((hz.mul (hc hq)).mul (ht.inv htne))
  · exact (hc hq).mul (ht.inv htne)

end VolumeConjecture.Expansion
