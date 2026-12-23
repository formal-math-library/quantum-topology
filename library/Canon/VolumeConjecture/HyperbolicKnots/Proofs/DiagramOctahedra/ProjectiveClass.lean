import Canon.Hyperbolic.CuspCompactification
import Canon.Lemmas.Kleinian.ConicalCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Invertible matrices as Möbius transformations

An invertible complex matrix of size two is a multiple of one of determinant one, and so stands for
an element of `PSL(2, ℂ)`.  Conjugation and the action on the points at infinity depend on this
element only.

## Main definitions and results

* `KashaevVolumeConjecture.DiagramOctahedra.Represents`
* `KashaevVolumeConjecture.DiagramOctahedra.Represents.eq_of_smul`
* `KashaevVolumeConjecture.DiagramOctahedra.Represents.conj_eq`
-/

noncomputable section

open Matrix Hyperbolic
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DiagramOctahedra

/-- The matrix `A` stands for the element `w` of `PSL(2, ℂ)`. -/
def Represents (A : Matrix (Fin 2) (Fin 2) ℂ) (w : PSL(2, ℂ)) : Prop :=
  ∃ (g : SL(2, ℂ)) (c : ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) = c • A ∧ QuotientGroup.mk g = w

variable {A B : Matrix (Fin 2) (Fin 2) ℂ} {v w : PSL(2, ℂ)}

/-- Every invertible matrix stands for an element. -/
theorem exists_represents (h : A.det ≠ 0) : ∃ w, Represents A w := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq A.det⁻¹ two_pos
  exact ⟨_, ⟨c • A, by rw [det_smul, Fintype.card_fin, hc, inv_mul_cancel₀ h]⟩, c, rfl, rfl⟩

/-- Products of matrices stand for products. -/
theorem Represents.mul (hA : Represents A v) (hB : Represents B w) :
    Represents (A * B) (v * w) := by
  obtain ⟨g, c, hg, rfl⟩ := hA
  obtain ⟨g', c', hg', rfl⟩ := hB
  refine ⟨g * g', c * c', ?_, rfl⟩
  rw [← smul_mul_smul_comm, ← hg, ← hg']
  rfl

/-- Proportional matrices stand for the same element. -/
theorem Represents.eq_of_smul (hA : Represents A v) (hB : Represents B w) {c : ℂ} (h : A = c • B) :
    v = w := by
  obtain ⟨g, a, hg, rfl⟩ := hA
  obtain ⟨g', b, hg', rfl⟩ := hB
  have hb : b ≠ 0 := fun hb => by
    have h1 := g'.2
    rw [hg', hb, zero_smul, det_zero] at h1
    exact zero_ne_one h1
  have h1 : (g : Matrix (Fin 2) (Fin 2) ℂ) = (a * c / b) • g'.1 := by
    rw [hg, hg', h, smul_smul, smul_smul, div_mul_cancel₀ _ hb]
  rw [eq_comm, QuotientGroup.eq, Matrix.SpecialLinearGroup.mem_center_iff]
  have h2 := congrArg det h1
  rw [det_smul, g.2, g'.2, mul_one] at h2
  refine ⟨_, h2.symm, ?_⟩
  have h3 : (g'⁻¹ * g).1 = (g'⁻¹).1 * g.1 := rfl
  have h4 : (g'⁻¹).1 * g'.1 = 1 := congrArg Subtype.val (inv_mul_cancel g')
  rw [h3, h1, Matrix.mul_smul, h4, scalar_apply, smul_one_eq_diagonal]

/-- Conjugation depends on the element of `PSL(2, ℂ)` only. -/
theorem conj_eq_of_mk_eq {A B : SL(2, ℂ)}
    (h : (QuotientGroup.mk A : PSL(2, ℂ)) = QuotientGroup.mk B)
    (N : SL(2, ℂ)) : A * N * A⁻¹ = B * N * B⁻¹ := by
  have h1 := Subgroup.mem_center_iff.1 (QuotientGroup.eq.1 h) N
  calc A * N * A⁻¹ = A * (N * (A⁻¹ * B)) * B⁻¹ := by group
    _ = A * (A⁻¹ * B * N) * B⁻¹ := by rw [h1]
    _ = B * N * B⁻¹ := by group

/-- The action at infinity depends on the element of `PSL(2, ℂ)` only. -/
theorem moebiusAtInfinity_eq_of_mk_eq {A B : SL(2, ℂ)}
    (h : (QuotientGroup.mk A : PSL(2, ℂ)) = QuotientGroup.mk B)
    (p : OnePoint ℂ) : moebiusAtInfinity A p = moebiusAtInfinity B p := by
  obtain ⟨r, hr, h1⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
  have e : ∀ i j, (A⁻¹ * B) i j = scalar (Fin 2) r i j := fun i j => by rw [h1]
  have h2 : moebiusAtInfinity (A⁻¹ * B) p = p := by
    have hr' : r ≠ 0 := fun h => by simp [h] at hr
    induction p using OnePoint.rec with
    | infty => rw [moebiusAtInfinity, Kleinian.toGL_smul_infty, e]; simp
    | coe z => rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, e, e, e, e]; simp [hr']
  rw [moebiusAtInfinity, map_mul, mul_smul, map_inv, inv_smul_eq_iff] at h2
  exact h2.symm

/-- Conjugation after a change of frame. -/
theorem Represents.conj_eq {C : Matrix (Fin 2) (Fin 2) ℂ} {w : PSL(2, ℂ)}
    (hC : Represents C w) {A B N N' : SL(2, ℂ)} (h : QuotientGroup.mk A = QuotientGroup.mk B * w)
    (hN : C * N'.1 = N.1 * C) : A * N' * A⁻¹ = B * N * B⁻¹ := by
  obtain ⟨g, c, hg, rfl⟩ := hC
  have h1 : g * N' = N * g := Subtype.ext (show g.1 * N'.1 = N.1 * g.1 by
    rw [hg, smul_mul, hN, Matrix.mul_smul])
  rw [conj_eq_of_mk_eq (B := B * g) h, mul_assoc B, h1]
  group

/-- The points at infinity after a change of frame. -/
theorem Represents.moebiusAtInfinity_eq {C : Matrix (Fin 2) (Fin 2) ℂ}
    {w : PSL(2, ℂ)} (hC : Represents C w) {A B : SL(2, ℂ)}
    (h : QuotientGroup.mk A = QuotientGroup.mk B * w) {p q : OnePoint ℂ}
    (hp : ∀ (g : SL(2, ℂ)) (c : ℂ), c ≠ 0 → g.1 = c • C → moebiusAtInfinity g p = q) :
    moebiusAtInfinity A p = moebiusAtInfinity B q := by
  obtain ⟨g, c, hg, rfl⟩ := hC
  have hc : c ≠ 0 := fun hc => by
    have h1 := g.2
    rw [hg, hc, zero_smul, det_zero] at h1
    exact zero_ne_one h1
  rw [moebiusAtInfinity_eq_of_mk_eq (B := B * g) h, ← hp g c hc hg]
  simp only [moebiusAtInfinity, map_mul, mul_smul]

section Points

variable {g : SL(2, ℂ)} {c : ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ} (hc : c ≠ 0) (hg : g.1 = c • C)

include hg

/-- The pole of the Möbius transformation of a matrix. -/
theorem moebiusAtInfinity_coe_eq_infty_of_smul {z : ℂ} (h0 : C 1 0 * z + C 1 1 = 0) :
    moebiusAtInfinity g (z : OnePoint ℂ) = ∞ := by
  have e : ∀ i j, g i j = c * C i j := fun i j => congrFun (congrFun hg i) j
  rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, e, e, mul_assoc, ← mul_add, h0, mul_zero,
    if_pos rfl]

include hc

/-- The image of a complex number that is not the pole. -/
theorem moebiusAtInfinity_coe_of_smul {z w : ℂ} (h0 : C 1 0 * z + C 1 1 ≠ 0)
    (h : C 0 0 * z + C 0 1 = w * (C 1 0 * z + C 1 1)) :
    moebiusAtInfinity g (z : OnePoint ℂ) = w := by
  have e : ∀ i j, g i j = c * C i j := fun i j => congrFun (congrFun hg i) j
  rw [moebiusAtInfinity, Kleinian.toGL_smul_coe, e, e, e, e, mul_assoc, ← mul_add, mul_assoc,
    ← mul_add, if_neg (mul_ne_zero hc h0), h, mul_div_mul_left _ _ hc, mul_div_cancel_right₀ _ h0]

/-- The image of `∞`. -/
theorem moebiusAtInfinity_infty_of_smul {w : ℂ} (h0 : C 1 0 ≠ 0) (h : C 0 0 = w * C 1 0) :
    moebiusAtInfinity g ∞ = w := by
  have e : ∀ i j, g i j = c * C i j := fun i j => congrFun (congrFun hg i) j
  rw [moebiusAtInfinity, Kleinian.toGL_smul_infty, e, e, if_neg (mul_ne_zero hc h0), h,
    mul_div_mul_left _ _ hc, mul_div_cancel_right₀ _ h0]

end Points

end KashaevVolumeConjecture.DiagramOctahedra

end
