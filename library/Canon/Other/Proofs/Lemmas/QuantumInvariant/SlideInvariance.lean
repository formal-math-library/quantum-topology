import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySmallDiagrams
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SurgeryValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.KirbyValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideValue

/-!
# When two framed links have the same value

The value `τ_ζ` at `z` is read from the bracket in space threaded with the Kirby colour at `-z`
and from the inertia of the linking matrix. So two framed links with congruent linking matrices
and equal such brackets have the same values.

## Main results

* `Canon.IntegralForm.indices_eq_of_congruence`
* `Canon.SpatialFramedLink.isWRTValue_iff_of_threadValue_eq`, `isThetaValue_iff_of_threadValue_eq`
-/

noncomputable section

open Matrix
open scoped Manifold

namespace Canon

namespace IntegralForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A change of basis over the integers keeps the indices of inertia. -/
lemma indices_eq_of_congruence (A P : Matrix n n ℤ) (hP : IsUnit P.det) :
    sigPos (realForm (Pᵀ * A * P)) = sigPos (realForm A) ∧
      sigNeg (realForm (Pᵀ * A * P)) = sigNeg (realForm A) := by
  set Q : Matrix n n ℝ := P.map (Int.cast : ℤ → ℝ)
  have hQ : IsUnit Q.det := by
    rw [show Q.det = ((P.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) P).symm]
    exact hP.map (Int.castRingHom ℝ)
  have e : QuadraticMap.Equivalent (realForm (Pᵀ * A * P)) (realForm A) := by
    refine ⟨⟨Q.toLinearEquiv' ((isUnit_iff_isUnit_det Q).2 hQ).invertible, fun x => ?_⟩⟩
    have hform : ∀ (B : Matrix n n ℤ) y,
        realForm B y = y ⬝ᵥ (B.map (Int.cast : ℤ → ℝ) *ᵥ y) := fun B y => by
      rw [realForm_apply]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.map_apply]
    rw [hform, hform]
    show (Q *ᵥ x) ⬝ᵥ (A.map Int.cast *ᵥ (Q *ᵥ x)) = _
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, ← Matrix.mul_assoc]
    refine congrArg (fun M : Matrix n n ℝ => x ⬝ᵥ (M *ᵥ x)) ?_
    rw [← Matrix.transpose_map]
    ext i j
    simp [Q, Matrix.mul_apply]
  exact ⟨e.sigPos_eq, e.sigNeg_eq⟩

end IntegralForm

namespace Skein.Slide

open Polynomial

/-- The Kirby colour of the slide has the coefficients `⟨e_j⟩` of the Kirby bracket. -/
lemma kirbyPolynomial_eq_sum (a : ℂˣ) (r : ℕ) :
    kirbyPolynomial a r = ∑ i : Fin (r - 1), bracketEval a (unknotColourValue i) •
      Chebyshev.S ℂ ((i : ℕ) : ℤ) := by
  rw [kirbyPolynomial, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  generalize (i : ℕ) = j
  set d := bracketEval a circleValue
  have hd : d = -(((a⁻¹ ^ 2 : ℂˣ) : ℂ) + ((a⁻¹ ^ 2 : ℂˣ)⁻¹ : ℂˣ)) := by
    rw [show d = _ from bracketEval_circleValue a, inv_pow, inv_inv, zpow_neg, zpow_ofNat,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    ring
  induction j using Nat.twoStepInduction with
  | zero => simp [kirbyWeight, weight_zero, unknotColourValue]
  | one =>
    show _ = bracketEval a ((Chebyshev.S _ ((1 : ℕ) : ℤ)).eval circleValue)
    rw [Nat.cast_one, Chebyshev.S_one, eval_X, show bracketEval a circleValue = d from rfl, hd]
    simp [kirbyWeight, weight, add_comm]
  | more j h₀ h₁ =>
    have hS : bracketEval a (unknotColourValue (j + 2)) =
        d * bracketEval a (unknotColourValue (j + 1)) - bracketEval a (unknotColourValue j) := by
      simp only [unknotColourValue, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
        Chebyshev.S_add_two, eval_sub, eval_mul, eval_X, map_sub, map_mul, d]
    rw [hS, ← h₀, ← h₁, hd]
    simp only [kirbyWeight, weight_add_two, one_pow, one_mul, pow_succ]
    ring

end Skein.Slide

namespace SpatialFramedLink

open Skein.SpaceBracket Skein.Slide

/-- Two framed links have the same values `τ_ζ` at all roots of unity. -/
def HasSameWRTValues (A B : SpatialFramedLink) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ z : ℂˣ, IsPrimitiveRoot (z : ℂ) (4 * r) →
    ∀ x, A.IsWRTValue r z x ↔ B.IsWRTValue r z x

variable {F G : SpatialFramedLink}

/-- Diagrams of framed links with congruent linking matrices have equal indices of inertia. -/
lemma indices_eq_of_congruence (e : Fin F.numComponents ≃ Fin G.numComponents)
    {P : Matrix (Fin F.numComponents) (Fin F.numComponents) ℤ} (hP : IsUnit P.det)
    (hG : G.linkingMatrix.submatrix e e = Pᵀ * F.linkingMatrix * P) {D E : LinkDiagram}
    (hD : D.RepresentsFramed F) (hE : E.RepresentsFramed G) :
    E.positiveIndex = D.positiveIndex ∧ E.negativeIndex = D.negativeIndex := by
  rw [hE.indices_eq_inertia.1, hE.indices_eq_inertia.2, hD.indices_eq_inertia.1,
    hD.indices_eq_inertia.2]
  have h₁ := IntegralForm.indices_eq_of_congruence F.linkingMatrix P hP
  rw [← hG] at h₁
  have h₂ := IntegralForm.indices_eq_of_apply_eq (A := G.linkingMatrix.submatrix e e)
    (B := G.linkingMatrix) one_pos e 1 fun a b => by simp
  exact ⟨h₂.1.symm.trans h₁.1, h₂.2.symm.trans h₁.2⟩

/-- Framed links with congruent linking matrices and equal brackets threaded with the Kirby colour
at `-z` have the same values. -/
theorem isWRTValue_iff_of_threadValue_eq (e : Fin F.numComponents ≃ Fin G.numComponents)
    {P : Matrix (Fin F.numComponents) (Fin F.numComponents) ℤ} (hP : IsUnit P.det)
    (hG : G.linkingMatrix.submatrix e e = Pᵀ * F.linkingMatrix * P) (r : ℕ) (z : ℂˣ)
    (h : threadValue (-z) G.toFramedLink (fun _ => kirbyPolynomial (-z) r) =
      threadValue (-z) F.toFramedLink fun _ => kirbyPolynomial (-z) r) (x : ℂ) :
    G.IsWRTValue r z x ↔ F.IsWRTValue r z x := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨E, hE⟩ := G.exists_representsFramed
  rw [hE.isWRTValue_iff, hD.isWRTValue_iff]
  suffices hv : E.wrtValue r z = D.wrtValue r z by rw [hv]
  by_cases hr : r = 1
  · simp [LinkDiagram.wrtValue, hr]
  have hi := indices_eq_of_congruence e hP hG hD hE
  obtain ⟨_, hD', -⟩ := id hD
  obtain ⟨_, hE', -⟩ := id hE
  rw [LinkDiagram.wrtValue, LinkDiagram.wrtValue, if_neg hr, if_neg hr, hi.1, hi.2,
    hE'.bracketEval_kirbyJones, hD'.bracketEval_kirbyJones, hD.bracketEval_kirbyBracket_eq,
    hE.bracketEval_kirbyBracket_eq, ← kirbyPolynomial_eq_sum, h]

/-- Framed links with congruent linking matrices and equal brackets threaded with the Kirby colour
of the first `(p - 1) / 2` colours have the same values `θ_p`. -/
theorem isThetaValue_iff_of_threadValue_eq (e : Fin F.numComponents ≃ Fin G.numComponents)
    {P : Matrix (Fin F.numComponents) (Fin F.numComponents) ℤ} (hP : IsUnit P.det)
    (hG : G.linkingMatrix.submatrix e e = Pᵀ * F.linkingMatrix * P) (p : ℕ) (a : ℂˣ)
    (h : threadValue a G.toFramedLink (fun _ => kirbyPolynomial a ((p - 1) / 2 + 1)) =
      threadValue a F.toFramedLink fun _ => kirbyPolynomial a ((p - 1) / 2 + 1)) (x : ℂ) :
    G.IsThetaValue p a x ↔ F.IsThetaValue p a x := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨E, hE⟩ := G.exists_representsFramed
  rw [hE.isThetaValue_iff, hD.isThetaValue_iff]
  suffices hv : E.thetaValue p a = D.thetaValue p a by rw [hv]
  obtain ⟨hpos, hneg⟩ := indices_eq_of_congruence e hP hG hD hE
  rw [LinkDiagram.thetaValue, LinkDiagram.thetaValue, hpos, hneg, hD.bracketEval_kirbyBracket_eq,
    hE.bracketEval_kirbyBracket_eq]
  have hN : ∀ N : ℕ, kirbyPolynomial a (N + 1) = ∑ i : Fin N,
      bracketEval a (unknotColourValue i) • Polynomial.Chebyshev.S ℂ ((i : ℕ) : ℤ) :=
    fun N => kirbyPolynomial_eq_sum a (N + 1)
  rw [hN] at h
  rw [h]

end SpatialFramedLink

end Canon
