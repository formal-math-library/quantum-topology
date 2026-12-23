/-
The shifts of the deck group at the parabolic fixed points.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic

/-!
# Shifts at the parabolic fixed points

In the coordinates at two parabolic fixed points `p` and `γ • p` an element `γ` of the group of an
oriented complete structure is a translation, and both points belong to one cusp.  The vector of
this translation, in the component of the cusp, is a shift of the group.

## Main definitions

* `SpineCalculus.cuspIndex`: the cusp of a parabolic fixed point.
* `SpineCalculus.cuspShift`: the shift of the group at its parabolic fixed points.

## Main results

* `SpineCalculus.exists_smul_eq_coord_shift`: two coordinates at a point differ by a translation.
-/

noncomputable section

open Set Matrix Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups OnePoint Manifold

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (hΓ : S.IsOriented)
  (h : S.IsCuspCoordinates m l g a b)

/-- The cusp of a parabolic fixed point. -/
def cuspIndex (p : S.Cusp) : Fin k :=
  (h.exists_coord hΓ p).choose.2

/-- A coordinate with its centre at a point is that of the point followed by a translation, and
belongs to the cusp of the point. -/
theorem exists_smul_eq_coord_shift {p : S.Cusp} {A : SL(2, ℂ)} {i : Fin k}
    (hA : moebius A ∈ S.Γ) (hp : moebiusAtInfinity (A * g i) ∞ = p.1) :
    cuspIndex hΓ h p = i ∧ ∃ w : ℂ, ∀ x,
      (A * g i) • x = h.coord hΓ p • UpperHalfSpace.shift w x := by
  obtain ⟨hB, hBp⟩ := (h.exists_coord hΓ p).choose_spec
  set B := (h.exists_coord hΓ p).choose.1
  set j := (h.exists_coord hΓ p).choose.2
  obtain ⟨hij, hmem⟩ := h.eq_of_centre_eq (i := i) (j := j) (A := B⁻¹ * A) (by
    rw [map_mul, map_inv]; exact S.Γ.mul_mem (S.Γ.inv_mem hB) hA) (by
    rw [mul_assoc, moebiusAtInfinity_mul, hp, ← hBp, moebiusAtInfinity_mul,
      moebiusAtInfinity_inv_apply])
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hmem
  refine ⟨hij.symm, w, fun x => ?_⟩
  show (A * g i) • x = (B * g j) • UpperHalfSpace.shift w x
  rw [← hij, mul_smul B, ← hw x, show moebius (B⁻¹ * A) (g i • x) = (B⁻¹ * A) • g i • x from rfl,
    mul_smul B⁻¹, smul_inv_smul, mul_smul]

/-- The vector by which an element moves the coordinate at a point to that at the image. -/
def shiftVector (γ : S.Γ) (p : S.Cusp) : ℂ :=
  ((h.coord hΓ (letI := cuspAction hΓ; γ • p))⁻¹ •
    (γ • (h.coord hΓ p • UpperHalfSpace.mk 0 1 one_pos))).z

/-- An element keeps the cusp and moves the coordinate at a point by its vector. -/
theorem smul_coord_smul (γ : S.Γ) (p : S.Cusp) :
    letI := cuspAction hΓ
    cuspIndex hΓ h (γ • p) = cuspIndex hΓ h p ∧ ∀ x, γ • (h.coord hΓ p • x) =
      h.coord hΓ (γ • p) • UpperHalfSpace.shift (shiftVector hΓ h γ p) x := by
  let := cuspAction hΓ
  obtain ⟨hA, hAp⟩ := (h.exists_coord hΓ p).choose_spec
  set A := (h.exists_coord hΓ p).choose.1
  set i := (h.exists_coord hΓ p).choose.2
  obtain ⟨hi, w, hw⟩ := exists_smul_eq_coord_shift hΓ h (p := γ • p) (i := i)
    (A := (lift hΓ).toFun γ * A) (by rw [map_mul]; exact S.Γ.mul_mem (moebius_lift_mem hΓ γ) hA)
    (by rw [mul_assoc, moebiusAtInfinity_mul, hAp]; rfl)
  have key : ∀ x, γ • (h.coord hΓ p • x) = h.coord hΓ (γ • p) • UpperHalfSpace.shift w x :=
    fun x => by
    rw [← hw, ← moebius_lift_apply hΓ, mul_assoc, mul_smul]
    rfl
  refine ⟨hi, fun x => ?_⟩
  have : shiftVector hΓ h γ p = w := by
    rw [shiftVector, key, inv_smul_smul]
    show (0 : ℂ) + w = w
    exact zero_add w
  rw [key, this]

/-- The vectors add along products. -/
theorem shiftVector_mul (γ δ : S.Γ) (p : S.Cusp) :
    shiftVector hΓ h (γ * δ) p =
      shiftVector hΓ h γ (letI := cuspAction hΓ; δ • p) + shiftVector hΓ h δ p := by
  let := cuspAction hΓ
  have key : (γ * δ) • (h.coord hΓ p • UpperHalfSpace.mk 0 1 one_pos) =
      h.coord hΓ ((γ * δ) • p) • UpperHalfSpace.shift (shiftVector hΓ h γ (δ • p))
        (UpperHalfSpace.shift (shiftVector hΓ h δ p) (UpperHalfSpace.mk 0 1 one_pos)) := by
    rw [mul_smul, (smul_coord_smul hΓ h δ p).2, (smul_coord_smul hΓ h γ (δ • p)).2, mul_smul]
  rw [shiftVector, key, inv_smul_smul]
  show 0 + shiftVector hΓ h δ p + shiftVector hΓ h γ (δ • p) = _
  ring

/-- **The shift of the group** at its parabolic fixed points. -/
def cuspShift : letI := cuspAction hΓ; Shift S.Γ S.Cusp (Fin k → ℂ) :=
  letI := cuspAction hΓ
  { shift := fun γ p => Pi.single (cuspIndex hΓ h p) (shiftVector hΓ h γ p)
    shift_mul := fun γ δ p => by
      rw [(smul_coord_smul hΓ h δ p).1, ← Pi.single_add, shiftVector_mul] }

/-- The value of the shift. -/
theorem cuspShift_apply (γ : S.Γ) (p : S.Cusp) :
    (letI := cuspAction hΓ; (cuspShift hΓ h).shift γ p) =
      Pi.single (cuspIndex hΓ h p) (shiftVector hΓ h γ p) :=
  rfl

end SpineCalculus

end
