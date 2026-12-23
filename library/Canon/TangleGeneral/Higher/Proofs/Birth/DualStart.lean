import Canon.TangleGeneral.Higher.Proofs.Birth.DualStage
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.RestartFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.RowScale

/-!
# The start of a move to another framing

A form of the shape of a model depends only on the lengths of the coordinates and on the values of
the rows.  So the zoomed end of a straight move is the start of a straight move in any coordinates
of the same lengths in which rows with factors take the same values, and the frame of such a move
from rows with factors ends at the start of a move of dual framings with these rows.

## Main results

* `TangleGeneral.Higher.StraightFrame.timedHeight_zero_eq_zoomed`: **the start at a zoomed end.**
* `TangleGeneral.Higher.DualFields.timedHeight_restartFrame_one`: the end of a restarted frame.
* `TangleGeneral.Higher.FrameChoice.graph_one_eq_dual_zero`: **the join with a move of framings.**
-/

open Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Values

variable {d j : ℕ} {B B' : Matrix (Fin j) (Fin d) ℝ}

/-- **The values of a model at an axis on which the rows read a multiple of a unit vector.** -/
theorem dotProduct_birthModelForm_of_single (hB : IsUnit (B * Bᵀ).det) (ε : ℝ) {v : Fin d → ℝ}
    {b : Fin j} {c : ℝ} (hc : c ≠ 0) (hv : B *ᵥ v = c • Pi.single b 1) (x : Fin d → ℝ) :
    x ⬝ᵥ birthModelForm ε B v *ᵥ x =
      (x - rowProjection B *ᵥ x) ⬝ᵥ (x - rowProjection B *ᵥ x) -
        ε * (B *ᵥ x ⬝ᵥ B *ᵥ x - (B *ᵥ x) b * (B *ᵥ x) b) := by
  rw [dotProduct_birthModelForm, dotProduct_slopeModel hB, hv]
  simp only [smul_dotProduct, dotProduct_smul, single_dotProduct, smul_eq_mul, Pi.single_eq_same,
    one_mul]
  field_simp
  ring

/-- **Coordinates of the same lengths in which the rows take the same values have the same
distances to the spans of the rows.** -/
theorem sub_rowProjection_dotProduct_eq (hB : IsUnit (B * Bᵀ).det) (hB' : IsUnit (B' * B'ᵀ).det)
    {p q : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)} (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hlen : ∀ z, p z ⬝ᵥ p z = q z ⬝ᵥ q z)
    (hrows : ∀ z, B *ᵥ p z = B' *ᵥ q z) (z : Fin d → ℝ) :
    (p z - rowProjection B *ᵥ p z) ⬝ᵥ (p z - rowProjection B *ᵥ p z) =
      (q z - rowProjection B' *ᵥ q z) ⬝ᵥ (q z - rowProjection B' *ᵥ q z) := by
  have hdot : ∀ u w, p u ⬝ᵥ p w = q u ⬝ᵥ q w := fun u w ↦ by
    have h := hlen (u + w)
    simp only [map_add, add_dotProduct, dotProduct_add, hlen u, hlen w,
      dotProduct_comm (p w) (p u), dotProduct_comm (q w) (q u)] at h
    linarith
  have hperp : ∀ {A : Matrix (Fin j) (Fin d) ℝ} (x y : Fin d → ℝ), A *ᵥ y = 0 →
      rowProjection A *ᵥ x ⬝ᵥ y = 0 := fun {A} x y hy ↦ by
    rw [rowProjection_dotProduct, rowProjection, ← mulVec_mulVec, hy, mulVec_zero, dotProduct_zero]
  have hker : ∀ {A : Matrix (Fin j) (Fin d) ℝ}, IsUnit (A * Aᵀ).det → ∀ x,
      A *ᵥ (x - rowProjection A *ᵥ x) = 0 := fun {A} hA x ↦ by
    rw [mulVec_sub, rowProjection, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hA, Matrix.one_mul, sub_self]
  obtain ⟨z₀, hz₀⟩ := hq (q z - rowProjection B' *ᵥ q z)
  obtain ⟨z₁, hz₁⟩ := hp (p z - rowProjection B *ᵥ p z - p z₀)
  have h₀ : B *ᵥ p z₀ = 0 := by rw [hrows, hz₀, hker hB']
  have h₁ : B' *ᵥ q z₁ = 0 := by rw [← hrows, hz₁, mulVec_sub, hker hB, h₀, sub_zero]
  have hd : p z₁ = 0 := dotProduct_self_eq_zero.1 <| calc
    p z₁ ⬝ᵥ p z₁ = (p z - p z₀) ⬝ᵥ p z₁ - rowProjection B *ᵥ p z ⬝ᵥ p z₁ := by
      rw [hz₁, ← sub_dotProduct, sub_right_comm]
    _ = 0 := by
      rw [hperp _ _ (by rw [hrows, h₁]), sub_zero, ← map_sub, hdot, map_sub, hz₀, sub_sub_cancel,
        hperp _ _ h₁]
  rw [hd] at hz₁
  rw [sub_eq_zero.1 hz₁.symm, ← hz₀, hlen]

end Values

variable {k n i l : ℕ}

/-- **A straight move starts at a zoomed end**, in coordinates of the same lengths in which rows
with factors take the values of the old ones. -/
theorem StraightFrame.timedHeight_zero_eq_zoomed {F H : StraightFrame k n i l} {ax : Fin (k + n)}
    {b a : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hpos : ∀ w r, 0 < a w r)
    {s : ExtSimplex l} {B : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {e : Fin (i + 1) → ℝ}
    (he : ∀ c, 0 < e c) (hF : IsUnit (F.rows s.1 * (F.rows s.1)ᵀ).det)
    (hB : IsUnit (B * Bᵀ).det) (hsurjF : Function.Surjective (F.read s.1))
    (hsurjH : Function.Surjective (H.read s.1))
    (hc : H.centre s.1 = zoomedCentre b a F.centre s.1)
    (hprof : ∀ X, H.profile (X, s.1) = (F.model (b s.1 ax.castSucc + a s.1 ax.castSucc * X, s.1) -
      b s.1 (Fin.last (k + n))) / a s.1 (Fin.last (k + n)))
    (hlen : ∀ z, H.read s.1 z ⬝ᵥ H.read s.1 z = F.read s.1 (fun r ↦ a s.1 r.castSucc * z r) ⬝ᵥ
      F.read s.1 (fun r ↦ a s.1 r.castSucc * z r))
    (hrows : ∀ z, (diagonal e * B) *ᵥ H.read s.1 z =
      F.rows s.1 *ᵥ F.read s.1 (fun r ↦ a s.1 r.castSucc * z r))
    (hform : H.form s.1 = (F.weight s.1 / a s.1 (Fin.last (k + n))) •
      birthModelForm (F.scale s.1) (diagonal e * B) (dualRow B (Fin.last i)))
    (y : Fin (k + n) → ℝ) :
    H.timedHeight ax (fun _ ↦ 0) (y, s.1) =
      zoomedHeight b a (F.timedHeight ax fun _ ↦ 1) (y, s.1) := by
  rw [timedHeight_zero, hprof, hform, hc]
  show _ = (F.timedHeight ax (fun _ ↦ 1) (_, s.1) - _) / _
  rw [timedHeight_one]
  set z := y - zoomedCentre b a F.centre s.1
  rw [show (fun r ↦ b s.1 r.castSucc + a s.1 r.castSucc * y r) - F.centre s.1 =
      fun r ↦ a s.1 r.castSucc * z r from funext fun r ↦ by
    simp [z, zoomedCentre]
    field_simp [(hpos s.1 r.castSucc).ne']
    ring]
  set S : (Fin (k + n) → ℝ) →ₗ[ℝ] (Fin (k + n) → ℝ) :=
    (F.read s.1).toLinearMap ∘ₗ (scaleCoords fun r ↦ a s.1 r.castSucc).toLinearMap with hS
  have hS' : ∀ z, S z = F.read s.1 (fun r ↦ a s.1 r.castSucc * z r) := fun z ↦ by
    simp [hS]
    rfl
  have hsurjS : Function.Surjective S := fun x ↦ by
    obtain ⟨w, hw⟩ := hsurjF x
    refine ⟨fun r ↦ (a s.1 r.castSucc)⁻¹ * w r, ?_⟩
    rw [hS', ← hw]
    exact congrArg _ (funext fun r ↦ mul_inv_cancel_left₀ (hpos s.1 _).ne' _)
  have key := sub_rowProjection_dotProduct_eq (p := (H.read s.1).toLinearMap) (q := S)
    (isUnit_det_diagonal_mul he hB) hF hsurjH hsurjS (fun z ↦ by rw [hS']; exact hlen z)
    (fun z ↦ by rw [hS']; exact hrows z) z
  have hv : (diagonal e * B) *ᵥ dualRow B (Fin.last i) =
      e (Fin.last i) • Pi.single (Fin.last i) 1 := by
    rw [← mulVec_mulVec, mulVec_dualRow hB]
    funext c
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne c (Fin.last i) with rfl | hc'
    · simp
    · simp [Pi.single_eq_of_ne hc']
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_birthModelForm_of_single (isUnit_det_diagonal_mul he hB) _ (he _).ne' hv,
    dotProduct_birthModelForm_of_single hF _ one_ne_zero
      ((mulVec_dualRow hF _).trans (one_smul ℝ _).symm), hrows]
  rw [← hS'] at *
  simp only [ContinuousLinearMap.coe_coe] at key
  rw [key]
  field_simp
  ring

/-- **A restarted frame ends at the start of its fields**, where the other forms have no share. -/
theorem DualFields.timedHeight_restartFrame_one (F : DualFields k n i l)
    (σ : (Fin (l + 1) → ℝ) → ℝ) (e : (Fin (l + 1) → ℝ) → Fin (i + 1) → ℝ) (ax : Fin (k + n))
    {s : ExtSimplex l} (h : F.share s.1 = 0) (y : Fin (k + n) → ℝ) :
    (F.restartFrame σ e).timedHeight ax (fun _ ↦ 1) (y, s.1) =
      F.frame.timedHeight ax (fun _ ↦ 0) (y, s.1) := by
  rw [StraightFrame.timedHeight_one, StraightFrame.timedHeight_zero]
  simp [DualFields.restartFrame, DualFields.frame, h]

section Joins

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}

variable {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} {a₀ : ι}

/-- **A straight move ends on the start of a move of framings** over its intervals and source,
when its frames are those restarted at the fields of the time zero. -/
theorem FrameChoice.graph_one_eq_dual_zero (C : FrameChoice S ax R) (C' : DualChoice S ax R₀ a₀)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (hI : C'.intervals D = C.intervals D)
    (hsource : C'.source (fun _ ↦ 0) D = C.source D) (hα : C'.action = C.action)
    (hpoint : ∀ s, C'.point D s = C.point D s)
    {σ : (Fin (L.unop.len + 1) → ℝ) → ℝ} {e : (Fin (L.unop.len + 1) → ℝ) → Fin (i + 1) → ℝ}
    (hframe : ∀ s : ExtSimplex L.unop.len, (C.frame D).fixed s.1 =
      (((C'.ends D).fieldsAt (fun _ ↦ 0) R₀ a₀).restartFrame σ e).fixed s.1) :
    C.toGraphChoice.graph (fun _ ↦ 1) D = C'.toGraphChoice.graph (fun _ ↦ 0) D :=
  GraphChoice.graph_eq_graph hI.symm hsource.symm hα.symm rfl fun s ↦
    ⟨(hpoint s).symm, congrArg (fun F ↦ F.centre 0) (hframe s),
      congrArg (fun F ↦ F.plane 0) (hframe s), fun y ↦ by
      refine (StraightFrame.timedHeight_congr (hframe s) rfl ax y).trans ?_
      refine (DualFields.timedHeight_restartFrame_one _ σ e ax ?_ y).trans ?_
      · exact pieceClock_zero 1
      · exact StraightFrame.timedHeight_congr
          (DualEnds.fieldsAt_congr _ _ _ _ rfl (by simp [StraightFrame.moveTime, acrossScale_zero]))
          rfl ax y⟩

end Joins

end TangleGeneral.Higher

end
