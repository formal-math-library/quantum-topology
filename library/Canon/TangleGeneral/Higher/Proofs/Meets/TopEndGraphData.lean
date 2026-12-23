import Canon.TangleGeneral.Higher.Proofs.Birth.EndFrames
import Canon.TangleGeneral.Higher.Proofs.Birth.EndGraphData
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndBound
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndMark
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndWalls

/-!
# The data along the axes at the end of a straight move at the top axis

Fields of straight frames at the top axis read marks without weights whose covectors on the lifts
of the planes are the rows and whose products there are those of the fields, as the marks at the
end are.  All second derivatives are allowed at the end, so the graphs of such frames at the time
one have data in the class of the births along their axes.

## Main results

* `TangleGeneral.Higher.IsTopFields.exists_hasMemberAxisData_endGraph`: **the data at the end.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsTopFields

variable {k n : ℕ} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1 + 1))}
  {L : SimplexCategoryᵒᵖ} {d : (Fin (k + (n + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {F : TopFields k (n + 1) n L.unop.len} {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
  {kk' : Fin (k + (n + 1 + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1 + 1)
    (pathStart (markProj π (Mark k (n + 1)))) kk' L.unop.len}
  {ax : Fin (k + (n + 1))}

/-- **The data along the axes at the end at the top axis**: where the source mark has no weights
and reads the lifts of the plane along a slope by the rows and the product of the fields. -/
theorem exists_hasMemberAxisData_endGraph (h : IsTopFields (fun a ↦ topSlopeMatrix (g a)) F)
    (hone : ∃ a, g a = 1) (hax : (ax : ℕ) + 1 = k + (n + 1))
    (hJ : IsPlanePlaced (F.frame fun a ↦ topSlopeMatrix (g a)).centre
      (F.frame fun a ↦ topSlopeMatrix (g a)).plane
      ((F.frame fun a ↦ topSlopeMatrix (g a)).timedHeight ax fun _ ↦ 1) J)
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1 + 1)))))
    (ho : ∀ u, o u ∈ fibre ρ.M u)
    (hU : ∀ u : ExtSimplex L.unop.len,
      IsSourcePlane ((F.frame fun a ↦ topSlopeMatrix (g a)).plane u.1) ax
        (pathStart (markProj π (Mark k (n + 1))) (ρ.label ⟨(o u, u), ho u⟩)))
    {s : ExtSimplex L.unop.len} {a : ℝ}
    (hsrc : ∀ v, (pathStart (markProj π (Mark k (n + 1))) (ρ.label ⟨(o s, s), ho s⟩)).1 v = 0 ↔
      ∃ x, F.plane s.1 x = x ∧ euclidVectorL (k + (n + 1 + 1)) (slopeLift ax a *ᵥ x) = v)
    (hprod : ∀ x x', F.plane s.1 x = x → F.plane s.1 x' = x' →
      weightedDot (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.1 (slopeLift ax a *ᵥ x)
        (slopeLift ax a *ᵥ x') = x ⬝ᵥ F.product s.1 *ᵥ x')
    (hcov : ∀ b x, F.plane s.1 x = x →
      (ρ.label ⟨(o s, s), ho s⟩).1.1.2.1 b ⬝ᵥ (slopeLift ax a *ᵥ x) = (F.rows s.1 *ᵥ x) b)
    (hwt : (ρ.label ⟨(o s, s), ho s⟩).1.1.2.2.2 = 0) :
    ∃ dom φ G sh, IsBirthChart (l := 0) (Fin.last (n + 1))
        (memberOverPoint (frameGraph h.isStraightFrame_frame hJ (markTwistAction k (n + 1))
          ρ o ho hU).M s) dom φ G sh ∧
      HasMemberAxisData (Fin.last (n + 1)) (IsPairClass g (n + 1))
        (simplexMembers (frameGraph h.isStraightFrame_frame hJ (markTwistAction k (n + 1))
          ρ o ho hU) s) dom φ G := by
  obtain ⟨a₀, ha₀⟩ := hone
  obtain rfl : ax = Fin.last (k + n) := Fin.ext (by simp; omega)
  have hR₀ : ∀ (b : Fin (n + 2)) (r : Fin (k + (n + 1))), n + 1 + 1 ≤ n + 1 + b →
      (r : ℕ) = k + (n + 1) + b - (n + 1 + 1) → ∀ y, (topSlopeMatrix (g a₀) *ᵥ y) b = y r := by
    intro b r hb hr y
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 (show b ≠ 0 from fun e ↦ by simp [e] at hb)
    rw [topSlopeMatrix_mulVec_succ, ha₀, one_mulVec]
    refine congrArg y (Fin.ext ?_)
    simp at hr ⊢
    omega
  have hR := h.readSlopes_lift (a₀ := a₀) hR₀
  have hrr : ∀ (y : Fin (k + (n + 1)) → ℝ),
      F.readRows s.1 *ᵥ orthoRead (F.product s.1) y = F.rows s.1 *ᵥ y := fun y ↦ by
    rw [TopFields.readRows, ← mulVec_mulVec]
    exact congrArg _ (orthoLift_orthoRead (h.posDef s.1) y)
  refine h.isStraightFrame_frame.exists_hasMemberAxisData_endGraph (p := Fin.last (n + 1)) rfl
    (Nat.succ_pos n) hax a₀ (g := g) (ℓ := fun u ↦ F.readRows u.1) (t := fun _ ↦ 0) (hR s) hJ
    (hJ.congr ((h.isStraightFrame_frame).contDiff_timedHeight _ _)
      (h.isStraightFrame_frame.endFrame.contDiff_timedHeight _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      fun y u ↦ StraightFrame.timedHeight_endFrame _ _ y u)
    o ho hU hsrc (fun x x' hx hx' ↦ ?_) (fun b x hx ↦ ?_) hwt fun _ _ c _ ↦ ?_
  · exact (hprod x x' hx hx').trans (orthoRead_dotProduct (h.posDef s.1) x x').symm
  · refine (hcov b x hx).trans ?_
    exact (congrFun (hrr x) b).symm
  refine h.isStraightFrame_frame.mem_boundSet_endFrame_top a₀
    (fun x ↦ ((hR s) (Fin.last (n + 1)) (Fin.last (k + n)) (by simp) (by simp; omega) x).symm)
    (e := fun _ ↦ 1) (fun _ ↦ one_pos) (fun b ↦ ?_) (fun b x r hr _ ↦ ?_) c
  · rw [inv_one, one_smul]
    have e := rowProjection_mulVec_transpose (h.isStraightFrame_frame.isUnit_det s.1)
      (Pi.single b 1)
    rwa [mulVec_single_one] at e
  · obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.2 (show r ≠ 0 from fun e ↦ by simp [e] at hr)
    rw [show rowDir (n := n + 1) c'.succ = c'.castSucc from
      Fin.ext (by simp [rowDir]; omega), Fin.snoc_castSucc, one_mul]
    conv_lhs => rw [← orthoRead_orthoLift (h.posDef s.1) x]
    rw [h.readSlopes_apply s.1 b _ (Fin.succ_ne_zero c')]
    show (topSlopeMatrix (g b) *ᵥ _) c'.succ = _
    rw [topSlopeMatrix_mulVec_succ]
    simp [TopFields.frame]

end TangleGeneral.Higher.IsTopFields
