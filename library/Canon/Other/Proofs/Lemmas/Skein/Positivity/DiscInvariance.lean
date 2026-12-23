import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscParity
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscValue
import Canon.Other.Proofs.Lemmas.Skein.Positivity.StepReplacement

/-!
# The signed class is invariant under changes in a disc

When a segment of a diagram changes inside a disc of a window, the class of the diagram times the
sign of its crossing number and the parity of the crossings without a null chain are both kept,
hence so is the signed class.

## Main results

* `Canon.MarkedSurface.CurveDiagram.discInvariant`.
-/

noncomputable section

open Set Metric Function

namespace Canon.MarkedSurface.CurveDiagram

/-- Changing a segment inside a disc of a window keeps the signed class. -/
theorem discInvariant (S : MarkedSurface) : DiscInvariant S := by
  intro D i c hc φ hφ r hr a b hab hb hsub hoff hold hnew
  set E : CurveDiagram S := ⟨_, _, update D.curve i c, hc⟩
  -- a rim to which both diagrams are transverse, still around the segment
  have hci : ContinuousOn c (Icc a b) := by
    have := (E.continuousOn_curve i).mono (hsub.trans (innerDomain_subset _))
    rw [show E.curve i = c from update_self _ _ _] at this
    exact this
  have hDi := (D.continuousOn_curve i).mono (hsub.trans (innerDomain_subset _))
  set K := invFun φ '' (D.curve i '' Icc a b ∪ c '' Icc a b)
  have hcoord : ContinuousOn (invFun φ) (range φ) := fun x ⟨z, hz⟩ =>
    hz ▸ (hφ.contMDiffAt_invFun z).continuousAt.continuousWithinAt
  have hK : IsCompact K :=
    ((isCompact_Icc.image_of_continuousOn hDi).union (isCompact_Icc.image_of_continuousOn hci))
      |>.image_of_continuousOn (hcoord.mono (union_subset
        (hold.image_subset.trans (image_subset_range _ _))
        (hnew.image_subset.trans (image_subset_range _ _))))
  have hKr : K ⊆ ball 0 r := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hx.elim (fun h => hold.image_subset h) fun h => hnew.image_subset h
    rwa [leftInverse_invFun hφ.2.1 z]
  obtain ⟨r₀, ⟨h0, hr₀⟩, hsubK⟩ := exists_pos_lt_subset_ball hr hK.isClosed hKr
  obtain ⟨ρ, hρ, htr⟩ := exists_isRimTransverse hφ (fun k : Bool => bif k then E else D) h0.le hr₀
  have hin : ∀ x ∈ D.curve i '' Icc a b ∪ c '' Icc a b, x ∈ φ '' ball 0 ρ := fun x hx => by
    have hxr : x ∈ range φ := hx.elim (fun h => image_subset_range _ _ (hold.image_subset h))
      fun h => image_subset_range _ _ (hnew.image_subset h)
    exact ⟨invFun φ x, ball_subset_ball hρ.1.le (hsubK (mem_image_of_mem _ hx)), invFun_eq hxr⟩
  have hold' : MapsTo (D.curve i) (Icc a b) (φ '' ball 0 ρ) := fun t ht =>
    hin _ (.inl (mem_image_of_mem _ ht))
  have hnew' : MapsTo c (Icc a b) (φ '' ball 0 ρ) := fun t ht =>
    hin _ (.inr (mem_image_of_mem _ ht))
  have hρ0 : 0 < ρ := h0.trans hρ.1
  have hpar := D.neg_one_pow_crossings_add_null_eq hc hφ hρ0 hab hb hsub hoff hold' hnew'
    (htr false) (htr true)
  have hval := D.neg_one_pow_smul_mk_eq hc hφ hρ0 hab hsub hoff hold' hnew' (htr false)
    (htr true)
  have hsq : ∀ n : ℕ, (-1 : ℤ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  have key : ∀ {F : CurveDiagram S}, F.signedClass =
      (-1 : ℤ) ^ (F.crossingPoints.ncard + F.nullCrossings.ncard) •
        (-1 : ℤ) ^ F.crossingPoints.ncard • ClassicalSkeinAlgebra.mk F := fun {F} => by
    rw [signedClass, smul_smul, pow_add, mul_comm ((-1 : ℤ) ^ F.crossingPoints.ncard), mul_assoc,
      hsq, mul_one]
  rw [key, key, ← hpar, ← hval]

end Canon.MarkedSurface.CurveDiagram

end
