import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.FormedMiddle

/-!
# Flattening keeps the new middle stars

A family of formed stars is new in the middle when each member descends.  When each moved profile
still descends in the window, each flattened member does, so the flattened family is new in the
middle too.

## Main results

* `TangleGeneral.Higher.new_middle_flattenSqueezed`: **the new middle is kept.**
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {T : Type} [TopologicalSpace T] {π : C(T, Plane k (n + 1))}
  (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l)
  (C : FoldStar σ.toPBordSimplex) (hn : 1 ≤ n) (hc : HasMemberCharts σ.toPBordSimplex p)
  {Λ : (Fin (l + 1) → ℝ) → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w)
  {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ)

include hn hc in
/-- **Flattening keeps the families new in the middle** when the moved profiles still descend. -/
theorem new_middle_flattenSqueezed
    (hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers σ s))
    (hallτ : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2))
      (simplexMembers (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s))
    (hdesc : ∀ s, (∃ X ∈ C.toProfile.foldSet s,
        deriv (fun Y ↦ C.toProfile.profile (Y, s)) X < 0) →
      ∃ Y ∈ Ioo ((squeezedEnd σ C (axisDir k n)).a 0 s)
          ((squeezedEnd σ C (axisDir k n)).b (Fin.last _) s),
        C.shiftedProfile e (Λ s.1) s Y ∈ Ioo ((squeezedEnd σ C (Fin.last (k + n))).a 0 s)
            ((squeezedEnd σ C (Fin.last (k + n))).b (Fin.last _) s) ∧
          deriv (C.shiftedProfile e (Λ s.1) s) Y < 0)
    (h : (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers σ s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers σ s)) :
    (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1))
        (simplexMembers (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1))
        (simplexMembers (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s) := by
  set τ := flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)
  have hcτ : HasMemberCharts τ.toPBordSimplex p :=
    hasMemberCharts_flattenSqueezed σ C hn hc hΛ h0 hR
  have hsτ : ∀ s, IsStarAt τ.toPBordSimplex s := fun s ↦
    (isStarMember_simplexMembers_iff τ τ.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ τ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hcτ s).1
      (isStarMember_flattenSqueezed σ C hn hc hΛ h0 hR s)
  refine (new_middle_iff τ hn hcτ hallτ hsτ).2 fun s ↦ ?_
  obtain ⟨X, hX, hd⟩ := (new_middle_iff σ hn hc hall (C.isStarAt hn hc)).1 h s
  rw [(C.foldValue_eventuallyEq hn hc hX).deriv_eq] at hd
  obtain ⟨Y, hY, hv, hd'⟩ := hdesc s ⟨X, C.mem_foldSet_iff_profile.1 hX, hd⟩
  have hYτ : Y ∈ foldSet τ.toPBordSimplex s :=
    mem_foldSet_flattenSqueezed σ C hn hc hΛ h0 hR hY hv
  refine ⟨Y, hYτ, ?_⟩
  have hev : (fun Z ↦ foldValue τ.toPBordSimplex (Z, s)) =ᶠ[𝓝 Y]
      C.shiftedProfile e (Λ s.1) s :=
    (((hcτ.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)).eventually_mem
      (show Y ∈ (fun Z ↦ (Z, s)) ⁻¹' {z | z.1 ∈ foldSet τ.toPBordSimplex z.2} from hYτ)).mono
        fun Z hZ ↦ (foldValue_flattenSqueezed σ C hn hc hΛ h0 hR hZ).2.2
  rw [hev.deriv_eq]
  exact hd'

end TangleGeneral.Higher
