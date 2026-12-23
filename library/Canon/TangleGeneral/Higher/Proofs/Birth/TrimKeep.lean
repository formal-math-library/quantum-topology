import Canon.TangleGeneral.Higher.Proofs.Birth.StarMember
import Canon.TangleGeneral.Higher.Proofs.Birth.TrimStage

/-!
# Trimming keeps the part at the births

The centres of the intervals of the last time stay in trimmed intervals and the points of the fold
at them avoid the intervals of the other directions, so a member is a star exactly when the
trimmed member is.

## Main results

* `TangleGeneral.Higher.isStarMember_trimTangle_iff`: stars are kept.
-/

open Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

section Star

variable {K : Fin (k + (n + 1)) → ℕ}
  (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart π) K l)
  (r : ExtSimplex l → ℝ) (hr : ExtSimplex.IsSmooth r) (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)

/-- The tangent spaces at the points of the trimmed tangle are those of the tangle. -/
theorem memberTangents_trimTangle {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    (hy : ((0 : Fin 0 → ℝ), y, s) ∈ (trimTangle σ r hr hr').toPBordSimplex.M) :
    memberTangents (simplexMembers (trimTangle σ r hr hr') s) y =
      memberTangents (simplexMembers σ s) y := by
  rw [memberTangents_simplexMembers _ hy,
    memberTangents_simplexMembers σ (show ((0 : Fin 0 → ℝ), y, s) ∈ σ.toPBordSimplex.M from hy.1),
    verticalCoords, verticalCoords]
  exact congrArg (Submodule.map _) (verticalSpace_inter_box _ _ hy.2)

/-- **Trimming keeps stars.** -/
theorem isStarMember_trimTangle_iff (hn : 1 ≤ n) (s : ExtSimplex l) :
    IsStarMember (simplexMembers (trimTangle σ r hr hr') s) ↔
      IsStarMember (simplexMembers σ s) := by
  set σ' := trimTangle σ r hr hr'
  set τ := σ'.toPBordSimplex
  have hmem := fun i j s ↦
    trimTimes_mem_Icc σ.I (fun s ↦ r s / 2) (hr.comp_contDiff (φ := fun x ↦ x / 2) (by fun_prop))
      (fun s ↦ half_pos (hr' s).1) (fun s ↦ by linarith [(hr' s).2]) i j s
  have hmid : ∀ j, (τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s =
      (σ.toPBordSimplex.I (Fin.last (k + n))).a j s +
        (σ.toPBordSimplex.I (Fin.last (k + n))).b j s := fun j ↦ by
    show (rateTimes r hr hr' σ.I (Fin.last (k + n))).a j s +
      (rateTimes r hr hr' σ.I (Fin.last (k + n))).b j s = _
    rw [(rateTimes_eq r hr hr' σ.I _ j s).1, (rateTimes_eq r hr hr' σ.I _ j s).2]
    simp only [TangleGeneral.Excision.trimLo, TangleGeneral.Excision.trimHi]
    ring
  have hpts : ∀ j, memberFoldPoints (simplexMembers σ' s)
      (((τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s) / 2) =
      memberFoldPoints (simplexMembers σ s)
        (((τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s) / 2) := fun j ↦
    Set.ext fun y ↦ (mem_memberFoldPoints_centre_iff σ' τ
      (inter_eq_left.2 fun x hx ↦ τ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
        (fun _ _ _ ↦ le_rfl) hn j).trans (mem_memberFoldPoints_centre_iff σ τ rfl
          (fun i j s ↦ (hmem i j s).1.1) (fun i j s ↦ (hmem i j s).2.2) hn j).symm
  refine forall_congr' fun j ↦ ?_
  rw [show ((simplexMembers σ' s).base.lo (Fin.last (k + n)) j +
      (simplexMembers σ' s).base.hi (Fin.last (k + n)) j) / 2 =
      ((τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s) / 2 from rfl,
    show ((simplexMembers σ s).base.lo (Fin.last (k + n)) j +
      (simplexMembers σ s).base.hi (Fin.last (k + n)) j) / 2 =
      ((τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s) / 2 from
      congrArg (· / 2) (hmid j).symm, hpts j]
  refine and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ ?_
  have hy' : y ∈ memberFoldPoints (simplexMembers σ' s)
      (((τ.I (Fin.last (k + n))).a j s + (τ.I (Fin.last (k + n))).b j s) / 2) :=
    (hpts j).ge hy
  rw [memberTangents_trimTangle σ r hr hr' (by
    have h := hy'.1
    rw [memberFibre_simplexMembers] at h
    exact h)]

end Star

end TangleGeneral.Higher
