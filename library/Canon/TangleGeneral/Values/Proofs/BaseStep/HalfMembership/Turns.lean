import Canon.TangleGeneral.Higher.Proofs.Pairs.IdleSubmersive
import Canon.TangleGeneral.Values.Proofs.BaseStep.HalfMembership.BowlMember
import Canon.TangleGeneral.Values.Proofs.Forced.Members

/-!
# Bowls without turns

Where the middle of a bowl is off the zeros of the profile over the whole spans, the bowl is cut
submersively in both directions of the plane; where it only moves in the first direction, in the
second.  So such edges are idle and such boxes degenerate in the second direction, in the tangles
of the lower half, which keep the labels when cut down.

## Main results

* `TangleGeneral.Values.Bowl.isIdleEdge_tangle`: edges without turns are idle.
* `TangleGeneral.Values.Bowl.exists_degenerate_tangle`: boxes without turns are degenerate.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle TangleGeneral.Labels
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex)

noncomputable section

namespace TangleGeneral.Values

/-- **An equation whose gradient always has a component before a direction is cut submersively
there.** -/
theorem Equation.cut_submersive_of_forall {j n : ℕ} {K : Fin (j + 1 + n) → ℕ}
    (H : Equation j n 0 K) (i : Fin (j + 1 + n))
    (h : ∀ q, IsZero H.I H.eqn q →
      ∃ a : Fin (j + 1 + n), j ≤ (a : ℕ) ∧ a < i ∧ gradient H.eqn q a ≠ 0)
    {x : Total 0 (j + 1 + n) 0} (hx : x ∈ H.carrier) :
    IsSubmersiveOnAt (n + 0) (Total.toAmbient '' H.carrier) (cutProj 0 (j + 1 + n) 0 i)
      (Submodule.prod ⊤ (simplexDirection 0)) x.toAmbient := by
  have hJ := Higher.boxFamily_widenAt i H.I fun _ ↦ 1
  let H' : Equation j n 0 K :=
    { I := Higher.widenAt i H.I fun _ ↦ 1
      eqn := H.eqn
      contDiff_eqn := H.contDiff_eqn
      exists_gradient_ne_zero := fun q hq ↦
        H.exists_gradient_ne_zero q ⟨hq.1, hq.2.1, hJ.subset hq.2.2⟩
      cut := fun q hq i' t h₁ h₂ ↦ by
        have hq' : IsZero H.I H.eqn q := ⟨hq.1, hq.2.1, hJ.subset hq.2.2⟩
        rcases eq_or_ne i' i with rfl | hi
        · exact h q hq'
        · rw [Higher.widenAt, Function.update_of_ne hi] at h₁ h₂
          exact H.cut q hq' i' t h₁ h₂ }
  have e : H'.carrier = H.carrier :=
    Set.ext fun y ↦ ⟨fun hy ↦ ⟨hy.1, hy.2.1, hJ.subset hy.2.2⟩,
      fun hy ↦ ⟨hy.1, hy.2.1, hJ.symm.subset hy.2.2⟩⟩
  have hb := (show IsZero H.I H.eqn x.2 from hx).2.2 i
  rw [← e]
  refine H'.cut_submersive i 0 (e.symm.subset hx) ?_ ?_
  · show (Higher.widenAt i H.I (fun _ ↦ 1) i).a 0 _ ≤ _
    rw [Higher.widenAt, Function.update_self, Higher.widenInterval_one]
    exact hb.1.le
  · show _ ≤ (Higher.widenAt i H.I (fun _ ↦ 1) i).b 0 _
    rw [Higher.widenAt, Function.update_self, Higher.widenInterval_one]
    exact hb.2.le

/-- A map of plane indices fixing the first direction fixes all directions before the last. -/
theorem planeIndex_map_eq_id_of_fst {J : Fin 2 → SimplexCategory} (θ : J ⟶ J) (hθ : θ 0 = 𝟙 _)
    (j : ℕ) (i : Fin (j + 2)) (hi : i ≠ Fin.last (j + 1)) : (planeIndex j).map θ i = 𝟙 _ := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by
      fin_cases i
      · rfl
      · exact absurd rfl hi
    exact hθ
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i fun e ↦ hi (by rw [e]; rfl)

/-- A map of the indices of a half fixing the first direction fixes all but the last. -/
theorem halfIndex_map_eq_id_of_fst {c m : ℕ} {J : Fin 2 → SimplexCategory} (θ : J ⟶ J)
    (hθ : θ 0 = 𝟙 _) (i : Fin (c + 1 + (m + 1))) (hi : i ≠ Fin.last (c + 1 + m)) :
    (halfIndex c m).map θ i = 𝟙 _ := by
  cases m with
  | zero => exact planeIndex_map_eq_id_of_fst θ hθ c i hi
  | succ m => exact planeIndex_map_eq_id_of_fst θ hθ (c + 1 + m) i hi

/-- A map of the indices of a half fixing the second direction fixes all but the last but one. -/
theorem halfIndex_map_eq_id {c m : ℕ} {J : Fin 2 → SimplexCategory} (θ : J ⟶ J)
    (hθ : θ 1 = 𝟙 _) (i : Fin (c + 1 + (m + 1))) (hi : (i : ℕ) ≠ c + m) :
    (halfIndex c m).map θ i = 𝟙 _ := by
  cases m with
  | zero => exact Higher.planeIndex_map_eq_id θ hθ c i fun e ↦ hi (by simp [e])
  | succ m =>
    exact Higher.planeIndex_map_eq_id θ hθ (c + 1 + m) i fun e ↦ hi (by simp [e]; omega)

variable {c m : ℕ}

/-- Cutting down keeps the labels in the lower half. -/
theorem halfSub_cutDown {K : (Fin (c + 1 + (m + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : LabelledSimplex (pathStart (spherePlane c (m + 1))) (fun i ↦ (K.unop i).len) L.unop.len)
    (J : ∀ i, IntSimplex (K.unop i).len L.unop.len) (hJ hcut)
    (h : (halfSub c (m + 1) (southPole (m + 1))).Mem
      (show ((Labelled (pathStart (spherePlane c (m + 1)))).obj K).obj L from σ)) :
    (halfSub c (m + 1) (southPole (m + 1))).Mem
      (show ((Labelled (pathStart (spherePlane c (m + 1)))).obj K).obj L from
        σ.cutDown (k' := fun i ↦ (K.unop i).len) J hJ hcut) :=
  fun _ ↦ h _

namespace Bowl

variable {B : Bowl 0} {K K' : Fin 2 → SimplexCategory} {I : CubeWindows c m K 0}

/-- **An edge whose middle is off the zeros of the profile is idle.** -/
theorem isIdleEdge_tangle {θ : cellIndex 1 0 ⟶ K} (h : B.IsClearAt I θ)
    (hoff : ∀ p s, InSpan (I.face θ) p s → B.profile (p, s.1) ≠ 0) :
    IsIdleEdge (Y := halfPlane c m) (tangle h) := by
  let u := (halfIndex c m).op.map ((cellIndexFunctor 1 2).map
    ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))).op
  let w := (halfIndex c m).op.map ((cellIndexFunctor 1 2).map
    ((SimplexCategory.δ (0 : Fin 2), 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))).op
  obtain ⟨x, hx⟩ := Higher.exists_π₀_mk_idle (halfSub c (m + 1) (southPole (m + 1)))
    (fun σ J hJ hcut ↦ halfSub_cutDown σ J hJ hcut) (spaceAxis c m) u w (fun i hi ↦ by
      rw [← Functor.map_comp]
      exact halfIndex_map_eq_id _ (SimplexCategory.isTerminalZero.hom_ext _ _) i
        fun e ↦ hi (Fin.ext (e.trans (by simp [sphereAxis]))))
    (tangle h).1 (tangle h).2 fun y hy ↦ by
      refine (B.equation _ h).cut_submersive_of_forall (spaceAxis c m) (fun q hq ↦ ?_) hy
      obtain ⟨k, hk⟩ := exists_bowlAxis_ne hq (hoff _ _ (inSpan_middle hq))
      exact ⟨bowlAxis c m k, Nat.le_add_right c _, Fin.lt_def.2 (by simp [sphereAxis]), hk⟩
  exact ⟨x, hx.symm⟩

/-- **A box whose middle moves in the first direction is degenerate in the second.** -/
theorem exists_degenerate_tangle {θ : cellIndex 1 1 ⟶ K} (h : B.IsClearAt I θ)
    (hmove : ∀ p s, InSpan (I.face θ) p s → B.profile (p, s.1) = 0 →
      B.slope (1, 0) p s.1 ≠ 0) :
    ∃ z : (((NUpleSimplicialSpace.cells 1 (halfPlane c m)) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk (tangle h) = SSet.π₀.mk
        ((((NUpleSimplicialSpace.cells 1 (halfPlane c m)) _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) z) := by
  let θs : cellIndex 1 1 ⟶ cellIndex 1 0 := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋1⦌, SimplexCategory.σ (0 : Fin 1)) :
      ((⦋1⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))
  let θd : cellIndex 1 0 ⟶ cellIndex 1 1 := (cellIndexFunctor 1 2).map
    ((𝟙 ⦋1⦌, SimplexCategory.δ (0 : Fin 2)) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌))
  obtain ⟨x, hx⟩ := Higher.exists_π₀_mk_idle (halfSub c (m + 1) (southPole (m + 1)))
    (fun σ J hJ hcut ↦ halfSub_cutDown σ J hJ hcut) (Fin.last (c + 1 + m))
    ((halfIndex c m).op.map θs.op) ((halfIndex c m).op.map θd.op) (fun i hi ↦ by
      rw [← Functor.map_comp]
      exact halfIndex_map_eq_id_of_fst _
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))) i hi)
    (tangle h).1 (tangle h).2 fun y hy ↦ by
      refine (B.equation _ h).cut_submersive_of_forall (Fin.last (c + 1 + m)) (fun q hq ↦ ?_) hy
      by_cases hp : B.profile (middle q, q.2.1) = 0
      · exact ⟨spaceAxis c m, Nat.le_add_right c _, Fin.lt_def.2 (by simp [sphereAxis]),
          (B.gradient_eqn q).2.1.trans_ne (hmove _ _ (inSpan_middle hq) hp)⟩
      · obtain ⟨k, hk⟩ := exists_bowlAxis_ne hq hp
        exact ⟨bowlAxis c m k, Nat.le_add_right c _, Fin.lt_def.2 (by simp [sphereAxis]; omega), hk⟩
  exact ⟨x, hx.symm⟩

end Bowl

end TangleGeneral.Values

end
