import Canon.TangleGeneral.Higher.Proofs.Cap.Minimum
import Canon.TangleGeneral.Higher.Proofs.Cap.Step
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Centred
import Canon.TangleGeneral.Higher.Proofs.Morse.OffHorizontal

/-!
# Straightened small bowls stay in the first step

Once the paraboloid is under a straightened small bowl its lowest points have data of the first
step for every mark; where it is not, the members are those of the small bowl.

## Main results

* `TangleGeneral.Higher.StraightBowl.hasFrameData_straighten`: straightening keeps the first step.
* `TangleGeneral.Higher.StraightBowl.constMark_straighten_mem_oneMinimumSub`: the straightenings of
  a bowl of the class stay in the class.
* `TangleGeneral.Higher.StraightBowl.exists_isPoint_slotAt_straighten`: and in the slot.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous (markedTangles markProj constMark simplexMembers mem_union_stableTuple
  label_simplexMembers_of_mem isTangFamily_simplexMembers)
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Generation (IsHorizontalIn slotAt)
open scoped Topology

noncomputable section

namespace TangleGeneral.Higher.StraightBowl

variable {k n : ℕ} {K : Fin (k + (n + 1)) → ℕ}
  {g : ∀ i, Fin (K i + 1) →o Fin (capLengths k n i + 1)} {l : ℕ} (B : StraightBowl g l)
  (ξ : Progress l)

/-- **Straightening keeps the first step**: where the bowl has data of the first step at its
centre, so has every straightening at the moved centre. -/
theorem hasFrameData_straighten (s : ExtSimplex l) (w : Mark k n)
    (hB : ξ.step 0 s = 0 → HasFrameData (CriticalData.IsInFiltration 1)
      {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ B.tangle.M} ((0 : ℕ → ℝ), B.centre s) w) :
    HasFrameData (CriticalData.IsInFiltration 1)
      {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ (B.straighten ξ).M}
      ((0 : ℕ → ℝ), B.centreAt ξ s) w := by
  rcases (ξ.mem_Icc 0 s).1.eq_or_lt with h | h
  · have h₀ : ξ.step 0 s = 0 := h.symm
    have h₃ : ξ.step 3 s = 0 := ξ.chain 0 3 s (by decide) (by rw [h₀]; exact zero_ne_one)
    have hset : {e : Canon.Bordism.Ambient (k + (n + 1)) |
        e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ (B.straighten ξ).M} =
          {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ B.tangle.M} :=
      Set.ext fun e ↦ and_congr_right fun _ ↦ B.mem_straighten_iff_of_step_zero ξ h₀ e.2
    rw [hset, show B.centreAt ξ s = B.centre s by simp [centreAt, h₃]]
    exact hB h₀
  · refine hasFrameData_filtration_one_of_quadratic (B.straighten ξ).M
      ((B.frame s).comp (leftInverse (B.frame s))) (fun v hv h0 ↦ ?_)
      (mul_pos h (lt_trans (by norm_num) (B.three_lt_sizeAt ξ s)))
      (Filter.Eventually.of_forall fun y hy ↦ ?_) w
    · exact B.eq_zero_of_leftInverse ξ ((B.isBowlFamily_straighten ξ).mem s) hv
        (B.framed.injective_frame s (h0.trans (map_zero _).symm))
    · exact B.paraboloid_le ξ hy

section Class

variable {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {t : ∀ i, Fin ((J.unop i).len + 1) →o Fin (capLengths k n i + 1)}
  (C : StraightBowl t L.unop.len) (η : Progress L.unop.len) (v : Mark k n)

/-- **The straightenings of a bowl of the class stay in the class.** -/
theorem constMark_straighten_mem_oneMinimumSub
    (z : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj J).obj L)
    (hz : (oneMinimumSub (baseMap 0 k (n + 1))).Mem z) (hB : framedOf k n z = C.tangle) :
    (oneMinimumSub (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app J).app L (C.straighten η)) := by
  let z₀ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
    (fun i ↦ (J.unop i).len) L.unop.len := z
  let σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
    (fun i ↦ (J.unop i).len) L.unop.len := ((constMark k (n + 1) v).app J).app L (C.straighten η)
  have hM₀ : z₀.toPBordSimplex.M = C.tangle.M :=
    congrArg (fun τ : TangSimplex 0 k (n + 1) (fun i ↦ (J.unop i).len) L.unop.len ↦ τ.M) hB
  have hσ : σ.toPBordSimplex = (C.straighten η).toPBordSimplex := rfl
  have hU : ∀ (τ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
      (fun i ↦ (J.unop i).len) L.unop.len) s, (simplexMembers τ s).base.union =
        {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ τ.toPBordSimplex.M} := fun τ s ↦ Set.ext
    fun e ↦ mem_union_stableTuple.trans (and_congr_right fun _ ↦ iff_of_eq
      (congrArg (fun a : Fin 0 → ℝ ↦ ((a, e.2, s) : Total 0 _ _) ∈ τ.M)
        (Subsingleton.elim _ 0)))
  have hbowl := C.isBowlFamily_straighten η
  refine ⟨fun s e lab hlab ↦ ?_, fun s u hu e he ↦ ?_⟩
  · obtain ⟨he0, hM⟩ : e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ (C.straighten η).M :=
      (hU σ s).le ((isTangFamily_simplexMembers σ).mem_union hlab)
    obtain ⟨e₁, y⟩ := e
    obtain rfl : e₁ = 0 := he0
    by_cases hor : ∀ w ∈ verticalSpace (C.straighten η).M ((0 : Fin 0 → ℝ), y, s),
        w.2 (Fin.last (k + n)) = 0
    · obtain rfl : y = C.centreAt η s := hbowl.eq_of_horizontal _ hM hor
      have hc : ((0 : ℕ → ℝ), C.centre s) ∈ (simplexMembers z₀ s).base.union := by
        rw [hU z₀ s, hM₀]
        exact ⟨rfl, C.framed.mem s⟩
      have hd' : ∃ w, HasFrameData (CriticalData.IsInFiltration 1)
          (simplexMembers z₀ s).base.union ((0 : ℕ → ℝ), C.centre s) w :=
        ⟨_, hz.1 s _ _ (label_simplexMembers_of_mem z₀ hc)⟩
      rw [(hU z₀ s).trans (congrArg (fun M : Set (Total 0 (k + (n + 1)) L.unop.len) ↦
        {e : Canon.Bordism.Ambient (k + (n + 1)) | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ M})
          hM₀)] at hd'
      obtain ⟨w₀, hd⟩ := hd'
      show HasFrameData _ (simplexMembers σ s).base.union _ _
      rw [hU σ s]
      exact C.hasFrameData_straighten η s _ fun _ ↦ hasFrameData_filtration_one_congr hd
    · exact isGoodOffHorizontal_classCondition _ _ (K := J) (L := L) σ y s
        (fun hp ↦ hor hp.2) lab hlab
  · have hcen : ∀ {e}, IsHorizontalIn (k := k + n) (simplexMembers σ s).base e →
        e = ((0 : ℕ → ℝ), C.centreAt η s) := fun {e} he ↦ by
      obtain ⟨h0, hM, hh⟩ := (isHorizontalIn_stableTuple_iff (k := k + n)
        σ.toPBordSimplex s).1 he
      exact Prod.ext h0 (hbowl.eq_of_horizontal _ hM hh)
    refine ⟨fun hh ↦ (hcen hh).trans (hcen hu.1).symm, ?_⟩
    obtain ⟨-, hM⟩ := (mem_part_stableTuple_iff σ.toPBordSimplex s).1 he
    simpa [Generation.timeHeight, hcen hu.1] using hbowl.le _ hM

/-- **The moved centre is marked and lies in the slot of the selection.** -/
theorem exists_isPoint_slotAt_straighten
    (T : J.unop ⟶ HigherCat.cellIndex (k + (n + 1)) (k + (n + 1)))
    (hT : ∀ i, (t i : Fin ((J.unop i).len + 1) → Fin (capLengths k n i + 1)) =
      fun j ↦ (T i).toOrderHom j) :
    ∃ y s, (horizontalMarking (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))).IsPoint
        (((constMark k (n + 1) v).app J).app L (C.straighten η)) y s ∧
      slotAt (C.straighten η).I s y = T := by
  have hbowl := C.isBowlFamily_straighten η
  let s : ExtSimplex L.unop.len := ExtSimplex.vertex 0
  refine ⟨C.centreAt η s, s, ⟨hbowl.mem s, fun w hw ↦ hbowl.centre_horizontal s hw⟩, ?_⟩
  refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  have hside := C.side_centreAt η i j s
  have hlt : ((T i).toOrderHom j).val < 2 :=
    lt_of_lt_of_eq ((T i).toOrderHom j).isLt (congrArg (· + 1) (by simp [HigherCat.cellIndex]))
  rw [hT i] at hside
  refine Fin.ext ?_
  show ((if (C.intervalsAt η i).b j s < C.centreAt η s i then (0 : Fin 2) else 1 : Fin 2) : ℕ) = _
  rcases Nat.lt_succ_iff.1 hlt |>.lt_or_eq with h | h
  · have h0 : ((T i).toOrderHom j).val = 0 := Nat.lt_one_iff.1 h
    rw [if_pos (hside.1 h0), h0]
    rfl
  · rw [if_neg (not_lt.2 ((hside.2 h).trans ((C.intervalsAt η i).lt j s)).le), h]
    rfl

end Class

end TangleGeneral.Higher.StraightBowl
