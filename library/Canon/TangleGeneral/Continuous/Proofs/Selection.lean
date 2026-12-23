import Canon.Bridge.Proofs.HigherBord.Comparison.Member

/-!
# Selecting intervals in families of bordisms over a space of parameters

A choice of intervals in each direction spans a smaller box, and the part of a family of bordisms
in it is a family of bordisms cut by the selected intervals.

## Main definitions

* `TangleGeneral.Continuous.selectGrid g I`: the selected intervals of a grid.
* `TangleGeneral.Continuous.selectMember g μ`: the part of a member in the selected box.

## Main results

* `TangleGeneral.Continuous.isMemberFamily_selectMember`: selection keeps families.
-/

open Set Canon.Bordism HigherBord
open scoped Topology

namespace TangleGeneral.Continuous

variable {n d m : ℕ} {k k' : Fin d → ℕ} {P : Type} [TopologicalSpace P]

/-- The selected intervals of a grid. -/
def selectGrid (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (I : ParamGrid k P) :
    ParamGrid k' P where
  lo i j := I.lo i (g i j)
  hi i j := I.hi i (g i j)
  lo_lt_hi i j := I.lo_lt_hi i (g i j)
  monotone_lo i s := (I.monotone_lo i s).comp (g i).monotone
  monotone_hi i s := (I.monotone_hi i s).comp (g i).monotone

/-- The box of selected intervals lies in the box. -/
theorem box_selectGrid_subset (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (I : ParamGrid k P) :
    (selectGrid g I).box ⊆ I.box := fun q hq i ↦
  ⟨(I.monotone_lo i q.2 (Fin.zero_le _)).trans_lt (hq i).1,
    (hq i).2.trans_le (I.monotone_hi i q.2 (Fin.le_last _))⟩

/-- The box of a grid is open. -/
theorem isOpen_paramBox (I : ParamGrid k P) : IsOpen I.box := by
  simp only [ParamGrid.box, mem_Ioo, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt ((I.lo i 0).continuous.comp continuous_snd)
      ((continuous_apply i).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply i).comp continuous_fst)
        ((I.hi i _).continuous.comp continuous_snd))

/-- The times of the points of a member in the selected box. -/
def selectedTimes (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (μ : FamilyMember d m k) :
    Set (Canon.Bordism.Ambient d) :=
  {e | ∀ i, e.2 i ∈ Ioo (μ.lo i (g i 0)) (μ.hi i (g i (Fin.last _)))}

/-- The part of a member in the selected box, with the selected intervals. -/
def selectMember (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (μ : FamilyMember d m k) :
    FamilyMember d m k' where
  lo i j := μ.lo i (g i j)
  hi i j := μ.hi i (g i j)
  part β := μ.part β ∩ selectedTimes g μ

/-- The times of a point stay in the selected box of a family near it. -/
theorem selectedTimes_mem_nhds (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) {μ : FamilyMember d m k}
    {e : Canon.Bordism.Ambient d} (he : e ∈ selectedTimes g μ) : selectedTimes g μ ∈ 𝓝 e := by
  refine IsOpen.mem_nhds ?_ he
  simp only [selectedTimes, mem_Ioo, ofPred_forall, ofPred_and]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)).inter
      (isOpen_lt ((continuous_apply i).comp continuous_snd) continuous_const)

/-- Selection keeps families. -/
theorem isMemberFamily_selectMember (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    {v : P → FamilyMember d m k} (hv : IsMemberFamily n v) :
    IsMemberFamily n fun s ↦ selectMember g (v s) := by
  obtain ⟨F, rfl⟩ := hv
  let I := selectGrid g F.grid
  have hB : IsOpen {p : Canon.Bordism.Ambient d × P | paramTime p ∈ I.box} :=
    (isOpen_paramBox I).preimage continuous_paramTime
  refine ⟨⟨I, fun β ↦ F.part β ∩ {p | paramTime p ∈ I.box}, fun β ↦ ?_, fun β γ h ↦
    (F.disjoint h).mono inter_subset_left inter_subset_left⟩, rfl⟩
  obtain ⟨N, hN⟩ := F.isFamily β
  refine ⟨N, ⟨fun _ hp ↦ hp.2, fun p hp ↦ hN.eq_zero p hp.1, ?_, fun p hp hbox ↦ ⟨?_, hbox⟩,
    hN.bounded.subset (image_mono inter_subset_left), fun p hp i j hj ↦ ?_⟩⟩
  · exact IsFibrewiseSubmanifold.of_local fun q hq ↦ ⟨_, paramIncl N ⁻¹' {p | paramTime p ∈ I.box},
      hN.isFibrewiseSubmanifold, hq.1, hB.preimage (continuous_paramIncl N), hq.2,
      fun q' hq' ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq'⟩⟩⟩
  · exact hN.isClosed p (closure_mono inter_subset_left hp) (box_selectGrid_subset g F.grid hbox)
  · have h := hN.submersive p hp.1 i (g i j) hj
    rwa [paramTangent, show {e | (e, p.2) ∈ F.part β ∩ {p | paramTime p ∈ I.box}} =
        {e | (e, p.2) ∈ F.part β} ∩ selectedTimes g (F.member p.2) from rfl,
      tangentConeAt_inter_nhds (selectedTimes_mem_nhds g hp.2), ← paramTangent]

end TangleGeneral.Continuous
