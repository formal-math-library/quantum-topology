import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegFlat
import Canon.TangleGeneral.Higher.Proofs.Birth.FrameProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegMove

/-!
# The new leg to the chosen frames of the straight move

After the contraction across the axis the inflection of the leg is that of the values along the
folds.  So where frame data at the families squeezed again with the carried marks have the values
there as profiles, the chosen frames start where the marks end, and below the top axis the squeeze
reaches their straight move.

## Main results

* `TangleGeneral.Higher.isFoldInflection_birthLegCentre`: the centre is the inflection.
* `TangleGeneral.Higher.isReached_straightStage_chosen`: **the straight move is reached.**
-/

open CategoryTheory Simplicial Opposite Set Filter HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type} [Fintype ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g p)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)

/-- **After contracting across, the centre is the inflection** of the values along the fold. -/
theorem isFoldInflection_birthLegCentre
    (flat : SmoothMargins (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
    (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
        IsUpperSet {Λ | flat.Allows z s Λ})
    {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len) :
    IsFoldInflection (LabelledSimplex.toPBordSimplex
        ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)) s
      (birthLegCentre h hn hπ hB hBP hall z s.1) := by
  obtain ⟨τ, J₀, T₀, hν, -, -⟩ := exists_isShrunkAcross_squeezeAgainMap h hn hBP _ _ _ _ flat hflat
    (birthNarrowStage h hn hB hBP _ (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
      (birthLegChoice h hn hπ hB hBP hall T flat hflat))
    (hasBirthForm_birthNarrowStage h hn hB hBP _
      (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat)
      (birthLegChoice h hn hπ hB hBP hall T flat hflat))
    (fun w z ↦ hasAcrossCuts_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
    (fun w z ↦ missesVertical_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) (fun _ _ ↦ rfl) w z)
    (fun w z ↦ acrossImage_birthSubpart_mem h hn hπ hB hBP hall _ _ _ _ w z)
    (isShrunkPart_birthNarrowStage h hn hπ hB hBP hall T flat hflat
      (birthLegChoice h hn hπ hB hBP hall T flat hflat) (fun _ ↦ rfl) fun _ _ ↦ rfl) z
  obtain ⟨dom, φ, F, sh, -, -, -, -, hchart, -, -, hF⟩ := hν.exists_chart s
  have hroom := (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1
  obtain ⟨dom', φ', F', sh', hch', hdom', -⟩ := hroom.exists_chart s
  have hX := (mem_foldSet_iff hn hch').2 (hdom' _ (hroom.centre s))
  have hc := hasMemberCharts_of_hasBirthForm _
    (hasBirthForm_squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
      (fun E t ↦ hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat _ E t) z)
  have hev := (foldValue_eventuallyEq hchart hX hn).trans
    (eventually_of_mem (((hc.isOpen_foldSet hn).preimage (Continuous.prodMk_left s)).mem_nhds hX)
      fun Y hY ↦ hF Y hY)
  refine ⟨hX, (Filter.EventuallyEq.iteratedDeriv_eq 2 hev).trans ?_⟩
  rw [show iteratedDeriv 2 = fun f : ℝ → ℝ ↦ deriv (deriv f) by
    funext f; rw [iteratedDeriv_succ, iteratedDeriv_one]]
  simpa only [birthLegCentre, pointValue_val] using (isInflectedProfile_legShift
    (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _)
    (descends_birthNewMap h hn hBP hπ _ hB _ hall) flat hflat z s).inflection

variable {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
  (hi : (p : ℕ) + 1 ≤ n)
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → BirthPoint k n}
  {prof : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ExtSimplex L.unop.len → ℝ}
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L →
      ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    I ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) =
      fun a ↦ (I z a).spatial f.unop.toOrderHom)
  (hdata : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    IsFrameData ax hi g p ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))).app L z)
      (birthLegMark h hn hπ hB hBP hall (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) z) (D z) (prof z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)
    (s : ExtSimplex L'.unop.len),
    D ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      D z (ExtSimplex.map f.unop.toOrderHom s) ∧
    (∀ Y, prof ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) (Y, s.1) =
      prof z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
    μ ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    let F := inflectionFrame ax hi g (LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))).app L z)) (D z) (prof z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L),
    frameGraph ((hdata z).isStraightFrame hn) (hplaced w z) (markTwistAction k n)
      (markedFamily (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
          (birthLegFlat h hn hπ hB hBP hall hg hax hi)
          (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi)))
        (birthLegMark h hn hπ hB hBP hall (birthLegFlat h hn hπ hB hBP hall hg hax hi)
          (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi)) z)
      (inflectionSource hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      (inflectionSource_mem hn (hdata z).hasMemberCharts (hdata z).exists_inflection)
      ((hdata z).isSource hn hax) ∈
      (birthPart π p (IsPairClass g p) B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L)
  (hprof : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) (s : ExtSimplex L.unop.len),
    let last := birthLegAcrossStage h hn hπ hB hBP hall T
      (birthLegFlat h hn hπ hB hBP hall hg hax hi)
      (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn last
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T _
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) fun _ ↦ 1) z
    let σ := LabelledSimplex.toPBordSimplex ((squeezeAgainMap T last).app L z)
    ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      Y ∈ foldSet σ s ∧ prof z (Y, s.1) = foldValue σ (Y, s))

include hI hnat hprof in
/-- **Below the top axis the squeeze reaches the straight move of the chosen frames**, through a
move of their intervals from those of the contraction along the axis. -/
theorem isReached_straightStage_chosen :
    let C := FrameChoice.ofFrameData T
      (squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))) hn
      (birthLegMark h hn hπ hB hBP hall (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi))
      (fun f z s ↦ birthLegMark_map h hn hπ hB hBP hall
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) f z s)
      I hI (markTwistAction k n) hdata hnat hax hplaced hmem
    ∀ M : IntervalMove C.toGraphChoice,
      (∀ {L} (E : T.Data L), M.intervals (fun _ ↦ 0) E =
        acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
          (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T
            (birthLegFlat h hn hπ hB hBP hall hg hax hi)
            (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) fun _ ↦ 1) (T.toSimplex E)) →
      (∀ {L} (E : T.Data L), M.intervals (fun _ ↦ 1) E = C.intervals E) →
      SimplexData.Stage.IsReached
        (birthNewSqueeze hπ (isOpenCondition_isPairClass g p) hB hn
          (isGoodOffHorizontal_classCondition _ _) hBP h T)
        C.straightStage := by
  intro C M hI₀ hI₁
  have hjoin := fun {L : SimplexCategoryᵒᵖ} (E : T.Data L) ↦
    FrameChoice.ofFrameData_join T _ hn _
      (fun f z s ↦ birthLegMark_map h hn hπ hB hBP hall
        (birthLegFlat h hn hπ hB hBP hall hg hax hi)
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) f z s) I hI
      (markTwistAction k n) hdata hnat hax hplaced hmem E
      (fun s ↦ isFoldInflection_birthLegCentre h hn hπ hB hBP hall T _
        (isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi) (T.toSimplex E) s)
      (hprof (T.toSimplex E))
  exact isReached_straightStage_birthLeg h hn hπ hB hBP hall T _ _
    (fun _ z s Λ hΛ ↦ (birthLegFlat_le h hn hπ hB hBP hall hg hax hi z s Λ hΛ).1) _
    (fun f z s ↦ birthLegMark_map h hn hπ hB hBP hall _ _ f z s)
    (hasBirthFormNear_birthLegMovedImage h hn hπ hB hBP hall T _ _
      (birthLegFlat_le h hn hπ hB hBP hall hg hax hi))
    C rfl hax (fun _ ↦ rfl) (fun E ↦ (hjoin E).1) (fun E ↦ (hjoin E).2) M hI₀ hI₁

end TangleGeneral.Higher

end
