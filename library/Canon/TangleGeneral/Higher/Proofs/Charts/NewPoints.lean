import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Canon.TangleGeneral.Continuous.Proofs.Marked.Open
import Canon.TangleGeneral.Higher.Proofs.Cap.Centre
import Canon.TangleGeneral.Higher.Proofs.Charts.Rows
import Canon.TangleGeneral.Higher.Proofs.Classes.Middle
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred

/-!
# One new point in each member moves continuously

Over an open condition the new points of a marked tangle form a closed set of horizontal points, so
over a compact set of parameters they form a compact set.  So when each member has exactly one new
point this point moves continuously: the tangle has a centre.  In the middle of a step the new
points persist along the parameter, so there it is enough that no member has two.

## Main results

* `TangleGeneral.Higher.isCompact_newPoints`: new points over compact parameters.
* `TangleGeneral.Higher.hasCentre_newMarking_of_existsUnique`: one new point in each member.
* `TangleGeneral.Higher.exists_section_newMarking`: new points of the middle of a step persist.
* `TangleGeneral.Higher.hasCentre_newMarking_middle`: at most one in each member is enough there.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open CobordismGeneral (CriticalData criticalData)
open Metric
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Condition

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G₀ : MarkCondition k (n + 1) V}
  {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The points of a family with values which are not good for an open condition form a closed
set. -/
theorem isClosed_isBadAt (hG₀ : G₀.IsOpenCondition)
    (z : ((markedTangles π V).obj K).obj L) :
    IsClosed {x : (LabelledSimplex.toPBordSimplex (z : LabelledSimplex _ _ _)).M |
      IsBadAt G₀ (simplexMembers (z : LabelledSimplex _ _ _) x.1.2.2) (0, x.1.2.1)} := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len) _ := z
  have hmem : ∀ x : σ.toPBordSimplex.M,
      ((0, x.1.2.1) : Canon.Bordism.Ambient (k + (n + 1))) ∈
        (simplexMembers σ x.1.2.2).base.union := by
    rintro ⟨⟨x₀, y, s⟩, hx⟩
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    exact mem_union_simplexMembers σ hx
  have hopen := (MarkCondition.IsOpenCondition.isOpen_setOf_good hG₀
    (isTangFamily_simplexMembers σ)).preimage
    (f := fun x : σ.toPBordSimplex.M ↦
      (⟨((0, x.1.2.1), x.1.2.2), hmem x⟩ : CobordismLow.totalSet fun s ↦ (simplexMembers σ s).base))
    ((((continuous_const).prodMk (continuous_fst.comp (continuous_snd.comp
      continuous_subtype_val))).prodMk (continuous_snd.comp (continuous_snd.comp
        continuous_subtype_val))).subtype_mk _)
  convert hopen.isClosed_compl using 1
  ext x
  have hlab := label_simplexMembers_of_mem σ (hmem x)
  exact ⟨fun h hg ↦ h _ hlab (hg _ hlab), fun h lab hlab' hgood ↦ h fun lab' hlab'' ↦
    Option.some_injective _ (hlab'.symm.trans hlab'') ▸ hgood⟩

/-- **The new points over a compact set of parameters form a compact set.** -/
theorem isCompact_newPoints (hG₀ : G₀.IsOpenCondition) (z : ((markedTangles π V).obj K).obj L)
    {B : Set (ExtSimplex L.unop.len)} (hB : IsCompact B) :
    IsCompact {p : (Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len |
      p.2 ∈ B ∧ (newMarking π G₀).IsPoint z p.1 p.2} := by
  have h := ((isCompact_horizontal_points z hB).inter_right (isClosed_isBadAt hG₀ z)).image
    (f := fun x ↦ x.1.2) (continuous_snd.comp continuous_subtype_val)
  convert h using 1
  ext ⟨y, s⟩
  constructor
  · exact fun ⟨hs, ⟨hy, hh⟩, hbad⟩ ↦ ⟨⟨(0, y, s), hy⟩, ⟨⟨hs, hh⟩, hbad⟩, rfl⟩
  · rintro ⟨⟨⟨x₀, y', s'⟩, hx⟩, ⟨⟨hs, hh⟩, hbad⟩, e⟩
    obtain rfl : x₀ = 0 := Subsingleton.elim _ _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hs, ⟨hx, hh⟩, hbad⟩

/-- **One new point in each member moves continuously**, so it is a centre. -/
theorem hasCentre_newMarking_of_existsUnique (hG₀ : G₀.IsOpenCondition)
    (z : ((markedTangles π V).obj K).obj L)
    (h : ∀ s, ∃! y, (newMarking π G₀).IsPoint z y s) : (newMarking π G₀).HasCentre z := by
  choose c hc huniq using h
  refine ⟨c, continuous_iff_continuousAt.2 fun s₀ ↦ ?_,
    fun y s ↦ ⟨huniq s y, fun e ↦ e ▸ hc s⟩⟩
  have : LocallyCompactSpace (ExtSimplex L.unop.len) := ExtSimplex.isLocallyCompactSpace _
  obtain ⟨B, hB, hBn⟩ := exists_compact_mem_nhds s₀
  rw [ContinuousAt, tendsto_def]
  intro U hU
  have hbad := (((isCompact_newPoints hG₀ z hB).inter_right
    ((isOpen_interior (s := U)).isClosed_compl.preimage continuous_fst)).image
      continuous_snd).isClosed
  have hs₀ : s₀ ∉ Prod.snd '' ({p | p.2 ∈ B ∧ (newMarking π G₀).IsPoint z p.1 p.2} ∩
      Prod.fst ⁻¹' (interior U)ᶜ) := by
    rintro ⟨⟨y, s⟩, ⟨⟨-, hy⟩, hyU⟩, rfl⟩
    exact hyU (by rw [mem_interior_iff_mem_nhds]; exact huniq s y hy ▸ hU)
  filter_upwards [hBn, hbad.isOpen_compl.mem_nhds hs₀] with s hs hns
  exact interior_subset (s := U) (not_not.1 fun hcU ↦ hns ⟨(c s, s), ⟨⟨hs, hc s⟩, hcU⟩, rfl⟩)

/-- **When new points persist, at most one in each member is enough**: a tangle with one has one in
each member, continuously. -/
theorem hasCentre_newMarking_of_atMostOne (hG₀ : G₀.IsOpenCondition)
    (z : ((markedTangles π V).obj K).obj L)
    (hone : ∀ y y' s, (newMarking π G₀).IsPoint z y s → (newMarking π G₀).IsPoint z y' s → y = y')
    (hpersist : ∀ y s, (newMarking π G₀).IsPoint z y s →
      ∀ᶠ t in 𝓝 s, ∃ y', (newMarking π G₀).IsPoint z y' t)
    {y₀ : Fin (k + (n + 1)) → ℝ} {s₀ : ExtSimplex L.unop.len}
    (h₀ : (newMarking π G₀).IsPoint z y₀ s₀) : (newMarking π G₀).HasCentre z := by
  let E := {s : ExtSimplex L.unop.len | ∃ y, (newMarking π G₀).IsPoint z y s}
  have hopen : IsOpen E := isOpen_iff_mem_nhds.2 fun s ⟨y, hy⟩ ↦ hpersist y s hy
  have hclosed : IsClosed E := by
    refine isClosed_of_closure_subset fun s hs ↦ ?_
    have : LocallyCompactSpace (ExtSimplex L.unop.len) := ExtSimplex.isLocallyCompactSpace _
    obtain ⟨B, hB, hBn⟩ := exists_compact_mem_nhds s
    have hsub : E ∩ B ⊆ Prod.snd ''
        {p : (Fin (k + (n + 1)) → ℝ) × ExtSimplex L.unop.len |
          p.2 ∈ B ∧ (newMarking π G₀).IsPoint z p.1 p.2} :=
      fun t ⟨⟨y, hy⟩, htB⟩ ↦ ⟨(y, t), ⟨htB, hy⟩, rfl⟩
    obtain ⟨⟨y, t⟩, ⟨-, hy⟩, rfl⟩ :=
      ((isCompact_newPoints hG₀ z hB).image continuous_snd).isClosed.closure_subset
        (closure_mono hsub (mem_closure_iff_nhds.2 fun W hW ↦ by
          obtain ⟨t, ⟨htW, htB⟩, htE⟩ := mem_closure_iff_nhds.1 hs (W ∩ B) (inter_mem hW hBn)
          exact ⟨t, htW, htE, htB⟩))
    exact ⟨y, hy⟩
  have := ExtSimplex.preconnectedSpace L.unop.len
  exact hasCentre_newMarking_of_existsUnique hG₀ z fun s ↦
    let ⟨y, hy⟩ := eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s₀, y₀, h₀⟩) s
    ⟨y, hy, fun y' hy' ↦ hone y' y s hy' hy⟩

end Condition

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **New points of the middle of a step persist along the parameter.** -/
theorem exists_section_newMarking (z : ((markedTangles π (Mark k n)).obj K).obj L)
    (hz : (markedSub (middleCondition k n j) π).Mem z)
    {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex L.unop.len}
    (hy : (newMarking π (filtrationCondition k n j)).IsPoint z y s) :
    ∀ᶠ t in 𝓝 s, ∃ y', (newMarking π (filtrationCondition k n j)).IsPoint z y' t := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (K.unop i).len) _ := z
  let σM := σ.toPBordSimplex
  let U := fun t ↦ (simplexMembers σ t).base.union
  have hU : ∀ t e, e ∈ U t ↔ e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, t) ∈ σM.M := by
    refine fun t e ↦ ⟨fun he ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · obtain ⟨e₁, e₂⟩ := e
      obtain ⟨h₁, h₂⟩ := mem_union_stableTuple.1 he
      obtain rfl : e₁ = 0 := h₁
      refine ⟨rfl, ?_⟩
      convert h₂ using 0
      exact Iff.rfl
    · obtain ⟨e₁, e₂⟩ := e
      obtain rfl : e₁ = 0 := h₁
      exact mem_union_simplexMembers σ h₂
  obtain ⟨⟨hM, hh⟩, hbad⟩ := hy
  -- in each chart of each frame of the point the data are Morse
  let x : Total 0 (k + (n + 1)) L.unop.len := (0, y, s)
  have hlab := label_simplexMembers_of_mem σ ((hU s (0, y)).2 ⟨rfl, hM⟩)
  set lab := σ.label _ with hlabdef
  let w := lab.1.1.2
  have hQ : HasFrameData (fun J ↦ J.IsBeforeBirths j) (U s) (0, y) w := hz s (0, y) lab hlab
  have hnew : ¬ HasFrameData (CriticalData.IsInFiltration j) (U s) (0, y) w := hbad lab hlab
  have hh' : ∀ u ∈ verticalSpace σM.M x, u.2 (Fin.natAdd k (Fin.last n)) = 0 := by
    rw [Fin.natAdd_last]
    exact hh
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (verticalSpace σM.M x).subtype
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨δ, ε, g, h⟩ := exists_isSheetChart σM hM (LinearMap.toContinuousLinearMap q) (by
    rw [show (LinearMap.toContinuousLinearMap q).toLinearMap.domRestrict (verticalSpace σM.M x) =
      LinearMap.id from LinearMap.ext fun v ↦ LinearMap.congr_fun hq v]
    exact Function.bijective_id)
  have hG : Module.finrank ℝ (verticalSpace σM.M x) = n + 1 := σM.finrank_verticalSpace hM
  have hmorse : HasFrameData (fun J ↦ J.IsMorse j) (U s) (0, y) w := fun f hf c hc hcrit ↦ by
    obtain ⟨f', hf', hfi', hvert', hM'⟩ := h.exists_isMorse_of_new hG hh' (hU s) hQ hnew
    have hvert : ∀ i, ((0 : Fin 0 → ℝ), coordVector (f i)) ∈ verticalSpace σM.M x :=
      fun i ↦ coordVector_mem_verticalSpace (fun e he ↦ (hU s e).1 he) hc i
    exact CriticalData.IsMorse.congr
      (h.hessian_eq_of_isFrameChart hG hh' (fun e he ↦ (hU s e).1 he) hc _) rfl
      (h.isMorse_of_isMorse_frame hG hf hvert hf' hvert' hM'
        (h.data_of_hasDataAt hG (fun b hb ↦ (hU s (0, b)).2 ⟨rfl, hb⟩)
          ⟨hf.linearIndependent, hf.eq_zero⟩ hvert (h.chartSlope_centre hG hh') (hQ f hf)))
  obtain ⟨θ, η, p, -, hη, hp, hps, hsec, -⟩ :=
    h.exists_horizontalSection_of_new hG hh' (hU s) hQ hnew
  let B : Set (ExtSimplex L.unop.len) := Subtype.val ⁻¹' ball s.1 η
  have hB : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  have hpt : ∀ t : B, ((0, (p t.1.1).2) : Canon.Bordism.Ambient (k + (n + 1))) ∈ U t.1 :=
    fun t ↦ (hU _ _).2 ⟨rfl, by simpa [Subsingleton.elim (p t.1.1).1 0] using (hsec t.1 t.2).1⟩
  let Gm : MarkCondition k (n + 1) (Mark k n) :=
    classCondition k (fun J : CriticalData (n + 1) ↦ J.IsMorse j) (isScaleInvariant_isMorse j)
  have hGm : Gm.IsOpenCondition := fun _P _ _S hS _u hu ↦
    isOpen_setOf_hasFrameData (CobordismGeneral.Generation.isOpenCondition_isMorse j) hS hu
  have hcont : Continuous fun t : B ↦
      (⟨((0, (p t.1.1).2), t.1), hpt t⟩ :
        CobordismLow.totalSet fun t ↦ (simplexMembers σ t).base) :=
    ((continuous_const.prodMk (continuous_snd.comp (hp.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun t ↦ t.2))).prodMk
        continuous_subtype_val).subtype_mk _
  have hev := ((MarkCondition.IsOpenCondition.isOpen_setOf_good hGm
    (isTangFamily_simplexMembers σ)).preimage hcont).mem_nhds (x := ⟨s, mem_ball_self hη⟩)
    (fun lab' hlab' ↦ by
      simp only [hps] at hlab' ⊢
      exact Option.some_injective _ (hlab.symm.trans hlab') ▸ hmorse)
  obtain ⟨W, hW, hWsub⟩ := mem_nhds_subtype _ _ _ |>.1 hev
  filter_upwards [hW, hB.mem_nhds (mem_ball_self hη)] with t htW htB
  obtain ⟨htM, hth⟩ := hsec t htB
  rw [Subsingleton.elim (p t.1).1 0] at htM hth
  refine ⟨(p t.1).2, ⟨htM, by simpa [Fin.natAdd_last] using hth⟩, fun lab' hlab' hold ↦ ?_⟩
  -- a Morse point of the index is not in the step
  let x' : Total 0 (k + (n + 1)) L.unop.len := (0, (p t.1).2, t)
  have hMt := hWsub (show (⟨t, htB⟩ : B) ∈ Subtype.val ⁻¹' W from htW) lab' hlab'
  obtain ⟨q', hq'⟩ := LinearMap.exists_leftInverse_of_injective (verticalSpace σM.M x').subtype
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨δ', ε', g', h'⟩ := exists_isSheetChart σM htM (LinearMap.toContinuousLinearMap q') (by
    rw [show (LinearMap.toContinuousLinearMap q').toLinearMap.domRestrict (verticalSpace σM.M x') =
      LinearMap.id from LinearMap.ext fun v ↦ LinearMap.congr_fun hq' v]
    exact Function.bijective_id)
  have hG' : Module.finrank ℝ (verticalSpace σM.M x') = n + 1 := σM.finrank_verticalSpace htM
  have hU' := fun b hb ↦ (hU t (0, b)).2 ⟨rfl, hb⟩
  obtain ⟨f, hf, hfi, hvert, hJ⟩ := h'.exists_data_of_hasFrameData hG' hth htM hU' hMt
  exact hJ.not_isInFiltration
    (CobordismGeneral.Generation.isRegular_criticalData
      (h'.isFrameChart hG' hU' hfi hvert).contDiffAt_snd _) le_rfl
    (h'.data_of_hasDataAt hG' hU' hfi hvert (h'.chartSlope_centre hG' hth) (hold f hf))

/-- **At most one new point of the middle of a step in each member gives a centre.** -/
theorem hasCentre_newMarking_middle (z : ((markedTangles π (Mark k n)).obj K).obj L)
    (hz : (markedSub (middleCondition k n j) π).Mem z)
    (hone : ∀ y y' s, (newMarking π (filtrationCondition k n j)).IsPoint z y s →
      (newMarking π (filtrationCondition k n j)).IsPoint z y' s → y = y')
    {y₀ : Fin (k + (n + 1)) → ℝ} {s₀ : ExtSimplex L.unop.len}
    (h₀ : (newMarking π (filtrationCondition k n j)).IsPoint z y₀ s₀) :
    (newMarking π (filtrationCondition k n j)).HasCentre z :=
  hasCentre_newMarking_of_atMostOne (isOpenCondition_filtrationCondition k n j) z hone
    (fun _ _ h ↦ exists_section_newMarking z hz h) h₀

end TangleGeneral.Higher
