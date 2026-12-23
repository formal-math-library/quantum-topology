import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegFlat
import Canon.TangleGeneral.Higher.Proofs.Birth.LegFrameData
import Canon.TangleGeneral.Higher.Proofs.Birth.LegInduction

/-!
# The frame data of the new leg of the births

After the new leg contracts across the axis the families squeezed again are, on the axis, those
reached by the first map magnified, so the data at the inflections of the first map, the cubic and
the magnification are data for the frames of the straight move at their inflections.  The profiles
are the values over the squeezed spans, and between the levels of the squeezed windows second
derivatives over the magnification are allowed for the data.

## Main definitions

* `TangleGeneral.Higher.birthLegData`, `birthLegProfile`, `birthLegScale`: the three.

## Main results

* `TangleGeneral.Higher.isInflectionData_birthLeg`, `isFrameData_birthLeg`: **the frame data.**
* `TangleGeneral.Higher.birthLegData_map`: they are natural.
* `TangleGeneral.Higher.birthLegProfile_eq_foldValue`: **the profiles are the values.**
* `TangleGeneral.Higher.mem_boundSet_birthLeg`: **the second derivatives are allowed.**
-/

open CategoryTheory Simplicial Opposite Set Filter HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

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
  (flat : SmoothMargins (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})
  {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g p) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L)

/-- **The data at the inflections** of the first map of the leg. -/
def birthLegData : ExtSimplex L.unop.len → BirthPoint k n :=
  legBirthData (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    (exists_memberChart_birthNewMap h hn hπ hB) z

/-- **The profiles**: the cubics at the end of the shrink. -/
def birthLegProfile : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ :=
  legProfile (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall) z

/-- **The magnification** of the forms across the axis. -/
def birthLegScale (s : ExtSimplex L.unop.len) : ℝ :=
  1 + legMagnification
    (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
    (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
    flat hflat z s.1

/-- **They are natural.** -/
theorem birthLegData_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (s : ExtSimplex L'.unop.len) :
    birthLegData h hn hπ hB hBP hall ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      birthLegData h hn hπ hB hBP hall z (ExtSimplex.map f.unop.toOrderHom s) ∧
    (∀ Y, birthLegProfile h hn hπ hB hBP hall ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) (Y, s.1) =
      birthLegProfile h hn hπ hB hBP hall z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
    birthLegScale h hn hπ hB hBP hall flat hflat
        ((birthPart π p (IsPairClass g p) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.map f z) s =
      birthLegScale h hn hπ hB hBP hall flat hflat z (ExtSimplex.map f.unop.toOrderHom s) :=
  ⟨legBirthData_map
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
      (exists_memberChart_birthNewMap h hn hπ hB) f z s,
    fun Y ↦ legProfile_map
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) f z s Y,
    congrArg (1 + ·) (legMagnification_map
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall) flat hflat f z s)⟩

/-- The families squeezed again are the shrunk ones contracted across. -/
theorem exists_isShrunkAcross_birthLeg :
    ∃ τ J₀ T₀, IsShrunkAcross
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
      flat hflat (markTwistAction k n) z τ (LabelledSimplex.toPBordSimplex
        ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z))
      J₀ T₀ :=
  let ⟨τ, J₀, T₀, hν, _⟩ := exists_isShrunkAcross_squeezeAgainMap h hn hBP _ _ _ _ flat hflat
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
  ⟨τ, J₀, T₀, hν⟩

/-- Their members have charts, with the fold over the squeezed span and the centre in it. -/
private theorem charts_birthLeg :
    let σ := LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z
    HasMemberCharts σ p ∧ ∀ s, ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s)
      ((J (axisDir k n)).b (Fin.last _) s), Y ∈ foldSet σ s := by
  refine ⟨hasMemberCharts_of_hasBirthForm _
    (hasBirthForm_squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)
      (fun E t ↦ hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat _ E t) z),
    fun s Y hY ↦ ?_⟩
  obtain ⟨dom, φ, F, sh, hch, hdom, -⟩ :=
    (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1.exists_chart s
  exact (mem_foldSet_iff hn hch).2 (hdom Y hY)

/-- The centre is in the fold. -/
private theorem legInflection_mem_birthLeg (s : ExtSimplex L.unop.len) :
    (legInflection (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _)
      (descends_birthNewMap h hn hBP hπ _ hB _ hall)).value z s ∈
      foldSet (LabelledSimplex.toPBordSimplex
        ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)) s :=
      by
  have hroom := (alongRoom_cuts_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat z).1
  have := (charts_birthLeg h hn hπ hB hBP hall T flat hflat z).2 s _ (hroom.centre s)
  simpa only [birthLegCentre, pointValue_val] using this

variable {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)

include hax in
/-- **Data at the inflections**, at every axis. -/
theorem isInflectionData_birthLeg :
    IsInflectionData ax p
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)
      (birthLegMark h hn hπ hB hBP hall flat hflat z) (birthLegData h hn hπ hB hBP hall z)
      (birthLegProfile h hn hπ hB hBP hall z) (birthLegScale h hn hπ hB hBP hall flat hflat z) :=
  let ⟨_, _, _, hν⟩ := exists_isShrunkAcross_birthLeg h hn hπ hB hBP hall T flat hflat z
  hν.isInflectionData (charts_birthLeg h hn hπ hB hBP hall T flat hflat z).1
    (legInflection_mem_birthLeg h hn hπ hB hBP hall T flat hflat z)
    (exists_memberChart_birthNewMap h hn hπ hB) hax

variable {a₀ : ι} (hg : g a₀ = 1) (hi : (p : ℕ) + 1 ≤ n)

include hax hg in
/-- **Data for the frames below the top axis.** -/
theorem isFrameData_birthLeg :
    IsFrameData ax hi g p
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)
      (birthLegMark h hn hπ hB hBP hall flat hflat z) (birthLegData h hn hπ hB hBP hall z)
      (birthLegProfile h hn hπ hB hBP hall z) (birthLegScale h hn hπ hB hBP hall flat hflat z) :=
  let ⟨_, _, _, hν⟩ := exists_isShrunkAcross_birthLeg h hn hπ hB hBP hall T flat hflat z
  hν.isFrameData (charts_birthLeg h hn hπ hB hBP hall T flat hflat z).1
    (legInflection_mem_birthLeg h hn hπ hB hBP hall T flat hflat z)
    (exists_memberChart_birthNewMap h hn hπ hB) hax hg hi

/-- **The profiles are the values along the folds** over the squeezed spans. -/
theorem birthLegProfile_eq_foldValue (s : ExtSimplex L.unop.len) :
    let σ := LabelledSimplex.toPBordSimplex
      ((squeezeAgainMap T (birthLegAcrossStage h hn hπ hB hBP hall T flat hflat)).app L z)
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z
    ∀ Y ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
      Y ∈ foldSet σ s ∧ birthLegProfile h hn hπ hB hBP hall z (Y, s.1) = foldValue σ (Y, s) := by
  intro σ J Y hY
  obtain ⟨τ, J₀, T₀, hν⟩ := exists_isShrunkAcross_birthLeg h hn hπ hB hBP hall T flat hflat z
  obtain ⟨hc, hspan⟩ := charts_birthLeg h hn hπ hB hBP hall T flat hflat z
  exact ⟨hspan s Y hY, (hν.foldValue_eq_legProfile hc (hspan s Y hY)).self_of_nhds.symm⟩

include hax hg in
/-- **Second derivatives over the magnification are allowed** for the data where straight lines
from the profiles take values between the levels of the squeezed windows, with the margins of the
leg. -/
theorem mem_boundSet_birthLeg (s : ExtSimplex L.unop.len) {t Y c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let flat := birthLegFlat h hn hπ hB hBP hall hg hax hi
    let hflat := isUpperSet_birthLegFlat h hn hπ hB hBP hall hg hax hi
    let J := acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
      (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z
    let D := birthLegData h hn hπ hB hBP hall z
    let μ := birthLegProfile h hn hπ hB hBP hall z
    (1 - t) * μ (Y, s.1) + t * modelProfile μ (Y, s.1) ∈
        Ioo ((J (Fin.last (k + n))).a 0 s) ((J (Fin.last (k + n))).b (Fin.last _) s) →
      c ∈ uIcc 0 (deriv (deriv fun W ↦ (1 - t) * μ (W, s.1) + t * modelProfile μ (W, s.1)) Y) →
      ∀ c₀ μ₀, (s, c / birthLegScale h hn hπ hB hBP hall flat hflat z s) ∈
        (birthFrame ax hi D (birthSlopeAt ax hi D g) c₀ μ₀).boundSet ax g
          (fun s ↦ (D s).covectorRead ax hi) fun s ↦ (D s).mark.2.2 := by
  intro flat hflat J D μ hY hc c₀ μ₀
  obtain ⟨τ, J₀, T₀, hν⟩ := exists_isShrunkAcross_birthLeg h hn hπ hB hBP hall T flat hflat z
  obtain ⟨h₁, h₂⟩ := (hν.bounds (nonempty_foldStar_squeezeAgainMap
    (isBirthSubpart_inf_newPart h hBP) T hn _
    (hasBirthForm_birthLegAcrossStage h hn hπ hB hBP hall T flat hflat fun _ ↦ 1) z).some s).1
  exact mem_boundSet_legBirthData (hfold := nonempty_foldStar_birthNewMap h hn hπ _ hB _)
    (hcharts := hasMemberCharts_birthNewMap h hn hπ _ hB _) (flat := flat) (hflat := hflat)
    (exists_memberChart_birthNewMap h hn hπ hB) hax hg hi
    (fun t Λ hΛ ↦ (legFlat_spec
      (birthNewMap h hn hπ (isOpenCondition_isPairClass g p) hB (SimplexData.self _))
      (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
      (hasMemberCharts_birthNewMap h hn hπ _ hB _) (descends_birthNewMap h hn hBP hπ _ hB _ hall)
      (isOpenCondition_isPairClass g p) (exists_memberChart_birthNewMap h hn hπ hB) _ _
      z t Λ hΛ).2.2) s ht
    ⟨h₁.trans_lt hY.1, hY.2.trans_le h₂⟩ hc c₀ μ₀

end TangleGeneral.Higher
