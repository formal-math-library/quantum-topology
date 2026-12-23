import Canon.TangleGeneral.Excision.Proofs.Margins.Pairs
import Canon.TangleGeneral.Excision.Proofs.Margins.Parameters
import Canon.TangleGeneral.Higher.Proofs.Cover.Union
import Canon.TangleGeneral.Higher.Proofs.StepLocal.Births
import Canon.TangleGeneral.Higher.Proofs.StepLocal.CentredSmooth
import Canon.TangleGeneral.Higher.Proofs.StepLocal.PatchCondition

/-!
# Members in the middle of a step with at most one new point

In the middle of a step the new points are isolated in nearby members, so having all values in the
middle and at most one new point has box margins in every class, and small boxes around a point
with values in the middle have it.  The new points lie between the centres of the outer intervals,
so trimming changes nothing and the property is an open condition on members.  In a class of
marks its tangles are those with one new point in the middle, and values in the class, and the
old ones.

## Main definitions

* `TangleGeneral.Higher.IsMiddleOne j μ vals`: the property.

## Main results

* `TangleGeneral.Higher.hasBoxMargin_isMiddleOne`, `exists_nhds_isMiddleOne_regrid`.
* `TangleGeneral.Higher.isMiddleOne_trimMember_iff`: trimming changes nothing.
* `TangleGeneral.Higher.isOpenMemberCondition_isMiddleOne`: the openness.
* `TangleGeneral.Higher.mem_middleOneSub_iff`: the tangles.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismGeneral
open TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Labels (LabelledSimplex pathStart regridLabels)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)} {K : Fin (k + (n + 1)) → ℕ}

/-- **In the middle, with at most one new point**: all values are those of the middle of the step
and at most one is not one of the earlier step. -/
def IsMiddleOne (j : ℕ) (μ : FamilyMember (k + (n + 1)) 1 K)
    (vals : Canon.Bordism.Ambient (k + (n + 1)) → Option (Mark k n)) : Prop :=
  ∀ e ∈ μ.part 0, ∀ e' ∈ μ.part 0, ∀ w, vals e = some w →
    (middleCondition k n j).Good μ.union e w ∧
      (¬ (filtrationCondition k n j).Good μ.union e w → ∀ w', vals e' = some w' →
        ¬ (filtrationCondition k n j).Good μ.union e' w' → e = e')

/-- At two points of a marked member: the value at the first is in the middle, and they are not
two new points. -/
def IsMiddleOnePair (j : ℕ) (μ : TangMember (markProj π (Mark k n)) K)
    (e e' : Canon.Bordism.Ambient (k + (n + 1))) : Prop :=
  (∀ z, μ.label e = some z → (middleCondition k n j).Good μ.base.union e z.1.1.2) ∧
    (IsNewPointIn (filtrationCondition k n j) μ e →
      IsNewPointIn (filtrationCondition k n j) μ e' → e = e')

/-- In terms of the labels and the new points. -/
theorem isMiddleOne_iff {μ : TangMember (markProj π (Mark k n)) K} :
    IsMiddleOne j μ.base (markValue μ) ↔
      ∀ e ∈ μ.base.part 0, ∀ e' ∈ μ.base.part 0, IsMiddleOnePair j μ e e' := by
  refine forall₂_congr fun e _ ↦ forall₂_congr fun e' _ ↦ ⟨fun h ↦ ⟨fun z hz ↦ ?_, ?_⟩, ?_⟩
  · exact (h z.1.1.2 (by simp [markValue, hz])).1
  · rintro ⟨z, hz, hbad⟩ ⟨z', hz', hbad'⟩
    exact (h _ (by simp [markValue, hz])).2 hbad _ (by simp [markValue, hz']) hbad'
  · rintro ⟨hmid, hone⟩ w hw
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hw
    refine ⟨hmid z hz, fun hbad w' hw' hbad' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hw'
    exact hone ⟨z, hz, hbad⟩ ⟨z', hz', hbad'⟩

/-- It holds on nearby pairs of points: the new points of the middle are isolated. -/
theorem eventually_middleOne {l : ℕ} (v : ((markedCutModel G π).level K) _⦋l⦌)
    (x : Canon.TopologicalSimplex l) {e e' : Canon.Bordism.Ambient (k + (n + 1))}
    (he : e ∈ (v.1 x).base.part 0) (he' : e' ∈ (v.1 x).base.part 0)
    (hmid : ∀ z, (v.1 x).label e = some z →
      (middleCondition k n j).Good (v.1 x).base.union e z.1.1.2)
    (hone : IsNewPointIn (filtrationCondition k n j) (v.1 x) e →
      IsNewPointIn (filtrationCondition k n j) (v.1 x) e' → e = e') :
    ∀ᶠ p in 𝓝 ((e, e'), x), p.1.1 ∈ (v.1 p.2).base.part 0 → p.1.2 ∈ (v.1 p.2).base.part 0 →
      IsMiddleOnePair j (v.1 p.2) p.1.1 p.1.2 := by
  have hv : IsTangFamily v.1 := v.2.1
  have hf₁ := (continuous_fst.fst.prodMk continuous_snd).continuousAt (x := ((e, e'), x))
  have hf₂ := (continuous_fst.snd.prodMk continuous_snd).continuousAt (x := ((e, e'), x))
  have hev₁ := hf₁.eventually
    (eventually_good (e := e) (isOpenCondition_middleCondition k n j) v he hmid)
  suffices ∀ᶠ p in 𝓝 ((e, e'), x), p.1.1 ∈ (v.1 p.2).base.part 0 →
      p.1.2 ∈ (v.1 p.2).base.part 0 → IsNewPointIn (filtrationCondition k n j) (v.1 p.2) p.1.1 →
        IsNewPointIn (filtrationCondition k n j) (v.1 p.2) p.1.2 → p.1.1 = p.1.2 by
    filter_upwards [hev₁, this] with p h₁ h₂ hp hp'
    exact ⟨h₁ hp, h₂ hp hp'⟩
  have hF := isOpenCondition_filtrationCondition k n j
  by_cases hnew : IsNewPointIn (filtrationCondition k n j) (v.1 x) e
  · by_cases hnew' : IsNewPointIn (filtrationCondition k n j) (v.1 x) e'
    · obtain rfl : e = e' := hone hnew hnew'
      obtain ⟨z, hz, hbad⟩ := hnew
      have hgood := hmid z hz
      have hpart : (v.1 x).base.union = (v.1 x).base.part 0 := Labels.union_eq_part _
      rw [hpart] at hgood hbad
      have h0 : ∀ q, ∀ y ∈ (v.1 q).base.part 0, y.1 = 0 := fun q y hy ↦
        hv.fst_eq_zero q y (mem_iUnion.2 ⟨0, hy⟩)
      obtain ⟨hhor, hnd⟩ := isHorizontalIn_and_injective_of_new hv.isMemberFamily h0 he hgood hbad
      obtain ⟨U, hU, hev⟩ :=
        eventually_subsingleton_horizontal (k := k + n) hv.isMemberFamily h0 hhor hnd
      filter_upwards [prod_mem_nhds (prod_mem_nhds hU hU) hev] with p hp hy hy' h h'
      exact hp.2 _ hp.1.1 _ hp.1.2 (isHorizontalIn_of_new hv hy h) (isHorizontalIn_of_new hv hy' h')
    · exact (hf₂.eventually (eventually_not_isNewPointIn hF hv (mem_iUnion.2 ⟨0, he'⟩)
        hnew')).mono fun p hp _ hy' _ h' ↦ absurd h' (hp (mem_iUnion.2 ⟨0, hy'⟩))
  · exact (hf₁.eventually (eventually_not_isNewPointIn hF hv (mem_iUnion.2 ⟨0, he⟩)
      hnew)).mono fun p hp hy _ h _ ↦ absurd h (hp (mem_iUnion.2 ⟨0, hy⟩))

variable (G j) in
/-- It is read in any box around two points. -/
theorem middleOne_regrid_iff {K' : Fin (k + (n + 1)) → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ)
    (μ : (markedCutModel G π).Member K) :
    ∀ e ∈ timesInside lo hi, ∀ e' ∈ timesInside lo hi,
      IsMiddleOnePair j (regridLabels lo hi μ) e e' ↔ IsMiddleOnePair j μ e e' := fun e he e' he' ↦
  and_congr (forall_good_regrid_iff _ lo hi μ he)
    (imp_congr (isRegridInvariant_isNewPointIn G _ π lo hi μ e he)
      (imp_congr (isRegridInvariant_isNewPointIn G _ π lo hi μ e' he') Iff.rfl))

/-- New intervals keep it. -/
theorem isMiddleOne_regrid {K' : Fin (k + (n + 1)) → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ)
    (μ : (markedCutModel G π).Member K) (h : IsMiddleOne j μ.base (markValue μ)) :
    IsMiddleOne j (regridLabels lo hi μ).base (markValue (regridLabels lo hi μ)) :=
  isMiddleOne_iff.2 fun e he e' he' ↦ (middleOne_regrid_iff j G lo hi μ e he.2 e' he'.2).2
    (isMiddleOne_iff.1 h e he.1 e' he'.1)

/-- **It has box margins.** -/
theorem hasBoxMargin_isMiddleOne :
    (markedCutModel G π).HasBoxMargin fun μ ↦ IsMiddleOne j μ.base (markValue μ) := by
  intro K K' l v x C hC hCv lo hi h hCin
  exact (hasBoxMargin_forall_pair (M := markedCutModel G π)
    (fun μ ↦ IsMiddleOnePair j μ)
    (fun lo hi μ ↦ middleOne_regrid_iff j G lo hi μ)
    (fun v x _ he _ he' hQ ↦ eventually_middleOne v x he he' hQ.1 hQ.2)
    v x C hC hCv lo hi (isMiddleOne_iff.1 h) hCin).mono
      fun s hs {K''} lo' hi' hsub ↦ isMiddleOne_iff.2 (hs lo' hi' hsub)

/-- **Small boxes around a point with values in the middle have it.** -/
theorem exists_nhds_isMiddleOne_regrid {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    (v : ((markedCutModel G π).diagram.obj d) _⦋0⦌) {x : Canon.TopologicalSimplex 0}
    {e : Canon.Bordism.Ambient (k + (n + 1))} (he : e ∈ (v.1 x).base.part 0)
    (hmid : ∀ z, (v.1 x).label e = some z →
      (middleCondition k n j).Good (v.1 x).base.union e z.1.1.2) :
    ∃ O ∈ 𝓝 e, ∀ {K' : Fin (k + (n + 1)) → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ),
      (regridLabels lo hi (v.1 x)).base.part 0 ⊆ O →
        IsMiddleOne j (regridLabels lo hi (v.1 x)).base (markValue (regridLabels lo hi (v.1 x))) := by
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_pair_regrid (M := markedCutModel G π)
    (fun μ ↦ IsMiddleOnePair j μ)
    (fun lo hi μ ↦ middleOne_regrid_iff j G lo hi μ) (μ := v.1 x) (e := e)
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      (eventually_middleOne v x he he hmid fun _ _ ↦ rfl))
  exact ⟨O, hO, fun lo hi hsub ↦ isMiddleOne_iff.2 (h lo hi hsub)⟩

section Family

variable {P : Type} [TopologicalSpace P] {v : P → TangMember (markProj π (Mark k n)) K}

/-- **Trimming changes nothing**: the new points are between the centres. -/
theorem isMiddleOne_trimMember_iff (hv : IsMarkedFamily G v) (s : P) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) :
    IsMiddleOne j ((markedCutModel G π).trimMember c (v s)).base
        (markValue ((markedCutModel G π).trimMember c (v s))) ↔
      IsMiddleOne j (v s).base (markValue (v s)) := by
  refine ⟨fun h ↦ isMiddleOne_iff.2 fun e he e' he' ↦ ?_, isMiddleOne_regrid (G := G) _ _ _⟩
  have hlt : ∀ i a, (v s).base.lo i a < (v s).base.hi i a := fun i a ↦
    (Generation.lo_lt_hi_member (k := k + n) hv.isTangFamily.isMemberFamily s i a).1
  have hin : ∀ {y}, y ∈ (v s).base.part 0 → IsNewPointIn (filtrationCondition k n j) (v s) y →
      y ∈ timesInside (trimLo c (v s).base.lo (v s).base.hi)
        (trimHi c (v s).base.lo (v s).base.hi) := fun {y} hy hnew ↦ by
    have he' : ((0 : ℕ → ℝ), y.2) = y :=
      Prod.ext (hv.isTangFamily.fst_eq_zero s y (mem_iUnion.2 ⟨0, hy⟩)).symm rfl
    rw [← he']
    exact centredBox_subset_timesBox_trim hlt hc.1 (mem_centredBox_of_new hv.isTangFamily hy hnew)
  have key := isMiddleOne_iff.1 h
  refine ⟨fun z hz ↦ ?_, fun hnew hnew' ↦ ?_⟩
  · by_cases hold : (filtrationCondition k n j).Good (v s).base.union e z.1.1.2
    · exact good_middleCondition_of_filtrationCondition hold
    have he₀ := hin he ⟨z, hz, hold⟩
    exact (forall_good_regrid_iff _ _ _ (v s) he₀).1
      (key e ⟨he, he₀⟩ e ⟨he, he₀⟩).1 z hz
  · exact ((middleOne_regrid_iff j G _ _ (v s) e (hin he hnew) e' (hin he' hnew')).1
      (key e ⟨he, hin he hnew⟩ e' ⟨he', hin he' hnew'⟩)).2 hnew hnew'

end Family

/-- **It is an open condition on members.** -/
theorem isOpenMemberCondition_isMiddleOne :
    IsOpenMemberCondition (K := K) G π (IsMiddleOne j) := by
  intro P _ _ _ _ v hv
  convert HasBoxMargin.isOpen_exists_trimMember (M := markedCutModel G π)
    (Pr := fun μ ↦ IsMiddleOne j μ.base (markValue μ))
    hasBoxMargin_isMiddleOne (isFamily_markedCutModel_iff.2 hv) (r := 0) le_rfl using 1
  refine Set.ext fun s ↦ ⟨fun h ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, fun ⟨c, hc, h⟩ ↦ ?_⟩
  · exact (isMiddleOne_trimMember_iff hv s ⟨by norm_num, by norm_num⟩).2 h
  · exact (isMiddleOne_trimMember_iff hv s ⟨hc.1, hc.2.le⟩).1 h

/-- The values in a class are a condition on centres. -/
theorem isCentreCondition_mem (B : Sub (markedTangles π (Mark k n))) :
    (newMarking π (filtrationCondition k n j)).IsCentreCondition fun {_ _} z ↦ B.Mem z where
  map f _ _ h := B.mem_map f h
  app {_ _} g {_} _ _ h _ := B.mem_app g h

variable (π G j) in
/-- **The middle of a step in a class**: the tangles with one new point, allowed in the middle,
and values in the class, and the old ones. -/
abbrev middleOneSub : Sub (markedTangles π (Mark k n)) :=
  oneNewSub π (middleCondition k n j) (isCentreCondition_mem (j := j) (markedSub G π))

/-- It lies in the class when the earlier data are allowed. -/
theorem middleOneSub_le (hG₀ : ∀ {U e w}, (filtrationCondition k n j).Good U e w →
    G.Good U e w) : middleOneSub j π G ≤ markedSub G π :=
  fun _ _ z h ↦ h.2.elim
    (fun h ↦ markedSub_mono hG₀ z
      ((unmarked_newMarking (isGoodOffHorizontal_classCondition _ _)).le z h))
    fun h ↦ h.2

/-- **The middle member by member**: its tangles in the class are those whose members are in the
middle with at most one new point. -/
theorem mem_middleOneSub_iff {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} {z : ((markedTangles π (Mark k n)).obj d).obj L}
    (hz : (markedSub G π).Mem z) :
    (middleOneSub j π G).Mem z ↔ ∀ s, IsMiddleOne j
      (simplexMembers (z : LabelledSimplex _ _ _) s).base
      (markValue (simplexMembers (z : LabelledSimplex _ _ _) s)) := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) _ := z
  let M := newMarking π (filtrationCondition k n j)
  have hv : IsMarkedFamily G (simplexMembers σ) :=
    isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers σ, hz⟩
  have hiff : ∀ {y s}, M.IsPoint z y s ↔ IsNewPointIn (filtrationCondition k n j)
      (simplexMembers σ s) (0, y) :=
    isPoint_newMarking_iff (isGoodOffHorizontal_classCondition _ _) z
  have hzero : ∀ {s e}, IsNewPointIn (filtrationCondition k n j) (simplexMembers σ s) e →
      e = ((0 : ℕ → ℝ), e.2) := fun {s e} ⟨w, hw, _⟩ ↦
    Prod.ext (hv.isTangFamily.fst_eq_zero s e (hv.isTangFamily.mem_union hw)) rfl
  constructor
  · rintro ⟨hm, h⟩ s
    refine isMiddleOne_iff.2 fun e _ e' _ ↦ ⟨fun w hw ↦ hm s e w hw, fun hnew hnew' ↦ ?_⟩
    have hp : M.IsPoint z e.2 s := hiff.2 (hzero hnew ▸ hnew)
    rcases h with h | ⟨⟨c, -, hc⟩, -⟩
    · exact absurd hp (h e.2 s)
    · have h₁ := (hc e.2 s).1 hp
      have h₂ := (hc e'.2 s).1 (hiff.2 (hzero hnew' ▸ hnew'))
      rw [hzero hnew, hzero hnew', h₁, h₂]
  · intro h
    have hm : (markedSub (middleCondition k n j) π).Mem z := fun s e w hw ↦ by
      have he : e ∈ (simplexMembers σ s).base.part 0 :=
        Labels.union_eq_part (simplexMembers σ s).base ▸ hv.isTangFamily.mem_union hw
      exact (isMiddleOne_iff.1 (h s) e he e he).1 w hw
    refine ⟨hm, or_iff_not_imp_left.2 fun hold ↦ ?_⟩
    obtain ⟨y₀, s₀, h₀⟩ := M.exists_isPoint hold
    refine ⟨hasCentre_newMarking_middle z hm (fun y y' s hy hy' ↦ ?_) h₀, hz⟩
    have hpart : ∀ {y}, IsNewPointIn (filtrationCondition k n j) (simplexMembers σ s) (0, y) →
        ((0 : ℕ → ℝ), y) ∈ (simplexMembers σ s).base.part 0 := fun {y} ⟨w, hw, _⟩ ↦
      Labels.union_eq_part (simplexMembers σ s).base ▸ hv.isTangFamily.mem_union hw
    exact (Prod.mk.inj ((isMiddleOne_iff.1 (h s) _ (hpart (hiff.1 hy)) _ (hpart (hiff.1 hy'))).2
      (hiff.1 hy) (hiff.1 hy'))).2

end TangleGeneral.Higher
