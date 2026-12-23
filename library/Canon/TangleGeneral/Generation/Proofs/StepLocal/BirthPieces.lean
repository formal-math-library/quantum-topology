import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentMember
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BirthBent
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PointPieces
import Canon.TangleGeneral.Generation.Proofs.StepLocal.ThinFramed

/-!
# Small pieces of members with framed height are bent or have only extrema

Near a point at which no parameter has vanishing first and second derivative of the height a
member with framed height has only extrema.  Near one at which some parameter has, a birth, it is
bent, with one inflection and one level point of each sign.  So the pieces lying close to a point
have one of the two profiles, and every member has a trimming in the last stage over them.

## Main results

* `TangleGeneral.Generation.exists_nhds_hasBentProfile`: the profiles near a point.
* `TangleGeneral.Generation.isTrimmable_lastStage_bentOrExtrema`: the trimming.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (CutModel regridMember timesInside isOpen_timesInside)
open TangleGeneral.Labels (regridLabels label_regridLabels_of_mem label_regridLabels_of_notMem)
open scoped ContDiff Topology Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)}
  {P : Type} [TopologicalSpace P] {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K} {s : P}
  {e : Canon.Bordism.Ambient (k + 1)}

omit [TopologicalSpace X] [TopologicalSpace P] in
/-- A member has one set of points. -/
theorem union_eq_part_zero (μ : FamilyMember (k + 1) 1 K) : μ.union = μ.part 0 := by
  refine Subset.antisymm (fun y hy ↦ ?_) (subset_iUnion μ.part 0)
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hy
  rwa [Subsingleton.elim 0 β]

/-- **Extrema next to a point which is not a birth.** Where every parameter with critical height
has nonzero second derivative, the labels nearby meet the condition of the extrema. -/
theorem eventually_good_extrema (hv : IsMarkedFamily (framedCondition k) v)
    (he : e ∈ (v s).base.part 0)
    (hnd : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = e.2 → deriv c 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, c t ∈ memberSlice (v s).base) → heightDeriv c 1 = 0 → heightDeriv c 2 ≠ 0) :
    ∀ᶠ y in 𝓝 e, ∀ z, (v s).label y = some z →
      (extremaCondition k).Good (v s).base.union y z.1.1.2 := by
  have hM : (markedCutModel (framedCondition k) π).IsFamily v := isFamily_markedCutModel_iff.2 hv
  filter_upwards [eventually_eq_framedCondition hM he] with y hiso z hz
  have hy : y ∈ (v s).base.part 0 :=
    union_eq_part_zero (v s).base ▸ hv.isTangFamily.mem_union hz
  have hy0 : y.1 = 0 := hv.isTangFamily.fst_eq_zero s y (hv.isTangFamily.mem_union hz)
  have hslice : ∀ {c : ℝ → Fin (k + 1) → ℝ},
      (∀ᶠ t in 𝓝 0, c t ∈ {y' | ((y.1, y') : Canon.Bordism.Ambient (k + 1)) ∈ (v s).base.union}) →
        ∀ᶠ t in 𝓝 0, c t ∈ memberSlice (v s).base := fun hA ↦ hA.mono fun t ht ↦ by
    rw [mem_ofPred_eq, hy0, union_eq_part_zero] at ht
    exact ht
  by_cases hye : y = e
  · subst hye
    have key : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y.2 → deriv c 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0,
          c t ∈ {y' | ((y.1, y') : Canon.Bordism.Ambient (k + 1)) ∈ (v s).base.union}) →
        heightData c z.1.1.2 ∈ framedHeightData ∧ heightData c (-z.1.1.2) ∈ framedHeightData :=
      fun c hc h0 hd hA ↦ heightData_and_neg_mem_iff.2 <| by
        by_cases h1 : heightDeriv c 1 = 0
        · have h2 := hnd c hc h0 hd (hslice hA) h1
          have h := hv.good s y z hz c hc h0 hd hA
          refine Or.inr ((lt_or_gt_of_ne h2).elim (fun h2 ↦ Or.inr ⟨h2, ?_⟩) Or.inl)
          rcases h with h | h | h | h
          · exact absurd h1 h
          · exact absurd h h2.not_gt
          · exact h.2
          · exact right_ne_zero_of_mul h.ne'
        · exact Or.inl h1
    exact ⟨fun c hc h0 hd hA ↦ (key c hc h0 hd hA).1, fun c hc h0 hd hA ↦ (key c hc h0 hd hA).2⟩
  · have hne : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y.2 → deriv c 0 ≠ 0 →
        (∀ᶠ t in 𝓝 0,
          c t ∈ {y' | ((y.1, y') : Canon.Bordism.Ambient (k + 1)) ∈ (v s).base.union}) →
        heightDeriv c 1 ≠ 0 := fun c hc h0 hd hA h1 ↦ hye <| (hiso hy).1 <|
      (isHorizontalIn_iff ((markedCutModel (framedCondition k) π).isMemberFamily hM)
        (fun q y hy ↦ hv.isTangFamily.fst_eq_zero q y (mem_iUnion.2 ⟨0, hy⟩)) hy hc h0 hd
        (hslice hA)).2 h1
    exact ⟨fun c hc h0 hd hA ↦ Or.inl (hne c hc h0 hd hA),
      fun c hc h0 hd hA ↦ Or.inl (hne c hc h0 hd hA)⟩

/-- **Bent next to a birth.** Near a birth the points are bent for their labels and one horizontal
covector, at most one is an inflection, for each sign at most one is level, and where one is both
the height is injective. -/
theorem exists_nhds_bent (hv : IsMarkedFamily (framedCondition k) v) (he : e ∈ (v s).base.part 0)
    {c : ℝ → Fin (k + 1) → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hc0 : c 0 = e.2) (hcd : deriv c 0 ≠ 0)
    (hcA : ∀ᶠ t in 𝓝 0, c t ∈ memberSlice (v s).base) (h1 : heightDeriv c 1 = 0)
    (h2 : heightDeriv c 2 = 0) :
    ∃ O ∈ 𝓝 e, ∃ ξ : Fin k → ℝ,
      (∀ y ∈ memberSlice (v s).base, ((0 : ℕ → ℝ), y) ∈ O → ∃ z, (v s).label (0, y) = some z ∧
        IsBentAt (memberSlice (v s).base) y z.1.1.2 ξ) ∧
      (∀ y ∈ memberSlice (v s).base, ∀ y' ∈ memberSlice (v s).base, ((0 : ℕ → ℝ), y) ∈ O →
        ((0 : ℕ → ℝ), y') ∈ O → IsInflectionAt (memberSlice (v s).base) y →
          IsInflectionAt (memberSlice (v s).base) y' → y = y') ∧
      (∀ ε : ℝ, ε ≠ 0 → ∀ y ∈ memberSlice (v s).base, ∀ y' ∈ memberSlice (v s).base,
        ((0 : ℕ → ℝ), y) ∈ O → ((0 : ℕ → ℝ), y') ∈ O → IsLevelAt ε (memberSlice (v s).base) y →
          IsLevelAt ε (memberSlice (v s).base) y' → y = y') ∧
      ∀ y ∈ memberSlice (v s).base, ((0 : ℕ → ℝ), y) ∈ O →
        IsInflectionAt (memberSlice (v s).base) y → IsLevelAt 1 (memberSlice (v s).base) y →
          InjOn (fun z : Fin (k + 1) → ℝ ↦ z (Fin.last k))
            (memberSlice (v s).base ∩ {z | ((0 : ℕ → ℝ), z) ∈ O}) := by
  have h0 : ∀ q, ∀ y ∈ (v q).base.part 0, y.1 = 0 :=
    fun q y hy ↦ hv.isTangFamily.fst_eq_zero q y (mem_iUnion.2 ⟨0, hy⟩)
  have hS := isFibrewiseSubmanifold_memberTimes (v := fun q ↦ (v q).base)
    ((markedCutModel (framedCondition k) π).isMemberFamily (isFamily_markedCutModel_iff.2 hv)) h0
  obtain ⟨wL, hwL, hlab⟩ := hv.isTangFamily.exists_label
  let j : memberTimes (fun q ↦ (v q).base) → CobordismLow.totalSet fun q ↦ (v q).base :=
    fun p ↦ ⟨(((0 : ℕ → ℝ), p.1.1), p.1.2), mem_iUnion.2 ⟨0, p.2⟩⟩
  let w : memberTimes (fun q ↦ (v q).base) → Fin (k + 1) → ℝ := fun p ↦ (wL (j p)).1.1.2
  have hw : Continuous w := by
    have hj : Continuous j := Continuous.subtype_mk (by fun_prop) _
    exact (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).comp (hwL.comp hj)
  have he0 : e = ((0 : ℕ → ℝ), e.2) := Prod.ext (h0 s e he) rfl
  have hp : (e.2, s) ∈ memberTimes (fun q ↦ (v q).base) :=
    show ((0 : ℕ → ℝ), e.2) ∈ (v s).base.part 0 from he0 ▸ he
  have hf : IsFramedAt (fibreSet (memberTimes fun q ↦ (v q).base) s) e.2 (w ⟨_, hp⟩) :=
    IsFramedAt.congr_nhds (hv.good s ((0 : ℕ → ℝ), e.2) _ (hlab (j ⟨_, hp⟩)).1)
      (Eventually.of_forall fun y hy ↦ mem_iUnion.2 ⟨0, hy⟩)
  obtain ⟨ξ, hξ⟩ := isBentAt_of_birth hS hp hf hc hc0 hcd hcA h1 h2
  obtain ⟨V, hV, hbent, -, -, hinf, hlev, hinj⟩ := exists_bentWindow hS hw (p₀ := ⟨_, hp⟩) hξ
  refine ⟨{y | (y.2, s) ∈ V},
    (continuous_snd.prodMk continuous_const).continuousAt.preimage_mem_nhds hV, ξ, ?_, ?_, ?_,
    fun y hy hyO hi hl z hz z' hz' ↦ hinj (y, s) hyO hy hi hl ⟨hz.2, hz.1⟩ ⟨hz'.2, hz'.1⟩⟩
  · exact fun y hy hyO ↦ ⟨_, (hlab (j ⟨(y, s), hy⟩)).1, hbent ⟨(y, s), hy⟩ hyO⟩
  · exact fun y hy y' hy' hyO hyO' hi hi' ↦
      congrArg Prod.fst (hinf (y, s) hyO (y', s) hyO' hy hy' rfl hi hi')
  · exact fun ε hε y hy y' hy' hyO hyO' hi hi' ↦
      congrArg Prod.fst (hlev ε hε (y, s) hyO (y', s) hyO' hy hy' rfl hi hi')

/-- **The profile near a point.** New intervals which see only points close to one point of a
member with framed height leave a member which is bent or has only extrema. -/
theorem exists_nhds_hasBentProfile (hv : IsMarkedFamily (framedCondition k) v)
    (he : e ∈ (v s).base.part 0) :
    ∃ O ∈ 𝓝 e, ∃ a, ∀ {K' : Fin (k + 1) → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ),
      (v s).base.part 0 ∩ timesInside lo hi ⊆ O →
        HasBentProfile π a (regridLabels lo hi (v s)) := by
  by_cases hb : ∃ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 ∧ c 0 = e.2 ∧ deriv c 0 ≠ 0 ∧
      (∀ᶠ t in 𝓝 0, c t ∈ memberSlice (v s).base) ∧ heightDeriv c 1 = 0 ∧ heightDeriv c 2 = 0
  · obtain ⟨c, hc, hc0, hcd, hcA, h1, h2⟩ := hb
    obtain ⟨O, hO, ξ, hbent, hinf, hlev, hinj⟩ := exists_nhds_bent hv he hc hc0 hcd hcA h1 h2
    refine ⟨O, hO, true, fun lo hi hsub ↦ ⟨ξ, fun y hy ↦ ?_, fun y hy y' hy' ↦ ?_,
      fun ε hε y hy y' hy' ↦ ?_, fun y hy hi hl ↦ ?_⟩⟩
    · obtain ⟨z, hz, hzb⟩ := hbent y hy.1 (hsub hy)
      exact ⟨z, (label_regridLabels_of_mem (v s) hy.2).trans hz,
        hzb.congr_nhds (Eventually.of_forall fun _ hz ↦ hz.1)⟩
    · exact hinf y hy.1.1 y' hy'.1.1 (hsub hy.1) (hsub hy'.1)
        (hy.2.congr_nhds (eventually_mem_memberSlice_regrid hy.1.2))
        (hy'.2.congr_nhds (eventually_mem_memberSlice_regrid hy'.1.2))
    · exact hlev ε hε y hy.1.1 y' hy'.1.1 (hsub hy.1) (hsub hy'.1)
        (hy.2.congr_nhds (eventually_mem_memberSlice_regrid hy.1.2))
        (hy'.2.congr_nhds (eventually_mem_memberSlice_regrid hy'.1.2))
    · refine (hinj y hy.1 (hsub hy) (hi.congr_nhds (eventually_mem_memberSlice_regrid hy.2))
        (hl.congr_nhds (eventually_mem_memberSlice_regrid hy.2))).mono ?_
      exact fun z hz ↦ ⟨hz.1, hsub hz⟩
  · push Not at hb
    refine ⟨_, eventually_good_extrema hv he hb, false, fun lo hi hsub y z hz ↦ ?_⟩
    by_cases hy : y ∈ timesInside lo hi
    · rw [label_regridLabels_of_mem (v s) hy] at hz
      change (extremaCondition k).Good (regridMember lo hi (v s).base).union y z.1.1.2
      rw [Labels.union_regridMember]
      refine (extremaCondition k).good_congr ?_ (hsub ⟨?_, hy⟩ z hz)
      · filter_upwards [(isOpen_timesInside lo hi).mem_nhds hy] with y' hy'
        exact ⟨fun h ↦ ⟨h, hy'⟩, And.left⟩
      · exact union_eq_part_zero (v s).base ▸ hv.isTangFamily.mem_union hz
    · exact absurd ((label_regridLabels_of_notMem (v s) hy).symm.trans hz)
        (Option.some_ne_none z).symm

/-- **Every member with framed height is trimmable** into the last stage over the families with
one profile in all members. -/
theorem isTrimmable_lastStage_bentOrExtrema {d : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    (v : ((markedCutModel (framedCondition k) π).diagram.obj d) _⦋0⦌) :
    (markedCutModel (framedCondition k) π).trimming.IsTrimmable
      (CutModel.lastStage (bentOrExtremaSub π (framedCondition k))) v := by
  refine CutModel.isTrimmable_lastStage_of_points (isHereditary_bentOrExtremaSub π _)
    (injOn_snd_markedCutModel v.2 _ 0) (isThinWindow_half_framedCondition v) ?_ fun e he ↦ ?_
  · refine fun w c hw hne ↦ ⟨false, fun q y z hz ↦ absurd (hne q) ?_⟩
    exact Nonempty.ne_empty ⟨y, union_eq_part_zero (w.1 q).base ▸ w.2.1.mem_union hz⟩
  · obtain ⟨O, hO, a, ha⟩ := exists_nhds_hasBentProfile (isFamily_markedCutModel_iff.1 v.2) he
    refine ⟨O, hO, fun w c hw hsub ↦ ⟨a, fun q ↦ ?_⟩⟩
    have hcq : c q = stdSimplex.vertex 0 :=
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))) _ _
    have hpart := hw.part_eq q
    rw [hcq] at hpart
    change HasBentProfile π a (w.1 q)
    rw [hw.eq_regrid q, hcq]
    exact ha _ _ (hpart ▸ hsub q)

end TangleGeneral.Generation
