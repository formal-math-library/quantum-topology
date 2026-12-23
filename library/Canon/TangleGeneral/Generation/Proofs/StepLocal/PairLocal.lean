import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentMargin
import Canon.TangleGeneral.Generation.Proofs.StepLocal.BentPair
import Canon.TangleGeneral.Generation.Proofs.StepLocal.InnerInflection
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairOpen
import Canon.TangleGeneral.Local.Proofs.Trimming.Exhaustion

/-!
# Families with only extrema, or all pair members up to trimming, include locally

In the model of marked members with framed height these families form a subdiagram: in selected
intervals pair members up to trimming stay such or get only extrema, in all members alike.  The
families of bent members or members with only extrema are near each parameter of this kind, as
being a pair member up to trimming is open, and halving carries these families back into them.
So as those include locally in all families, these do.

## Main definitions

* `TangleGeneral.Generation.pairOrExtremaSub π`: the subdiagram.

## Main results

* `TangleGeneral.Generation.isOpen_isMarkedAt_extremaCondition`: only extrema is open.
* `TangleGeneral.Generation.isLocal_bentOrExtremaSub_ι`, `isLocal_pairOrExtremaSub_ι`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Excision (CutModel regridMember trimLo trimHi timesInside)
open TangleGeneral.Labels (regridLabels label_regridLabels_of_mem)
open TangleGeneral.Local (Sub IsLocal)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k 1)} {K : Fin (k + 1) → ℕ}
  {P : Type} [TopologicalSpace P]

/-- **Only extrema is open** along families of marked members: the horizontal points stay among
the extrema. -/
theorem isOpen_isMarkedAt_extremaCondition [T2Space P] [WeaklyLocallyCompactSpace P]
    {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K} (hv : IsTangFamily v) :
    IsOpen {s | IsMarkedAt (extremaCondition k) (v s)} := by
  have h0 : ∀ s, ∀ e ∈ (v s).base.part 0, e.1 = 0 := fun s e he ↦
    hv.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)
  set S := memberTimes fun s ↦ (v s).base
  have hS : IsFibrewiseSubmanifold 1 S := isFibrewiseSubmanifold_memberTimes hv.isMemberFamily h0
  obtain ⟨w, hw, hwl⟩ := exists_continuous_covector hv
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1
    ((isOpen_setOf_isFramedAt hS hw).inter (isOpen_setOf_isFramedAt hS hw.neg))
  have hgood : ∀ {s y z}, (v s).label ((0 : ℕ → ℝ), y) = some z → ∀ hy : (y, s) ∈ S,
      (extremaCondition k).Good (v s).base.union ((0 : ℕ → ℝ), y) z.1.1.2 ↔ (y, s) ∈ V := by
    intro s y z hz hy
    obtain ⟨z', hz', hzw⟩ := hwl ⟨(y, s), hy⟩
    obtain rfl : z = z' := Option.some_injective _ (hz.symm.trans hz')
    rw [extremaCondition_good_iff, hzw]
    exact (Set.ext_iff.1 hVeq ⟨(y, s), hy⟩).symm
  refine isOpen_iff_mem_nhds.2 fun s hs ↦ ?_
  have hhor : ∀ e, IsHorizontalIn (v s).base e → (e.2, s) ∈ V := by
    rintro ⟨f, y⟩ he
    obtain rfl : f = 0 := h0 s _ he.1
    obtain ⟨z, hz, -⟩ := hwl ⟨(y, s), he.1⟩
    exact (hgood hz he.1).1 (hs _ z hz)
  have hev := eventually_horizontal_mem (n := 1) hv.isMemberFamily
    (O := (fun p : Canon.Bordism.Ambient (k + 1) × P ↦
      ((p.1.2, p.2) : (Fin (k + 1) → ℝ) × P)) ⁻¹' V)
    (hV.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) hhor
  filter_upwards [hev] with q hq ⟨f, y⟩ z hz
  have heq : ((f, y) : Canon.Bordism.Ambient (k + 1)) ∈ (v q).base.part 0 :=
    Labels.union_eq_part (v q).base ▸ hv.mem_union hz
  obtain rfl : f = 0 := h0 q _ heq
  by_cases hh : IsHorizontalIn (v q).base ((0 : ℕ → ℝ), y)
  · exact (hgood hz heq).2 (hq _ hh)
  rw [extremaCondition_good_iff]
  have hne : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → c 0 = y → deriv c 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, c t ∈ memberSlice (v q).base) → heightDeriv c 1 ≠ 0 :=
    fun c hc hc0 hd hA h1 ↦ hh
      ((isHorizontalIn_iff hv.isMemberFamily h0 heq hc hc0 hd hA).2 h1)
  exact ⟨fun c hc hc0 hd hA ↦ Or.inl (hne c hc hc0 hd hA),
    fun c hc hc0 hd hA ↦ Or.inl (hne c hc hc0 hd hA)⟩

variable (π) in
/-- Only extrema, or a pair member up to trimming. -/
def HasPairProfile (a : Bool) {K : Fin (k + 1) → ℕ}
    (μ : TangMember (markProj π (Fin (k + 1) → ℝ)) K) : Prop :=
  bif a then IsPairUpTo μ.base (markValue μ) else IsMarkedAt (extremaCondition k) μ

variable (π) in
/-- **The families with only extrema in all members, or all whose members are pair members up to
trimming.** -/
def pairOrExtremaSub : Sub (markedCutModel (framedCondition k) π : CutModel 1 (k + 1)).diagram :=
  Sub.ofMem (fun v ↦ ∃ a, ∀ s, HasPairProfile π a (v.1 s))
    (fun _ _ ⟨a, h⟩ ↦ ⟨a, fun _ ↦ h _⟩) fun {d d'} g {L} v ⟨a, h⟩ ↦ by
      have hM : IsMarkedFamily (framedCondition k) v.1 := isFamily_markedCutModel_iff.1 v.2
      cases a
      · exact ⟨false, fun s ↦ IsMarkedAt.regrid (h s) _ _⟩
      · -- one choice in all members
        have : PreconnectedSpace (Canon.TopologicalSimplex L.unop.len) :=
          Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (L.unop.len + 1))).isPreconnected
        have hcl := isClopen_hasInnerInflection hM.isTangFamily.isMemberFamily
          (fun s e he ↦ hM.isTangFamily.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)) h
          fun i ↦ (g.unop i).toOrderHom
        rcases isClopen_iff.1 hcl with he | he
        · exact ⟨false, fun s ↦ ((IsPairUpTo.select hM (h s) _).resolve_left fun hi ↦
            notMem_empty s (he.subset hi.1)).2⟩
        · exact ⟨true, fun s ↦ ((IsPairUpTo.select hM (h s) _).resolve_right fun hi ↦
            hi.1 (he.symm.subset (mem_univ s))).2⟩

/-- The model of marked members with framed height. -/
private abbrev pairModel (π : C(X, Plane k 1)) : CutModel 1 (k + 1) :=
  markedCutModel (framedCondition k) π

/-- The families all whose members have one of the two profiles. -/
theorem mem_pairOrExtremaSub_iff {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ}
    {v : (CutModel.diagram (pairModel π) |>.obj d).obj L} :
    (pairOrExtremaSub π).Mem v ↔ (∀ s, IsMarkedAt (extremaCondition k) (v.1 s)) ∨
      ∀ s, IsPairUpTo (v.1 s).base (markValue (v.1 s)) :=
  ⟨fun ⟨a, h⟩ ↦ by cases a; exacts [Or.inl h, Or.inr h],
    fun h ↦ h.elim (fun h ↦ ⟨false, h⟩) fun h ↦ ⟨true, h⟩⟩

/-- Pullbacks keep the subdiagram. -/
theorem mem_pull_pairOrExtremaSub {d : Local.Index (k + 1)} {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b))
    {v : (CutModel.diagram (pairModel π) |>.obj d) _⦋b⦌} (h : (pairOrExtremaSub π).Mem v) :
    (pairOrExtremaSub π).Mem (((CutModel.trimming (pairModel π)).pullbacks d).pull u v) :=
  let ⟨c, hc⟩ := h
  ⟨c, fun _ ↦ hc _⟩

/-- Trimmings keep the subdiagram. -/
theorem isTrimClosed_pairOrExtremaSub :
    (CutModel.trimming (pairModel π)).IsTrimClosed (pairOrExtremaSub π) := by
  rintro d l r v ⟨a, h⟩
  refine ⟨a, fun s ↦ ?_⟩
  cases a
  · exact IsMarkedAt.regrid (h s) _ _
  · obtain ⟨hlt, hlo, hhi⟩ := intervals_of_isMemberFamily
      ((markedCutModel (framedCondition k) π).isMemberFamily v.2) s
    exact ((h s).trim hlt hlo hhi (r.2 s)).congr fun y hy ↦ markValue_trim hy

variable (π) in
/-- **Bent or extremal members are local.** -/
theorem isLocal_bentOrExtremaSub_ι :
    IsLocal (bentOrExtremaSub π (framedCondition k)).ι :=
  CutModel.isLocal_ι_of_isTrimmable (isHereditary_bentOrExtremaSub π _)
    (hasMargin_stageTower_bentOrExtremaSub π _) isTrimmable_lastStage_bentOrExtrema

/-- A bent member of a family which does not have only extrema is a pair member up to trimming. -/
theorem isPairUpTo_of_hasBentProfile {v : P → TangMember (markProj π (Fin (k + 1) → ℝ)) K}
    (hv : IsMarkedFamily (framedCondition k) v) {s : P} {a : Bool}
    (h : HasBentProfile π a (v s)) (hne : ¬ IsMarkedAt (extremaCondition k) (v s)) :
    IsPairUpTo (v s).base (markValue (v s)) := by
  cases a
  · exact absurd h hne
  obtain ⟨hlt, hlo, hhi⟩ :=
    intervals_of_isMemberFamily (v := fun q ↦ (v q).base) hv.isTangFamily.isMemberFamily s
  exact (IsBentMember.isPairMember hv h hne).isPairUpTo hlt hlo hhi

/-- The halving of a family of the subdiagram is bent or has only extrema. -/
theorem mem_bentOrExtremaSub_trim_half {d : Local.Index (k + 1)} {l : ℕ}
    {v : (CutModel.diagram (pairModel π) |>.obj d) _⦋l⦌} (r : CobordismLow.Tower.Scale l)
    (hr : ∀ s, r.1 s = 1 / 2) (h : (pairOrExtremaSub π).Mem v) :
    (bentOrExtremaSub π (framedCondition k)).Mem ((CutModel.trimming (pairModel π)).trim r v) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun s ↦ ?_⟩
  cases a
  · exact IsMarkedAt.regrid (ha s) _ _
  have hM : IsMarkedFamily (framedCondition k) v.1 := isFamily_markedCutModel_iff.1 v.2
  obtain ⟨hlt, hlo, hhi⟩ :=
    intervals_of_isMemberFamily (v := fun q ↦ (v.1 q).base) hM.isTangFamily.isMemberFamily s
  have hp := (ha s).isPairValued_trim hlt hlo hhi ⟨by norm_num, le_rfl⟩
  rw [← hr s] at hp
  exact IsPairValued.isBentMember
    (isFamily_markedCutModel_iff.1 ((CutModel.trimming (pairModel π)).trim r v).2)
    (hp.congr fun y hy ↦ markValue_trim hy)

variable (π) in
/-- **Families with only extrema, or all pair members up to trimming, include locally** in all,
as being a pair member up to trimming is open along families. -/
theorem isLocal_pairOrExtremaSub_ι : IsLocal (pairOrExtremaSub π).ι := by
  let T := CutModel.trimming (pairModel π)
  let Y := bentOrExtremaSub π (framedCondition k)
  have hY : CutModel.IsHereditary Y 0 := isHereditary_bentOrExtremaSub π _
  let W := CutModel.smallBase Y
  let Z := CutModel.smallBase (pairOrExtremaSub π)
  have hU : IsLocal (Sub.homOfLE (Local.le_locallyIn (pairOrExtremaSub π) T.pullbacks T.map_pull
      fun u _ h ↦ mem_pull_pairOrExtremaSub u h)) :=
    Local.isLocal_le_locallyIn _ _ _ fun u _ h ↦ mem_pull_pairOrExtremaSub u h
  have hW : T.IsTrimClosed W :=
    CutModel.isTrimClosed_of_isHereditary (CutModel.isHereditary_smallBase hY)
  have hZ : T.IsTrimClosed Z := fun {d l} r v h ↦
    (Local.mem_locallyIn_iff _ T.pullbacks T.map_pull _).2 fun x ↦ by
      obtain ⟨O, hO, hx, hmem⟩ := (Local.mem_locallyIn_iff _ T.pullbacks T.map_pull _).1 h x
      exact ⟨O, hO, hx, fun u hu ↦ (T.pull_trim u r v).symm ▸
        isTrimClosed_pairOrExtremaSub _ (hmem u hu)⟩
  -- bent or extremal families are near each parameter of the kind of the subdiagram
  have hYZ : ∀ {d : Local.Index (k + 1)} {l : ℕ}
      {v : (CutModel.diagram (pairModel π) |>.obj d) _⦋l⦌},
      Y.Mem v → Z.Mem v := fun {d l v} ⟨a, h⟩ ↦
    (Local.mem_locallyIn_iff _ T.pullbacks T.map_pull _).2 fun x ↦ by
      have hM : IsMarkedFamily (framedCondition k) v.1 := isFamily_markedCutModel_iff.1 v.2
      by_cases hx : IsMarkedAt (extremaCondition k) (v.1 x)
      · exact ⟨_, isOpen_isMarkedAt_extremaCondition hM.isTangFamily, hx,
          fun u hu ↦ ⟨false, fun s ↦ hu ⟨s, rfl⟩⟩⟩
      have : LocallyPathConnectedSpace (Canon.TopologicalSimplex l) :=
        (convex_stdSimplex ℝ (Fin (l + 1))).locallyPathConnectedSpace
      exact ⟨_, isOpenMemberCondition_isPairUpTo _ hM, isPairUpTo_of_hasBentProfile hM (h x) hx,
        fun u hu ↦ ⟨true, fun s ↦ hu ⟨s, rfl⟩⟩⟩
  have hWZ : W ≤ Z := fun {d L} v h ↦ Local.isLocalInParameter_locallyIn _ T (l := L.unop.len) v
    fun x ↦ by
      obtain ⟨O, hO, hx, hmem⟩ := (Local.mem_locallyIn_iff _ T.pullbacks T.map_pull _).1 h x
      exact ⟨O, hO, hx, fun u hu ↦ hYZ (hmem u hu)⟩
  -- halving carries them back
  have hhalf : ∀ {d : Local.Index (k + 1)} {l : ℕ}
      {v : (CutModel.diagram (pairModel π) |>.obj d) _⦋l⦌},
      Z.Mem v → W.Mem (T.trim (CobordismLow.Tower.halfScale l) v) := fun {d l v} h ↦
    (Local.mem_locallyIn_iff _ T.pullbacks T.map_pull _).2 fun x ↦ by
      obtain ⟨O, hO, hx, hmem⟩ := (Local.mem_locallyIn_iff _ T.pullbacks T.map_pull _).1 h x
      refine ⟨O, hO, hx, fun {m} u hu ↦ ?_⟩
      rw [T.pull_trim]
      exact mem_bentOrExtremaSub_trim_half _ (fun _ ↦ rfl) (hmem u hu)
  exact Local.Trimming.isLocal_ι_of_halve_into (Z := Z) (W := W)
    (CutModel.isLocal_le_smallBase hY) hU hWZ hW hZ hhalf (isLocal_bentOrExtremaSub_ι π)

end TangleGeneral.Generation
