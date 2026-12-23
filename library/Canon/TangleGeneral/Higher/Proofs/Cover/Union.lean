import Canon.TangleGeneral.Continuous.Proofs.Marked.Open
import Canon.TangleGeneral.Higher.Proofs.Models
import Canon.TangleGeneral.Higher.Proofs.StepLocal.MarkedLocal
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# Unions of open classes of marked points

For open conditions on marked points whose union contains another one the small pieces of a
marked member have their values in one of them, and with margins and thinning motions the families
with values in one of them include locally in all.  Two conditions with the same change of scales
have an intersection, whose families are the common ones.

## Main definitions

* `TangleGeneral.Continuous.MarkCondition.inter`: the intersection.

## Main results

* `TangleGeneral.Continuous.isLocal_iUnion_markedCutSub`: excision for an open cover.
* `TangleGeneral.Continuous.markedSub_inter_iff`: intersections.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Labels (PathSpace regridLabels union_eq_part union_regridMember)
open TangleGeneral.Local (Sub IsLocal)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {G G₁ G₂ : MarkCondition k n V}

/-- Inside new intervals the values at a point meet a condition as before. -/
theorem forall_good_regrid_iff (G : MarkCondition k n V) {K K' : Fin (k + n) → ℕ}
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : TangMember (markProj π V) K)
    {e : Canon.Bordism.Ambient (k + n)} (he : e ∈ timesInside lo hi) :
    (∀ z, (regridLabels lo hi μ).label e = some z →
      G.Good (regridLabels lo hi μ).base.union e z.1.1.2) ↔
      ∀ z, μ.label e = some z → G.Good μ.base.union e z.1.1.2 := by
  rw [Labels.label_regridLabels_of_mem μ he]
  have h : ∀ᶠ y in 𝓝 e, y ∈ (regridLabels lo hi μ).base.union ↔ y ∈ μ.base.union := by
    filter_upwards [(isOpen_timesInside lo hi).mem_nhds he] with y hy
    show y ∈ (regridMember lo hi μ.base).union ↔ _
    rw [union_regridMember]
    exact and_iff_left hy
  exact forall₂_congr fun z _ ↦ ⟨G.good_congr h, G.good_congr (h.mono fun _ ↦ Iff.symm)⟩

open Simplicial

variable {ι : Type*} {Gs : ι → MarkCondition k n V}

/-- **Margins of classes.** The families with values in one of several open classes give a base
with the margin property for windows. -/
theorem hasWindowMargin_smallBase_markedCutSub (hGs : ∀ a, (Gs a).IsOpenCondition) :
    HasWindowMargin (smallBase (Sub.iUnion fun a ↦ markedCutSub (Gs a) G π)) 0 := by
  refine CutModel.hasWindowMargin_smallBase (M := markedCutModel G π)
    (fun a {K} μ e ↦ ∀ z, μ.label e = some z → (Gs a).Good μ.base.union e z.1.1.2) ?_ ?_ ?_ ?_
  · intro a K K' lo hi μ e he
    exact forall_good_regrid_iff (Gs a) lo hi μ he
  · intro a K l v p hp hQ
    obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 ((hGs a).isOpen_setOf_good v.2.1)
    have hp' : p ∈ totalSet (fun s ↦ (v.1 s).base) := by
      show p.1 ∈ (v.1 p.2).base.union
      rw [union_eq_part]
      exact hp
    filter_upwards [hW.mem_nhds ((Set.ext_iff.1 hWU ⟨p, hp'⟩).2 hQ)] with q hqW hq
    have hq' : q ∈ totalSet (fun s ↦ (v.1 s).base) := by
      show q.1 ∈ (v.1 q.2).base.union
      rw [union_eq_part]
      exact hq
    exact (Set.ext_iff.1 hWU ⟨q, hq'⟩).1 hqW
  · rintro d ρ ⟨a, ha⟩
    exact ⟨a, fun s e _ ↦ ha s e⟩
  · intro d L τ a h
    refine ⟨a, fun s e z hz ↦ h s e ?_ z hz⟩
    rw [← union_eq_part]
    exact τ.2.1.mem_union hz

/-- **Small pieces.** A marked member has, over all small boxes inside its box trimmed by one
half, its pieces in one of open classes which cover its condition. -/
theorem exists_containsPieces_markedCutSub [Nonempty ι] (hGs : ∀ a, (Gs a).IsOpenCondition)
    (hcov : G.IsCoveredBy Gs)
    {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} (v : ((markedCutModel G π).diagram.obj d) _⦋0⦌) :
    ∃ δ > 0, ∀ lo hi : Fin (k + n) → ℝ, (∀ j, hi j - lo j ≤ δ) → halfLo v ≤ lo → hi ≤ halfHi v →
      ContainsPieces (Sub.iUnion fun a ↦ markedCutSub (Gs a) G π) 0 (L := op ⦋0⦌) v lo hi := by
  have hsub : Subsingleton (Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  let s₀ : Canon.TopologicalSimplex (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len := stdSimplex.vertex 0
  let W := pointsOver (L := op ⦋0⦌) v s₀ (halfLo v) (halfHi v)
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 (isCompact_pointsOver_half v)
  let g : ↥W → totalSet (fun s ↦ (v.1 s).base) := fun e ↦ ⟨(e.1, s₀), mem_iUnion.2 ⟨0, e.2.1⟩⟩
  have hg : Continuous g := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  let t : ↥W → Fin (k + n) → ℝ := fun e ↦ e.1.2
  have ht : Continuous t := continuous_subtype_val.snd
  have hinj : Function.Injective t := fun e e' h ↦ Subtype.ext <| Prod.ext
    ((v.2.1.fst_eq_zero s₀ _ (mem_iUnion.2 ⟨0, e.2.1⟩)).trans
      (v.2.1.fst_eq_zero s₀ _ (mem_iUnion.2 ⟨0, e'.2.1⟩)).symm) h
  have hemb := ht.isClosedEmbedding hinj
  choose O hO hOU using fun a ↦
    hemb.isInducing.isOpen_iff.1 (((hGs a).isOpen_setOf_good v.2.1).preimage hg)
  obtain ⟨w, -, hwv⟩ := v.2.1.exists_label
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_range ht) hO <| by
    rintro _ ⟨e, rfl⟩
    obtain ⟨a, ha⟩ :=
      hcov.exists_good v.2.1 (hwv (g e)).1 (v.2.2 s₀ e.1 _ (hwv (g e)).1)
    refine mem_iUnion.2 ⟨a, (hOU a).symm.subset fun z hz ↦ ?_⟩
    obtain rfl := Option.some_injective _ ((hwv (g e)).1.symm.trans hz)
    exact ha
  refine ⟨ε / 2, half_pos hε, fun lo hi hd hlo hhi d' L' x c hx hbox ↦ ?_⟩
  -- one class for the box
  obtain ⟨a, ha⟩ : ∃ a, ∀ e : ↥W, t e ∈ Icc lo hi →
      ∀ z, (v.1 s₀).label e.1 = some z → (Gs a).Good (v.1 s₀).base.union e.1 z.1.1.2 := by
    by_cases hne : ∃ e : ↥W, t e ∈ Icc lo hi
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨a, ha⟩ := hleb (t e₀) (mem_range_self e₀)
      refine ⟨a, fun e he ↦ (hOU a).subset (ha ?_)⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro j
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hd j, he.1 j, he.2 j, he₀.1 j, he₀.2 j, half_lt_self hε]
    · exact ⟨Classical.arbitrary ι, fun e he ↦ absurd ⟨e, he⟩ hne⟩
  refine ⟨a, fun s e z hz ↦ ?_⟩
  rw [hx.eq_regrid s] at hz ⊢
  change (regridLabels _ _ (v.1 (c s))).label e = some z at hz
  by_cases heb : e ∈ timesInside ((markedCutModel G π).base (x.1 s)).lo
      ((markedCutModel G π).base (x.1 s)).hi
  · refine (forall_good_regrid_iff (Gs a) _ _ (v.1 (c s)) heb).2 (fun z' hz' ↦ ?_) z hz
    have heu := v.2.1.mem_union hz'
    rw [Subsingleton.elim (c s) s₀] at heu hz' ⊢
    have hin : e.2 ∈ Icc lo hi :=
      ⟨fun j ↦ (hbox j (Nat.zero_le _) s).1.trans (heb j).1.le,
        fun j ↦ (heb j).2.le.trans (hbox j (Nat.zero_le _) s).2⟩
    exact ha ⟨e, by rwa [union_eq_part] at heu, hlo.trans hin.1, hin.2.trans hhi⟩ hin z' hz'
  · exact (Option.some_ne_none z (hz.symm.trans (Labels.label_regridLabels_of_notMem _ heb))).elim

/-- **Excision for classes.** The families with values in one of open classes which cover an open
condition include locally in the families of the condition. -/
theorem isLocal_iUnion_markedCutSub [Nonempty ι] (hG : G.IsOpenCondition)
    (hGs : ∀ a, (Gs a).IsOpenCondition) (hcov : G.IsCoveredBy Gs) :
    IsLocal (Sub.iUnion fun a ↦ markedCutSub (Gs a) G π).ι := by
  have hY : IsHereditary (Sub.iUnion fun a ↦ markedCutSub (Gs a) G π) 0 :=
    isHereditary_iUnion fun a _ _ _ _ v w c hw hv s ↦ by
      rw [hw.eq_regrid s]
      exact IsMarkedAt.regrid (hv (c s)) _ _
  have hmargin : (trimming (markedCutModel G π)).HasMargin
      (lastStage (Sub.iUnion fun a ↦ markedCutSub (Gs a) G π)) :=
    hasMargin_stageTower (hasWindowMargin_smallBase_markedCutSub hGs)
  refine isLocal_ι_of_motions hY hmargin (kanComplex_markedCutModel hG) fun x hx ↦
    exists_marked_trimming_motion hG
      (isLocalInParameter_stageTower isLocalInParameter_smallBase _) hmargin (fun v hv ↦ ?_) x hx
  obtain ⟨δ, hδ, h⟩ := exists_containsPieces_markedCutSub hGs hcov v
  exact isTrimmable_stageTower v hv hδ fun lo hi hd hlo hhi d' L' y c hy hbox ↦
    le_smallBase hY y (h lo hi hd hlo hhi y c hy hbox)

/-- The intersection of two conditions with the same change of scales. -/
def MarkCondition.inter (G₁ G₂ : MarkCondition k n V) (h : G₂.scale = G₁.scale) :
    MarkCondition k n V where
  Good U e x := G₁.Good U e x ∧ G₂.Good U e x
  scale := G₁.scale
  good_congr hU hg := ⟨G₁.good_congr hU hg.1, G₂.good_congr hU hg.2⟩
  scale_one := G₁.scale_one
  continuous_scale := G₁.continuous_scale
  good_affine a b ha hg := ⟨G₁.good_affine a b ha hg.1, h ▸ G₂.good_affine a b ha hg.2⟩

/-- The intersection of open conditions is open. -/
theorem MarkCondition.IsOpenCondition.inter (hG₁ : G₁.IsOpenCondition)
    (hG₂ : G₂.IsOpenCondition) (h : G₂.scale = G₁.scale) :
    (G₁.inter G₂ h).IsOpenCondition := fun P _ S hS u hu ↦ by
  convert (hG₁ P S hS u hu).inter (hG₂ P S hS u hu) using 1
  rfl

variable {h : G₂.scale = G₁.scale}

/-- The tangles with values in both classes are those of the intersection. -/
theorem markedSub_inter_iff {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : ((markedTangles π V).obj d).obj L) :
    (markedSub (G₁.inter G₂ h) π).Mem σ ↔ (markedSub G₁ π).Mem σ ∧ (markedSub G₂ π).Mem σ :=
  ⟨fun hv ↦ ⟨fun s e z hz ↦ (hv s e z hz).1, fun s e z hz ↦ (hv s e z hz).2⟩,
    fun hv s e z hz ↦ ⟨hv.1 s e z hz, hv.2 s e z hz⟩⟩

end TangleGeneral.Continuous

namespace TangleGeneral.Higher

open CobordismGeneral TangleGeneral.Continuous

variable {k n : ℕ} {Q Q' : CriticalData (n + 1) → Prop}
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
  {w : Mark k n}

end TangleGeneral.Higher
