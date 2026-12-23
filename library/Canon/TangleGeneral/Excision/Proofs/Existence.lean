import Canon.TangleGeneral.Excision.Proofs.CutTrim
import Canon.TangleGeneral.Excision.Proofs.Margins.Windows
import Canon.TangleGeneral.Excision.Proofs.SmallBoxes
import Canon.TangleGeneral.Excision.Proofs.StageTower
import Canon.TangleGeneral.Excision.Proofs.TrimPieces
import Canon.TangleGeneral.Local.Proofs.Trimming.Trimmable

/-!
# A thin member trimmed enough reaches the end of a tower of stages

A member at one parameter is thin over a box when, in each direction, the times at which it fails
to submerse onto the times from that direction on have empty interior on each line which fixes
the later times.  In a direction of space these are all its times.  If the pieces of a thin member
over small boxes lie in the first member of a sequence of stages, then meshes of cuts exist in
every direction, so the member trimmed until its intervals are shorter than the spacings lies in
the last one.

## Main definitions

* `TangleGeneral.Excision.CutModel.IsThinWindow v s lo hi`: thinness over a box.

## Main results

* `TangleGeneral.Excision.CutModel.IsStageSequence.exists_trim_mem_of_small`.
* `TangleGeneral.Excision.CutModel.isTrimmable_stageTower`: the same for the tower of stages.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open CobordismLow.Tower (Scale halfScale trimGrid exists_mesh exists_scale_le)
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {K : Fin N → ℕ} {L : SimplexCategoryᵒᵖ}

/-- The points of a family at a parameter with times in a closed box. -/
def pointsOver (v : (M.level K).obj L) (s : Canon.TopologicalSimplex L.unop.len)
    (lo hi : Fin N → ℝ) : Set (Canon.Bordism.Ambient N) :=
  {e | e ∈ (M.base (v.1 s)).part 0 ∧ e.2 ∈ Icc lo hi}

/-- Thinness at a parameter over a closed box: on each line fixing the times after a direction
the critical times in that direction have empty interior. -/
def IsThinWindow (v : (M.level K).obj L) (s : Canon.TopologicalSimplex L.unop.len)
    (lo hi : Fin N → ℝ) : Prop :=
  ∀ (i : Fin N) (y : Fin N → ℝ), interior ((fun e : Canon.Bordism.Ambient N ↦ e.2 i) ''
    {e | e ∈ pointsOver v s lo hi ∧ (∀ j, i < j → e.2 j = y j) ∧ ¬SurjectsOntoTimesFrom
      (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 s)).part 0) e)) i}) = ∅

/-- The left ends of the box trimmed by one half. -/
def halfLo (v : (M.level K) _⦋0⦌) (j : Fin N) : ℝ :=
  (trimGrid (halfScale 0) (intervals v) j).lo 0 (stdSimplex.vertex 0)

/-- The right ends of the box trimmed by one half. -/
def halfHi (v : (M.level K) _⦋0⦌) (j : Fin N) : ℝ :=
  (trimGrid (halfScale 0) (intervals v) j).hi (Fin.last _) (stdSimplex.vertex 0)

/-- The points over the box trimmed by one half form a compact set. -/
theorem isCompact_pointsOver_half (v : (M.level K) _⦋0⦌) :
    IsCompact (pointsOver v (stdSimplex.vertex 0) (halfLo v) (halfHi v)) := by
  have hsub : Subsingleton (Canon.TopologicalSimplex 0) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  have h := (isCompact_closedWindow (L := op ⦋0⦌) v (halfScale 0) (c₀ := 1 / 2) (by norm_num)
    (by norm_num) N (fun _ ↦ ContinuousMap.const _ 0) fun _ ↦ ContinuousMap.const _ 0).image
      continuous_fst
  convert h using 1
  ext e
  refine ⟨fun he ↦ ⟨(e, stdSimplex.vertex 0),
    ⟨he.1, fun j ↦ ⟨he.2.1 j, he.2.2 j⟩, le_rfl, fun j hj ↦ absurd j.2 (not_lt.2 hj)⟩, rfl⟩, ?_⟩
  rintro ⟨⟨e, s⟩, ⟨he, hb, -, -⟩, rfl⟩
  obtain rfl : s = stdSimplex.vertex 0 := Subsingleton.elim _ _
  exact ⟨he, fun j ↦ (hb j).1, fun j ↦ (hb j).2⟩

/-- The points over a box at which a member does not submerse onto the times from a direction on
form a closed set. -/
theorem isClosed_not_surjectsOntoTimesFrom (v : (M.level K) _⦋0⦌) {lo hi : Fin N → ℝ} (j : Fin N) :
    IsClosed ({e | ¬SurjectsOntoTimesFrom
      (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 (stdSimplex.vertex 0))).part 0) e.1)) j} :
      Set ↥(pointsOver v (stdSimplex.vertex 0) lo hi)) :=
  isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun e he ↦ by
    have hc : Continuous fun e' : ↥(pointsOver v (stdSimplex.vertex 0) lo hi) ↦
        (e'.1, (stdSimplex.vertex 0 : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len)) :=
      continuous_subtype_val.prodMk continuous_const
    filter_upwards [hc.continuousAt.eventually (eventually_surjectsOntoTimesFrom_part
      (M.isMemberFamily v.2) (β := 0) (p := (e.1, stdSimplex.vertex 0)) e.2.1 (not_not.1 he))]
      with e' he'
    exact not_not.2 (he' e'.2.1)

/-- The box trimmed by more than one half lies in the box trimmed by one half. -/
theorem halfLo_le_trimGrid (v : (M.level K) _⦋0⦌) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1)
    (hhalf : c ≤ 1 / 2) (j : Fin N) (s : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :
    halfLo v j ≤ (trimGrid (Scale.const 0 c hc) (intervals v) j).lo 0 s ∧
      (trimGrid (Scale.const 0 c hc) (intervals v) j).hi (Fin.last _) s ≤ halfHi v j := by
  have : Subsingleton (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  obtain rfl := Subsingleton.elim s (stdSimplex.vertex 0)
  let s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  constructor
  · change (1 + (1 / 2 : ℝ)) / 2 * (intervals v j).lo 0 s₀ +
        (1 - (1 / 2 : ℝ)) / 2 * (intervals v j).hi 0 s₀ ≤
      (1 + c) / 2 * (intervals v j).lo 0 s₀ + (1 - c) / 2 * (intervals v j).hi 0 s₀
    nlinarith [(intervals v j).lo_lt_hi 0 s₀]
  · change (1 - c) / 2 * (intervals v j).lo (Fin.last _) s₀ +
        (1 + c) / 2 * (intervals v j).hi (Fin.last _) s₀ ≤
      (1 - (1 / 2 : ℝ)) / 2 * (intervals v j).lo (Fin.last _) s₀ +
        (1 + (1 / 2 : ℝ)) / 2 * (intervals v j).hi (Fin.last _) s₀
    nlinarith [(intervals v j).lo_lt_hi (Fin.last _) s₀]

/-- **Existence.** A member at one parameter which is thin over its box trimmed by one half and
whose pieces over small boxes there lie in the first member of a stage sequence lies in the last
when trimmed enough. -/
theorem IsStageSequence.exists_trim_mem_of_small {T : ℕ → Local.Sub M.diagram}
    (hT : IsStageSequence T) {d : (Fin N → SimplexCategory)ᵒᵖ} (v : (M.diagram.obj d) _⦋0⦌)
    (hthin : IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsmall : ∀ lo hi : Fin N → ℝ, (∀ j, hi j - lo j ≤ δ₀) → halfLo v ≤ lo → hi ≤ halfHi v →
      ContainsPieces (T 0) 0 (L := op ⦋0⦌) v lo hi) :
    ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
      (T N).Mem ((trimming M).trim (Scale.const 0 c hc) v) := by
  have hsub : Subsingleton (Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  have : Subsingleton (Canon.TopologicalSimplex
      (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop.len) := hsub
  let s₀ : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  let W := pointsOver (L := op ⦋0⦌) v s₀ (halfLo v) (halfHi v)
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 (isCompact_pointsOver_half v)
  let t : ↥W → Fin N → ℝ := fun e ↦ e.1.2
  let C : Fin N → Set ↥W := fun j ↦ {e | ¬SurjectsOntoTimesFrom
    (Submodule.span ℝ (tangentConeAt ℝ ((M.base (v.1 s₀)).part 0) e.1)) j}
  have hC : ∀ j, IsClosed (C j) := fun j ↦ isClosed_not_surjectsOntoTimesFrom v j
  have hCi : ∀ (j : Fin N) (y : Fin N → ℝ),
      interior ((fun e ↦ t e j) '' (C j ∩ {e | ∀ i, j < i → t e i = y i})) = ∅ := fun j y ↦ by
    refine subset_empty_iff.1 ?_
    rw [← hthin j y]
    refine interior_mono ?_
    rintro _ ⟨e, ⟨hec, he⟩, rfl⟩
    exact ⟨e.1, ⟨e.2, he, hec⟩, rfl⟩
  obtain ⟨δ, hδ, hanti, hzero, hgaps⟩ := exists_mesh (t := t) continuous_subtype_val.snd hC hCi
    (K := fun j ↦ 4 * (((d.unop j).len : ℝ) + 2)) (fun j ↦ by positivity) hδ₀
  obtain ⟨c, hc, hhalf, hwidth⟩ := exists_scale_le (a := ⦋0⦌) (intervals v)
    (d := fun j ↦ δ j.castSucc / (4 * (((d.unop j).len : ℝ) + 2)))
    fun j ↦ div_pos (hδ _) (by positivity)
  refine ⟨c, hc, ?_⟩
  let σ : (M.diagram.obj d) _⦋0⦌ := (trimming M).trim (Scale.const 0 c hc) v
  have hpiece : IsPiece (L := op ⦋0⦌) (L' := op ⦋0⦌) 0 v σ (ContinuousMap.id _) :=
    isPiece_trimFamily _ _
  have hlo : ∀ j y s, (intervals (L := op ⦋0⦌) σ j).lo y s =
      (trimGrid (Scale.const 0 c hc) (intervals v) j).lo y s := fun j y s ↦
    congrArg (fun μ : FamilyMember N 1 (fun i ↦ (d.unop i).len) ↦ μ.lo j y) (M.base_regrid _ _ _)
  have hhi : ∀ j y s, (intervals (L := op ⦋0⦌) σ j).hi y s =
      (trimGrid (Scale.const 0 c hc) (intervals v) j).hi y s := fun j y s ↦
    congrArg (fun μ : FamilyMember N 1 (fun i ↦ (d.unop i).len) ↦ μ.hi j y) (M.base_regrid _ _ _)
  have hbox : ∀ j s, halfLo v j ≤ (intervals (L := op ⦋0⦌) σ j).lo 0 s ∧
      (intervals (L := op ⦋0⦌) σ j).hi (Fin.last _) s ≤ halfHi v j := fun j s ↦ by
    rw [hlo, hhi]
    exact halfLo_le_trimGrid v hc hhalf j s
  refine hT.containsPieces (L := op ⦋0⦌) (v := σ) (t := t) (C := C) hδ hanti
    (fun i s e he hns ↦ ?_) hgaps
    (fun i j s ↦ by rw [hlo, hhi]; exact hwidth i j s)
    (fun lo hi hlh d' L' w c' hw hwbox ↦ hsmall (lo ⊔ halfLo v) (hi ⊓ halfHi v) (fun i ↦ ?_)
      le_sup_right inf_le_right w _ (hpiece.trans hw) fun j hj s ↦ ?_)
    N le_rfl (fun _ ↦ 0) (fun _ ↦ 0) (fun i hi ↦ absurd i.2 (not_lt.2 hi))
    (L' := op ⦋0⦌) σ (ContinuousMap.id _) (IsPiece.refl _ _)
    fun i hi ↦ absurd i.2 (not_lt.2 hi)
  · rw [hpiece.part_eq s] at he hns
    rw [tangentConeAt_inter_nhds ((isOpen_timesInside _ _).mem_nhds he.2)] at hns
    rw [ContinuousMap.id_apply, Subsingleton.elim s s₀] at he hns
    exact ⟨⟨e, he.1, fun j ↦ (hbox j s₀).1.trans (he.2 j).1.le,
      fun j ↦ (he.2 j).2.le.trans (hbox j s₀).2⟩, hns, rfl⟩
  · have h₁ := hlh i
    rw [hzero] at h₁
    have h₂ : lo i ≤ (lo ⊔ halfLo v) i := le_sup_left
    have h₃ : (hi ⊓ halfHi v) i ≤ hi i := inf_le_left
    linarith
  · exact ⟨sup_le (hwbox j hj s).1 ((hbox j (c' s)).1.trans (hw.span j s).1),
      le_inf (hwbox j hj s).2 ((hw.span j s).2.trans (hbox j (c' s)).2)⟩

/-- The tower of stages is a stage sequence. -/
theorem isStageSequence_stageTower (Y : Local.Sub M.diagram) : IsStageSequence (stageTower Y) := by
  intro i d L w S h
  rw [stageTower_succ i.2]
  exact Local.le_locallyMarked (validMarking (stageTower Y i) i) diagramPullbacks map_pull
    validMarking_pull h

/-- **Thin members are trimmable into the last stage** over a subdiagram which contains their
pieces over small boxes. -/
theorem isTrimmable_stageTower {Y : Local.Sub M.diagram} {d : (Fin N → SimplexCategory)ᵒᵖ}
    (v : (M.diagram.obj d) _⦋0⦌)
    (hthin : IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsmall : ∀ lo hi : Fin N → ℝ, (∀ j, hi j - lo j ≤ δ₀) → halfLo v ≤ lo → hi ≤ halfHi v →
      ContainsPieces Y 0 (L := op ⦋0⦌) v lo hi) :
    (trimming M).IsTrimmable (stageTower Y N) v :=
  (isStageSequence_stageTower Y).exists_trim_mem_of_small v hthin hδ₀ hsmall

end TangleGeneral.Excision.CutModel
