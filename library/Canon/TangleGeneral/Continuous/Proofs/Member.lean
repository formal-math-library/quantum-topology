import Canon.CobordismLow.Structured.Proofs.Continuous.FieldMember
import Canon.TangleGeneral.Continuous.Proofs.Label
import Canon.TangleGeneral.Continuous.Proofs.Selection

/-!
# Members of continuous families of labelled tangles

For a space `X` over the `k`-planes of `ℝ^k × ℝ^n`, a member of a continuous family of
`n`-dimensional tangles labelled by `X` is a member of a family of bordisms in the times alone
with, at each of its points, a point of `X` and a path of planes to its plane; for a point over
the base plane these are framed tangles.  The families of these are the families of members
without heights whose paths start at the normal planes and whose labels vary continuously over
the total space.  They pull back, glue along finite closed
covers, select intervals, and follow shrinkings and affine changes of time.

## Main definitions

* `TangleGeneral.Continuous.TangMember π K`: members with labels.
* `TangleGeneral.Continuous.IsTangFamily v`: their families.
* `TangleGeneral.Continuous.TangMember.restrict g`: the selection of intervals.
* `TangleGeneral.Continuous.TangMember.affineTime a b`: an affine change of time.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Labels (PathSpace)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {K K' : Fin (k + n) → ℕ} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P'] {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}

/-- A member with a label at its points: no label is recorded elsewhere. -/
@[ext]
structure TangMember {k n : ℕ} {X : Type} [TopologicalSpace X] (π : C(X, Plane k n))
    (K : Fin (k + n) → ℕ) where
  /-- The member. -/
  base : FamilyMember (k + n) 1 K
  /-- The labels. -/
  label : Canon.Bordism.Ambient (k + n) → Option (PathSpace π)

/-- Members with labels form a family when the members do and have no heights, and there are labels
exactly on them, varying continuously and admissible for the tangent spaces. -/
structure IsTangFamily (v : P → TangMember π K) : Prop where
  isMemberFamily : IsMemberFamily n fun s ↦ (v s).base
  fst_eq_zero : ∀ s, ∀ e ∈ (v s).base.union, e.1 = 0
  label_eq_none : ∀ s e, e ∉ (v s).base.union → (v s).label e = none
  exists_label : ∃ w : totalSet (fun s ↦ (v s).base) → PathSpace π, Continuous w ∧ ∀ p,
    (v p.1.2).label p.1.1 = some (w p) ∧
      IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).base.union p.1.1)) (w p).1.2

open Classical in
/-- The member function of a family of members with labels on its total space. -/
def withLabel (v : P → FamilyMember (k + n) 1 K) (w : totalSet v → PathSpace π) (s : P) :
    TangMember π K :=
  ⟨v s, fun e ↦ if h : e ∈ (v s).union then some (w ⟨(e, s), h⟩) else none⟩

/-- A family of members without heights with continuous admissible labels is a family of members
with labels. -/
theorem isTangFamily_withLabel {v : P → FamilyMember (k + n) 1 K} (hv : IsMemberFamily n v)
    (h0 : ∀ s, ∀ e ∈ (v s).union, e.1 = 0) {w : totalSet v → PathSpace π} (hw : Continuous w)
    (hadm : ∀ p,
      IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).union p.1.1)) (w p).1.2) :
    IsTangFamily (withLabel v w) where
  isMemberFamily := hv
  fst_eq_zero := h0
  label_eq_none _ _ h := dif_neg h
  exists_label := ⟨w, hw, fun p ↦ ⟨dif_pos p.2, hadm p⟩⟩

/-- A label is only recorded on the member. -/
theorem IsTangFamily.mem_union {v : P → TangMember π K}
    (hv : IsTangFamily v) {s : P} {e : Canon.Bordism.Ambient (k + n)} {z : PathSpace π}
    (h : (v s).label e = some z) : e ∈ (v s).base.union :=
  Classical.by_contradiction fun he ↦ by simp [hv.label_eq_none s e he] at h

/-- Families of members with labels pull back along continuous maps. -/
theorem IsTangFamily.comp {v : P → TangMember π K} (hv : IsTangFamily v) (φ : C(P', P)) :
    IsTangFamily (v ∘ φ) where
  isMemberFamily := hv.isMemberFamily.comp φ
  fst_eq_zero s := hv.fst_eq_zero (φ s)
  label_eq_none s := hv.label_eq_none (φ s)
  exists_label := by
    obtain ⟨w, hw, hwv⟩ := hv.exists_label
    exact ⟨fun p ↦ w ⟨(p.1.1, φ p.1.2), p.2⟩,
      hw.comp (((continuous_fst.comp continuous_subtype_val).prodMk
      (φ.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _),
      fun p ↦ hwv ⟨(p.1.1, φ p.1.2), p.2⟩⟩

/-- Being a family of members with labels is local for finite closed covers. -/
theorem IsTangFamily.of_closedCover {ι : Type} [Finite ι] {v : P → TangMember π K}
    (C : ι → Set P) (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (hv : ∀ j, IsTangFamily fun x : C j ↦ v x) : IsTangFamily v where
  isMemberFamily := IsMemberFamily.of_closedCover C hC hcov fun j ↦ (hv j).isMemberFamily
  fst_eq_zero s := by
    obtain ⟨j, hj⟩ := hcov s
    exact (hv j).fst_eq_zero ⟨s, hj⟩
  label_eq_none s := by
    obtain ⟨j, hj⟩ := hcov s
    exact (hv j).label_eq_none ⟨s, hj⟩
  exists_label := by
    choose w hw hwv using fun j ↦ (hv j).exists_label
    choose sel hsel using hcov
    refine ⟨fun p ↦ w (sel p.1.2) ⟨(p.1.1, ⟨p.1.2, hsel _⟩), p.2⟩, ?_, fun p ↦
      hwv (sel p.1.2) ⟨(p.1.1, ⟨p.1.2, hsel _⟩), p.2⟩⟩
    refine (locallyFinite_of_finite fun j ↦
      {p : totalSet (fun s ↦ (v s).base) | p.1.2 ∈ C j}).continuous
      (iUnion_eq_univ_iff.2 fun p ↦ ⟨sel p.1.2, hsel p.1.2⟩)
      (fun j ↦ (hC j).preimage (continuous_snd.comp continuous_subtype_val))
      fun j ↦ continuousOn_iff_continuous_domRestrict.2 ?_
    let i : {p : totalSet (fun s ↦ (v s).base) | p.1.2 ∈ C j} →
        totalSet (fun x : C j ↦ (v x).base) := fun x ↦ ⟨(x.1.1.1, ⟨x.1.1.2, x.2⟩), x.1.2⟩
    have hi : Continuous i := ((continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)).prodMk ((continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)).subtype_mk _
    exact ((hw j).comp hi).congr fun x ↦ Option.some_injective _
      ((hwv j (i x)).1.symm.trans (hwv (sel x.1.1.2) ⟨(x.1.1.1, ⟨x.1.1.2, hsel _⟩), x.1.2⟩).1)

/-- A change of the intervals alone keeps families of members with labels. -/
theorem IsTangFamily.congr_part {v : P → TangMember π K} (hv : IsTangFamily v)
    {b : P → FamilyMember (k + n) 1 K} (hb : IsMemberFamily n b)
    (hpart : ∀ s, (b s).part = (v s).base.part) :
    IsTangFamily fun s ↦ (⟨b s, (v s).label⟩ : TangMember π K) := by
  have hu : ∀ s, (b s).union = (v s).base.union := fun s ↦ by
    simp only [FamilyMember.union, hpart]
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  refine ⟨hb, fun s e he ↦ hv.fst_eq_zero s e ((hu s).subset he),
    fun s e he ↦ hv.label_eq_none s e (hu s ▸ he),
    ⟨fun p ↦ w ⟨p.1, (hu p.1.2).subset p.2⟩, hw.comp (continuous_subtype_val.subtype_mk _),
      fun p ↦ ?_⟩⟩
  change _ ∧ IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ (b p.1.2).union p.1.1)) _
  rw [hu p.1.2]
  exact hwv ⟨p.1, (hu p.1.2).subset p.2⟩

/-- A member with labels, with its intervals shrunk. -/
def TangMember.shrink (θ : ℝ) (μ : TangMember π K) : TangMember π K :=
  ⟨μ.base.shrink θ, μ.label⟩

/-- Shrinking keeps families of members with labels. -/
theorem IsTangFamily.shrink {v : P → TangMember π K} (hv : IsTangFamily v) (θ : C(P, ℝ)) :
    IsTangFamily fun s ↦ (v s).shrink (θ s) :=
  hv.congr_part (hv.isMemberFamily.shrink θ) fun _ ↦ rfl

/-! ### Selection of intervals -/

open Classical in
/-- The part of a member with labels in the box of selected intervals. -/
def TangMember.restrict (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (μ : TangMember π K) :
    TangMember π K' :=
  ⟨selectMember g μ.base, fun e ↦ if e ∈ selectedTimes g μ.base then μ.label e else none⟩

/-- The labels of a selection are those of the member in the selected box. -/
theorem TangMember.label_restrict_of_mem (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (μ : TangMember π K) {e : Canon.Bordism.Ambient (k + n)} (h : e ∈ selectedTimes g μ.base) :
    (μ.restrict g).label e = μ.label e := by
  classical exact if_pos h

/-- A selection has no labels off the selected box. -/
theorem TangMember.label_restrict_of_notMem (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1))
    (μ : TangMember π K) {e : Canon.Bordism.Ambient (k + n)} (h : e ∉ selectedTimes g μ.base) :
    (μ.restrict g).label e = none := by
  classical exact if_neg h

/-- The points of a selection. -/
theorem mem_union_selectMember {g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)}
    {μ : FamilyMember (k + n) 1 K} {e : Canon.Bordism.Ambient (k + n)} :
    e ∈ (selectMember g μ).union ↔ e ∈ μ.union ∧ e ∈ selectedTimes g μ := by
  simp [FamilyMember.union, selectMember]

/-- Selection keeps families of members with labels. -/
theorem IsTangFamily.restrict {v : P → TangMember π K} (hv : IsTangFamily v)
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) : IsTangFamily fun s ↦ (v s).restrict g := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  refine ⟨isMemberFamily_selectMember g hv.isMemberFamily,
    fun s e he ↦ hv.fst_eq_zero s e (mem_union_selectMember.1 he).1, fun s e he ↦ ?_,
    ⟨fun p ↦ w ⟨p.1, (mem_union_selectMember.1 p.2).1⟩,
      hw.comp (continuous_subtype_val.subtype_mk _), fun p ↦ ⟨?_, ?_⟩⟩⟩
  · by_cases h : e ∈ selectedTimes g (v s).base
    · exact (TangMember.label_restrict_of_mem g _ h).trans
        (hv.label_eq_none s e fun he' ↦ he (mem_union_selectMember.2 ⟨he', h⟩))
    · exact TangMember.label_restrict_of_notMem g _ h
  · rw [TangMember.label_restrict_of_mem g _ (mem_union_selectMember.1 p.2).2]
    exact (hwv ⟨p.1, (mem_union_selectMember.1 p.2).1⟩).1
  · change IsPlanePath (Submodule.span ℝ
      (tangentConeAt ℝ (selectMember g (v p.1.2).base).union p.1.1)) _
    rw [show (selectMember g (v p.1.2).base).union =
        (v p.1.2).base.union ∩ selectedTimes g (v p.1.2).base from
          Set.ext fun _ ↦ mem_union_selectMember,
      tangentConeAt_inter_nhds (selectedTimes_mem_nhds g (mem_union_selectMember.1 p.2).2)]
    exact (hwv ⟨p.1, (mem_union_selectMember.1 p.2).1⟩).2

/-! ### Affine changes of time -/

/-- A member with its times moved by an affine map and its labels by the linear part. -/
def TangMember.affineTime (a b : Fin (k + n) → ℝ) (μ : TangMember π K) : TangMember π K :=
  ⟨μ.base.affineTime a b, fun e ↦
    (μ.label (affinePointTime a⁻¹ (-(b / a)) e)).map (scaleLabel a)⟩

/-- The identical change of time. -/
theorem TangMember.affineTime_one (μ : TangMember π K) : μ.affineTime 1 0 = μ := by
  refine TangMember.ext μ.base.affineTime_one (funext fun e ↦ ?_)
  simp [TangMember.affineTime, affinePointTime, funext scaleLabel_one]

/-- Affine changes of time keep families of members with labels. -/
theorem IsTangFamily.affineTime {v : P → TangMember π K} (hv : IsTangFamily v)
    (a b : C(P, Fin (k + n) → ℝ)) (ha : ∀ s i, 0 < a s i) :
    IsTangFamily fun s ↦ (v s).affineTime (a s) (b s) := by
  have ha' : ∀ s i, a s i ≠ 0 := fun s i ↦ (ha s i).ne'
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  have hunion : ∀ s, ((v s).base.affineTime (a s) (b s)).union =
      affinePointTime (a s) (b s) '' (v s).base.union := fun s ↦ by
    simp [FamilyMember.union, FamilyMember.affineTime, image_iUnion]
  have hmem : ∀ s e, e ∈ ((v s).base.affineTime (a s) (b s)).union ↔
      affinePointTime (a s)⁻¹ (-(b s / a s)) e ∈ (v s).base.union := fun s e ↦ by
    rw [hunion]
    refine ⟨fun ⟨e₀, he₀, he⟩ ↦ ?_, fun h ↦ ⟨_, h, Prod.ext rfl (funext fun i ↦ ?_)⟩⟩
    · rwa [← he, affinePointTime_inv (ha' s)]
    · simp only [affinePointTime, Pi.inv_apply, Pi.neg_apply, Pi.div_apply]
      field_simp [ha' s i]
      ring
  let inv : totalSet (fun s ↦ (v s).base.affineTime (a s) (b s)) →
      totalSet (fun s ↦ (v s).base) := fun p ↦
    ⟨(affinePointTime (a p.1.2)⁻¹ (-(b p.1.2 / a p.1.2)) p.1.1, p.1.2), (hmem _ _).1 p.2⟩
  have hinv : Continuous inv := by
    refine (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_pi fun i ↦ ?_)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    have hs : ∀ c : C(P, Fin (k + n) → ℝ),
        Continuous fun p : totalSet (fun s ↦ (v s).base.affineTime (a s) (b s)) ↦ c p.1.2 i :=
      fun c ↦ (continuous_apply i).comp
        (c.continuous.comp (continuous_snd.comp continuous_subtype_val))
    exact (((hs a).inv₀ fun p ↦ ha' p.1.2 i).mul ((continuous_apply i).comp (continuous_snd.comp
      (continuous_fst.comp continuous_subtype_val)))).add
        ((hs b).div (hs a) fun p ↦ ha' p.1.2 i).neg
  refine ⟨hv.isMemberFamily.affineTime a b ha, fun s e he ↦ ?_, fun s e he ↦ ?_,
    ⟨fun p ↦ scaleLabel (a p.1.2) (w (inv p)), continuous_scaleLabel
      (a.continuous.comp (continuous_snd.comp continuous_subtype_val)) (fun p ↦ ha p.1.2)
      (hw.comp hinv), fun p ↦ ⟨?_, ?_⟩⟩⟩
  · exact (show (affinePointTime _ _ e).1 = e.1 from rfl) ▸
      hv.fst_eq_zero s _ ((hmem s e).1 he)
  · change ((v s).label _).map _ = none
    rw [hv.label_eq_none s _ fun h ↦ he ((hmem s e).2 h)]
    rfl
  · change ((v _).label _).map _ = some _
    rw [(hwv (inv p)).1]
    rfl
  · obtain ⟨e₀, he₀, he⟩ := (hunion _).le p.2
    have h0 : (inv p).1.1 = e₀ := by
      change affinePointTime _ _ p.1.1 = e₀
      rw [← he, affinePointTime_inv (ha' _)]
    change IsPlanePath (Submodule.span ℝ (tangentConeAt ℝ
      ((v p.1.2).base.affineTime (a p.1.2) (b p.1.2)).union p.1.1)) _
    rw [hunion, ← he, span_tangentConeAt_affinePointTime (ha' _)]
    refine IsPlanePath.scalePath (h0 ▸ (hwv (inv p)).2) (ha _) fun x ↦ ?_
    ext (i | i)
    · exact i.elim0
    · rfl

end TangleGeneral.Continuous
