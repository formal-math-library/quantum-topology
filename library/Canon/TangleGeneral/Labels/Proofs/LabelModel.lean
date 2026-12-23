import Canon.TangleGeneral.Continuous.Proofs.Member
import Canon.TangleGeneral.Excision.Proofs.CutModel

/-!
# Continuous families of labelled tangles as a model that may be cut

The continuous families of tangles labelled over the planes form a cut model: new intervals keep
the labels of the points inside the new box. Those families all of whose labels are points of a
set form a subdiagram of the diagram of families.

## Main definitions

* `TangleGeneral.Labels.labelModel π`: the cut model.
* `TangleGeneral.Labels.memberLabelSub π S`: the families with all labels over a set.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Continuous TangleGeneral.Excision

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {K K' K'' : Fin (k + n) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)}

open Classical in
/-- A member with labels in a new box. -/
def regridLabels (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : TangMember π K) : TangMember π K' :=
  ⟨regridMember lo hi μ.base, fun e ↦ if e ∈ timesInside lo hi then μ.label e else none⟩

/-- Inside the new box the labels are kept. -/
theorem label_regridLabels_of_mem {lo hi : ∀ i, Fin (K' i + 1) → ℝ} (μ : TangMember π K)
    {e : Canon.Bordism.Ambient (k + n)} (h : e ∈ timesInside lo hi) :
    (regridLabels lo hi μ).label e = μ.label e := by
  classical exact if_pos h

/-- Off the new box there are no labels. -/
theorem label_regridLabels_of_notMem {lo hi : ∀ i, Fin (K' i + 1) → ℝ} (μ : TangMember π K)
    {e : Canon.Bordism.Ambient (k + n)} (h : e ∉ timesInside lo hi) :
    (regridLabels lo hi μ).label e = none := by
  classical exact if_neg h

/-- The points of a member in a new box. -/
theorem union_regridMember (lo hi : ∀ i, Fin (K' i + 1) → ℝ)
    (μ : FamilyMember (k + n) 1 K) :
    (regridMember lo hi μ).union = μ.union ∩ timesInside lo hi := by
  simp [FamilyMember.union, regridMember, iUnion_inter]

/-- The points of a member of a family are inside its box. -/
theorem union_subset_timesInside {P : Type} [TopologicalSpace P]
    {v : P → FamilyMember (k + n) 1 K} (hv : IsMemberFamily n v) (s : P) :
    (v s).union ⊆ timesInside (v s).lo (v s).hi := by
  obtain ⟨F, rfl⟩ := hv
  intro e he i
  obtain ⟨β, he⟩ := mem_iUnion.1 he
  obtain ⟨N, hN⟩ := F.isFamily β
  exact hN.mem_box (e, s) he i

variable (π) in
/-- **The cut model of labelled tangles.** -/
def labelModel : CutModel n (k + n) where
  Member K := TangMember π K
  base μ := μ.base
  IsFamily := IsTangFamily
  isMemberFamily h := h.isMemberFamily
  isFamily_comp h φ := h.comp φ
  regrid := regridLabels
  base_regrid _ _ _ := rfl
  regrid_regrid {K K' K''} {lo hi lo' hi'} μ h := by
    have hsub : timesInside lo' hi' ⊆ timesInside lo hi := fun e he i ↦
      ⟨(h i).1.trans_lt (he i).1, (he i).2.trans_le (h i).2⟩
    refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ ?_)) (funext fun e ↦ ?_)
    · change μ.base.part β ∩ timesInside lo hi ∩ timesInside lo' hi' = _
      rw [inter_assoc, inter_eq_right.2 hsub]
      rfl
    · by_cases he : e ∈ timesInside lo' hi'
      · rw [label_regridLabels_of_mem _ he, label_regridLabels_of_mem _ (hsub he),
          label_regridLabels_of_mem _ he]
      · rw [label_regridLabels_of_notMem _ he, label_regridLabels_of_notMem _ he]
  regrid_self {K} {P} _ {v} hv s := by
    have hu := union_subset_timesInside hv.isMemberFamily s
    refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ inter_eq_left.2
      ((subset_iUnion _ β).trans hu))) (funext fun e ↦ ?_)
    by_cases he : e ∈ timesInside (v s).base.lo (v s).base.hi
    · exact label_regridLabels_of_mem _ he
    · rw [label_regridLabels_of_notMem _ he, hv.label_eq_none s e fun h ↦ he (hu h)]
  isFamily_regrid {K K'} {P} _ {v} {lo hi} hv hb := by
    obtain ⟨w, hw, hwv⟩ := hv.exists_label
    have hu : ∀ {s e}, e ∈ (regridMember (lo s) (hi s) (v s).base).union →
        e ∈ (v s).base.union ∧ e ∈ timesInside (lo s) (hi s) := fun h ↦ by
      rwa [union_regridMember] at h
    refine ⟨hb, fun s e he ↦ hv.fst_eq_zero s e (hu he).1, fun s e he ↦ ?_,
      ⟨fun p ↦ w ⟨p.1, (hu p.2).1⟩, hw.comp (continuous_subtype_val.subtype_mk _),
        fun p ↦ ⟨?_, ?_⟩⟩⟩
    · by_cases h : e ∈ timesInside (lo s) (hi s)
      · rw [label_regridLabels_of_mem _ h]
        refine hv.label_eq_none s e fun he' ↦ he ?_
        change e ∈ (regridMember (lo s) (hi s) (v s).base).union
        rw [union_regridMember]
        exact ⟨he', h⟩
      · exact label_regridLabels_of_notMem _ h
    · show (regridLabels _ _ _).label _ = _
      rw [label_regridLabels_of_mem _ (hu p.2).2]
      exact (hwv ⟨p.1, (hu p.2).1⟩).1
    · change IsPlanePath (Submodule.span ℝ
        (tangentConeAt ℝ (regridMember (lo p.1.2) (hi p.1.2) (v p.1.2).base).union p.1.1)) _
      rw [union_regridMember,
        tangentConeAt_inter_nhds ((isOpen_timesInside _ _).mem_nhds (hu p.2).2)]
      exact (hwv ⟨p.1, (hu p.2).1⟩).2

variable (π) in
/-- The families whose labels are all points of a set. -/
def memberLabelSub (S : Set X) : Local.Sub (labelModel π).diagram :=
  Local.Sub.ofMem
    (fun {d L} (v : ((labelModel π).level fun i ↦ (d.unop i).len).obj L) ↦
      ∀ s e, ∀ z ∈ (v.1 s).label e, z.1.1 ∈ S)
    (fun f _ h s e z hz ↦ h _ e z hz)
    fun {d d'} a {L} v h s e z hz ↦ by
      refine h s e z ?_
      by_contra hne
      have hz' : (regridLabels (fun i j ↦ (v.1 s).base.lo i ((a.unop i).toOrderHom j))
        (fun i j ↦ (v.1 s).base.hi i ((a.unop i).toOrderHom j)) (v.1 s)).label e = some z := hz
      by_cases hin : e ∈ timesInside (fun i j ↦ (v.1 s).base.lo i ((a.unop i).toOrderHom j))
        (fun i j ↦ (v.1 s).base.hi i ((a.unop i).toOrderHom j))
      · exact hne ((label_regridLabels_of_mem _ hin).symm.trans hz')
      · exact Option.some_ne_none z (hz'.symm.trans (label_regridLabels_of_notMem _ hin))

end TangleGeneral.Labels
