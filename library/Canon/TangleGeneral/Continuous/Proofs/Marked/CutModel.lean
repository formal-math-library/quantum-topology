import Canon.TangleGeneral.Continuous.Proofs.Marked.Model
import Canon.TangleGeneral.Labels.Proofs.LabelModel

/-!
# Marked members as a model that may be cut

New intervals keep the labels of the points inside the new box and the set near them, so they
keep a condition on marked points.  Hence the members meeting a condition form a cut model, whose
families are those of marked members.

## Main definitions

* `TangleGeneral.Excision.CutModel.subModel`: the cut model of the members in a class.
* `TangleGeneral.Continuous.markedCutModel G π`: the cut model of marked members.

## Main results

* `TangleGeneral.Continuous.IsMarkedFamily.exists_good`: every point has a label with a good value.
* `TangleGeneral.Continuous.injOn_snd_markedCutModel`: the times determine the points of a member.
-/

open Set Filter Canon.Bordism HigherBord
open TangleGeneral.Labels (PathSpace regridLabels labelModel)
open TangleGeneral.Excision (CutModel regridMember timesInside isOpen_timesInside)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ}

/-- The cut model of the members in a class kept by new intervals. -/
def subModel (M : CutModel n N) (Q : ∀ {K : Fin N → ℕ}, M.Member K → Prop)
    (hQ : ∀ {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
      Q μ → Q (M.regrid lo hi μ)) : CutModel n N where
  Member := M.Member
  base := M.base
  IsFamily v := M.IsFamily v ∧ ∀ s, Q (v s)
  isMemberFamily h := M.isMemberFamily h.1
  isFamily_comp h φ := ⟨M.isFamily_comp h.1 φ, fun s ↦ h.2 (φ s)⟩
  regrid := M.regrid
  base_regrid := M.base_regrid
  regrid_regrid := M.regrid_regrid
  regrid_self h := M.regrid_self h.1
  isFamily_regrid h hb := ⟨M.isFamily_regrid h.1 hb, fun s ↦ hQ _ _ _ (h.2 s)⟩

end TangleGeneral.Excision.CutModel

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {K K' : Fin (k + n) → ℕ} {G : MarkCondition k n V}

/-- New intervals keep a condition on marked points. -/
theorem IsMarkedAt.regrid {μ : TangMember (markProj π V) K} (h : IsMarkedAt G μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : IsMarkedAt G (regridLabels lo hi μ) := by
  intro e z hz
  by_cases he : e ∈ timesInside lo hi
  · change G.Good (regridMember lo hi μ.base).union e z.1.1.2
    rw [Labels.union_regridMember]
    refine G.good_congr ?_ (h e z ((Labels.label_regridLabels_of_mem μ he).symm.trans hz))
    filter_upwards [(isOpen_timesInside lo hi).mem_nhds he] with y hy
    exact ⟨fun h ↦ ⟨h, hy⟩, And.left⟩
  · exact absurd ((Labels.label_regridLabels_of_notMem μ he).symm.trans hz)
      (Option.some_ne_none z).symm

/-- **The cut model of marked members.** -/
def markedCutModel (G : MarkCondition k n V) (π : C(X, Plane k n)) : CutModel n (k + n) :=
  (labelModel (markProj π V)).subModel (fun μ ↦ IsMarkedAt G μ) fun lo hi _ h ↦
    h.regrid lo hi

/-- Its families are the families of marked members. -/
theorem isFamily_markedCutModel_iff {P : Type} [TopologicalSpace P]
    {v : P → TangMember (markProj π V) K} :
    (markedCutModel G π).IsFamily v ↔ IsMarkedFamily G v :=
  isMarkedFamily_iff.symm

/-- Every point of a member of a family has a label whose value meets the condition. -/
theorem IsMarkedFamily.exists_good {P : Type} [TopologicalSpace P]
    {v : P → TangMember (markProj π V) K} (hv : IsMarkedFamily G v) {s : P}
    {e : Canon.Bordism.Ambient (k + n)} (he : e ∈ (v s).base.union) :
    ∃ z, (v s).label e = some z ∧ G.Good (v s).base.union e z.1.1.2 := by
  obtain ⟨w, -, hw⟩ := hv.isTangFamily.exists_label
  exact ⟨w ⟨(e, s), he⟩, (hw ⟨(e, s), he⟩).1, hv.good s e _ (hw ⟨(e, s), he⟩).1⟩

/-- In a family of marked members the times determine the points of each member. -/
theorem injOn_snd_markedCutModel {P : Type} [TopologicalSpace P]
    {v : P → (markedCutModel G π).Member K} (hv : (markedCutModel G π).IsFamily v) (s : P)
    (β : Fin 1) : InjOn Prod.snd (((markedCutModel G π).base (v s)).part β) :=
  fun _ hx _ hy h ↦ Prod.ext ((hv.1.fst_eq_zero s _ (mem_iUnion.2 ⟨β, hx⟩)).trans
    (hv.1.fst_eq_zero s _ (mem_iUnion.2 ⟨β, hy⟩)).symm) h

end TangleGeneral.Continuous
