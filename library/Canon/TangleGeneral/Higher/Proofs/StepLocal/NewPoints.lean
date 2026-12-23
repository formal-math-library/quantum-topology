import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Continuous.Proofs.Marked.Open
import Canon.TangleGeneral.Higher.Proofs.StepLocal.AtMostOne
import Canon.TangleGeneral.Higher.Proofs.StepLocal.NewHessian

/-!
# New points of marked members

For an older condition on marked points the new points of a member are those with a value not
meeting it.  Being new is read in any box around a point, and for an open older condition a point
which is not new stays so nearby along families.  So the new points are sparse when they are
isolated in nearby members; as are those of the middle of a step of the filtration, which are
nondegenerate.

## Main definitions

* `TangleGeneral.Continuous.IsNewPointIn G₀ μ e`: the new points.

## Main results

* `TangleGeneral.Continuous.isRegridInvariant_isNewPointIn`.
* `TangleGeneral.Continuous.isSparse_isNewPointIn`: sparseness from isolation.
* `TangleGeneral.Higher.isSparse_isNewPointIn_middle`: the middle of a step.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Labels (regridLabels)
open TangleGeneral.Excision (CutModel regridMember timesInside isOpen_timesInside)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {G G₀ : MarkCondition k n V} {K : Fin (k + n) → ℕ}

/-- A point with a value which does not meet the older condition. -/
def IsNewPointIn (G₀ : MarkCondition k n V) (μ : TangMember (markProj π V) K)
    (e : Canon.Bordism.Ambient (k + n)) : Prop :=
  ∃ z, μ.label e = some z ∧ ¬ G₀.Good μ.base.union e z.1.1.2

/-- Near a point of a family which is not new no point is new. -/
theorem eventually_not_isNewPointIn (hG₀ : G₀.IsOpenCondition) {P : Type} [TopologicalSpace P]
    {v : P → TangMember (markProj π V) K} (hv : IsTangFamily v) {x : P}
    {e : Canon.Bordism.Ambient (k + n)} (he : e ∈ (v x).base.union)
    (hnot : ¬ IsNewPointIn G₀ (v x) e) :
    ∀ᶠ p in 𝓝 (e, x), p.1 ∈ (v p.2).base.union → ¬ IsNewPointIn G₀ (v p.2) p.1 := by
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1
    (MarkCondition.IsOpenCondition.isOpen_setOf_good hG₀ hv)
  have hmem : ((⟨(e, x), he⟩ : totalSet fun s ↦ (v s).base) : Canon.Bordism.Ambient (k + n) × P) ∈
      U := (Set.ext_iff.1 hUeq ⟨(e, x), he⟩).2 fun z hz ↦ by_contra fun h ↦ hnot ⟨z, hz, h⟩
  filter_upwards [hU.mem_nhds hmem] with p hp hpv ⟨z, hz, hbad⟩
  exact hbad ((Set.ext_iff.1 hUeq ⟨p, hpv⟩).1 hp z hz)

variable (G G₀) in
/-- Being new is read in any box around a point. -/
theorem isRegridInvariant_isNewPointIn (π : C(X, Plane k n)) :
    (markedCutModel G π).IsRegridInvariant fun μ ↦ IsNewPointIn G₀ μ := by
  intro K K' lo hi μ e he
  have hnhds : ∀ᶠ y in 𝓝 e, y ∈ μ.base.union ∩ timesInside lo hi ↔ y ∈ μ.base.union :=
    Filter.mem_of_superset ((isOpen_timesInside lo hi).mem_nhds he) fun y hy ↦ and_iff_left hy
  show (∃ z, (regridLabels lo hi μ).label e = some z ∧
      ¬ G₀.Good (regridMember lo hi μ.base).union e z.1.1.2) ↔ _
  rw [Labels.label_regridLabels_of_mem μ he, Labels.union_regridMember]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦
    not_congr ⟨G₀.good_congr hnhds, G₀.good_congr (hnhds.mono fun _ h ↦ h.symm)⟩

/-- **New points are sparse** for an open older condition when they are isolated in nearby
members. -/
theorem isSparse_isNewPointIn (hG₀ : G₀.IsOpenCondition)
    (hiso : ∀ {K : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P]
      {v : P → TangMember (markProj π V) K}, IsMarkedFamily G v → ∀ x, ∀ e ∈ (v x).base.part 0,
        IsNewPointIn G₀ (v x) e → ∃ U ∈ 𝓝 e, ∀ᶠ q in 𝓝 x, ∀ y ∈ U, ∀ y' ∈ U,
          y ∈ (v q).base.part 0 → y' ∈ (v q).base.part 0 →
            IsNewPointIn G₀ (v q) y → IsNewPointIn G₀ (v q) y' → y = y') :
    (markedCutModel G π).IsSparse fun μ ↦ IsNewPointIn G₀ μ := by
  intro K l v x e he
  refine ⟨fun hnot ↦ ?_, hiso (isFamily_markedCutModel_iff.1 v.2) x e he⟩
  exact (eventually_not_isNewPointIn hG₀ v.2.1 (mem_iUnion.2 ⟨0, he⟩) hnot).mono
    fun p hp hp0 ↦ hp (mem_iUnion.2 ⟨0, hp0⟩)

end TangleGeneral.Continuous

namespace TangleGeneral.Higher

open CobordismGeneral TangleGeneral.Continuous
open TangleGeneral.Generation (IsHorizontalIn)

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {G : MarkCondition k (n + 1) (Mark k n)}

/-- **The new points of the middle of a step are sparse**: they are nondegenerate, so isolated
in nearby members. -/
theorem isSparse_isNewPointIn_middle {j : ℕ}
    (hG : ∀ {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
      {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}, G.Good U e w →
        HasFrameData (fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths j) U e w)
    (hopen : (filtrationCondition k n j).IsOpenCondition) :
    (markedCutModel G π).IsSparse fun μ ↦ IsNewPointIn (filtrationCondition k n j) μ := by
  refine isSparse_isNewPointIn hopen fun {K P} _ {v} hv x e he hnew ↦ ?_
  have hv' : IsMemberFamily (n + 1) fun s ↦ (v s).base := hv.isTangFamily.isMemberFamily
  have h0 : ∀ s, ∀ e ∈ (v s).base.part 0, e.1 = 0 := fun s e he ↦
    hv.isTangFamily.fst_eq_zero s e (mem_iUnion.2 ⟨0, he⟩)
  have hpart : ∀ s, (v s).base.union = (v s).base.part 0 := fun s ↦
    iUnion_eq_const fun β : Fin 1 ↦ by rw [Subsingleton.elim β 0]
  have key : ∀ q y, y ∈ (v q).base.part 0 → IsNewPointIn (filtrationCondition k n j) (v q) y →
      IsHorizontalIn (k := k + n) (v q).base y ∧ ∀ c : (Fin (n + 1) → ℝ) → Fin (k + n + 1) → ℝ,
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c 0 → c 0 = y.2 →
        Function.Injective (fderiv ℝ c 0) →
        (∀ᶠ ξ in 𝓝 0, ((0 : ℕ → ℝ), c ξ) ∈ (v q).base.part 0) →
        fderiv ℝ (fun ξ ↦ c ξ (Fin.last (k + n))) 0 = 0 →
          Function.Injective (fderiv ℝ (fderiv ℝ fun ξ ↦ c ξ (Fin.last (k + n))) 0) :=
    fun q y hy ⟨z, hz, hbad⟩ ↦ by
      rw [hpart] at hbad
      have hmid := hG (hv.good q y z hz)
      rw [hpart] at hmid
      exact isHorizontalIn_and_injective_of_new hv' h0 hy hmid hbad
  obtain ⟨hhor, hnd⟩ := key x e he hnew
  obtain ⟨U, hU, hev⟩ := eventually_subsingleton_horizontal (k := k + n) hv' h0 hhor hnd
  exact ⟨U, hU, hev.mono fun q hq y hy y' hy' hyp hyp' h h' ↦
    hq y hy y' hy' (key q y hyp h).1 (key q y' hyp' h').1⟩

end TangleGeneral.Higher
