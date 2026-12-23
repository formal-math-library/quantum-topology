import Canon.TangleGeneral.Higher.Proofs.Cap.Horizontal
import Canon.TangleGeneral.Higher.Proofs.Models
import Canon.TangleGeneral.Higher.Proofs.Slots.OnePoint

/-!
# The centred step over a class of marked tangles

Over the marked tangles of a condition `G₀`, the new points of a marked tangle are the points,
horizontal for the last time, at which its value is not good for `G₀`.  When `G₀` is good away
from the horizontal points the tangles without new points are those of `G₀`, and those of a
larger condition with one new point in each member, continuously, and a further property, form a
centred step over them.  At a step of the filtration by the index the new points are the Morse
points, or births, of the new index.

## Main definitions

* `TangleGeneral.Higher.newMarking π G₀`: the new points.
* `TangleGeneral.Higher.oneNewSub π G hR`: one new point, with a property, in each member.

## Main results

* `TangleGeneral.Higher.unmarked_newMarking`: the tangles without new points.
* `TangleGeneral.Higher.isCentredStep_oneNewSub`: the centred step.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V}

/-- The value at a point of a member is not good. -/
def IsBadAt (G₀ : MarkCondition k (n + 1) V) {K : Fin (k + (n + 1)) → ℕ}
    (μ : TangMember (markProj π V) K) (e : Canon.Bordism.Ambient (k + (n + 1))) : Prop :=
  ∀ lab, μ.label e = some lab → ¬ G₀.Good μ.base.union e lab.1.1.2

/-- A selection of intervals around a point does not see whether the value there is good. -/
theorem isBadAt_restrict_iff {K K' : Fin (k + (n + 1)) → ℕ}
    (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (μ : TangMember (markProj π V) K)
    {e : Canon.Bordism.Ambient (k + (n + 1))} (he : e ∈ (μ.restrict g).base.union) :
    IsBadAt G₀ (μ.restrict g) e ↔ IsBadAt G₀ μ e := by
  obtain ⟨-, hsel⟩ := mem_union_selectMember.1 he
  refine forall_congr' fun lab ↦ ?_
  rw [TangMember.label_restrict_of_mem g μ hsel]
  refine imp_congr_right fun _ ↦ not_congr ?_
  have hU : ∀ᶠ x in nhds e, x ∈ (μ.restrict g).base.union ↔ x ∈ μ.base.union :=
    Filter.mem_of_superset (selectedTimes_mem_nhds g hsel) fun x hx ↦
      ⟨fun h ↦ (mem_union_selectMember.1 h).1, fun h ↦ mem_union_selectMember.2 ⟨h, hx⟩⟩
  exact ⟨G₀.good_congr hU, G₀.good_congr (hU.mono fun _ ↦ Iff.symm)⟩

/-- A position in the times alone is a point of the members at its parameter. -/
theorem mem_union_simplexMembers {K : Fin (k + (n + 1)) → ℕ} {l : ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) K l) {y : Fin (k + (n + 1)) → ℝ}
    {s : ExtSimplex l} (hy : ((0 : Fin 0 → ℝ), y, s) ∈ σ.toPBordSimplex.M) :
    ((0, y) : Canon.Bordism.Ambient (k + (n + 1))) ∈ (simplexMembers σ s).base.union := by
  refine mem_union_stableTuple.2 ⟨rfl, ?_⟩
  show _ ∈ fibre σ.M s
  convert hy using 0
  exact Iff.rfl

variable (π G₀) in
/-- **The new points over a condition**: horizontal points with a value which is not good. -/
def newMarking : PointMarking (markedTangles π V) :=
  (horizontalMarking (pathStart (markProj π V))).restrict
    (fun {_ _} σ y s ↦
      IsBadAt G₀ (simplexMembers (σ : LabelledSimplex _ _ _) s) (0, y))
    (fun {K L L'} f σ y s _ ↦ by
      let σ' : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len) _ := σ
      show IsBadAt G₀ (simplexMembers (σ'.spatial f.unop.toOrderHom) s) (0, y) ↔ _
      rw [congrFun (simplexMembers_spatial f.unop.toOrderHom σ') s]
      exact Iff.rfl)
    (fun {K K'} g {L} σ y s hy ↦ by
      let σ' : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len) _ := σ
      have he := mem_union_simplexMembers (σ'.reindex fun i ↦ (g.unop i).toOrderHom) hy.1
      show IsBadAt G₀ (simplexMembers (σ'.reindex fun i ↦ (g.unop i).toOrderHom) s) (0, y) ↔ _
      rw [congrFun (simplexMembers_reindex (fun i ↦ (g.unop i).toOrderHom) σ') s] at he ⊢
      exact isBadAt_restrict_iff _ _ he)

variable (π G₀) in
/-- The condition is good away from the horizontal points of marked tangles. -/
def IsGoodOffHorizontal : Prop :=
  ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : ((markedTangles π V).obj K).obj L) (y : Fin (k + (n + 1)) → ℝ)
    (s : ExtSimplex L.unop.len),
    ¬ (horizontalMarking (pathStart (markProj π V))).IsPoint σ y s →
      ∀ lab, (simplexMembers (σ : LabelledSimplex _ _ _) s).label (0, y) = some lab →
        G₀.Good (simplexMembers (σ : LabelledSimplex _ _ _) s).base.union (0, y) lab.1.1.2

/-- **The tangles without new points are those of the condition.** -/
theorem unmarked_newMarking (h₀ : IsGoodOffHorizontal π G₀) :
    (newMarking π G₀).unmarked = markedSub G₀ π := by
  refine Sub.ext fun {K L} z ↦ ?_
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len) _ := z
  refine ⟨fun h s e lab hlab ↦ ?_, fun h y s hp ↦ ?_⟩
  · obtain ⟨e₁, y⟩ := e
    obtain rfl : e₁ = 0 := by
      refine (isTangFamily_simplexMembers σ).fst_eq_zero s (e₁, y) ?_
      exact (isTangFamily_simplexMembers σ).mem_union hlab
    by_contra hbad
    exact h y s ⟨by_contra fun hh ↦ hbad (h₀ z y s hh lab hlab),
      fun lab' hlab' ↦ Option.some_injective _ (hlab.symm.trans hlab') ▸ hbad⟩
  · have he := mem_union_simplexMembers σ hp.1.1
    exact hp.2 _ (label_simplexMembers_of_mem σ he)
      (h s _ _ (label_simplexMembers_of_mem σ he))

variable (π G) in
/-- **The tangles of a condition with one new point, continuously, and a property in each
member**, and those without new points. -/
abbrev oneNewSub
    {R : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      ((markedTangles π V).obj K).obj L → Prop}
    (hR : (newMarking π G₀).IsCentreCondition R) : Sub (markedTangles π V) :=
  (newMarking π G₀).onePointSub (markedSub G π) hR

/-- **The centred step** over the tangles of the smaller condition. -/
theorem isCentredStep_oneNewSub (h₀ : IsGoodOffHorizontal π G₀)
    (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v)
    {R : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      ((markedTangles π V).obj K).obj L → Prop}
    (hR : (newMarking π G₀).IsCentreCondition R) :
    IsCentredStep (newMarking π G₀) (oneNewSub π G hR) :=
  PointMarking.isCentredStep_onePointSub hR (unmarked_newMarking h₀ ▸ markedSub_mono hle)

end TangleGeneral.Higher
