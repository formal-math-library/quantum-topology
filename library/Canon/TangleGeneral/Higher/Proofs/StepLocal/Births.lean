import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Continuous.Proofs.Marked.Open
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# Open conditions hold near a point of a marked family

An open condition on marks which holds at a point of a member of a continuous family holds at
the points of the members nearby.

## Main results

* `TangleGeneral.Continuous.eventually_good`: the points nearby.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Labels (union_eq_part)
open TangleGeneral.Local (Sub IsLocal)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {G G₁ : MarkCondition k n V}

/-- An open condition holds at the points of a family near one at which it holds. -/
theorem eventually_good (hG₁ : G₁.IsOpenCondition) {K : Fin (k + n) → ℕ} {l : ℕ}
    (v : ((markedCutModel G π).level K) _⦋l⦌) {e : Canon.Bordism.Ambient (k + n)}
    {x : Canon.TopologicalSimplex l} (he : e ∈ (v.1 x).base.part 0)
    (h : ∀ z, (v.1 x).label e = some z → G₁.Good (v.1 x).base.union e z.1.1.2) :
    ∀ᶠ q in 𝓝 (e, x), q.1 ∈ (v.1 q.2).base.part 0 →
      ∀ z, (v.1 q.2).label q.1 = some z → G₁.Good (v.1 q.2).base.union q.1 z.1.1.2 := by
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 (hG₁.isOpen_setOf_good v.2.1)
  have hmem : ∀ {q : Canon.Bordism.Ambient (k + n) × Canon.TopologicalSimplex l},
      q.1 ∈ (v.1 q.2).base.part 0 → q ∈ totalSet fun s ↦ (v.1 s).base := fun {q} hq ↦ by
    show q.1 ∈ (v.1 q.2).base.union
    rwa [union_eq_part]
  filter_upwards [hW.mem_nhds ((Set.ext_iff.1 hWU ⟨(e, x), hmem he⟩).2 h)] with q hqW hq
  exact (Set.ext_iff.1 hWU ⟨q, hmem hq⟩).1 hqW

end TangleGeneral.Continuous
