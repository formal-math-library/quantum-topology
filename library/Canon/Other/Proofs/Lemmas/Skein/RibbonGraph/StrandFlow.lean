import Canon.Other.Proofs.Lemmas.Combinatorics.IntegralFlows
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.StrandLabels
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Placement

/-!
# The flow of weights on the strands of a graph

The strands of a closed ribbon graph are the edges of a directed graph whose vertices are the
coupons and one more, where the closed strands are. The net flow of weights of the strands out of a
coupon is their signed sum over its top minus that over its bottom, and integral weights without
net flow are balanced degrees of the graph labelled by its strands.

## Main definitions

* `Canon.EmbeddedRibbonGraph.vertexAt`

## Main results

* `Canon.EmbeddedRibbonGraph.netFlow_vertexAt_some`
* `Canon.EmbeddedRibbonGraph.isBalanced_relabel_of_netFlow_eq_zero`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u u' v w

variable {κ : Type u} {ι : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph κ Coupon I M) {A : Type*} [AddCommGroup A]

/-- The coupon at an end of a strand, and `none` at a free end and for a closed strand. -/
def vertexAt (e : T.Strand) (b : Fin 2) : Option (Fin T.numCoupons) :=
  Sum.elim (fun _ => none)
    (fun i => Sum.elim (fun x => some x.1) (fun _ => none) (T.endpoint (i, b))) e

/-- The signed weights at the places of a coupon, by the strands there. -/
lemma netFlow_eq_sum_port (g : T.Strand → A) (c : Fin T.numCoupons) :
    netFlow (T.vertexAt · 0) (T.vertexAt · 1) g (some c) =
      ∑ p : (T.label c).Port,
        if (T.label c).arrives p then -g (.inr (T.endpoint.symm (.inl ⟨c, p⟩)).1)
        else g (.inr (T.endpoint.symm (.inl ⟨c, p⟩)).1) := by
  let φ : Fin T.numEdges × Fin 2 → A := fun x =>
    if T.vertexAt (.inr x.1) x.2 = some c then (if x.2 = 1 then -g (.inr x.1) else g (.inr x.1))
    else 0
  have hedge : ∀ i, ((if T.vertexAt (.inr i) 0 = some c then g (.inr i) else 0) -
      if T.vertexAt (.inr i) 1 = some c then g (.inr i) else 0) = φ (i, 0) + φ (i, 1) := fun i => by
    simp only [φ]
    split_ifs <;> simp_all [sub_eq_add_neg]
  rw [netFlow, Fintype.sum_sum_type, Finset.sum_eq_zero (fun i _ => by simp [vertexAt]), zero_add,
    Finset.sum_congr rfl fun i _ => (hedge i).trans (Fin.sum_univ_two fun b => φ (i, b)).symm,
    ← Fintype.sum_prod_type, ← Equiv.sum_comp T.endpoint.symm φ, Fintype.sum_sum_type,
    Finset.sum_eq_zero (fun k _ => ?_) (s := (Finset.univ : Finset (Fin T.numEnds))), add_zero,
    Fintype.sum_sigma, Finset.sum_eq_single c (fun c' _ hc' => Finset.sum_eq_zero fun p _ => ?_)
      (fun h => absurd (Finset.mem_univ c) h)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    generalize hx : T.endpoint.symm (.inl ⟨c, p⟩) = x
    have hx' : T.endpoint x = .inl ⟨c, p⟩ := hx ▸ T.endpoint.apply_symm_apply _
    have hv : T.vertexAt (.inr x.1) x.2 = some c := by simp [vertexAt, hx']
    have ha := (T.attached x.1 x.2 c p hx').2.1
    simp [φ, hv, ← ha]
  · have hv : T.vertexAt (.inr (T.endpoint.symm (.inl ⟨c', p⟩)).1)
        (T.endpoint.symm (.inl ⟨c', p⟩)).2 = some c' := by simp [vertexAt]
    simp [φ, hv, hc']
  · have hv : T.vertexAt (.inr (T.endpoint.symm (.inr k)).1) (T.endpoint.symm (.inr k)).2 =
        none := by simp [vertexAt]
    simp [φ, hv]

/-- **The net flow out of a coupon is the signed sum over its top minus that over its bottom.** -/
theorem netFlow_vertexAt_some (σ : T.Strand → ι) (G : ι → A) (c : Fin T.numCoupons) :
    netFlow (T.vertexAt · 0) (T.vertexAt · 1) (fun e => G (σ e)) (some c) =
      ((T.topStrands σ c).map fun a => if a.2 then G a.1 else -G a.1).sum -
        ((T.bottomStrands σ c).map fun a => if a.2 then G a.1 else -G a.1).sum := by
  rw [netFlow_eq_sum_port, Fintype.sum_sum_type, topStrands, bottomStrands, List.map_ofFn,
    List.map_ofFn, List.sum_ofFn, List.sum_ofFn, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rcases Bool.eq_false_or_eq_true ((T.label c).top.get j).2 with h | h <;>
    · have ha : (T.label c).arrives (.inr j) = _ := congrArg (fun b : Bool => !b) h
      have he : ((T.label c).portEnd (.inr j)).2 = _ := h
      simp [strandEnd, ha, he]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rcases Bool.eq_false_or_eq_true ((T.label c).bottom.get j).2 with h | h <;>
    · have ha : (T.label c).arrives (.inl j) = _ := h
      have he : ((T.label c).portEnd (.inl j)).2 = _ := h
      simp [strandEnd, ha, he]

/-- No weights flow at the vertex off the coupons when no end is free. -/
lemma netFlow_vertexAt_none (hT : T.numEnds = 0) (g : T.Strand → A) :
    netFlow (T.vertexAt · 0) (T.vertexAt · 1) g none = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases e with i | i
  · simp [vertexAt]
  · have h : ∀ b, T.vertexAt (.inr i) b ≠ none := fun b => by
      rcases hx : T.endpoint (i, b) with x | k
      · simp [vertexAt, hx]
      · exact (Fin.cast hT k).elim0
    simp [h 0, h 1]

end Manifold

/-- Integral weights of the strands without net flow are balanced on the relabelled graph. -/
theorem isBalanced_relabel_of_netFlow_eq_zero
    (T : Skein.RibbonTangle.Tangle κ Coupon) (σ : T.Strand → ι) (G : ι → ℤ)
    (h : ∀ c, netFlow (T.vertexAt · 0) (T.vertexAt · 1) (fun e => G (σ e)) (some c) = 0) :
    Skein.RibbonLinking.IsBalanced (T.relabel σ) G := by
  show ∀ c : Fin T.numCoupons,
    ∑ p, Skein.RibbonLinking.outWeight G (T.relabelLabel σ c) p = 0
  intro c
  refine Eq.trans ?_ ((netFlow_eq_sum_port T _ c).symm.trans (h c))
  refine (Fintype.sum_equiv (T.relabelPort σ c) _ _ fun p => ?_).symm
  show _ = Skein.RibbonLinking.outWeight G (T.relabelLabel σ c) (T.relabelPort σ c p)
  simp only [Skein.RibbonLinking.outWeight, arrives_relabelPort, portEnd_relabelPort, strandEnd]
  cases (T.label c).arrives p <;> simp

end Canon.EmbeddedRibbonGraph

end
