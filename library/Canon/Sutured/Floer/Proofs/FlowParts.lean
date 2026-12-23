/-
Two odd parts of the states of a flow give two odd parts of the generators of a diagram read off
it.
-/
import Canon.KnotFloer.Proofs.Fibred.TwoParts
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Existence
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Translation
import Canon.Sutured.Floer.Proofs.IsolatedDiagram
import Canon.Sutured.Floer.Proofs.OddParts

/-!
# Parts of a flow on the diagram read off it

The generators of a diagram read off a side flow are the states and non-negative class domains
give non-negative domains of the flow, so an odd part of the states is the set of states of an
odd closed part of generators.  A flow with two odd parts so gives rank at least two modulo two.

## Main results

* `FarFloer.Sutured.TautFlow.FlowReading.isClosedPart_preimage`
* `FarFloer.Sutured.exists_hasGroupModTwo_two_le_finrank_of_hasTwoParts`
-/

noncomputable section

open Set Function
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 3) N}
  {h s : N → ℝ} {F : Canon.Sutured.SideFlow oN h s}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : _root_.Sutured.SuturedManifold o} {e : M → N}

namespace TautFlow.FlowReading

variable (R : FlowReading γ F e) {C : Set (Set N)}

omit [T2Space N] [CompactSpace N] in
/-- The generators of an odd part are odd in number. -/
theorem odd_ncard_preimage (hC : FibredDetection.IsOddPart F C) :
    Odd (R.stateOf ⁻¹' C).ncard := by
  have hinj : Injective R.stateOf := fun t t' htt =>
    R.bijective_stateOf.1 (Subtype.ext htt)
  rw [ncard_preimage_of_injective_subset_range hinj fun y hy =>
    R.exists_stateOf_eq (hC.state y hy)]
  exact hC.odd

/-- The generators of an odd part form a closed part. -/
theorem isClosedPart_preimage [Nonempty R.diagram.Surface] (hc : γ.IsSideCopy oN h s e)
    (hh : Continuous h) (hC : FibredDetection.IsOddPart F C) :
    IsClosedPart R.diagram (R.stateOf ⁻¹' C) := by
  intro a ha b hb f μ hf hpos P hP
  by_contra hne
  refine hb (hC.closed _ ha _ (R.isState_stateOf b) ⟨fun q => f (R.back q),
    hf.imp (R.isDomain_back hc hh) (R.isDomain_back hc hh),
    fun q hq => hpos _ ((R.mem_regular_iff q (R.regular_subset hq)).1 hq),
    e (R.diagram.inclusion P),
    (R.mem_regular_iff _ (R.inclusion_mem P)).2 (by rwa [R.back_inclusion]),
    by simpa only [R.back_inclusion] using hne⟩)

end TautFlow.FlowReading

/-- **A flow with two odd parts gives rank at least two modulo two.** -/
theorem exists_hasGroupModTwo_two_le_finrank_of_hasTwoParts [Nonempty M] (hγ : γ.IsBalanced)
    (hh : Canon.Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hc : γ.IsSideCopy oN h s e)
    (h2 : FibredDetection.HasTwoParts oN h s) :
    ∃ (E : _root_.Sutured.BalancedDiagram γ) (_ : Nonempty E.Surface)
      (G : ModuleCat.{0} (ZMod 2)),
      E.IsAdmissible ∧ 2 ≤ Module.finrank (ZMod 2) G ∧ HasGroupModTwo G E := by
  obtain ⟨F, C₁, C₂, ⟨x, hx⟩, h₁, h₂, hd⟩ := h2
  obtain ⟨e', hc', ⟨R⟩⟩ := TautFlow.exists_flowReading F hγ hc hh hs
  have := R.diagram.nonempty_surface hγ
  have hcont : Continuous h := hh.1.continuous
  have hD := R.isAdmissible_of_isIsolated hc' hcont hx
  obtain ⟨G, hG, hGE⟩ := exists_hasGroupModTwo_two_le_finrank hD
    (hd.preimage R.stateOf) (R.odd_ncard_preimage h₁) (R.odd_ncard_preimage h₂)
    (R.isClosedPart_preimage hc' hcont h₁) (R.isClosedPart_preimage hc' hcont h₂)
  exact ⟨R.diagram, this, G, hD, hG, hGE⟩

end FarFloer.Sutured

end
