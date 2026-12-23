/-
Loop growth of homeomorphisms which agree up to homotopy off a finite set.
-/
import Canon.Lemmas.FundamentalGroup.PunctureLoops
import Canon.Surface.NielsenThurstonTypes.Proofs.Closed.Descent

/-!
# Loop growth across a filled puncture

Homeomorphisms of a cofinite part `V` of a closed surface which restrict to homotopic
homeomorphisms of a smaller cofinite part have loops of the same growth, as every loop of `V`
can be pushed into the smaller part.

## Main results

* `Surface.loopGrowthLE_of_restrict_homotopic`: the growth is the same.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold

noncomputable section

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar} {g : ℕ}

/-- Homeomorphisms which restrict to homotopic homeomorphisms off finitely many points have
loops of the same growth. -/
theorem loopGrowthLE_of_restrict_homotopic (hS : IsPuncturedSurface ι g 0) {U V : Opens S}
    (hfin : (U : Set S)ᶜ.Finite) (hUV : U ≤ V) {φ φ₀ : U ≃ₜ U}
    (h : ContinuousMap.Homotopic (φ : C(U, U)) (φ₀ : C(U, U))) {φV ψV : V ≃ₜ V}
    (hφ : ∀ x : U, (φV (Opens.inclusion hUV x) : S) = φ x)
    (hψ : ∀ x : U, (ψV (Opens.inclusion hUV x) : S) = φ₀ x) {r : ℝ}
    (hr : ψV.LoopGrowthLE r) : φV.LoopGrowthLE r := by
  obtain ⟨hV, hfg⟩ :=
    pathConnectedSpace_and_fg hS (U := V) (hfin.subset (compl_subset_compl.2 hUV))
  have := (pathConnectedSpace_and_fg hS hfin).1
  have := hS.isOfType.t2Space
  obtain ⟨w⟩ : Nonempty U := PathConnectedSpace.nonempty
  let k : C(U, V) := ContinuousMap.inclusion hUV
  have : Group.FG (FundamentalGroup V (k w)) := hfg _
  refine hr.of_semiconj (i := k) (k := ContinuousMap.id V) (w := w) (ω := φ₀) ?_ ?_ ?_
  · rw [show (ψV : C(V, V)).comp k = k.comp (φ₀ : C(U, U)) from
      ContinuousMap.ext fun x => Subtype.ext (hψ x)]
  · rw [ContinuousMap.id_comp, show (φV : C(V, V)).comp k = k.comp (φ : C(U, U)) from
      ContinuousMap.ext fun x => Subtype.ext (hφ x)]
    exact (ContinuousMap.Homotopic.refl k).comp h
  · rw [ContinuousMap.id_comp]
    exact FundamentalGroup.surjective_map_inclusion_compl_finite hUV V.isOpen
      (hfin.subset fun x hx => hx.2) w

end Surface
