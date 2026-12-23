import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Degeneration
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.ColourIso
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Continuity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.DirectSum

/-!
# The value is additive in the colour of a loop

A submodule of the colour of a loop is split off by a continuous degeneration of the colour, so
the value is additive on submodules and quotients. It therefore satisfies every linear relation
that the dimensions of the weight spaces of the colours satisfy.

## Main results

* `Canon.SpaceRibbonGraph.value_withLoops_subObject_add_quotientObject`
* `Canon.SpaceRibbonGraph.sum_mul_value_withLoops_eq_zero`
-/

noncomputable section

open CategoryTheory Filter Set
open scoped Topology Manifold ContDiff

namespace Canon

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

variable (G : SpaceRibbonGraph r) (U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
  (hd : Disjoint U.image G.1.image)

/-- **The value is additive on a submodule and the quotient by it.** -/
theorem value_withLoops_subObject_add_quotientObject (hG : G.HasProjectiveStrand)
    (hU : U.numComponents = 1) (X : UnrolledWeightModule r) (p : Submodule ℂ X.obj)
    (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p) :
    (G.withLoops U (fun _ => X) hd).value =
      (G.withLoops U (fun _ => subObject p hp) hd).value +
        (G.withLoops U (fun _ => quotientObject p hp) hd).value := by
  obtain ⟨Y, ι, _, b, hb, hiso, i, q, i', q', h₁, h₂, h₃, h₄, h₅⟩ := exists_degeneration p hp
  rw [← G.value_withLoops_eq_add hG U hU hd i q i' q' h₁ h₂ h₃ h₄ h₅]
  have hcont : ContinuousAt (fun t => (G.withLoops U (fun _ => Y t) hd).value) 0 :=
    G.continuousAt_value_withLoops_of_projective U hG hd (fun t _ => Y t) (fun t _ => b t)
      fun _ => hb
  refine tendsto_nhds_unique (l := 𝓝[≠] (0 : ℂ)) ?_ (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (G.value_withLoops_iso U hd (fun _ => Y t) (fun _ => X) (fun _ => (hiso t ht).some)
    (hasProjectiveStrand_withLoops hG U _ hd)).symm

/-- **The value satisfies the linear relations of the weights of the colours of a loop.** -/
theorem sum_mul_value_withLoops_eq_zero {n : ℕ} (hG : G.HasProjectiveStrand)
    (hU : U.numComponents = 1) (V : Fin n → UnrolledWeightModule r) (a : Fin n → ℂ)
    (h : ∀ μ : ℂ, ∑ j, a j * (weightDim (V j) μ : ℂ) = 0) :
    ∑ j, a j * (G.withLoops U (fun _ => V j) hd).value = 0 :=
  sum_mul_eq_zero_of_weightDim (F := fun X => (G.withLoops U (fun _ => X) hd).value)
    (fun _ _ e => G.value_withLoops_iso U hd _ _ (fun _ => e)
      (hasProjectiveStrand_withLoops hG U _ hd))
    (fun X p hp => G.value_withLoops_subObject_add_quotientObject U hd hG hU X p hp) a V h

end SpaceRibbonGraph

end Canon

end
