/-
The state space of the empty boundary in the universal construction.
-/
import Canon.Lemmas.Links2.UniversalConstruction.Basic

/-!
# The state space of the empty boundary

The universal construction makes a state space for every boundary from an invariant of closed
manifolds.  If the invariant is multiplicative, the state space of the empty boundary is the ground
ring.

## Main definition

* `Published2.UniversalConstruction.unitEquiv`: the isomorphism.
-/

noncomputable section

namespace Published2.UniversalConstruction

variable {C k : Type*} [CommRing k] {z : C → C → k}

/-- The **state space of the empty boundary** as the ground ring.  The states and the tests of the
empty boundary are the closed objects.  If their invariant `θ` is multiplicative and takes the value
`1`, the isomorphism sends the vector of a closed object `c` to its invariant `θ c`.

See more: bcgp-non-semisimple-tqft p.15
See more: carqueville-runkel-introductory-lectures-tqft p.11
Convention: an arbitrary set of closed objects; `z c d` is the invariant of the disjoint union of `c` and `d`. -/
def unitEquiv (θ : C → k) (hz : ∀ c d, z c d = θ c * θ d) (h1 : ∃ c, θ c = 1) : Space z ≃ₗ[k] k :=
  have hker : kernel z ≤ LinearMap.ker (Finsupp.linearCombination k θ) := fun f hf => by
    obtain ⟨c, hc⟩ := h1
    refine Eq.trans ?_ ((Submodule.mem_iInf _).1 hf c)
    simp [hz, hc]
  let θ' : Space z →ₗ[k] k := (kernel z).liftQ (Finsupp.linearCombination k θ) hker
  have hθ (c : C) : θ' (vector z c) = θ c := ((kernel z).liftQ_apply ..).trans (by simp)
  .ofBijective θ' (by
    obtain ⟨c, hc⟩ := h1
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => eq_zero_of_forall_evaluate fun d => ?_,
      fun r => ⟨r • vector z c, by simp [hθ, hc]⟩⟩
    rw [show evaluate z d = θ d • θ' from hom_ext fun x => by simp [hz, hθ, mul_comm],
      LinearMap.smul_apply, hv, smul_zero])

end Published2.UniversalConstruction

end
