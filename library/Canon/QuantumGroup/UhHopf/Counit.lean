/-
The counit of the h-adic quantum group.
-/
import Canon.QuantumGroup.UhLift
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# The counit of `U_h(𝔤)`

The algebra `QuantumGroup.UhB k C t` is a topological Hopf algebra over `k⟦X⟧`.  This file
defines its counit by the universal property of `U_h(𝔤)`.

## Main definitions

* `QuantumGroup.UhB.counit`: the counit `ε : U_h(𝔤) → k⟦X⟧`, which vanishes on the generators.
-/

open PowerSeries

namespace QuantumGroup

variable {I : Type*}

namespace UhB

variable (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The values `0` of the counit on the generators satisfy the defining relations. -/
theorem counit_relations :
    ∀ r ∈ relators k t C,
      preEval k (fun _ : I => (0 : k⟦X⟧)) (fun _ => 0) (fun _ => 0) r = 0 :=
  preEval_eq_zero_of_relations _ _ _ (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ => by rw [cartanEval_zero_cartanSeries]; simp) (fun _ _ _ => rfl)
    (fun _ _ _ => by simp [qSerre]) (fun _ _ _ => by simp [qSerre])

/-- The counit `ε : U_h(𝔤) → k⟦X⟧` of the h-adic quantum group: the algebra map over `k⟦X⟧`
with `ε(E_i) = ε(F_i) = ε(H_i) = 0`.

See more: habiro-le-unified-simple-lie p.37 -/
noncomputable def counit : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧ :=
  lift k C t (fun _ => 0) (fun _ => 0) (fun _ => 0) (counit_relations k C t)

end UhB

end QuantumGroup
