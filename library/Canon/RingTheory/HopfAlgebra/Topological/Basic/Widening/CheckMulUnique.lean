import Canon.RingTheory.HopfAlgebra.Topological.Basic

open TensorProduct CompletedTensorProduct

noncomputable section

namespace TopologicalHopfAlgebra

variable {k : Type*} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}

local notation "ι" => AdicCompletion.of 𝔥

variable {H : Type*} [Ring H] [Algebra (PowerSeries k) H] (𝓗 : TopologicalHopfAlgebra k H)

/-- The multiplication `μ : H ⊗̂ H → H` is the only `k⟦h⟧`-linear map `f : H ⊗̂ H → H` with
`f (x ⊗ y) = x y` for all `x, y ∈ H`. Two linear maps out of the h-adic completion `H ⊗̂ H` into
the h-adically separated `H` that agree on the image of `H ⊗ H` agree everywhere: every element
of `H ⊗̂ H` is congruent modulo `hⁿ` to the image of an element of `H ⊗ H`, and a linear map
sends `hⁿ (H ⊗̂ H)` into `hⁿ H`.
See more: Habiro–Lê, *Unified quantum invariants for integral homology spheres associated with
simple Lie algebras*, §2.2, p. 14.
Catalogue: qt-def-hopf-algebra-3. -/
theorem mul_unique (f : H ⊗̂[k] H →ₗ[PowerSeries k] H) :
    (∀ x y : H, f (ι _ (x ⊗ₜ y)) = x * y) → f = 𝓗.mul := by
  intro hf
  have hH : IsHausdorff 𝔥 H := 𝓗.isAdicComplete.toIsHausdorff
  have key : ∀ g₁ g₂ : H ⊗̂[k] H →ₗ[PowerSeries k] H,
      g₁ ∘ₗ ι (H ⊗[PowerSeries k] H) = g₂ ∘ₗ ι (H ⊗[PowerSeries k] H) → g₁ = g₂ := by
    intro g₁ g₂ h
    refine LinearMap.ext fun x => sub_eq_zero.mp ?_
    refine IsHausdorff.haus hH _ fun n => SModEq.zero.mpr ?_
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    have hx : x - ι (H ⊗[PowerSeries k] H) m ∈
        𝔥 ^ n • (⊤ : Submodule (PowerSeries k) (H ⊗̂[k] H)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval
        (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k)), LinearMap.mem_ker,
        map_sub, AdicCompletion.eval_of, AdicCompletion.eval_apply, ← hm, Submodule.mkQ_apply,
        sub_self]
    have hm' : g₁ (ι _ m) = g₂ (ι _ m) := LinearMap.congr_fun h m
    have hmem := Submodule.mem_map_of_mem (f := g₁ - g₂) hx
    rw [Submodule.map_smul''] at hmem
    have e : (g₁ - g₂) (x - ι _ m) = g₁ x - g₂ x := by
      rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, hm', sub_self, sub_zero]
    rw [← e]
    exact Submodule.smul_mono le_rfl le_top hmem
  refine key _ _ (TensorProduct.ext' fun x y => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf]
  have := 𝓗.isAdicComplete
  exact (AdicCompletion.ofLinearEquiv_symm_of 𝔥 (x * y)).symm

end TopologicalHopfAlgebra
