import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.AddStrand


namespace BraidGroup

noncomputable def writhe (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (TuraevBraid.exponentSum_relator n)

end BraidGroup

namespace EnhancedYangBaxterOperator

open TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

noncomputable def braidGroupRepresentation (S : EnhancedYangBaxterOperator K V) (n : ℕ) :
    BraidGroup n →* (⨂[K]^n V ≃ₗ[K] ⨂[K]^n V) :=
  QuantumGroup.braidGroupRepresentation S.R n (TuraevBraid.braidRelations S n)

noncomputable def braidInvariant (S : EnhancedYangBaxterOperator K V) (x : Σ n, BraidGroup n) :
    K :=
  ((S.a ^ (-Multiplicative.toAdd (BraidGroup.writhe x.1 x.2)) * S.b ^ (-(x.1 : ℤ)) : Kˣ) : K) *
    LinearMap.trace K (⨂[K]^x.1 V) ((S.braidGroupRepresentation x.1 x.2).toLinearMap ∘ₗ
      PiTensorProduct.map fun _ => S.μ.toLinearMap)
end EnhancedYangBaxterOperator
