import Canon.RepresentationTheory.Soergel.Bimodule
import Mathlib.RingTheory.Support

namespace CoxeterMatrix.Realization

open Module TensorProduct

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

variable (N : Type*) [AddCommGroup N]
  [Module (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) N]

/-- For `n` in an `R`-bimodule `N`, the closed set `V(Ann(n)) ⊆ Spec(R ⊗ R)` is the support of the
cyclic sub-bimodule `(R ⊗ R) n`; hence `n ∈ Γ_A N` exactly when that support lies in `Gr(A)`.
Catalogue: rt-def-support-subbimodule-gamma-functors-gamma-x-etc. -/
theorem mem_supportSubmodule_iff_support_span_singleton (A : Set W) (n : N) :
    PrimeSpectrum.zeroLocus (Ideal.torsionOf (𝓡 ⊗[k] 𝓡) N n : Set (𝓡 ⊗[k] 𝓡)) =
        Module.support (𝓡 ⊗[k] 𝓡) ((𝓡 ⊗[k] 𝓡) ∙ n) ∧
      (n ∈ P.supportSubmodule cs N A ↔
        Module.support (𝓡 ⊗[k] 𝓡) ((𝓡 ⊗[k] 𝓡) ∙ n) ⊆ P.graphLocus cs A) := by
  have he : PrimeSpectrum.zeroLocus (Ideal.torsionOf (𝓡 ⊗[k] 𝓡) N n : Set (𝓡 ⊗[k] 𝓡)) =
      Module.support (𝓡 ⊗[k] 𝓡) ((𝓡 ⊗[k] 𝓡) ∙ n) := by
    rw [Module.support_eq_zeroLocus, ← Ideal.annihilator_span_singleton_eq_torsionOf]
  refine ⟨he, ?_⟩
  rw [← he]
  rfl

end CoxeterMatrix.Realization
