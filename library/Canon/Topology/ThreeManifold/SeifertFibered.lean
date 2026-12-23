import Mathlib.Analysis.Complex.Circle
import Mathlib.RingTheory.Coprime.Basic


open Set Topology Filter

universe u v

namespace SeifertFibration

noncomputable def localModel (p : ℤ) (q : ℕ) (x : ℂ × Circle) : ℂ :=
  x.1 ^ q * ((x.2 ^ (-p) : Circle) : ℂ)

end SeifertFibration

structure SeifertFibration (M : Type u) (B : Type v) [TopologicalSpace M] [TopologicalSpace B]
    [T2Space M] [T2Space B] where
  proj : C(M, B)
  surjective : Function.Surjective proj
  multiplicity : B → ℕ
  finite_singular : {b | multiplicity b ≠ 1}.Finite
  exists_localModel : ∀ b, ∃ U : Set B, IsOpen U ∧ ∃ hb : b ∈ U, ∃ k : ℤ,
    IsCoprime k (multiplicity b : ℤ) ∧ ∃ (φ : proj ⁻¹' U ≃ₜ ℂ × Circle) (ψ : U ≃ₜ ℂ),
      ψ ⟨b, hb⟩ = 0 ∧
      ∀ x : proj ⁻¹' U, ψ ⟨proj x, x.2⟩ = SeifertFibration.localModel k (multiplicity b) (φ x)
