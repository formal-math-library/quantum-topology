/-
The multiplicity of a fibre of a map from a 3-manifold to a surface.
-/
import Canon.Topology.ThreeManifold.SeifertFibered

/-!
# Seifert fibrations near a fibre

## Main definition

* `Published3.Seifert.HasMultiplicityAt Ψ b n`: near the fibre over `b` the map `Ψ` is the
  projection of a fibred solid torus with a core of multiplicity `n`.
-/

namespace Published3.Seifert

/-- The map `Ψ` from a 3-manifold to a surface is, near the fibre over `b`, the **projection of a
fibred solid torus** with a core of **multiplicity `n`**, where `n > 0`.

This means that the part of the 3-manifold over some open neighbourhood `U` of `b` is an open solid
torus `ℂ × S¹`, on which `Ψ` is the map `(z, u) ↦ z ^ n u ^ (-k)` with `k` prime to `n`, for a
homeomorphism of `U` and `ℂ` that takes `b` to `0`.  The fibres in this solid torus are the core
`{0} × S¹` and circles that wind `k` times around the core while they run `n` times along it.  So a
meridian disc lies over `U` with `n` sheets, except at its centre.  The fibre over `b` is
exceptional if `n > 1` and regular if `n = 1`.

See more: thurston-gt3m-notes p.75
Convention: regular fibres are included; `k` is any integer prime to `n`, not only one between `1` and `n`; topological, for continuous or smooth maps alike. -/
def HasMultiplicityAt {M B : Type*} [TopologicalSpace M] [TopologicalSpace B] (Ψ : M → B) (b : B)
    (n : ℕ) : Prop :=
  0 < n ∧ ∃ U : Set B, IsOpen U ∧ ∃ hb : b ∈ U, ∃ k : ℤ, IsCoprime k (n : ℤ) ∧
    ∃ (φ : Ψ ⁻¹' U ≃ₜ ℂ × Circle) (ψ : U ≃ₜ ℂ), ψ ⟨b, hb⟩ = 0 ∧
      ∀ x : Ψ ⁻¹' U, ψ ⟨Ψ x, x.2⟩ = SeifertFibration.localModel k n (φ x)

end Published3.Seifert
