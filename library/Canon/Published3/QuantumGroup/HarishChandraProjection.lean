/-
The Harish-Chandra projection of the h-adic quantum group.
-/
import Canon.QuantumGroup.TriangularPieces
import Canon.QuantumGroup.UhHopf

/-!
# The Harish-Chandra projection

The `h`-adic quantum group `U_h(𝔤)` is topologically the tensor product of its pieces `U⁻_h`,
`U⁰_h` and `U⁺_h`, and the counit on the outer pieces gives a projection to the Cartan piece.

## Main definition

* `Published3.QuantumGroup.harishChandraProjection k C t`: the projection `p₀ : U_h(𝔤) → U⁰_h`.
-/

namespace Published3.QuantumGroup

open PowerSeries _root_.QuantumGroup

open Classical in
/-- The **Harish-Chandra projection** `p₀ : U_h(𝔤) → U⁰_h` along the triangular decomposition: the
`k⟦h⟧`-linear map with `p₀(y u x) = ε(y) ε(x) u` for `y` in `U⁻_h`, `u` in the Cartan piece `U⁰_h`
and `x` in `U⁺_h`, where `ε` is the counit.

See more: habiro-le-unified-simple-lie p.100
Convention: any Cartan datum `C`, `ℚ`-algebra `k` and series `t` are allowed, and the value is the zero map if not exactly one linear map has this property; the source has `k = ℂ`, `t = 1/2` and a simple Lie algebra. -/
noncomputable def harishChandraProjection {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k]
    (C : CartanDatum I) (t : k⟦X⟧) : UhB k C t →ₗ[k⟦X⟧] triangularPieces.hadic k C t .zero :=
  if h : ∃! p : UhB k C t →ₗ[k⟦X⟧] triangularPieces.hadic k C t .zero,
      ∀ y ∈ triangularPieces.hadic k C t .neg, ∀ u : triangularPieces.hadic k C t .zero,
        ∀ x ∈ triangularPieces.hadic k C t .pos,
          p (y * u * x) = (UhB.counit k C t y * UhB.counit k C t x) • u
  then h.choose else 0

end Published3.QuantumGroup
