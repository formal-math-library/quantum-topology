import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space
import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section

open scoped TensorProduct

namespace HomologyCobordism

variable (Λ : Type*) [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ)

/-- `A_1(Σ)` for `Σ` not closed: `∧³H ⊕ ∧²H₂ ⊕ H₂ ⊕ ℤ/2`, where `H = Λ = H₁(Σ; ℤ)` and
`H₂ = ℤ/2 ⊗ H ≅ H₁(Σ; ℤ/2)`. `∧²H₂` is taken over `ℤ/2`.
See more: habiro-claspers, §8.5, p. 78, prose.
Catalogue: qt-def-a1-for-not-closed. -/
abbrev DegreeOneGraphGroup : Type _ :=
  ⋀[ℤ]^3 Λ × ⋀[ZMod 2]^2 (ZMod 2 ⊗[ℤ] Λ) × (ZMod 2 ⊗[ℤ] Λ) × ZMod 2

/-- `ω ∧ H ⊆ ∧³H`: the span of the elements `Σᵢ xᵢ ∧ yᵢ ∧ h`, for `h ∈ Λ` and `(x, y)` a
symplectic basis of `(Λ, ω)`, meaning `ω(xᵢ, xⱼ) = ω(yᵢ, yⱼ) = 0` and `ω(xᵢ, yⱼ) = δᵢⱼ`. For
alternating `ω` (`ω v v = 0`), as the intersection form is, the element `ω = Σᵢ xᵢ ∧ yᵢ` does not
depend on the basis.
See more: habiro-claspers, §8.5, p. 78, prose.
Catalogue: qt-def-a1-for-closed. -/
def symplecticWedgeSpan : Submodule ℤ (⋀[ℤ]^3 Λ) :=
  Submodule.span ℤ {z | ∃ (g : ℕ) (x y : Fin g → Λ) (h : Λ),
    LinearIndependent ℤ (Sum.elim x y) ∧ Submodule.span ℤ (Set.range (Sum.elim x y)) = ⊤ ∧
    (∀ i j, ω (x i) (x j) = 0 ∧ ω (y i) (y j) = 0 ∧ ω (x i) (y j) = if i = j then 1 else 0) ∧
    z = ∑ i, exteriorPower.ιMulti ℤ 3 ![x i, y i, h]}

/-- `(ω₂) ⊆ ∧²H₂`: the span of `ω₂ = Σᵢ (1 ⊗ xᵢ) ∧ (1 ⊗ yᵢ)`, the reduction mod 2 of
`ω = Σᵢ xᵢ ∧ yᵢ`, taken over the symplectic bases `(x, y)` of `(Λ, ω)`.
See more: habiro-claspers, §8.5, p. 78, prose.
Catalogue: qt-def-a1-for-closed. -/
def symplecticModTwoSpan : Submodule (ZMod 2) (⋀[ZMod 2]^2 (ZMod 2 ⊗[ℤ] Λ)) :=
  Submodule.span (ZMod 2) {z | ∃ (g : ℕ) (x y : Fin g → Λ),
    LinearIndependent ℤ (Sum.elim x y) ∧ Submodule.span ℤ (Set.range (Sum.elim x y)) = ⊤ ∧
    (∀ i j, ω (x i) (x j) = 0 ∧ ω (y i) (y j) = 0 ∧ ω (x i) (y j) = if i = j then 1 else 0) ∧
    z = ∑ i, exteriorPower.ιMulti (ZMod 2) 2 ![(1 : ZMod 2) ⊗ₜ[ℤ] x i, (1 : ZMod 2) ⊗ₜ[ℤ] y i]}

/-- `A_1(Σ)` for `Σ` closed of genus `g`: `(∧³H)/(ω ∧ H) ⊕ (∧²H₂)/(ω₂) ⊕ H₂ ⊕ ℤ/2`, where
`H = Λ = H₁(Σ; ℤ)`, `H₂ = ℤ/2 ⊗ H` and `ω ∈ ∧²H` is the symplectic class of the intersection form.
See more: habiro-claspers, §8.5, p. 78, prose.
Catalogue: qt-def-a1-for-closed. -/
abbrev ClosedDegreeOneGraphGroup : Type _ :=
  (⋀[ℤ]^3 Λ ⧸ symplecticWedgeSpan Λ ω) ×
    (⋀[ZMod 2]^2 (ZMod 2 ⊗[ℤ] Λ) ⧸ symplecticModTwoSpan Λ ω) × (ZMod 2 ⊗[ℤ] Λ) × ZMod 2

end HomologyCobordism
