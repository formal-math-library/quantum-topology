/-
The third cohomology index of states of planar quantum spin systems.
-/
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Published.QuantumLattice.PlanarAut
import Canon.Published.QuantumLattice.ProductState
import Mathlib.Analysis.Complex.Circle
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Ogata's index of planar quantum spin systems with a symmetry

A finite group `G` acts on the quantum spin system of the square lattice by the same unitaries at
every site. A state `ω` that comes from a pure product state by an automorphism of the class `QAut`,
and that is invariant under the symmetry restricted to the upper half plane up to automorphisms near
its boundary, has an index in `H³(G, U(1))`.

## Main definitions

* `Published.QuantumLattice.IsQAutState`: the states `ω₀ ∘ α` for a pure product state `ω₀` and an
  automorphism `α` of the class `QAut`.
* `Published.QuantumLattice.IsConeFactorization`: a family of automorphisms is the symmetry of the
  upper half plane, up to automorphisms of the two halves of a cone and inner automorphisms.
* `Published.QuantumLattice.IndexChoice`: the choices from which the index is computed.
* `Published.QuantumLattice.IsPlanarIndex`: the class in `H³(G, U(1))` that is the index.
-/

noncomputable section

namespace Published.QuantumLattice

open Quantum.Lattice groupCohomology

universe u

section State

variable {A : Type*} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}

/-- The state `ω` of a planar quantum spin system belongs to the class of the states `ω₀ ∘ α` that
are made from a pure product state `ω₀` by an automorphism `α` of the class `QAut`.

See more: ogata-h-3-g p.7
Convention: the source fixes the product state and notes that the class does not depend on it; here any pure product state is allowed. -/
def IsQAutState (hι : IsQuasiLocalAlgebra d ι) (ω : A →ₗ[ℂ] ℂ) : Prop :=
  ∃ ξ ω₀ α, IsPureProductState hι ξ ω₀ ∧ IsQAut hι α ∧ ∀ a, ω a = ω₀ (α a)

end State

variable {G : Type} [Group G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The automorphisms `ηL g` of the left half and `ηR g` of the right half of the cone `C_θ` compare
the automorphisms `β' g` with the symmetry `βU g` of the upper half plane, which acts by the unitary
`U g` at every site: up to an inner automorphism, `β' g` is `ηL g ⊗ ηR g` after `βU g`.

See more: ogata-h-3-g p.8
Convention: the group need not be finite. -/
structure IsConeFactorization (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) (θ : ℝ) (βU β' ηL ηR : G → A ≃⋆ₐ[ℂ] A) : Prop where
  /-- The automorphisms `βU g` act by `U g` at every site of the upper half plane. -/
  isOnSiteAction : hι.IsOnSiteAction U (halfPlane 1 true) βU
  /-- The first factor is an automorphism of the left half of the cone. -/
  left : ∀ g, hι.IsAutOn (planarCone θ ∩ halfPlane 0 false) (ηL g)
  /-- The second factor is an automorphism of the right half of the cone. -/
  right : ∀ g, hι.IsAutOn (planarCone θ ∩ halfPlane 0 true) (ηR g)
  /-- The product of the factors with `βU g` is `β' g` up to an inner automorphism. -/
  exists_eq : ∀ g, ∃ v : unitary A, β' g = Unitary.conjStarAlgAut ℂ A v * (ηL g * ηR g) * βU g

/-- The **choices from which the index of a state is computed**. Let `ω` be a state of a planar
quantum spin system on which the group `G` acts by the unitaries `U g` at every site. The choices
are a pure product state `ω₀`, with a GNS representation `π₀`; an automorphism `α` of the class
`QAut` with `ω = ω₀ ∘ α`; a cone `C_θ`; automorphisms `β' g` that keep `ω` and are, up to an inner
automorphism, `ηL g ⊗ ηR g` after the symmetry `βU g` of the upper half plane, for automorphisms
`ηL g` and `ηR g` of the two halves of the cone; a decomposition of `α` into automorphisms `αL`,
`αR` and `Θ` of the left half plane, of the right half plane and of the complement of the cone; and
unitaries `W g` and `u g h` that implement certain composites of these automorphisms in `π₀`.

See more: ogata-h-3-g p.9
See more: ogata-h-3-g p.12
Convention: the source fixes the product state, which the index does not see; its `1 ⊗ u_R(g, h)` on the tensor product of the GNS spaces of the two half planes are the `u g h`, unitaries of the GNS space of the plane implementing the same automorphisms; its `u_L(g, h)`, not used by the index, are left out. -/
structure IndexChoice {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (U : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (ω : A →ₗ[ℂ] ℂ) (π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) where
  /-- The symmetry of the upper half plane. -/
  βU : G → A ≃⋆ₐ[ℂ] A
  /-- The symmetry of the upper right quadrant. -/
  βRU : G → A ≃⋆ₐ[ℂ] A
  /-- It acts by `U g` at every site of the upper right quadrant. -/
  isOnSiteAction_βRU : hι.IsOnSiteAction U (halfPlane 0 true ∩ halfPlane 1 true) βRU
  /-- The reference state. -/
  ω₀ : A →ₗ[ℂ] ℂ
  /-- The reference state is a pure product state. -/
  isPureProductState : ∃ ξ, IsPureProductState hι ξ ω₀
  /-- The representation `π₀` is a GNS representation of the reference state. -/
  isGNSTriple : ∃ Ω₀, π₀.IsGNSTriple ω₀ Ω₀
  /-- The automorphism that makes `ω` from the reference state. -/
  α : A ≃⋆ₐ[ℂ] A
  /-- It belongs to the class `QAut`. -/
  isQAut : IsQAut hι α
  /-- It makes `ω` from the reference state. -/
  apply_α : ∀ a, ω a = ω₀ (α a)
  /-- The angle of the cone. -/
  θ : ℝ
  /-- The angle lies between `0` and `π / 2`. -/
  θ_mem : θ ∈ Set.Ioo 0 (Real.pi / 2)
  /-- The automorphisms that keep the state. -/
  β' : G → A ≃⋆ₐ[ℂ] A
  /-- They keep the state. -/
  apply_β' : ∀ g a, ω (β' g a) = ω a
  /-- The automorphisms of the left half of the cone. -/
  ηL : G → A ≃⋆ₐ[ℂ] A
  /-- The automorphisms of the right half of the cone. -/
  ηR : G → A ≃⋆ₐ[ℂ] A
  /-- They compare the automorphisms that keep the state with the symmetry. -/
  isConeFactorization : IsConeFactorization hι U θ βU β' ηL ηR
  /-- The factor of `α` on the left half plane. -/
  αL : A ≃⋆ₐ[ℂ] A
  /-- The factor of `α` on the right half plane. -/
  αR : A ≃⋆ₐ[ℂ] A
  /-- The factor of `α` on the complement of the cone. -/
  Θ : A ≃⋆ₐ[ℂ] A
  /-- They decompose `α`. -/
  isHalfPlaneDecomposition : IsHalfPlaneDecomposition hι θ α αL αR Θ
  /-- The unitaries that implement the symmetry of the upper half plane. -/
  W : G → unitary (H →L[ℂ] H)
  /-- They implement `ηL g ⊗ ηR g` after `βU g`, conjugated by `(αL ⊗ αR) ∘ Θ`. -/
  conj_W : ∀ g a, W g * π₀ a * star (W g : H →L[ℂ] H) =
    π₀ ((αL * αR * Θ * (ηL g * ηR g * βU g) * Θ⁻¹ * (αL * αR)⁻¹) a)
  /-- The unitaries that implement the defects of the right half plane. -/
  u : G → G → unitary (H →L[ℂ] H)
  /-- They implement the defects of the right half plane, conjugated by `αR`. -/
  conj_u : ∀ g h a, u g h * π₀ a * star (u g h : H →L[ℂ] H) =
    π₀ ((αR * (ηR g * βRU g * ηR h * (βRU g)⁻¹ * (ηR (g * h))⁻¹) * αR⁻¹) a)

/-- The class `x` in `H³(G, U(1))` is the **index** of the state `ω` of a planar quantum spin system
on which the group `G` acts by the unitaries `U g` at every site: for some choice of the data of
`IndexChoice`, it is the class of the 3-cocycle `c` with
`u g h * u (g * h) k = c g h k • (W g * u h k * (W g)* * u g (h * k))`.

See more: ogata-h-3-g p.11
See more: ogata-h-3-g p.13
Convention: `G` is any group in the lowest universe, a finite group in the source, and `U(1)` is written additively in cohomology and has the trivial action. -/
def IsPlanarIndex (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (U : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (ω : A →ₗ[ℂ] ℂ) (x : groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (D : IndexChoice hι U ω π₀) (c : G → G → G → Circle),
    (∀ g h k, (D.u g h * D.u (g * h) k : H →L[ℂ] H) =
      (c g h k : ℂ) • (D.W g * D.u h k * star (D.W g : H →L[ℂ] H) * D.u g (h * k))) ∧
    ∃ hc, groupCohomology.π (Rep.trivial ℤ G (Additive Circle)) 3
      (cocyclesMk (fun x : Fin 3 → G => Additive.ofMul (c (x 0) (x 1) (x 2))) hc) = x

end Published.QuantumLattice
