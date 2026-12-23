import Canon.Quantum.Lattice.PlanarPath
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Automorphisms of planar quantum spin systems that factor along cones

On the square lattice `ℤ²`, the double cone `C_θ` around the first axis cuts the plane into pieces.
An automorphism of the quasi-local algebra that comes from a finite-depth circuit or from a path
of gapped interactions is, up to an inner automorphism, a product of automorphisms of the algebras
of such pieces, whatever the angles are. Ogata's index of symmetry protected phases is built from
classes of automorphisms that are defined by such factorisations.

Automorphisms are multiplied by composition, and `Unitary.conjStarAlgAut ℂ A v` is the inner
automorphism `a ↦ v * a * v⁻¹`.

## Main definitions

* `Published.QuantumLattice.IsHalfPlaneDecomposition`: the factorisation of an automorphism into
  automorphisms of the left and of the right half plane and one that is supported off a cone.
* `Published.QuantumLattice.IsQAut`: the automorphisms with such a factorisation for every cone.
* `Published.QuantumLattice.IsHAut`: the automorphisms that factor, for every cone, into
  automorphisms of the left and of the right half of the cone.
* `Published.QuantumLattice.IsConeDecomposition`: the factorisation into two layers of
  automorphisms of pieces between cones.
* `Published.QuantumLattice.IsSQAut`, `Published.QuantumLattice.IsGSQAut`: the automorphisms with
  such a factorisation for all angles, and those where the factors commute with a symmetry.
* `Published.QuantumLattice.IsGUQAut`: the products of automorphisms of the last and of the third
  class.
-/

namespace Published.QuantumLattice

open Quantum.Lattice

variable {A : Type*} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}

/-- The half planes of the square lattice: the sites whose `i`-th coordinate is at least `0`, if
`s` is `true`, or negative, if `s` is `false`. So `halfPlane 0 false`, `halfPlane 0 true`,
`halfPlane 1 false` and `halfPlane 1 true` are the left, right, lower and upper half planes. -/
def halfPlane (i : Fin 2) (s : Bool) : Set (Fin 2 → ℤ) :=
  {p | s = true ↔ 0 ≤ p i}

/-- The automorphism `e` is the tensor product of automorphisms of the algebras of the two halves
of the region `Γ`: the left and the right half for `i = 0`, the lower and the upper one for
`i = 1`. -/
def IsHalvesAut (hι : IsQuasiLocalAlgebra d ι) (i : Fin 2) (Γ : Set (Fin 2 → ℤ))
    (e : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∃ f : Bool → A ≃⋆ₐ[ℂ] A, (∀ s, hι.IsAutOn (Γ ∩ halfPlane i s) (f s)) ∧ e = f false * f true

/-- The automorphism `e` is the tensor product of automorphisms of the algebras of the four
quarters of the region `Γ`, its intersections with the quadrants of the plane. -/
def IsQuartersAut (hι : IsQuasiLocalAlgebra d ι) (Γ : Set (Fin 2 → ℤ)) (e : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∃ f : Bool → Bool → A ≃⋆ₐ[ℂ] A,
    (∀ s t, hι.IsAutOn (Γ ∩ halfPlane 0 s ∩ halfPlane 1 t) (f s t)) ∧
    e = f false false * f false true * (f true false * f true true)

/-- The automorphisms `αL` of the left half plane, `αR` of the right half plane and `Θ` of the
complement of the cone `C_θ` decompose the automorphism `α`: up to an inner automorphism, `α` is
`αL ⊗ αR` after `Θ`.

See more: ogata-h-3-g p.6 -/
structure IsHalfPlaneDecomposition (hι : IsQuasiLocalAlgebra d ι) (θ : ℝ)
    (α αL αR Θ : A ≃⋆ₐ[ℂ] A) : Prop where
  /-- The first factor is an automorphism of the left half plane. -/
  left : hι.IsAutOn (halfPlane 0 false) αL
  /-- The second factor is an automorphism of the right half plane. -/
  right : hι.IsAutOn (halfPlane 0 true) αR
  /-- The third factor is an automorphism of the complement of the cone. -/
  outside : hι.IsAutOn (planarCone θ)ᶜ Θ
  /-- The product of the factors is `α` up to an inner automorphism. -/
  exists_eq : ∃ v : unitary A, α = Unitary.conjStarAlgAut ℂ A v * (αL * αR) * Θ

/-- The class `QAut` of automorphisms of a planar quantum spin system: those that have, for every
angle `θ` between `0` and `π/2`, a decomposition into automorphisms of the left half plane, of the
right half plane and of the complement of the cone `C_θ`.

See more: ogata-h-3-g p.6 -/
def IsQAut (hι : IsQuasiLocalAlgebra d ι) (α : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), ∃ αL αR Θ : A ≃⋆ₐ[ℂ] A,
    IsHalfPlaneDecomposition hι θ α αL αR Θ

/-- The class `HAut` of automorphisms of a planar quantum spin system: those that are, for every
angle `θ` between `0` and `π/2`, up to an inner automorphism the tensor product of an automorphism
of the left half of the cone `C_θ` and one of its right half.

See more: ogata-h-3-g p.7 -/
def IsHAut (hι : IsQuasiLocalAlgebra d ι) (α : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∀ θ ∈ Set.Ioo 0 (Real.pi / 2), ∃ (v : unitary A) (αL αR : A ≃⋆ₐ[ℂ] A),
    hι.IsAutOn (planarCone θ ∩ halfPlane 0 false) αL ∧
    hι.IsAutOn (planarCone θ ∩ halfPlane 0 true) αR ∧
    α = Unitary.conjStarAlgAut ℂ A v * (αL * αR)

/-- The automorphisms `τ` and `σ` decompose the automorphism `α` along the cones of nine angles
`θ 0 < θ 1 < ⋯ < θ 8`. Up to an inner automorphism, `α` is the product of two layers. The factors
`τ 0, …, τ 3` of the outer layer belong to the cone of `θ 1`, to the regions between the cones of
`θ 1`, `θ 4` and `θ 7`, and to the complement of the last cone. The factors `σ 0`, `σ 1`, `σ 2` of
the inner layer belong to the regions between the cones of `θ 0` and `θ 2`, of `θ 3` and `θ 5`, and
of `θ 6` and `θ 8`. Each factor is a tensor product of automorphisms of the four quarters of its
region; for the first cone these are its two halves, left and right, and for the complement of the
last cone its lower and its upper half.

See more: ogata-h-3-g p.6
Convention: the angles θ_{0.8}, θ₁, θ_{1.2}, θ_{1.8}, θ₂, θ_{2.2}, θ_{2.8}, θ₃, θ_{3.2} of the source are `θ 0, …, θ 8`; the angle θ₀ that the source prints once for the region of its first factor is read as θ₁. -/
structure IsConeDecomposition (hι : IsQuasiLocalAlgebra d ι) (θ : Fin 9 → ℝ) (α : A ≃⋆ₐ[ℂ] A)
    (τ : Fin 4 → A ≃⋆ₐ[ℂ] A) (σ : Fin 3 → A ≃⋆ₐ[ℂ] A) : Prop where
  /-- The factor of the first cone. -/
  tau_zero : IsHalvesAut hι 0 (planarCone (θ 1)) (τ 0)
  /-- The factor between the first and the second cone. -/
  tau_one : IsQuartersAut hι (planarCone (θ 4) \ planarCone (θ 1)) (τ 1)
  /-- The factor between the second and the third cone. -/
  tau_two : IsQuartersAut hι (planarCone (θ 7) \ planarCone (θ 4)) (τ 2)
  /-- The factor of the complement of the third cone. -/
  tau_three : IsHalvesAut hι 1 (planarCone (θ 7))ᶜ (τ 3)
  /-- The factor around the boundary of the first cone. -/
  sigma_zero : IsQuartersAut hι (planarCone (θ 2) \ planarCone (θ 0)) (σ 0)
  /-- The factor around the boundary of the second cone. -/
  sigma_one : IsQuartersAut hι (planarCone (θ 5) \ planarCone (θ 3)) (σ 1)
  /-- The factor around the boundary of the third cone. -/
  sigma_two : IsQuartersAut hι (planarCone (θ 8) \ planarCone (θ 6)) (σ 2)
  /-- The product of the two layers is `α` up to an inner automorphism. -/
  exists_eq : ∃ v : unitary A,
    α = Unitary.conjStarAlgAut ℂ A v * (τ 0 * τ 1 * τ 2 * τ 3) * (σ 0 * σ 1 * σ 2)

/-- The class `SQAut` of automorphisms of a planar quantum spin system: those that decompose into
two layers of automorphisms along the cones of any nine angles `0 < θ 0 < θ 1 < ⋯ < θ 8 < π/2`.

See more: ogata-h-3-g p.7 -/
def IsSQAut (hι : IsQuasiLocalAlgebra d ι) (α : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∀ θ : Fin 9 → ℝ, StrictMono θ → 0 < θ 0 → θ 8 < Real.pi / 2 →
    ∃ τ σ, IsConeDecomposition hι θ α τ σ

section symmetry

variable {G : Type*} [Group G] {n : ℕ}
  {κ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The class `GSQAut` of automorphisms of a planar quantum spin system with an on-site symmetry,
given by a unitary representation `U` of a group on the `n` levels of a site: those that decompose,
along the cones of any nine angles `0 < θ 0 < θ 1 < ⋯ < θ 8 < π/2`, into two layers of automorphisms
all of which commute with the action `β` of the group on the sites of the upper half plane.

See more: ogata-h-3-g p.7
Convention: the group need not be finite; there is exactly one on-site action `β`. -/
def IsGSQAut (hκ : IsQuasiLocalAlgebra (fun _ => n) κ) (U : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (α : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∃ β : G → A ≃⋆ₐ[ℂ] A, hκ.IsOnSiteAction U (halfPlane 1 true) β ∧
    ∀ θ : Fin 9 → ℝ, StrictMono θ → 0 < θ 0 → θ 8 < Real.pi / 2 →
      ∃ τ σ, IsConeDecomposition hκ θ α τ σ ∧
        ∀ g, (∀ i, Commute (τ i) (β g)) ∧ ∀ i, Commute (σ i) (β g)

/-- The class `GUQAut` of automorphisms of a planar quantum spin system with an on-site symmetry
`U`: the composites `γC * γH` of an automorphism `γC` of the class `GSQAut` with an automorphism
`γH` of the class `HAut`.

See more: ogata-h-3-g p.7
Convention: the group need not be finite. -/
def IsGUQAut (hκ : IsQuasiLocalAlgebra (fun _ => n) κ) (U : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (γ : A ≃⋆ₐ[ℂ] A) : Prop :=
  ∃ γC γH : A ≃⋆ₐ[ℂ] A, IsGSQAut hκ U γC ∧ IsHAut hκ γH ∧ γ = γC * γH

end symmetry

end Published.QuantumLattice
