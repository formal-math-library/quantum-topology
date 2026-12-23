/-
The SO(3) theory at a root of unity of order r or 2r, by the universal construction on 3-manifolds.
-/
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# The theory `V_r` on 3-manifolds

Let `r ≥ 5` be prime and `A²` a primitive `r`-th root of unity, so that `A` has order `r` or `2r`.
The surgery formula of Blanchet, Habegger, Masbaum and Vogel gives an invariant `θ_r` of closed
3-manifolds at `A`, and their universal construction turns it into a vector space `V_r(S)` for every
surface `S`: the space spanned by the 3-manifolds with boundary `S`, divided by the combinations
that `θ_r` cannot tell from zero after gluing.  A mapping class acts by gluing its mapping cylinder.

The 3-manifolds, on both sides of a gluing, carry no framed links.  At order `2r` links are allowed
as well, as in `WRT.StateSpace`, and they give the same space
(`RefinedNotions.SO3Theory.exists_linearEquiv_withLinks`).  At order `r` a link would have a value only
up to its sign.

The action of mapping classes on these spaces is the `SO(3)` quantum representation
`WRT.IsSO3Representation` (`RefinedNotions.SO3Theory.exists_linearEquiv_isSO3Representation_iff`).

## Main definitions

* `RefinedNotions.SO3Theory.StateSpace r A S`: the vector space `V_r(S)` at `A`.
* `RefinedNotions.SO3Theory.IsTheoryRepresentation s r A ρ`: the homomorphism `ρ` is the action of the
  mapping class group by mapping cylinders.
-/

open scoped Manifold ContDiff
open BordismB WRT

noncomputable section

namespace RefinedNotions.SO3Theory

/-- The compact oriented 3-manifolds with boundary the extended surface `S` and with a weight: the
extended bordisms to `S` from extended surfaces without points. -/
def Filling (S : ExtendedSurface) : Type 1 :=
  Σ E : {E : ExtendedSurface // IsEmpty E.surface.carrier}, ExtendedBordismB E.1 S

/-- The formal combinations `∑ a_k M_k` of 3-manifolds with boundary `S` that the invariant `θ_r` at
`A` cannot tell from zero: `∑ a_k z_k = 0` whenever `N` is an extended bordism from `S` to a surface
without points and `z` assigns to every `M` a value of `θ_r` on a gluing of `M` and `N`. -/
def stateKernel (r : ℕ) (A : ℂˣ) (S : ExtendedSurface) : Submodule ℂ (Filling S →₀ ℂ) :=
  ⨅ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1)
    (z : {z : Filling S → ℂ // ∀ M, IsGluedValue r A M.2 ∅ N ∅ (z M)}),
    LinearMap.ker (Finsupp.linearCombination ℂ z.1)

/-- The vector space `V_r(S)` of the extended surface `S` at `A`, by the universal construction from
3-manifolds without links. -/
def StateSpace (r : ℕ) (A : ℂˣ) (S : ExtendedSurface) : Type 1 :=
  (Filling S →₀ ℂ) ⧸ stateKernel r A S
deriving AddCommGroup, Module ℂ

/-- The vector of `V_r(S)` at `A` given by a compact oriented 3-manifold `M` with boundary `S` and a
weight. -/
def StateSpace.mk (r : ℕ) (A : ℂˣ) {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) : StateSpace r A S :=
  Submodule.Quotient.mk (Finsupp.single (⟨⟨E, inferInstance⟩, M⟩ : Filling S) 1)

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- Let `r ≥ 5` be prime and `A²` a primitive `r`-th root of unity.  The homomorphism `ρ` from the
mapping class group of `F` to the linear automorphisms of the space of the Heegaard splitting `s`
modulo their centre is the **projective representation of the theory** `V_r` at `A`: an isomorphism
with `V_r(F)` carries the vector of the empty link to that of the closed first handlebody, and the
class `ρ [f]` of every orientation-preserving diffeomorphism `f` of `F` to the class of the operator
of the mapping cylinder of `f`.

See more: larsen-wang-density-so-3 p.4 -/
def IsTheoryRepresentation (s : HeegaardSplitting oF g) (r : ℕ) (A : ℂˣ)
    (ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) : Prop :=
  FurtherNotions.IsSplittingRepresentation s (fun _ => BHMVSpace.ofLink s ℂ A ∅)
    (fun M _ => StateSpace.mk r A M) ρ

end RefinedNotions.SO3Theory

end
