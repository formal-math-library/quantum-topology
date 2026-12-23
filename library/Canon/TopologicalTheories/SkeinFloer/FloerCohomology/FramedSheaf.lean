/-
The framed perverse sheaf of a three-manifold and its hypercohomology.
-/
import Canon.ClassicalLanglands.Hypercohomology
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherNotions.SkeinFloer.FramedPair
import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# The framed perverse sheaf

For a closed connected three-manifold `Y` with a Heegaard splitting, the two framed Lagrangians
meet in a copy of the representation variety of `Y`.  Their perverse sheaf is the framed perverse
sheaf of `Y`, and its hypercohomology is the framed sheaf-theoretic `SL₂(ℂ)` Floer cohomology
`HP_#(Y)`.  The groups do not depend on the splitting, so a manifold has rank `N` in degree `i` when
one such sheaf exists and all of them have that rank.  The coefficients are `ℤ`, or any other
integral domain.

## Main definitions

* `FarTopology.SkeinFloer.IsFramedSheaf k T K`: the complex `K` is the framed perverse sheaf.
* `FarTopology.SkeinFloer.HasFramedFloerRank k Y i N`: the rank of `HP_#^i(Y)` over `k` is `N`.
-/

open FurtherTheory.LagrangianFloer Set
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

universe u

section Splitting

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}

/-- Standard generators of the group of the surface of a Heegaard splitting, at any base point. -/
def SurfaceGenerators (_h : Manifold3.IsHeegaardSplitting g U₀ U₁) : Type u :=
  Σ z : ↥(U₀ ∩ U₁), PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
    FundamentalGroup ↥(U₀ ∩ U₁) z

namespace SurfaceGenerators

variable {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (T : SurfaceGenerators h)

/-- The base point. -/
def basePoint : ↥(U₀ ∩ U₁) := T.1

/-- The standard generators, with their relation. -/
def generators : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) ≃*
    FundamentalGroup ↥(U₀ ∩ U₁) T.basePoint := T.2

/-- The representation variety of `Y`, as the space of the tuples of matrices at the generators
which come from representations of the groups of both handlebodies. -/
abbrev intersection : TopCat.{0} :=
  TopCat.of ↥(factoringTuples ((inclusionMap inter_subset_left _).comp T.generators.toMonoidHom) ∩
    factoringTuples ((inclusionMap inter_subset_right _).comp T.generators.toMonoidHom))

/-- The framed Lagrangian of one of the two handlebodies, `U`. -/
def lagrangian (U : Set Y) (hU : U₀ ∩ U₁ ⊆ U) : Set (TwistedCharacterVariety (g + 1)) :=
  framedLagrangian hU T.basePoint T.generators

end SurfaceGenerators

/-- The twisted representation `ρ` of the group of `Σ# ∖ {w}`, where `Σ# = Σ # T²`, extends the tuple
`x`: it has these matrices at the generators of the group of `Σ`, and the anticommuting matrices
`!![i, 0; 0, -i]` and `!![0, 1; -1, 0]` at the two generators of the torus. -/
def IsExtension (ρ : TwistedRep (.refl (FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)))))
    (x : SurfaceTuple g) : Prop :=
  (∀ s, (ρ.1 (.of (s.map Fin.castSucc Fin.castSucc))).1 = matrixAt x s) ∧
  (ρ.1 (.of (.inl (Fin.last g)))).1 = !![Complex.I, 0; 0, -Complex.I] ∧
  (ρ.1 (.of (.inr (Fin.last g)))).1 = !![0, 1; -1, 0]

/-- The complex `K` is the framed perverse sheaf `P_#(Y)` of Abouzaid and Manolescu: Bussi's
perverse sheaf of the framed Lagrangians `L₀` and `L₁` of the handlebodies `U₀` and `U₁` of a
Heegaard splitting, with spin structures.  They meet in the representation variety of `Y`, where a
tuple of matrices stands for the class of the twisted representation which extends it.

See more: abouzaid-manolescu-sheaf-theoretic-model p.31
See more: abouzaid-manolescu-sheaf-theoretic-model p.17
See more: abouzaid-manolescu-sheaf-theoretic-model p.5 -/
def IsFramedSheaf (k : Type) [CommRing k] {h : Manifold3.IsHeegaardSplitting g U₀ U₁}
    (T : SurfaceGenerators h)
    (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))) : Prop :=
  ∃ (L₀ L₁ : SpinLagrangian (FurtherNotions.isHolomorphicSymplecticForm_form g))
    (j : T.intersection → TwistedCharacterVariety (g + 1)) (hj : IsIntersection ⟨L₀, L₁⟩ j),
    L₀.carrier = T.lagrangian U₀ inter_subset_left ∧
    L₁.carrier = T.lagrangian U₁ inter_subset_right ∧
    (∀ x, ∃ ρ, IsExtension ρ x.1 ∧ j x = TwistedCharacterVariety.mk ρ) ∧
    FurtherTheory.LagrangianFloer.IsPerverseSheafOfPair k hj K

end Splitting

/-- The framed sheaf-theoretic `SL₂(ℂ)` Floer cohomology `HP_#^i(Y)` of Abouzaid and Manolescu,
with coefficients in `k`, has finite rank `N`: some Heegaard splitting of `Y` has framed Lagrangians
with a perverse sheaf, and for all of them the `i`-th hypercohomology of this sheaf has rank `N`.
It is an abelian group for `k = ℤ`, and a vector space of dimension `N` for a field `k`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.31
See more: abouzaid-manolescu-sheaf-theoretic-model p.5
See more: abouzaid-manolescu-sheaf-theoretic-model p.40
Convention: the coefficients are `ℤ` or any other integral domain, of the lowest universe; the rank is asked of every splitting, marking and sheaf, with one existing; `Y` carries no orientation, as `HP_#(Y) ≅ HP_#(-Y)` (§8), so both orders of a splitting occur; splittings are topological. -/
def HasFramedFloerRank (k : Type) [CommRing k] [IsDomain k] (Y : Type u) [TopologicalSpace Y]
    [T2Space Y] (i : ℤ) (N : ℕ) : Prop :=
  (∃ (g : ℕ) (U₀ U₁ : Set Y) (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (T : SurfaceGenerators h)
    (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))), IsFramedSheaf k T K) ∧
  ∀ (g : ℕ) (U₀ U₁ : Set Y) (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (T : SurfaceGenerators h)
    (K : CochainComplex.Plus (T.intersection.Sheaf (ModuleCat.{0} k))), IsFramedSheaf k T K →
      Module.rank k ((ClassicalLanglands.hypercohomology k T.intersection i).obj K) = (N : Cardinal)

end FarTopology.SkeinFloer

end
