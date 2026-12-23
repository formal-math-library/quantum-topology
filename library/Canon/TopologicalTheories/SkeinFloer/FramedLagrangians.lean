/-
The two Lagrangians of a Heegaard splitting in the twisted character variety of the stabilised
surface.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.FramedLaws
import Canon.Manifold3.Heegaard

/-!
# The framed Lagrangians of a Heegaard splitting

A Heegaard splitting `Y = U₀ ∪ U₁` with a base point on the surface `Σ` gives two complex
Lagrangians in the twisted character variety of `Σ # T²`: the classes of the representations of
`π₁` of the two handlebodies, identified with `Hom(π₁(Uᵢ), SL₂(ℂ))`.  Free bases of these groups
give their invariant volume forms, and so their spin structures.

## Main definitions

* `FarTopology.SkeinFloer.SplittingMarking.framedPair`: the pair of Lagrangians.
-/

open Set
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

universe u

variable {Y : Type u} [TopologicalSpace Y] {g : ℕ}

/-- The pair of complex Lagrangians of a marked splitting in the twisted character variety of the
stabilised surface, near `R(Σ)`: the tuples whose representation of the surface group factors
through the first, and through the second, handlebody.  The spin structure of each is given by
the invariant volume form of `Hom(π₁(Uᵢ), SL₂(ℂ)) ≅ SL₂(ℂ)^g`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.17
See more: abouzaid-manolescu-sheaf-theoretic-model p.31
Convention: the twisted character variety is replaced by its chart `twistedNeighbourhood g` around the image of `R(Σ)`, holding both Lagrangians; tuples are completed by a last pair depending on the product `C` of commutators, the fixed one at `C = 1`; spin structures are roots of the invariant volume forms. -/
def SplittingMarking.framedPair {U₀ U₁ : Set Y} (μ : SplittingMarking g U₀ U₁) :
    PairData (SurfaceTuple g) where
  halfDim := g * 3
  ambient := twistedNeighbourhood g
  fst := factoringTuples ((inclusionMap inter_subset_left μ.base).comp μ.surfaceGroup.toMonoidHom)
  snd :=
    factoringTuples ((inclusionMap inter_subset_right μ.base).comp μ.surfaceGroup.toMonoidHom)
  fst_subset := (factoringTuples_isLagrangianAt _ μ.fst_basis).1
  snd_subset := (factoringTuples_isLagrangianAt _ μ.snd_basis).1
  isSymplecticAt _ hx := isSymplecticAt_twistedNeighbourhood hx
  fst_isLagrangianAt := (factoringTuples_isLagrangianAt _ μ.fst_basis).2
  snd_isLagrangianAt := (factoringTuples_isLagrangianAt _ μ.snd_basis).2
  form := twistedSurfaceForm stabilise
  form_isAlt := twistedSurfaceForm_isAlt stabilise
  fstVolume := wordVolume μ.fstWord
  sndVolume := wordVolume μ.sndWord
  fstVolume_continuousOn := (continuous_wordVolume μ.fstWord).continuousOn
  sndVolume_continuousOn := (continuous_wordVolume μ.sndWord).continuousOn

end FarTopology.SkeinFloer

end
