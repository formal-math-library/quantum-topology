/-
The spaces of covariantly constant sections on labelled marked surfaces.
-/
import Canon.Bordism.ModularFunctor
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.TopologicalTheories.ConformalBlocks.Labels

/-!
# Section spaces of labelled marked surfaces

A labelled marked surface gives its labels as weights, and with them the space of covariantly
constant sections of the twisted vacua, with which the spaces of a modular functor are compared.

## Main definitions

* `FarTopology.ConformalBlocks.sectionSpace`: the flat sections of a labelled marked surface.
* `FarTopology.ConformalBlocks.SectionIdentification`: identifications of the spaces of a modular
  functor with them.
-/

noncomputable section

open BordismB

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The weights of the labels of a labelled marked surface. -/
def labelWeight (X : MarkedSurface.Labeled (LevelLabel hN K)) :
    X.toMarkedSurface.points → Weight N K :=
  fun p => (X.label p).weight

/-- The covariantly constant sections of the vacua of a labelled marked surface. -/
abbrev sectionSpace (X : MarkedSurface.Labeled (LevelLabel hN K)) :
    Submodule ℂ (FormFamily hN (labelWeight X)) :=
  flatSections hN (labelWeight X) X.toMarkedSurface.lagrangian

/-- A family of linear equivalences, one for each labelled marked surface, of the spaces of a
modular functor with the covariantly constant sections. -/
abbrev SectionIdentification (V : BordismB.ModularFunctor (LevelLabel hN K)) : Type _ :=
  ∀ X : MarkedSurface.Labeled (LevelLabel hN K), V.obj X ≃ₗ[ℂ] sectionSpace X

end FarTopology.ConformalBlocks

end
