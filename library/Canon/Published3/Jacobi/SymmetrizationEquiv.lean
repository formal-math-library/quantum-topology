/-
The symmetrization isomorphism of Jacobi diagrams, on diagrams and on series of diagrams.
-/
import Canon.Lemmas.Links3.Jacobi.SymmetrizationEquiv

/-!
# The symmetrization isomorphism

The symmetrization map `χ` glues the free legs of some colours to strands, one strand for each of
these colours, in all possible orders, and takes the average. It is an isomorphism from the space
of the diagrams with free legs of these colours onto the space of the diagrams with strands in their
place, the diagrammatic form of the Poincaré–Birkhoff–Witt theorem; its inverse is written `σ`.
Applied to every term, it identifies the series of diagrams of the two kinds.

## Main definitions

* `Published3.symmetrizationEquiv`: the isomorphism `χ` between the spaces of diagrams.
* `Published3.seriesSymmetrization`: the isomorphism `χ` between the spaces of series of diagrams.
-/

noncomputable section

namespace Published3

open Jacobi

/-- The **symmetrization isomorphism** `χ`, from the Jacobi diagrams in which the legs of the
colours of the list `l` are free to the Jacobi diagrams in which they lie on oriented intervals, one
for each of these colours. It sends a diagram to the average of the diagrams obtained by placing
the legs of each colour of the list on the interval of that colour, in all possible orders; the
other components of the skeleton and the other colours are kept. This is the linear map
`Jacobi.symmetrization`, which is a bijection, and the inverse isomorphism is the map `σ` of the
sources. For the list of all of `m` colours, and no other component, it is the isomorphism from the
diagrams with legs of `m` colours onto the diagrams on `m` strands.

See more: moffatt-aarhus-integral-mu p.7
See more: bar-natan-le-thurston-wheels p.9
See more: cdm-vassiliev-book p.157
Convention: the ground field has characteristic zero; no site carries link relations (`hno`), since the spaces of the sources have none; the sources also allow components without legs, and here every component of a diagram has a leg, as in `Jacobi.TangleSpace`. -/
def symmetrizationEquiv (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (l : List S)
    (κ κ' : S → SiteKind) (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    TangleSpace k κ ≃ₗ[k] TangleSpace k κ' :=
  LinearEquiv.ofBijective (symmetrization k l κ κ' hl h hκ)
    (symmetrization_bijective hl h hκ hno)

/-- The symmetrization isomorphism `χ` on the **series of Jacobi diagrams**. The spaces of diagrams
are completed by the degree, half the number of vertices: an element is a formal sum
`a₀ + a₁ + a₂ + ⋯` in which `a_d` is a combination of diagrams of degree `d`. The isomorphism
`Published3.symmetrizationEquiv` keeps the degree and is applied to every term, and so is its
inverse.

See more: bar-natan-le-thurston-wheels p.9
See more: bar-natan-le-thurston-wheels p.8
Convention: the ground field has characteristic zero; no site carries link relations (`hno`), since the spaces of the source have none; the source also allows components without legs, and here every component of a diagram has a leg, as in `Jacobi.TangleSpace`. -/
def seriesSymmetrization (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (l : List S)
    (κ κ' : S → SiteKind) (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    GradedCompletion.space (TangleSpace.degreePart k κ) ≃ₗ[k]
      GradedCompletion.space (TangleSpace.degreePart k κ') :=
  LinearEquiv.ofSubmodules
    (LinearEquiv.piCongrRight fun _ => symmetrizationEquiv k l κ κ' hl h hκ hno) _ _
    (map_space_piCongrRight _ (map_degreePart_symmetrization hl h hκ hno))

end Published3

end
