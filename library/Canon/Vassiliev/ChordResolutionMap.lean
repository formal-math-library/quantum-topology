/-
The canonical map from chord diagrams onto the graded pieces of the Vassiliev filtration of
knots.
-/
import Canon.Knot.VassilievFiltration
import Canon.Vassiliev.Symbol
import Canon.ChordDiagram.DiagramClass
import Canon.Lemmas.Vassiliev.GradedSymbol
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The canonical map onto the graded pieces of the Vassiliev filtration

Let `R` be a commutative ring and `F_d` the `d`-th term of the Vassiliev filtration of the free
`R`-module on the isotopy classes of knots in `ℝ³`: the submodule spanned by the singular knots
with `d` double points, each read as the alternating sum of its resolutions, positive crossing
minus negative crossing.  A singular knot with `d` double points has a chord diagram with `d`
chords.  The canonical map sends the class of a chord diagram of order `d`, in the space of
unframed chord diagrams of order `d`, to the class modulo `F_{d+1}` of a singular knot with
that chord diagram.

## Main definitions

* `Vassiliev.GradedPiece R d`: the quotient `F_d / F_{d+1}`, with its quotient map
  `Vassiliev.GradedPiece.mk R d`.
* `Vassiliev.chordResolutionMap R d`: the canonical map from the unframed chord diagrams of
  order `d` to `F_d / F_{d+1}`.
-/

open scoped Manifold

noncomputable section

namespace Vassiliev

open Knot ChordDiagram

set_option maxSynthPendingDepth 2 in
/-- The graded piece `F_d / F_{d+1}` of the Vassiliev filtration of knots in `ℝ³` over the
commutative ring `R`: the quotient of the term `F_d` of the filtration
(`Knot.vassilievFiltration`, for links with one component in `ℝ³`) by the submodule of its
elements that lie in the term `F_{d+1}`. -/
def GradedPiece (R : Type*) [CommRing R] (d : ℕ) : Type _ :=
  ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d) ⧸
    (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
      (d + 1)).submoduleOf
      (vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
deriving AddCommGroup, Module R

/-- The quotient map from the term `F_d` of the Vassiliev filtration of knots in `ℝ³` onto the
graded piece `F_d / F_{d+1}`: it sends an element of `F_d` to its class modulo `F_{d+1}`. -/
def GradedPiece.mk (R : Type*) [CommRing R] (d : ℕ) :
    ↥(vassilievFiltration R 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 d)
      →ₗ[R] GradedPiece R d :=
  Submodule.mkQ _

/-- The class in `F_d / F_{d+1}` of a singular knot with `d` double points and chord diagram
`D`.  The singular knot is read as the element of `F_d` in which every double point is replaced
by its positive resolution minus its negative one: the alternating sum of the basis elements
`[T ε]` of the knots of a positive complete resolution `T` of it
(`Knot.MarkedSingularLink.IsPositiveResolution`), with the sign `(-1) ^ m` for a sequence `ε` with
`m` entries false.  Every chord diagram with `d` chords is the chord diagram of a singular knot; one
such knot and one positive resolution of it are taken, and the class does not depend on them. -/
def resolutionClass (R : Type*) [CommRing R] (d : ℕ) (D : {D : OnCircles 1 // D.order = d}) :
    GradedPiece R d :=
  GradedPiece.mk R d
    ⟨∑ ε : Fin d → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
        Finsupp.single
          (Quot.mk _ (Classical.choose (exists_isPositiveResolution_chordDiagram_eq D) ε))
          (1 : R),
      sum_single_mem_vassilievFiltration_of_exists R
        (Classical.choose_spec (exists_isPositiveResolution_chordDiagram_eq D))⟩

/-- The canonical map `φ_d` from the space of unframed chord diagrams of order `d` on a circle
onto the graded piece `F_d / F_{d+1}` of the Vassiliev filtration of knots in `ℝ³`, over the
commutative ring `R`: the linear map that sends the class of a chord diagram `D` with `d` chords
to the class modulo `F_{d+1}` of a singular knot with `d` double points whose chord diagram is
`D` (`Vassiliev.resolutionClass`).  It is the map induced on the quotient of the free module on
the chord diagrams by the four-term and the one-term relations; that the classes of the singular
knots satisfy these relations, so that the map is well defined, is the proof that the
definition carries.  The map is surjective.  In `ℝ³`, as in the 3-sphere of the source, the
positive and the negative resolution of a double point are told apart.

See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.27
See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.27
Convention: the source's `A(S¹; R)(d) / FI` is taken as the chord diagrams with `d` chords modulo the four-term and the one-term relations (chord diagrams span the Jacobi diagrams, STU gives 4T, FI is 1T); knots are parametrised, so oriented, smooth knots in `ℝ³` up to isotopy, with the knot types of `S³`. -/
def chordResolutionMap (R : Type*) [CommRing R] (d : ℕ) :
    ReducedSpace.degree R 1 d →ₗ[R] GradedPiece R d :=
  linearSymbol (resolutionClass R d) (fourTerm_sup_oneTerm_le_ker_of_forall_exists R d _
    fun D => ⟨_, Classical.choose_spec (exists_isPositiveResolution_chordDiagram_eq D), _, rfl,
      rfl⟩)

end Vassiliev

end
