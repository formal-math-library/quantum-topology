/-
The complement of the knot 5₂, with its certificates checked cheaply in the kernel.
-/
import Canon.Other.Proofs.Lemmas.Knot.GridJoin.Drilling
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Representation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.Drilled
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.PathData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Certificate.TableData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Unfold
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.OfFacets
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.FacetTableKernel
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TableKernel

/-!
# The complement of the knot `5₂` as three ideal tetrahedra

The certificates of `Canon.FiveTwo.Certificate` from the knot in a join of two cycles to three
ideal tetrahedra, with the stellar moves checked in blocks and the table moves on packed numbers:
the kernel then takes a small part of the time that the checks on lists take.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.nonempty_compl_homeomorph_gluing`
-/

noncomputable section

namespace VolumeConjecture.Expansion.FiveTwo

open Canon Canon.FiveTwo Canon.FiveTwo.Certificate Canon.FacetComplex Canon.GluedTetrahedra

/-- The stellar moves make the knot in the join of two cycles a full subcomplex. -/
theorem isPairHomeomorphic_join :
    IsPairHomeomorphic 192 fullFacets fullEdges (joinFacets 7) grid.joinEdges :=
  isPairHomeomorphic_of_applyMoves (ms := coreMoves) (PathKernel.applyMoves_of_check
    (by decide +kernel))

/-- The stellar moves that fix the cone vertex reduce the coned-off complex. -/
theorem isPairHomeomorphic_path :
    IsPairHomeomorphic 192 reducedFacets apex drilledFacets apex := by
  have h1 : FacetComplex.applyMoves 192 pathMoves1 (drilledFacets, apex) =
      some (pathFacets1, apex) := PathKernel.applyMoves_of_check (by decide +kernel)
  have h2 : FacetComplex.applyMoves 192 pathMoves2 (pathFacets1, apex) =
      some (pathFacets2, apex) := PathKernel.applyMoves_of_check (by decide +kernel)
  have h3 : FacetComplex.applyMoves 192 pathMoves3 (pathFacets2, apex) =
      some (pathFacets3, apex) := PathKernel.applyMoves_of_check (by decide +kernel)
  have h4 : FacetComplex.applyMoves 192 pathMoves4 (pathFacets3, apex) =
      some (pathFacets4, apex) := PathKernel.applyMoves_of_check (by decide +kernel)
  have h5 : FacetComplex.applyMoves 192 pathMoves5 (pathFacets4, apex) =
      some (reducedFacets, apex) := PathKernel.applyMoves_of_check (by decide +kernel)
  exact ((((isPairHomeomorphic_of_applyMoves h5).trans (isPairHomeomorphic_of_applyMoves h4)).trans
    (isPairHomeomorphic_of_applyMoves h3)).trans (isPairHomeomorphic_of_applyMoves h2)).trans
    (isPairHomeomorphic_of_applyMoves h1)

/-- The facets in sorted order are those of the reduced complex. -/
theorem isPairHomeomorphic_sortedFacets :
    IsPairHomeomorphic 192 sortedFacets apex reducedFacets apex :=
  have h : reducedFacets.all sortedFacets.contains = true ∧
      sortedFacets.all reducedFacets.contains = true := by decide +kernel
  isPairHomeomorphic_of_mem (fun t => by
    simp only [List.all_eq_true, List.contains_iff_mem] at h
    exact ⟨h.2 t, h.1 t⟩) fun _ => Iff.rfl

/-- The last table is that of the gluing of three ideal tetrahedra. -/
theorem matches_idealTable : idealTable.length = 3 ∧ ∀ (i : Fin 3) (a : Fin 4),
    target idealTable i a = tileNeighbour i a ∧ isIdeal idealTable i a = true ∧
      ∀ b, across idealTable i a b = permTable i a b := by
  decide +kernel

/-- The checked table moves turn the reduced table into three ideal tetrahedra. -/
theorem nonempty_homeomorph_table :
    Nonempty (Space reducedTable ≃ₜ Space idealTable) := by
  obtain ⟨e₁⟩ := nonempty_homeomorph_of_checkMoves
    (show GluedTetrahedra.checkMoves tableMoves1 reducedTable tableAfter1 = true from
      TableKernel.checkMoves_of_check (by decide +kernel))
  obtain ⟨e₂⟩ := nonempty_homeomorph_of_checkMoves
    (show GluedTetrahedra.checkMoves tableMoves2 tableAfter1 tableAfter2 = true from
      TableKernel.checkMoves_of_check (by decide +kernel))
  obtain ⟨e₃⟩ := nonempty_homeomorph_of_checkMoves
    (show GluedTetrahedra.checkMoves tableMoves3 tableAfter2 idealTable = true from
      TableKernel.checkMoves_of_check (by decide +kernel))
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- **The complement of a knot `5₂`** is the space glued from three ideal tetrahedra. -/
theorem nonempty_compl_homeomorph_gluing {K : Knot} (hK : K.IsFiveTwo) (q : ℂ) :
    Nonempty (↥(K.1.sphereImage)ᶜ ≃ₜ Quot (gluing q).Glue) := by
  obtain ⟨L, hL, hrep⟩ := exists_represents_word hK
  obtain ⟨a⟩ := grid.nonempty_homeomorph_compl_of_represents_or
    (closureDiagram_grid ▸ .refl _) hL hrep
  obtain ⟨e⟩ := grid.nonempty_homeomorph_space_of_drilling (N := 192) (by omega)
    isPairHomeomorphic_join canConeOff_knot coversFaces_drilledFacets
    (isPairHomeomorphic_sortedFacets.trans isPairHomeomorphic_path)
    (show checkFacets 192 63 sortedFacets vertexLists reducedTable = true from
      FacetKernel.checkFacets_of_packed (by decide +kernel))
  obtain ⟨f⟩ := nonempty_homeomorph_table
  obtain ⟨g⟩ := IdealGluing.nonempty_homeomorph_space (T := idealTable) (gluing q) matches_idealTable.1
    (fun i a => (matches_idealTable.2 i a).1) (fun i a b => (matches_idealTable.2 i a).2.2 b)
    fun i a => (matches_idealTable.2 i a).2.1
  exact ⟨a.trans ((e.trans f).trans g)⟩

end VolumeConjecture.Expansion.FiveTwo

end
