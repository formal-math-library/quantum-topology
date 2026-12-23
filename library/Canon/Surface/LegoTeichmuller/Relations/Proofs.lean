/-
Completeness of the relations between the moves on markings by triangles.
-/
import Canon.Lemmas.BordismPresentation.Markings.Completeness
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.Existence
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Lemmas.FurtherTheory.LocalChange.Equiv
import Canon.Surface.LegoTeichmuller.Proofs
import Canon.Surface.LegoTeichmuller.Relations.Statements

/-!
# The relations of the Lego–Teichmüller game

The markings by triangles are the pants decompositions with seams, so the complex of their changes
in small subsurfaces is simply connected because the complex of the latter is.

## Main results

* `FurtherTheory.MarkingClass.isSimplyConnectedWith_moveCells`: the complex of pants decompositions
  with seams.
* `FurtherTheory.MarkingClass.isSimplyConnectedWith_localChangeCells_proved`: completeness of the
  relations.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace FurtherTheory.MarkingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

open BordismPresentation BordismPresentation.Markings in
/-- The complex of the pants decompositions with seams is connected and simply connected. -/
theorem isSimplyConnectedWith_moveCells (X : ESurface I S) {g n : ℕ} (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) : SimpleGraph.IsSimplyConnectedWith (moveCells X) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  have hN := hasNerve_of_hasCompletion hS (hasCompletion X hS)
  refine ⟨?_, fun a p => walkHomotopic_nil_of_hasNerve hS hN a p⟩
  obtain ⟨M, -⟩ := exists_isStandard X hS hgn
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨M.toClass, fun b => ?_⟩
  obtain ⟨N, rfl⟩ := exists_toClass_eq b
  have hall : ∀ N : Surface.Marking X, M.AgreeOutside (I.interior S) N := fun N =>
    agreeOutside_interior (isConnected_interior X hS) M N
  obtain ⟨p⟩ := (isSimplyConnectedWith_relCells (isPieceCount X) hS hN
    (isAdapted_interior (isConnected_interior X hS) M)).1.preconnected ⟨M, hall M⟩ ⟨N, hall N⟩
  exact ⟨classWalk p⟩

/-- The complex of the pants decompositions with seams is a complex of local changes. -/
theorem isSimplyConnectedWith_localChangeCells_seams (X : ESurface I S) {g n : ℕ}
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    SimpleGraph.IsSimplyConnectedWith (localChangeCells (Surface.Marking.setoid X)
      Surface.Marking.AgreeOutside {U | Surface.Marking.IsMovePiece U}
      {U | Surface.Marking.IsRelationPiece U}) := by
  let φ : moveGraph X ≃g localChangeGraph (Surface.Marking.setoid X) Surface.Marking.AgreeOutside
      {U | Surface.Marking.IsMovePiece U} :=
    { toEquiv := .refl _
      map_rel_iff' := by
        have key : ∀ a b : Surface.MarkingClass X, (∃ U ∈ {U | Surface.Marking.IsMovePiece U},
            ∃ M M' : Surface.Marking X, M.toClass = a ∧ M'.toClass = b ∧ M.AgreeOutside U M') ↔
              ∃ (M M' : Surface.Marking X) (U : Set S), M.toClass = a ∧ M'.toClass = b ∧
                Surface.Marking.IsMovePiece U ∧ M.AgreeOutside U M' := fun a b =>
          ⟨fun ⟨U, hU, M, M', e, e', h⟩ => ⟨M, M', U, e, e', hU, h⟩,
            fun ⟨M, M', U, e, e', hU, h⟩ => ⟨U, hU, M, M', e, e', h⟩⟩
        exact fun {a b} => and_congr_right fun _ => or_congr (key a b) (key b a) }
  refine (isSimplyConnectedWith_moveCells X hS hgn).of_iso φ fun a c hc => ?_
  have hs : (c.map φ.toHom).support = c.support :=
    (SimpleGraph.Walk.support_map _ _).trans (List.map_id _)
  rcases hc with hc | ⟨U, l, hU, hc, hl⟩
  · rw [← hs] at hc
    exact .inl hc
  · exact .inr ⟨U, hU, l, hl, hs.trans hc⟩

/-- **Completeness of the relations**: the complex of markings is connected and simply connected.

Route: Bakalov–Kirillov get this from their theorem on the complex with arbitrary cuts,
by maximal subdivisions and a coherence lemma.  That theorem rests on a presentation of the mapping
class groups of spheres with holes, on the generators of braid groups (Birman), and on the complex
of cut systems of Hatcher and Thurston, simply connected by Harer's theorem.
Departure: none of these is used.  Markings by triangles are pants
decompositions with seams (`FurtherTheory.Marking.seamEquiv`).  Those which agree outside a piece
are covered by the stars of pointed curves
(`BordismPresentation.Markings.isSimplyConnectedWith_relCells`, by induction on the curves
inside); the nerve of this cover is simply connected
(`BordismPresentation.Markings.hasNerve_of_hasCompletion`) because the complex of curves is, as
Harer and Ivanov proved (`BordismPresentation.CurveComplex.literalGraph_isSimplyConnectedWith`,
from `Surface.IsPuncturedSurface.curveGraph_isSimplyConnectedWith`, through arcs), and
compatible curves extend to pants decompositions
(`BordismPresentation.Markings.exists_agreeOutside_carrying`).  Isotopic markings are joined by
moves within one class (`BordismPresentation.Markings.exists_chain_isStep_of_toClass_eq`). -/
theorem isSimplyConnectedWith_localChangeCells_proved (X : ESurface I S) {g n : ℕ}
    (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    SimpleGraph.IsSimplyConnectedWith (V := MarkingClass X IsPantsTriangle)
      (localChangeCells (Marking.setoid X IsPantsTriangle) Marking.AgreeOutside
        {U | IsOfType U 0 0 3 ∨ IsOfType U 0 0 4 ∨ IsOfType U 1 0 1}
        {U | (∃ b ≤ 5, IsOfType U 0 0 b) ∨ ∃ b ≤ 2, IsOfType U 1 0 b}) := by
  refine isSimplyConnectedWith_localChangeCells_of_equiv _
    (Marking.seamEquiv hS hgn)
    (fun _ _ => (Marking.seamEquiv_equiv_iff hS hgn).symm) (fun U M M' => ?_)
    (isSimplyConnectedWith_localChangeCells_seams X hS hgn)
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => (and_iff_left rfl).symm

end FurtherTheory.MarkingClass
