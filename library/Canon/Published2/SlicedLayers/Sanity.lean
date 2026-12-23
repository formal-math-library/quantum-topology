import Canon.Lemmas.Links2.BorderedKnot.Diagrams
import Canon.Published2.SlicedLayers

/-!
# Tests of the layers of a sliced tangle diagram

The layers of an oriented sliced diagram form an oriented layered diagram between its ends, with one
layer for each crossing, maximum and minimum. The layers of a circle and of the trefoil are
computed.
-/

namespace Published2.SlicedLayersTests

open SlicedLayers Diagram Diagram.Layered

theorem isPath_append {τ : Bool → Bool} {d c : PEmpty.{1} → List Bool} :
    ∀ {u v x : List Bool} {ls ls' : List (Layer Bool PEmpty.{1})}, IsPath τ d c u ls v →
      IsPath τ d c v ls' x → IsPath τ d c u (ls ++ ls') x
  | _, _, _, [], _, h, h' => h ▸ h'
  | _, _, _, _ :: _, _, h, h' => ⟨h.1, isPath_append h.2 h'⟩

/-- Property. The layers of an oriented row lead from its lower to its upper ends. -/
theorem isPath_rowLayers {s : List Elementary} {t b : List Bool} (p : List Bool) :
    Sliced.orientedRow s t b = true →
      IsPath not PEmpty.elim PEmpty.elim (p ++ b) (rowLayers p s t b) (p ++ t) := by
  fun_induction Sliced.orientedRow s t b generalizing p <;>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_imp, reduceCtorEq, false_implies]
  · exact fun _ => rfl
  · rename_i x _ y _ ih
    rintro rfl h
    simpa [rowLayers] using ih (p ++ [x]) h
  · rename_i x x' _ y y' _ ih
    rintro rfl rfl h
    rw [rowLayers]
    exact ⟨by simp [Layer.dom, Piece.dom, Piece.cross], by
      simpa [Layer.cod, Piece.cod, Piece.cross] using ih (p ++ [x, x']) h⟩
  · rename_i x x' _ y y' _ ih
    rintro rfl rfl h
    rw [rowLayers]
    exact ⟨by simp [Layer.dom, Piece.dom, Piece.cross], by
      simpa [Layer.cod, Piece.cod, Piece.cross] using ih (p ++ [x, x']) h⟩
  · rename_i y y' _ ih
    intro hy h
    obtain rfl := Bool.eq_not.2 hy
    rw [rowLayers]
    exact ⟨by simp [Layer.dom, Piece.dom, Piece.cap], by
      simpa [Layer.cod, Piece.cod, Piece.cap] using ih p h⟩
  · rename_i x x' _ _ ih
    intro hx h
    obtain rfl := Bool.eq_not.2 hx.symm
    rw [rowLayers]
    exact ⟨by simp [Layer.dom, Piece.dom, Piece.cup], by
      simpa [Layer.cod, Piece.cod, Piece.cup] using ih (p ++ [x, !x]) h⟩

/-- Property. The layers of an oriented sliced diagram form an oriented layered diagram from the
ends on its bottom line to those on its top line. -/
theorem isPath_layers : ∀ {w : List (List Elementary)} {t : List Bool} {o : List (List Bool)},
    Sliced.IsOrientation w (t :: o) →
      IsPath not PEmpty.elim PEmpty.elim ((t :: o).getLastD []) (layers w (t :: o)) t
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: _, _, b :: o, h => by
    have := isPath_append (isPath_layers h.2) (by simpa using isPath_rowLayers [] h.1)
    simpa [layers] using this

/-- Property. An oriented row has one layer for each piece that is not a vertical strand. -/
theorem length_rowLayers {s : List Elementary} {t b : List Bool} (p : List Bool) :
    Sliced.orientedRow s t b = true →
      (rowLayers p s t b).length = s.countP fun e => e ≠ Elementary.id := by
  fun_induction Sliced.orientedRow s t b generalizing p <;>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_imp, reduceCtorEq, false_implies] <;>
    intros <;> simp_all [rowLayers]

/-- Property. An oriented diagram has one layer for each crossing, maximum and minimum. -/
theorem length_layers : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    Sliced.IsOrientation w o →
      (layers w o).length = (w.map fun s => s.countP fun e => e ≠ Elementary.id).sum
  | [], [_], _ => rfl
  | _ :: _, _ :: _ :: _, h => by
    simp [layers, length_layers h.2, length_rowLayers [] h.1, Nat.add_comm]

/-- Value. The circle, run through clockwise, is a cup below a cap. -/
theorem layers_circle : layers [[.max], [.min]] [[], [true, false], []] =
    [([], .cup true, []), ([], .cap false, [])] := rfl

/-- Value. The closure of three positive crossings of two upward strands. -/
theorem layers_trefoil :
    layers BorderedKnotExamples.trefoil.word BorderedKnotExamples.trefoil.dir =
      [([], .cup true, []), ([true], .cup true, [false]), ([], .cross true true true, [false, false]),
        ([], .cross true true true, [false, false]), ([], .cross true true true, [false, false]),
        ([true], .cap false, [false]), ([], .cap false, [])] := rfl

/-- Value. Two crossings side by side have a layer each, the left one first. Its strands run upwards
and are exchanged when the right one is read. -/
theorem layers_side_by_side :
    layers [[.crossPos, .crossNeg]] [[false, true, true, false], [true, false, false, true]] =
      [([], .cross true false true, [false, true]), ([false, true], .cross false true false, [])] := rfl

end Published2.SlicedLayersTests
