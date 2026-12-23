/-
Tests for the braid of a planar grid diagram.
-/
import Canon.Published3.Grid.Braid
import Canon.Published3.Grid.Symmetry
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Grid.TrefoilFiveLink
import Canon.Lemmas.Knot.TrefoilChiral

/-!
# Tests for `Published3.Grid.numStrands` and `Published3.Grid.braidWord`

* Examples: the grid diagram of the unknot gives the trivial braid on one strand, that of the
  left-handed trefoil a braid on two strands whose closure is this trefoil and not the right-handed
  one, and a grid diagram of grid number six the braid on three strands that closes to the
  figure-eight knot; two diagrams of grid number seven give the braids of two torus knots.
* Properties: when the bottom row of a grid diagram moves to the top, the braid word is permuted
  cyclically; the numbers of strands of a diagram and of the same diagram with the two kinds of
  decorations exchanged add up to the grid number.
-/

namespace Published3.Grid

namespace BraidSanity

open _root_.Grid (Diagram InOpenArc)

open Braid

open scoped Manifold

variable {n : ℕ}

/-- The letters of a braid word with their indices as natural numbers. -/
def letters (G : Diagram n) : List (ℕ × Bool) :=
  (braidWord G).map fun a => (a.1.val, a.2)

/-! ### Examples -/

/-- The grid diagram of grid number two, a diagram of the unknot. -/
def unknot : Diagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩

/-- A grid diagram of grid number four, a diagram of the Hopf link. -/
def hopf : Diagram 4 := ⟨1, finRotate 4 ^ 2, by decide⟩

/-- A grid diagram of grid number five, a diagram of the left-handed trefoil. -/
def trefoil : Diagram 5 :=
  ⟨1, ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩, by decide⟩

/-- A grid diagram of grid number six, a diagram of the figure-eight knot. -/
def figureEight : Diagram 6 :=
  ⟨⟨![0, 3, 2, 4, 5, 1], ![0, 5, 2, 1, 3, 4], by decide, by decide⟩,
    ⟨![2, 1, 5, 0, 3, 4], ![3, 1, 0, 4, 5, 2], by decide, by decide⟩, by decide⟩

theorem numStrands_unknot : numStrands unknot = 1 ∧ letters unknot = [] := by decide

theorem numStrands_hopf : numStrands hopf = 2 ∧ letters hopf = [(0, false), (0, false)] := by
  decide

theorem numStrands_trefoil :
    numStrands trefoil = 2 ∧ letters trefoil = [(0, false), (0, false), (0, false)] := by decide

theorem numStrands_figureEight : numStrands figureEight = 3 ∧
    letters figureEight = [(0, true), (1, false), (0, true), (1, false)] := by decide

/-- A grid diagram of grid number seven, a diagram of the negative torus knot `(3, 4)`: every
horizontal arc that crosses two vertical ones runs to the right. -/
def torusNeg : Diagram 7 := ⟨1, finRotate 7 ^ 3, by decide⟩

/-- The picture of `torusNeg` reflected in a vertical line: every horizontal arc that crosses two
vertical ones runs to the left. -/
def torusPos : Diagram 7 := ⟨Fin.revPerm, finRotate 7 ^ 3 * Fin.revPerm, by decide⟩

theorem numStrands_torusNeg : numStrands torusNeg = 3 ∧
    letters torusNeg = (List.replicate 4 [(0, false), (1, false)]).flatten := by decide

theorem numStrands_torusPos : numStrands torusPos = 3 ∧
    letters torusPos = (List.replicate 4 [(1, true), (0, true)]).flatten := by decide

/-- Words with the same letters, on equally many strands, have the same closures. -/
theorem isClosure_of_letters {m k l : ℕ} (h : m = k) {w : List (Fin (m - 1) × Bool)}
    {w' : List (Fin (k - 1) × Bool)}
    (hw : w.map (fun a => (a.1.val, a.2)) = w'.map fun a => (a.1.val, a.2))
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : IsClosure (BraidGroup.mk k (FreeGroup.mk w')) L) :
    IsClosure (BraidGroup.mk m (FreeGroup.mk w)) L := by
  subst h
  have hinj : Function.Injective fun a : Fin (m - 1) × Bool => (a.1.val, a.2) := by
    rintro ⟨a, s⟩ ⟨b, t⟩ hab
    simpa [Fin.ext_iff] using hab
  rwa [List.map_injective_iff.2 hinj hw]

/-- The closure of the braid of the diagram of the unknot is the unknot. -/
theorem isClosure_unknot :
    IsClosure (BraidGroup.mk _ (FreeGroup.mk (braidWord unknot))) Knot.unknot :=
  isClosure_of_letters numStrands_unknot.1 (w' := []) numStrands_unknot.2
    ClosedBraid.isClosure_one_unknot

/-- The diagram of grid number five presents the left-handed trefoil, and so does the closure of
its braid: in it the vertical arcs pass over the horizontal ones too. -/
theorem isClosure_trefoil : trefoil.Presents Knot.leftTrefoil.toSphere ∧
    IsClosure (BraidGroup.mk _ (FreeGroup.mk (braidWord trefoil))) Knot.leftTrefoil := by
  refine ⟨Diagram.presentsAt_leftTrefoil.presents, isClosure_of_letters numStrands_trefoil.1
    (w' := [(0, false), (0, false), (0, false)]) numStrands_trefoil.2 ?_⟩
  have h : BraidGroup.mk 2 (FreeGroup.mk [(0, false), (0, false), (0, false)]) =
      (BraidGroup.σ 0)⁻¹ ^ 3 := rfl
  rw [h]
  exact ClosedBraid.isClosure_leftTrefoil

/-- The closure of the braid of the diagram of the left-handed trefoil is not the right-handed
one. -/
theorem not_isClosure_trefoil :
    ¬ IsClosure (BraidGroup.mk _ (FreeGroup.mk (braidWord trefoil))) Knot.rightTrefoil := fun h =>
  Knot.not_isotopic_leftTrefoil_rightTrefoil
    (Knot.Link.equivalent_iff_isotopic.1 (isClosure_trefoil.2.equivalent h))

/-- The closure of the braid of the diagram of grid number six is the figure-eight knot. -/
theorem isClosure_figureEight :
    IsClosure (BraidGroup.mk _ (FreeGroup.mk (braidWord figureEight))) Knot.figureEight := by
  refine isClosure_of_letters numStrands_figureEight.1
    (w' := [(0, true), (1, false), (0, true), (1, false)]) numStrands_figureEight.2 ?_
  rw [ClosedBraid.mk_figureEightWord]
  exact ClosedBraid.isClosure_figureEight

/-! ### Properties -/

/-- The numbers of strands of a diagram and of the one with the decorations exchanged add up to the
grid number: each column has its arc across the edge for exactly one of them. -/
theorem numStrands_add_exchange (G : Diagram n) : numStrands G + numStrands (exchange G) = n := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun c => G.X c < G.O c
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine (congrArg (numStrands G + ·) (congrArg Finset.card ?_)).trans h
  refine Finset.filter_congr fun c _ => ?_
  have := G.O_ne_X c
  change G.O c < G.X c ↔ _
  omega

/-- The diagram with its bottom row moved to the top, all other rows moving down by one. -/
def bottomToTop (G : Diagram n) : Diagram n :=
  ⟨G.O.trans (finRotate n).symm, G.X.trans (finRotate n).symm, fun i h =>
    G.O_ne_X i ((finRotate n).symm.injective h)⟩

/-- The cyclic order of three rows does not change when the bottom row moves to the top. -/
theorem inOpenArc_finRotate (a b i : Fin n) :
    InOpenArc (finRotate n a) (finRotate n b) (finRotate n i) ↔ InOpenArc a b i := by
  obtain _ | n := n
  · exact a.elim0
  have h (j : Fin (n + 1)) : (finRotate (n + 1) j).val = if j.val = n then 0 else j.val + 1 := by
    rw [coe_finRotate]
    simp [Fin.ext_iff]
  have ha := h a
  have hb := h b
  have hi := h i
  unfold InOpenArc
  simp only [Fin.lt_def, ha, hb, hi]
  split_ifs <;> omega

theorem columnsThrough_bottomToTop (G : Diagram n) (j : Fin n) :
    columnsThrough (bottomToTop G) j = columnsThrough G (finRotate n j) := by
  refine Finset.filter_congr fun c _ => ?_
  rw [← inOpenArc_finRotate]
  simp only [bottomToTop, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- The letters of the crossings in the row `j`, from left to right or from right to left. -/
def rowLetters (G : Diagram n) (j : Fin n) : List (ℕ × Bool) :=
  (if G.X.symm j < G.O.symm j then List.finRange n else (List.finRange n).reverse).filterMap
    fun c => (crossing G j c).map fun a => (a.1.val, a.2)

theorem letters_eq (G : Diagram n) : letters G = (List.finRange n).flatMap (rowLetters G) := by
  unfold letters braidWord rowLetters
  simp only [List.map_flatMap, List.map_filterMap]

theorem map_crossing (G : Diagram n) (j c : Fin n) :
    (crossing G j c).map (fun a => (a.1.val, a.2)) =
      if c ∈ columnsThrough G j ∧
          (G.X.symm j < c ∧ c < G.O.symm j ∨ G.O.symm j < c ∧ c < G.X.symm j) then
        some (((columnsThrough G j).filter (· < c)).card, decide (G.O.symm j < G.X.symm j))
      else none := by
  unfold crossing
  split_ifs <;> rfl

theorem rowLetters_bottomToTop (G : Diagram n) (j : Fin n) :
    rowLetters (bottomToTop G) j = rowLetters G (finRotate n j) := by
  have hX : (bottomToTop G).X.symm j = G.X.symm (finRotate n j) := rfl
  have hO : (bottomToTop G).O.symm j = G.O.symm (finRotate n j) := rfl
  simp only [rowLetters, map_crossing, hX, hO, columnsThrough_bottomToTop]

/-- The braid belongs to the diagram on the cylinder whose top and bottom edges are identified: if
the bottom row moves to the top, the letters of this row move to the end of the word. -/
theorem letters_bottomToTop (G : Diagram (n + 1)) :
    letters G = rowLetters G 0 ++ (List.finRange n).flatMap (fun j => rowLetters G j.succ) ∧
      letters (bottomToTop G) =
        (List.finRange n).flatMap (fun j => rowLetters G j.succ) ++ rowLetters G 0 := by
  constructor
  · rw [letters_eq, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
  · rw [letters_eq, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp [rowLetters_bottomToTop]

end BraidSanity

end Published3.Grid
