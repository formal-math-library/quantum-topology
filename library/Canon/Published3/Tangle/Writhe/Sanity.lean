/-
Tests for the signs of crossings and for the writhes of sliced diagrams.
-/
import Canon.Published3.Tangle.Writhe
import Canon.Published3.Tangle.SlicedTangleOperations
import Canon.FoamCategories.Kirby.Framing

/-!
# Tests for the writhe and the self-writhes

* The sign of a crossing is the sign of the determinant of the velocities of the strand that passes
  over and of the strand that passes under.  It changes when one strand is reversed or when the
  strands exchange their roles, and not when both strands are reversed.
* The writhe and the self-writhes add up when diagrams are composed or placed side by side.
* The closure of `n` positive crossings of two strands has writhe `n`, and this is its self-writhe
  when it has one colour: `1` for the circle with a curl, `3` for the trefoil.  The Hopf link with
  two colours has writhe `2` and its two components have self-writhe `0`.
* For diagrams without coupons the self-writhes are invariant under regular isotopy.
* The self-writhe is the framing `FoamCat.FramedTangle.framing` of a closed component.
-/

namespace Published3.WritheSanity

open Diagram.Layered

universe u v

variable {I : Type u} {K : Type v}

/-- The sign of a crossing is the sign of the determinant of the velocity of the strand that passes
over and the velocity of the strand that passes under.  The first strand runs along the diagonal
`(1, 1)` and the second one along `(-1, 1)`, upwards or downwards. -/
theorem sign_eq_sign_det (a b : TangleEnd I) (over : Bool) :
    ElementaryTangle.sign (Piece.cross a b over : ElementaryTangle I K) =
      let up (e : TangleEnd I) : ℤ := if e.2 then 1 else -1
      let v : ℤ × ℤ := (up a, up a)
      let w : ℤ × ℤ := (-up b, up b)
      let o := if over then v else w
      let u := if over then w else v
      Int.sign (o.1 * u.2 - o.2 * u.1) := by
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;> rcases over with _ | _ <;> rfl

/-- A crossing of two upward strands is positive exactly if the strand from the lower left passes
over. -/
theorem sign_upward (i j : I) :
    ElementaryTangle.sign (Piece.cross (i, true) (j, true) true : ElementaryTangle I K) = 1 ∧
      ElementaryTangle.sign (Piece.cross (i, true) (j, true) false : ElementaryTangle I K) = -1 :=
  ⟨rfl, rfl⟩

/-- The sign changes when one of the two strands is reversed, or when the other strand passes over,
and it stays when both strands are reversed. -/
theorem sign_reverse (a b : TangleEnd I) (over : Bool) :
    ElementaryTangle.sign (Piece.cross a.flip b over : ElementaryTangle I K) =
        -ElementaryTangle.sign (Piece.cross a b over : ElementaryTangle I K) ∧
      ElementaryTangle.sign (Piece.cross a b (!over) : ElementaryTangle I K) =
        -ElementaryTangle.sign (Piece.cross a b over : ElementaryTangle I K) ∧
      ElementaryTangle.sign (Piece.cross a.flip b.flip over : ElementaryTangle I K) =
        ElementaryTangle.sign (Piece.cross a b over : ElementaryTangle I K) := by
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;> rcases over with _ | _ <;>
    exact ⟨rfl, rfl, rfl⟩

/-- Cups, caps and coupons have no sign. -/
theorem sign_other (a : TangleEnd I) (c : K) :
    ElementaryTangle.sign (Piece.cup a : ElementaryTangle I K) = 0 ∧
      ElementaryTangle.sign (Piece.cap a : ElementaryTangle I K) = 0 ∧
      ElementaryTangle.sign (Piece.node c : ElementaryTangle I K) = 0 :=
  ⟨rfl, rfl, rfl⟩

section Additivity

variable {bot top : K → List (TangleEnd I)} {s t r s' t' : List (TangleEnd I)}

/-- The writhe of a composite is the sum of the writhes. -/
theorem writhe_comp (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top t r) :
    (T.comp T').writhe = T.writhe + T'.writhe := by
  simp [SlicedTangle.writhe, SlicedTangle.comp]

/-- The diagram of one crossing. -/
abbrev crossing (bot top : K → List (TangleEnd I)) (a b : TangleEnd I) (over : Bool) :
    SlicedTangle bot top [a, b] [b, a] :=
  SlicedTangle.ofElementary (Piece.cross a b over)

/-- A crossing and the crossing back have together the writhe `0`. -/
theorem writhe_back (bot top : K → List (TangleEnd I)) (a b : TangleEnd I) (over : Bool) :
    ((crossing bot top a b over).comp (crossing bot top b a !over)).writhe = 0 := by
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;> rcases over with _ | _ <;> rfl

/-- The writhe of two diagrams side by side is the sum of the writhes. -/
theorem writhe_tensor (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top s' t') :
    (T.tensor T').writhe = T.writhe + T'.writhe := by
  simp [SlicedTangle.writhe, SlicedTangle.tensor, SlicedTangle.comp, SlicedTangle.whiskerLeft,
    SlicedTangle.whiskerRight, Layer.whisker, Function.comp_def]

variable [DecidableEq I]

/-- The self-writhe of a composite is the sum of the self-writhes. -/
theorem selfWrithe_comp (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top t r) (k : I) :
    (T.comp T').selfWrithe k = T.selfWrithe k + T'.selfWrithe k := by
  simp [SlicedTangle.selfWrithe, SlicedTangle.comp]

/-- The self-writhe of two diagrams side by side is the sum of the self-writhes. -/
theorem selfWrithe_tensor (T : SlicedTangle bot top s t) (T' : SlicedTangle bot top s' t') (k : I) :
    (T.tensor T').selfWrithe k = T.selfWrithe k + T'.selfWrithe k := by
  simp [SlicedTangle.selfWrithe, SlicedTangle.tensor, SlicedTangle.comp, SlicedTangle.whiskerLeft,
    SlicedTangle.whiskerRight, Layer.whisker, Function.comp_def]

/-- A crossing of strands of different colours has a sign and adds nothing to the self-writhes. -/
theorem selfWrithe_crossing (bot top : K → List (TangleEnd I)) (a b : TangleEnd I) (over : Bool)
    (h : a.1 ≠ b.1) (k : I) : (crossing bot top a b over).selfWrithe k = 0 :=
  (add_zero _).trans (if_neg fun h' => h (h'.1.trans h'.2.symm))

/-- With one colour the self-writhe is the writhe. -/
theorem selfWrithe_eq_writhe [Subsingleton I] (T : SlicedTangle bot top s t) (k : I) :
    T.selfWrithe k = T.writhe := by
  unfold SlicedTangle.selfWrithe SlicedTangle.writhe
  congr 2
  funext ⟨p, g, q⟩
  rcases g with c | a | a | ⟨a, b, over⟩
  · rfl
  · rfl
  · rfl
  · exact if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end Additivity

section Examples

/-- Diagrams of links without coupons. -/
abbrev LinkDiagram (I : Type u) : Type u :=
  SlicedTangle (PEmpty.elim : PEmpty.{1} → List (TangleEnd I)) PEmpty.elim [] []

/-- The closure of `n` positive crossings of two upward strands of the colour `a`. -/
def torusLink (a : I) (n : ℕ) : LinkDiagram I :=
  ⟨[([], .cup (a, true), []), ([(a, true)], .cup (a, true), [(a, false)])] ++
    (List.replicate n ([], .cross (a, true) (a, true) true, [(a, false), (a, false)]) ++
      [([(a, true)], .cap (a, false), [(a, false)]), ([], .cap (a, false), [])]), by
    refine ⟨rfl, rfl, ?_⟩
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih => exact ⟨rfl, ih⟩⟩

/-- The closure of `n` positive crossings of two strands has writhe `n`. -/
theorem writhe_torusLink (a : I) (n : ℕ) : (torusLink a n).writhe = n := by
  simp [SlicedTangle.writhe, torusLink, ElementaryTangle.sign, Piece.cup, Piece.cap, Piece.cross]

/-- The closure of `n` positive crossings of two strands of one colour has self-writhe `n`: the
circle with a curl has self-writhe `1` and the trefoil has self-writhe `3`. -/
theorem selfWrithe_torusLink [DecidableEq I] (a : I) (n : ℕ) :
    (torusLink a n).selfWrithe a = n := by
  simp [SlicedTangle.selfWrithe, torusLink, ElementaryTangle.selfSign, ElementaryTangle.sign,
    Piece.cup, Piece.cap, Piece.cross]

/-- The Hopf link with the colours `a` and `b` and two positive crossings. -/
def hopfLink (a b : I) : LinkDiagram I :=
  ⟨[([], .cup (a, true), []), ([(a, true)], .cup (b, true), [(a, false)]),
    ([], .cross (a, true) (b, true) true, [(b, false), (a, false)]),
    ([], .cross (b, true) (a, true) true, [(b, false), (a, false)]),
    ([(a, true)], .cap (b, false), [(a, false)]), ([], .cap (a, false), [])],
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The positive Hopf link has writhe `2`, and each of its components has self-writhe `0` if they
have different colours. -/
theorem writhe_hopfLink [DecidableEq I] {a b : I} (h : a ≠ b) :
    (hopfLink a b).writhe = 2 ∧ (hopfLink a b).selfWrithe a = 0 ∧
      (hopfLink a b).selfWrithe b = 0 := by
  simp [SlicedTangle.writhe, SlicedTangle.selfWrithe, hopfLink, ElementaryTangle.selfSign,
    ElementaryTangle.sign, Piece.cup, Piece.cap, Piece.cross, h, h.symm]

end Examples

section Invariance

variable [DecidableEq I] {s t : List (TangleEnd I)}

/-- A crossing that is turned by a quarter keeps its contribution to the self-writhes. -/
theorem selfSign_quarterTurn (k : I) (x z : TangleEnd I) (over : Bool) :
    ElementaryTangle.selfSign k (Piece.cross x.flip z (!over) : ElementaryTangle I K) =
      ElementaryTangle.selfSign k (Piece.cross z x over : ElementaryTangle I K) := by
  rcases x with ⟨i, _ | _⟩ <;> rcases z with ⟨j, _ | _⟩ <;> rcases over with _ | _ <;>
    exact if_congr and_comm rfl rfl

/-- A crossing followed by the crossing back contributes nothing to the self-writhes. -/
theorem selfSign_back (k : I) (x y : TangleEnd I) (over : Bool) :
    ElementaryTangle.selfSign k (Piece.cross y x (!over) : ElementaryTangle I K) =
      -ElementaryTangle.selfSign k (Piece.cross x y over : ElementaryTangle I K) := by
  by_cases h : x.1 = k ∧ y.1 = k
  · refine (if_pos h.symm).trans (Eq.trans ?_ (congrArg Neg.neg (if_pos h).symm))
    rcases x with ⟨i, _ | _⟩ <;> rcases y with ⟨j, _ | _⟩ <;> rcases over with _ | _ <;> rfl
  · exact (if_neg fun h' => h h'.symm).trans (neg_eq_zero.2 (if_neg h)).symm

/-- What a sequence of simple tangles adds to the self-writhe of the colour `k`. -/
def selfSum (k : I) (w : List (SimpleTangle I K)) : ℤ :=
  (w.map fun l => ElementaryTangle.selfSign k l.2.1).sum

/-- A move of regular isotopy without coupons keeps the sum of the signs of the self-crossings. -/
theorem selfSum_move [IsEmpty K] {bot top : K → List (TangleEnd I)} (k : I)
    {M M' : List (SimpleTangle I K)} (h : Move TangleEnd.flip bot top M M') :
    selfSum k M = selfSum k M' := by
  rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, over, rfl, rfl⟩ |
    ⟨z, x, over, rfl, rfl⟩ | ⟨x, y, over, rfl, rfl⟩ | ⟨x, y, z, over, rfl, rfl⟩ | ⟨_, f, _⟩
  · simp [selfSum, add_comm]
  · rfl
  · rfl
  · simp only [selfSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      selfSign_quarterTurn]
  · simp only [selfSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      selfSign_quarterTurn, add_comm]
  · simp [selfSum, selfSign_back]
  · simp only [selfSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · exact isEmptyElim f

/-- The self-writhes of a diagram without coupons do not change under regular isotopy. -/
theorem selfWrithe_eq_of_regularIsotopic [IsEmpty K] {bot top : K → List (TangleEnd I)}
    {T T' : SlicedTangle bot top s t} (h : RegularIsotopic T T') (k : I) :
    T.selfWrithe k = T'.selfWrithe k := by
  induction h with
  | rel T T' h =>
    obtain ⟨B, C, M, M', p, q, h, e, e'⟩ := h
    have key (M : List (SimpleTangle I K)) : selfSum k (B ++ M.map (Layer.whisker p q) ++ C) =
        selfSum k B + selfSum k M + selfSum k C := by
      simp [selfSum, Layer.whisker, Function.comp_def, add_assoc]
    change selfSum k T.1 = selfSum k T'.1
    rw [e, e', key, key, selfSum_move k h]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A curl changes the self-writhe: it is no invariant of the first Reidemeister move. -/
theorem not_regularIsotopic_curl (a : I) : ¬ RegularIsotopic (torusLink a 1) (torusLink a 3) :=
  fun h => by simpa [selfWrithe_torusLink] using selfWrithe_eq_of_regularIsotopic h a

/-- The self-writhe is the framing of a closed component of a framed tangle. -/
theorem selfWrithe_eq_framing {r : ℕ} {u v : List Bool} (T : FoamCat.FramedTangle r u v)
    (i : Fin r) :
    SlicedTangle.selfWrithe (K := PEmpty.{1}) (bot := PEmpty.elim) (top := PEmpty.elim)
      ⟨T.layers, T.isPath⟩ (some i) = T.framing i := by
  unfold SlicedTangle.selfWrithe FoamCat.FramedTangle.framing FoamCat.crossingSum
  congr 2
  funext ⟨p, g, q⟩
  rcases g with c | a | a | ⟨a, b, over⟩ <;> rfl

end Invariance

end Published3.WritheSanity
