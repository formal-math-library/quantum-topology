/-
Tests for the decorated elementary move of decorated ideal triangulations.
-/
import Canon.Surface.IdealTriangulation.DecoratedFlip
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Lemmas.ComplementaryLemmas.Surface.CornerGerm
import Canon.Lemmas.QuantumTrace.Components.Restrict

/-!
# Tests for `DecoratedIdealTriangulation.IsElementaryMove`

* The move is the diagonal exchange of the underlying ideal triangulations at an arc between
  two distinct triangles; it exists exactly when the distinguished corners of the two triangles
  are both at the end `A` of the arc, and then its result is unique: the distinguished corners
  and the sides of the faces are determined, and the triangulation is determined up to isotopy.
* The distinguished corners are located by the sides of the quadrilateral `ABCD` that meet
  there: before the move both at `A`, where the arc meets the sides `AB` and `DA`; after the
  move in the triangle `ABD` at `A`, between `DA` and `AB`, and in the triangle `BCD` at `B`,
  between the new diagonal and `BC`.  All other triangles keep their sides and corners.
* The places of the new corners in the surface: the corner of `ABD` at `A` is made of the old
  corners of `x` and `y` there, and the corner of `x` at `B` is divided by the new diagonal into
  the distinguished corner of `BCD` and a corner of `ABD`.  Two results differ by an isotopy which
  carries every triangle onto the triangle with the same name, and its corners onto the corners.
* Example: the once-punctured torus, glued from two triangles with the same three sides.  The
  move has a result there, whose new triangles have the same three sides again; when these two
  triangles are exchanged, the sides, the edges and the numbers of the distinguished corners stay
  the same, but other corners are marked, and this is not a result of the move.
* Example: the unit square with vertices `A = (0, 0)`, `B = (1, 0)`, `C = (1, 1)`,
  `D = (0, 1)`, cut by the diagonal `AC`, with both distinguished corners at `A`; the move gives
  the square cut by `BD` with the distinguished corners at `B` in `BCD` and at `A` in `ABD`,
  and no other choice of corners is related by the move.
-/

namespace ElementaryMoveSanity

open Surface Surface.IdealTriangulation DecoratedIdealTriangulation ComplementaryLemmas

section General

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [DecidableEq F]

/-- Link. The move is a diagonal exchange of the underlying ideal triangulations, at an arc
between two distinct triangles. -/
theorem isDiagonalExchange_of_isElementaryMove {τ τ' : DecoratedIdealTriangulation S F E}
    {x y : F} {k l : Fin 3} (h : τ.IsElementaryMove τ' x k y l) :
    x ≠ y ∧ τ.toIdealTriangulation.IsDiagonalExchange τ'.toIdealTriangulation x k y l :=
  ⟨h.1, h.2.1⟩

/-- Property (the move exists when both corners are at `A`). If the side `k` of `x` and the
side `l` of another triangle `y` are the same arc, and the distinguished corners of `x` and `y`
are the vertices `k + 1` of `x` and `l` of `y`, the end `A` of the arc, then the move along the
arc has a result; in it the face `x` has the corner index that it had, and the corner index of
the face `y` is moved two steps on, that is, one step back. -/
theorem exists_isElementaryMove (τ : DecoratedIdealTriangulation S F E) {x y : F} {k l : Fin 3}
    (hxy : x ≠ y) (hs : τ.side x k = τ.side y l) (hx : τ.corner x = k + 1)
    (hy : τ.corner y = l) :
    ∃ τ' : DecoratedIdealTriangulation S F E, τ.IsElementaryMove τ' x k y l ∧
      τ'.corner = Function.update τ.corner y (τ.corner y + 2) := by
  obtain ⟨hA, hB, hC⟩ := CornerGerm.cornerGerm_diagonalExchange τ.toIdealTriangulation hxy hs
  refine ⟨⟨τ.toIdealTriangulation.diagonalExchange hxy hs,
    Function.update τ.corner y (τ.corner y + 2)⟩, ⟨hxy,
      τ.toIdealTriangulation.isDiagonalExchange_diagonalExchange hxy hs, hx, hy, ?_, ?_, hA, hB,
      fun f hfx hfy => ⟨Function.update_of_ne hfy .., hC f hfx hfy⟩⟩, rfl⟩
  · exact (Function.update_self ..).trans (by rw [hy])
  · exact (Function.update_of_ne hxy ..).trans hx

/-- Property (the move applies only when both corners are at `A`). If the distinguished corner
of `x` is not its vertex `k + 1`, or that of `y` is not its vertex `l`, nothing arises by the
move along the arc. -/
theorem not_isElementaryMove_of_corner {τ τ' : DecoratedIdealTriangulation S F E} {x y : F}
    {k l : Fin 3} (h : τ.corner x ≠ k + 1 ∨ τ.corner y ≠ l) : ¬ τ.IsElementaryMove τ' x k y l :=
  fun hm => h.elim (fun hx => hx hm.2.2.1) fun hy => hy hm.2.2.2.1

/-- Property (the result is determined). Two results of the move along the same arc have the
same distinguished corners and the same sides of the faces, and their ideal triangulations are
isotopic, edge by edge. -/
theorem isElementaryMove_unique {τ τ' τ'' : DecoratedIdealTriangulation S F E} {x y : F}
    {k l : Fin 3} (h' : τ.IsElementaryMove τ' x k y l) (h'' : τ.IsElementaryMove τ'' x k y l) :
    τ'.corner = τ''.corner ∧ τ'.side = τ''.side ∧
      τ'.toIdealTriangulation.IsIsotopic τ''.toIdealTriangulation (Equiv.refl E) := by
  refine ⟨?_, ?_, IdealTriangulationMovesSanity.isIsotopic_of_isDiagonalExchange h'.2.1 h''.2.1⟩
  · funext f
    by_cases hfx : f = x
    · rw [hfx, h'.2.2.2.2.2.1, h''.2.2.2.2.2.1]
    · by_cases hfy : f = y
      · rw [hfy, h'.2.2.2.2.1, h''.2.2.2.2.1]
      · rw [(h'.2.2.2.2.2.2.2.2 f hfx hfy).1, (h''.2.2.2.2.2.2.2.2 f hfx hfy).1]
  · exact h'.2.1.2.2.1.trans h''.2.1.2.2.1.symm

/-- Property (the result is determined, with its corners). Two results of the move along the same
arc differ by an isotopy of the surface which carries every edge, and every triangle with its
distinguished corner and its other corners, onto the one with the same name. -/
theorem exists_isotopic_of_isElementaryMove {τ τ' τ'' : DecoratedIdealTriangulation S F E}
    {x y : F} {k l : Fin 3} (h' : τ.IsElementaryMove τ' x k y l)
    (h'' : τ.IsElementaryMove τ'' x k y l) :
    ∃ η : S ≃ₜ S, (Homeomorph.refl S).IsotopicB η ∧ (∀ e, η '' τ'.edgeSet e = τ''.edgeSet e) ∧
      ∀ f, η '' τ'.faceSet f = τ''.faceSet f ∧ τ''.corner f = τ'.corner f ∧
        ∀ j, Filter.map η (cornerGerm τ'.toIdealTriangulation f j) =
          cornerGerm τ''.toIdealTriangulation f j := by
  have hc := (isElementaryMove_unique h' h'').1
  obtain ⟨hxy, hex', -, -, -, -, hA', hB', hC'⟩ := h'
  obtain ⟨-, hex'', -, -, -, -, hA'', hB'', hC''⟩ := h''
  obtain ⟨η, hη, he, hf⟩ := CornerGerm.exists_isotopic_faces hex' hex'' hxy hA' hB' hA'' hB''
    (fun f hx hy => (hC' f hx hy).2) fun f hx hy => (hC'' f hx hy).2
  exact ⟨η, hη, he, fun f => ⟨(hf f).1, (congrFun hc f).symm, (hf f).2⟩⟩

/-- Value (where the corners of the new triangles are). The corner `l + 2` of the face `y` after
the move, the distinguished corner of `ABD`, is the corner `A` of the quadrilateral, made of the
old corners of `x` and `y` there; in the same way the corner `k + 2` of the face `x`, the triangle
`BCD`, is the corner `C`.  The new diagonal divides the corner of `x` at `B` into the corner
`k + 1` of the face `x` after the move, the distinguished corner of `BCD`, and a corner of `ABD`,
and it divides the corner of `y` at `D` into the two remaining corners. -/
theorem cornerGerm_of_isElementaryMove {τ τ' : DecoratedIdealTriangulation S F E} {x y : F}
    {k l : Fin 3} (h : τ.IsElementaryMove τ' x k y l) :
    (cornerGerm τ'.toIdealTriangulation y (l + 2) =
        cornerGerm τ.toIdealTriangulation x (k + 1) ⊔ cornerGerm τ.toIdealTriangulation y l ∧
      cornerGerm τ'.toIdealTriangulation x (k + 2) =
        cornerGerm τ.toIdealTriangulation x k ⊔ cornerGerm τ.toIdealTriangulation y (l + 1)) ∧
      cornerGerm τ'.toIdealTriangulation x (k + 1) ⊔ cornerGerm τ'.toIdealTriangulation y l =
        cornerGerm τ.toIdealTriangulation x (k + 2) ∧
      cornerGerm τ'.toIdealTriangulation x k ⊔ cornerGerm τ'.toIdealTriangulation y (l + 1) =
        cornerGerm τ.toIdealTriangulation y (l + 2) := by
  obtain ⟨hxy, hex, -, -, -, -, hA, hB, -⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := CornerGerm.cornerGerm_of_turn hex hxy hA hB
  exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- Value (where the distinguished corners are). The corner `j` of a face lies between its
sides `j + 2`, which ends there, and `j`, which starts there.  Before the move the distinguished
corner of `x` is where the arc ends and that of `y` where the arc starts: both at `A`.  After
the move the distinguished corner of the face `y`, the triangle `ABD`, lies between the old
sides `DA` of `y` and `AB` of `x`: at `A`.  That of the face `x`, the triangle `BCD`, lies
between the new diagonal, which keeps the label of the arc, and the old side `BC` of `x`: at
`B`. -/
theorem side_corner_of_isElementaryMove {τ τ' : DecoratedIdealTriangulation S F E} {x y : F}
    {k l : Fin 3} (h : τ.IsElementaryMove τ' x k y l) :
    (τ.side x (τ.corner x + 2) = τ.side x k ∧ τ.side y (τ.corner y) = τ.side x k) ∧
      (τ'.side y (τ'.corner y + 2) = τ.side y (l + 2) ∧
        τ'.side y (τ'.corner y) = τ.side x (k + 1)) ∧
      τ'.side x (τ'.corner x + 2) = τ.side x k ∧ τ'.side x (τ'.corner x) = τ.side x (k + 2) := by
  obtain ⟨hxy, hex, hx, hy, hy', hx', -, -, -⟩ := h
  obtain ⟨a1, a2, -, -, a5, a6, -⟩ :=
    IdealTriangulationMovesSanity.side_of_isDiagonalExchange hex hxy
  have e1 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have e2 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  rw [hx, hy, hy', hx', e1, e2]
  exact ⟨⟨rfl, hex.2.1.symm⟩, ⟨a5, a6⟩, a1, a2⟩

/-- Property. Every triangle other than the two along the arc is kept, as a subset of the surface,
with its sides and its distinguished corner. -/
theorem corner_of_isElementaryMove_of_ne {τ τ' : DecoratedIdealTriangulation S F E} {x y : F}
    {k l : Fin 3} (h : τ.IsElementaryMove τ' x k y l) {f : F} (hx : f ≠ x) (hy : f ≠ y) :
    τ'.corner f = τ.corner f ∧ τ'.side f = τ.side f ∧ τ'.faceSet f = τ.faceSet f :=
  ⟨(h.2.2.2.2.2.2.2.2 f hx hy).1,
    (IdealTriangulationMovesSanity.side_of_isDiagonalExchange h.2.1 h.1).2.2.2.2.2.2 f hx hy,
    CornerGerm.faceSet_eq_of_cornerGerm_eq h.2.1 h.1 hx hy ((h.2.2.2.2.2.2.2.2 f hx hy).2 0)⟩

/-- Non-example. No decorated ideal triangulation arises from itself by the move: the
distinguished corner of the face `y` changes. -/
theorem not_isElementaryMove_self (τ : DecoratedIdealTriangulation S F E) (x y : F)
    (k l : Fin 3) : ¬ τ.IsElementaryMove τ x k y l := by
  intro h
  have key : ∀ j : Fin 3, j ≠ j + 2 := by decide
  exact key l (h.2.2.2.1.symm.trans h.2.2.2.2.1)

end General

/-! ### The square -/

/-- Value (the move in the unit square). Cut the unit square, with vertices `A = (0, 0)`,
`B = (1, 0)`, `C = (1, 1)`, `D = (0, 1)`, by the diagonal `AC` into the triangles `x = ABC`
(face `0`, vertices in this order) and `y = ACD` (face `1`); the diagonal is the side `2` of `x`
and the side `0` of `y`.  The square cut by `BD` has the triangles `BCD` (face `0`, vertices in
this order) and `BDA` (face `1`).  With distinguished corners `c` before and `c'` after, the
second arises from the first by the move along the diagonal exactly when both corners of `c`
are at `A`, the vertex `0` of both faces, and `c'` has the corner `B` of `BCD`, its vertex `0`,
and the corner `A` of `BDA`, its vertex `2`. -/
theorem isElementaryMove_square_iff (c c' : Fin 2 → Fin 3) :
    IsElementaryMove (⟨square, c⟩ : DecoratedIdealTriangulation _ _ _) ⟨squareFlip, c'⟩ 0 2 1 0 ↔
      c = ![0, 0] ∧ c' = ![0, 2] := by
  constructor
  · rintro ⟨-, -, hx, hy, hy', hx', -⟩
    refine ⟨?_, ?_⟩
    · funext f
      fin_cases f
      · exact hx
      · exact hy
    · funext f
      fin_cases f
      · exact hx'
      · exact hy'
  · rintro ⟨rfl, rfl⟩
    refine ⟨by decide, IdealTriangulationMovesSanity.isDiagonalExchange_square.1, rfl, rfl, rfl,
      rfl, CornerGerm.cornerGerm_le_of_pieceA (k := 2) (l := 0) fun u hu => ?_,
      CornerGerm.cornerGerm_le_of_pieceA (k := 2) (l := 2) fun u hu => ?_, fun f hx hy => ?_⟩
    · have hs : (u : Fin 3 → ℝ) 0 + (u : Fin 3 → ℝ) 1 + (u : Fin 3 → ℝ) 2 = 1 :=
        idealTriangle_sum u.2 0
      obtain ⟨-, a1, a2⟩ := DiagonalExchange.pieceA_coords 2 0 hu
      obtain ⟨b0, b1, -, -⟩ := square_faceMap_coords u
      obtain ⟨-, -, c0, c1⟩ := square_faceMap_coords (DiagonalExchange.pieceA 2 0 u)
      obtain ⟨d0, d1⟩ := squareRot_coords (square.faceMap 1 (DiagonalExchange.pieceA 2 0 u))
      have a1' : (DiagonalExchange.pieceA 2 0 u : Fin 3 → ℝ) 1 = (u : Fin 3 → ℝ) 2 := a1
      have a2' : (DiagonalExchange.pieceA 2 0 u : Fin 3 → ℝ) 2 =
          (u : Fin 3 → ℝ) 0 - (u : Fin 3 → ℝ) 2 := a2
      refine square_ext_real (b0.trans (Eq.trans ?_ d0.symm)) (b1.trans (Eq.trans ?_ d1.symm))
      · rw [c1, a1', a2']
        linarith
      · rw [c0, a1']
    · have hs : (u : Fin 3 → ℝ) 0 + (u : Fin 3 → ℝ) 1 + (u : Fin 3 → ℝ) 2 = 1 :=
        idealTriangle_sum u.2 0
      obtain ⟨a0, -, a2⟩ := DiagonalExchange.pieceA_coords 2 2 hu
      obtain ⟨b0, b1, -, -⟩ := square_faceMap_coords (DiagonalExchange.pieceA 2 2 u)
      obtain ⟨c0, c1, -, -⟩ := square_faceMap_coords u
      obtain ⟨d0, d1⟩ := squareRot_coords (square.faceMap 0 u)
      have a0' : (DiagonalExchange.pieceA 2 2 u : Fin 3 → ℝ) 2 =
          (u : Fin 3 → ℝ) 2 + (u : Fin 3 → ℝ) 1 := a0
      have a2' : (DiagonalExchange.pieceA 2 2 u : Fin 3 → ℝ) 1 =
          (u : Fin 3 → ℝ) 0 - (u : Fin 3 → ℝ) 2 := a2
      refine square_ext_real (d0.trans (Eq.trans ?_ b0.symm)) (d1.trans (Eq.trans ?_ b1.symm))
      · rw [c1, a0', a2']
        linarith
      · rw [c0, a0']
        ring
    · fin_cases f
      · exact absurd rfl hx
      · exact absurd rfl hy

/-! ### The once-punctured torus -/

/-- Example and non-example (the once-punctured torus). Glue two triangles with the sides
`0, 1, 2` into the once-punctured torus, with the distinguished corners at the two ends `A` of
the edge `0`.  The move along this edge has a result `τ'`, and the two triangles of `τ'` have the
same three sides.  Exchange the names of these two triangles, and let the distinguished corners
have the same numbers as before: the triangulation `τ''` that arises has the sides of the faces,
the edges and the corner numbers of `τ'`, but other corners are distinguished in it, and it is not
a result of the move. -/
theorem exists_not_isElementaryMove_torus :
    ∃ τ τ' τ'' : DecoratedIdealTriangulation
        (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3),
      (τ.side = fun _ k => k) ∧ τ.IsElementaryMove τ' 0 0 1 0 ∧ τ'.side 0 = τ'.side 1 ∧
        τ''.side = τ'.side ∧ (∀ e, τ''.edgeSet e = τ'.edgeSet e) ∧ τ''.corner = τ'.corner ∧
        τ''.faceMap 0 = τ'.faceMap 1 ∧ τ''.faceMap 1 = τ'.faceMap 0 ∧
        ¬ τ.IsElementaryMove τ'' 0 0 1 0 := by
  let T : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3) :=
    ofSide (fun _ k => k) (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide)
  obtain ⟨τ', h, -⟩ := exists_isElementaryMove
    (⟨T, ![1, 0]⟩ : DecoratedIdealTriangulation _ (Fin 2) (Fin 3)) (x := 0) (y := 1) (k := 0)
    (l := 0) (by decide) rfl rfl rfl
  have hside : τ'.side = fun _ => ![0, 2, 1] := by
    rw [h.2.1.2.2.1]
    funext f k
    change flipSide (fun (_ : Fin 2) (k : Fin 3) => k) 0 0 1 0 f k = _
    revert f k
    decide
  refine ⟨⟨T, ![1, 0]⟩, τ', ⟨τ'.toIdealTriangulation.reindexBoth (Equiv.swap 0 1) (Equiv.refl _),
    τ'.corner⟩, rfl, h, by rw [hside], ?_, reindexBoth_edgeSet _ _ _, rfl, rfl, rfl, fun h' => ?_⟩
  · funext f k
    show τ'.side _ _ = _
    rw [hside]
  · -- otherwise both triangles of `τ'` would have a corner at the corner `A` of the square
    have h1 := (cornerGerm_of_isElementaryMove h').1.1
    rw [← (cornerGerm_of_isElementaryMove h).1.1] at h1
    have h2 : cornerGerm τ'.toIdealTriangulation 0 (0 + 2) ≤
        cornerGerm τ'.toIdealTriangulation 1 (0 + 2) := h1.le
    exact absurd (CornerGerm.cornerGerm_le_cornerGerm_iff.1 h2).1 (by decide)

end ElementaryMoveSanity
