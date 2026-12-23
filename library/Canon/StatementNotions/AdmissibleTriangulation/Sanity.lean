/-
Tests of admissible triangulations.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Cocycles
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Vanishing
import Canon.QuantumTeichmuller.PartitionFunction.Sanity
import Canon.StatementNotions.AdmissibleTriangulation

/-!
# Tests of admissible triangulations

The triangulated complements of the trefoil and of the figure-eight knot, one-vertex triangulations
of the 3-sphere and of real projective space and a tetrahedron, with two sides glued or with none,
are admissible, the 3-sphere with four vertices and a ball with a vertex inside are not.
-/

noncomputable section

open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open TuraevViro (TetEdge)

namespace StatementNotions

variable {X : OrderedTriangulation}

/-- A triangulation is admissible if and only if zero is its only relative cocycle. -/
theorem isAdmissibleTriangulation_iff :
    IsAdmissibleTriangulation X ↔ ∀ w, IsRelativeCocycle X w → w = 0 :=
  ⟨fun h _ => h.eq_zero, isAdmissibleTriangulation_of_forall_eq_zero⟩

/-- The values of a relative cocycle on the edges of a tetrahedron. -/
theorem IsRelativeCocycle.tetrahedron {w : X.Edge → ℤ} (hw : IsRelativeCocycle X w) (t : X.Tet) :
    w (X.edge t e02) = w (X.edge t e01) + w (X.edge t e12) ∧
      w (X.edge t e03) = w (X.edge t e01) + w (X.edge t e13) ∧
      w (X.edge t e03) = w (X.edge t e02) + w (X.edge t e23) ∧
      w (X.edge t e13) = w (X.edge t e12) + w (X.edge t e23) :=
  ⟨hw.1 t 0 1 2 (by decide) (by decide), hw.1 t 0 1 3 (by decide) (by decide),
    hw.1 t 0 2 3 (by decide) (by decide), hw.1 t 1 2 3 (by decide) (by decide)⟩

/-- A function on the edges is zero if it is so on the six edges of each tetrahedron. -/
theorem eq_zero_of_six {w : X.Edge → ℤ} (h : ∀ t, w (X.edge t e01) = 0 ∧ w (X.edge t e02) = 0 ∧
    w (X.edge t e03) = 0 ∧ w (X.edge t e12) = 0 ∧ w (X.edge t e13) = 0 ∧ w (X.edge t e23) = 0) :
    w = 0 := by
  funext e
  induction e using Quot.ind with
  | mk x =>
    obtain ⟨t, s⟩ := x
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h t
    rcases six s with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h1, h2, h3, h4, h5, h6]

/-- The triangulation of the complement of the trefoil is admissible. -/
theorem isAdmissibleTriangulation_trefoil : IsAdmissibleTriangulation trefoil := by
  refine isAdmissibleTriangulation_of_forall_eq_zero fun w hw => eq_zero_of_six fun t => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hw.tetrahedron t
  have cl : ∀ s : TetEdge, s ≠ e03 → w (trefoil.edge t s) = w (trefoil.edge t e01) :=
    fun s h => congrArg w ((trefoil_edge_eq_iff t t s e01).2 (by
      unfold trefoilClass; revert s; decide))
  have := cl e02 (by decide)
  have := cl e12 (by decide)
  have := cl e13 (by decide)
  have := cl e23 (by decide)
  omega

/-- The triangulation of the complement of the figure-eight knot is admissible. -/
theorem isAdmissibleTriangulation_figureEight : IsAdmissibleTriangulation figureEight := by
  refine isAdmissibleTriangulation_of_forall_eq_zero fun w hw => eq_zero_of_six fun t => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hw.tetrahedron t
  have cl : ∀ s s' : TetEdge, (∀ t, figureEightClass t s.1 = figureEightClass t s'.1) →
      w (figureEight.edge t s) = w (figureEight.edge t s') :=
    fun s s' h => congrArg w ((figureEight_edge_eq_iff t t s s').2 (h t))
  have := cl e01 e03 (by unfold figureEightClass; decide)
  have := cl e01 e23 (by unfold figureEightClass; decide)
  have := cl e02 e12 (by unfold figureEightClass; decide)
  have := cl e02 e13 (by unfold figureEightClass; decide)
  omega

/-- The one-vertex triangulation of the 3-sphere by one tetrahedron is admissible. -/
theorem isAdmissibleTriangulation_trefoilH : IsAdmissibleTriangulation trefoilH := by
  refine isAdmissibleTriangulation_of_forall_eq_zero fun w hw => eq_zero_of_six fun t => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hw.tetrahedron t
  have cl : ∀ s : TetEdge, s ≠ e03 → w (trefoilH.edge t s) = w (trefoilH.edge t e01) :=
    fun s h => congrArg w ((trefoilH_edge_eq_iff t t s e01).2 (by
      unfold trefoilHClass; revert s; decide))
  have := cl e02 (by decide)
  have := cl e12 (by decide)
  have := cl e13 (by decide)
  have := cl e23 (by decide)
  omega

/-- Two positive tetrahedra with one vertex, glued to a closed manifold in which an edge has order
two: real projective space. -/
@[reducible] def projectiveSpace : OrderedTriangulation where
  Tet := Fin 2
  sign := ![1, 1]
  partner := fun (t, i) =>
    ![![(0, 3), (1, 0), (1, 3), (0, 0)], ![(0, 1), (1, 2), (1, 1), (0, 2)]] t i
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- **The coefficients are integral**: a one-vertex triangulation of real projective space is
admissible, though an edge has order two. -/
theorem isAdmissibleTriangulation_projectiveSpace :
    IsAdmissibleTriangulation projectiveSpace := by
  refine isAdmissibleTriangulation_of_forall_eq_zero fun w hw => eq_zero_of_six fun t => ?_
  have glue (t u : Fin 2) (s s' : TetEdge) (i : Fin 4) (j k : Fin 3)
      (h : projectiveSpace.partner (t, i) ≠ (t, i) ∧ (projectiveSpace.partner (t, i)).1 = u ∧
        s.1 = {i.succAbove j, i.succAbove k} ∧
        s'.1 = {(projectiveSpace.partner (t, i)).2.succAbove j,
          (projectiveSpace.partner (t, i)).2.succAbove k}) :
      w (projectiveSpace.edge t s) = w (projectiveSpace.edge u s') :=
    congrArg w (edge_eq_of_glue (X := projectiveSpace) t u s s' i j k h.1 h.2.1 h.2.2.1 h.2.2.2)
  have h0 := hw.tetrahedron 0
  have h1 := hw.tetrahedron 1
  have := glue 0 0 e12 e01 0 0 1 (by decide)
  have := glue 0 0 e13 e02 0 0 2 (by decide)
  have := glue 0 1 e01 e01 2 0 1 (by decide)
  have := glue 0 1 e03 e02 2 0 2 (by decide)
  have := glue 0 1 e03 e13 1 0 2 (by decide)
  have := glue 1 1 e02 e01 1 0 1 (by decide)
  obtain rfl | rfl : t = (0 : Fin 2) ∨ t = (1 : Fin 2) := by revert t; decide
  all_goals omega

/-- A function on the edges that vanishes on the boundary is zero on the sides that are not
glued. -/
theorem IsRelativeCocycle.eq_zero_of_partner {w : X.Edge → ℤ} (hw : IsRelativeCocycle X w)
    {t : X.Tet} {i : Fin 4} (hi : X.partner (t, i) = (t, i)) (s : TetEdge) (hs : i ∉ s.1) :
    w (X.edge t s) = 0 :=
  hw.2 _ fun h => h t i s hi hs rfl

/-- A tetrahedron with two sides glued is admissible. -/
theorem isAdmissibleTriangulation_oneGluing : IsAdmissibleTriangulation oneGluing := by
  refine isAdmissibleTriangulation_of_forall_eq_zero fun w hw => eq_zero_of_six fun t => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hw.tetrahedron t
  have h5 : ∀ t, oneGluing.partner (t, 2) = (t, 2) := by decide
  have h6 : ∀ t, oneGluing.partner (t, 3) = (t, 3) := by decide
  have := hw.eq_zero_of_partner (h5 t) e01 (by decide)
  have := hw.eq_zero_of_partner (h5 t) e03 (by decide)
  have := hw.eq_zero_of_partner (h5 t) e13 (by decide)
  have := hw.eq_zero_of_partner (h6 t) e02 (by decide)
  have := hw.eq_zero_of_partner (h6 t) e12 (by decide)
  omega

/-- A single tetrahedron is admissible. -/
theorem isAdmissibleTriangulation_tetrahedron (ε : ℤˣ) :
    IsAdmissibleTriangulation (tetrahedron ε) := by
  refine isAdmissibleTriangulation_of_forall_eq_zero fun w hw => eq_zero_of_six fun t => ?_
  have h (i : Fin 4) := hw.eq_zero_of_partner (t := t) (i := i) rfl
  exact ⟨h 2 _ (by decide), h 1 _ (by decide), h 1 _ (by decide), h 0 _ (by decide),
    h 0 _ (by decide), h 0 _ (by decide)⟩

/-- A triangulation whose sides are glued to sides with the same index is not admissible if its last
vertices lie inside, that is, if only sides opposite to last vertices are not glued. -/
theorem not_isAdmissibleTriangulation_of_partner (t : X.Tet)
    (h : ∀ s, (X.partner s).2 = s.2) (h' : ∀ s, X.partner s = s → s.2 = 3) :
    ¬ IsAdmissibleTriangulation X := fun hX => by
  let w : X.Edge → ℤ := Quot.lift
    (fun x : X.Tet × TetEdge => if (3 : Fin 4) ∈ x.2.1 then 1 else 0) (by
      rintro ⟨t, s⟩ ⟨u, s'⟩ ⟨i, j, k, -, -, h1, h2⟩
      have : s.1 = s'.1 := h1.trans (h2.trans (by rw [h])).symm
      simp only [this])
  have hw : IsRelativeCocycle X w := by
    refine ⟨fun t a b c hab hbc => ?_, fun e he => ?_⟩
    · show (if (3 : Fin 4) ∈ ({a, c} : Finset (Fin 4)) then (1 : ℤ) else 0) =
        (if (3 : Fin 4) ∈ ({a, b} : Finset (Fin 4)) then 1 else 0) +
          if (3 : Fin 4) ∈ ({b, c} : Finset (Fin 4)) then 1 else 0
      revert a b c
      decide
    · simp only [OrderedTriangulation.IsInternalEdge, not_forall, not_not] at he
      obtain ⟨t, i, s, hi, hs, rfl⟩ := he
      exact if_neg ((h' (t, i) hi : i = 3) ▸ hs)
  exact one_ne_zero (congrFun (hX.eq_zero hw) (X.edge t e03) : (1 : ℤ) = 0)

/-- Two tetrahedra glued along all their sides, a 3-sphere with four vertices, are not
admissible. -/
theorem not_isAdmissibleTriangulation_doubled : ¬ IsAdmissibleTriangulation doubled :=
  not_isAdmissibleTriangulation_of_partner (0 : Fin 2) (fun _ => rfl) (by decide)

/-- Two tetrahedra glued along the three sides at their last vertices. -/
@[reducible] def twoTetrahedraCone : OrderedTriangulation where
  Tet := Fin 2
  sign := ![1, -1]
  partner := fun (t, i) => if i = 3 then (t, i) else (t.rev, i)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- Two tetrahedra glued along the three sides at their last vertices, a ball with one vertex in its
interior, are not admissible. -/
theorem not_isAdmissibleTriangulation_cone : ¬ IsAdmissibleTriangulation twoTetrahedraCone :=
  not_isAdmissibleTriangulation_of_partner (0 : Fin 2) (by decide) (by decide)

end StatementNotions

end
