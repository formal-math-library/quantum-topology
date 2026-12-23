/-
Tests of the ordered triangulations and their shape structures.
-/
import Canon.QuantumTeichmuller.OrderedTriangulation
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Tests of ordered triangulations

The examples are those of Andersen and Kashaev: one tetrahedron alone, one tetrahedron with one
identification of two of its sides, the one-vertex H-triangulation of the trefoil knot by one
tetrahedron, and the ideal triangulations of the complements of the trefoil and of the figure-eight
knot by two tetrahedra.  Their faces, edges and weights are computed.  Disjoint unions exist, and so
does the triangulation without tetrahedra.  A closed ordered triangulation is compared with the
triangulations by glued tetrahedra.
-/

noncomputable section

open TuraevViro

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The edge from the vertex `0` to the vertex `1`. -/
abbrev e01 : TetEdge := ⟨{0, 1}, rfl⟩
/-- The edge from the vertex `0` to the vertex `2`. -/
abbrev e02 : TetEdge := ⟨{0, 2}, rfl⟩
/-- The edge from the vertex `0` to the vertex `3`. -/
abbrev e03 : TetEdge := ⟨{0, 3}, rfl⟩
/-- The edge from the vertex `1` to the vertex `2`. -/
abbrev e12 : TetEdge := ⟨{1, 2}, rfl⟩
/-- The edge from the vertex `1` to the vertex `3`. -/
abbrev e13 : TetEdge := ⟨{1, 3}, rfl⟩
/-- The edge from the vertex `2` to the vertex `3`. -/
abbrev e23 : TetEdge := ⟨{2, 3}, rfl⟩

lemma six : ∀ s : TetEdge, s = e01 ∨ s = e02 ∨ s = e03 ∨ s = e12 ∨ s = e13 ∨ s = e23 := by
  decide

lemma sum_six {α : Type*} [AddCommMonoid α] (g : TetEdge → α) :
    ∑ s, g s = g e01 + g e02 + g e03 + g e12 + g e13 + g e23 := by
  have h : (Finset.univ : Finset TetEdge) = {e01, e02, e03, e12, e13, e23} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  abel

/-- The indices of the six edges: opposite edges have the same one. -/
theorem parameterIndex_six :
    [e01, e02, e03, e12, e13, e23].map TetEdge.parameterIndex = [0, 1, 2, 2, 1, 0] := by
  decide

lemma edge_eq_of_glue (t u : X.Tet) (s s' : TetEdge) (i : Fin 4) (j k : Fin 3)
    (hp : X.partner (t, i) ≠ (t, i)) (hu : (X.partner (t, i)).1 = u)
    (hs : s.1 = {i.succAbove j, i.succAbove k})
    (hs' : s'.1 = {(X.partner (t, i)).2.succAbove j, (X.partner (t, i)).2.succAbove k}) :
    X.edge t s = X.edge u s' :=
  Quot.sound ⟨i, j, k, hp, hu.symm, hs, hs'⟩

lemma eq_of_edge_eq {β : Type*} (f : X.Tet → Finset (Fin 4) → β)
    (h : ∀ t i j k, X.partner (t, i) ≠ (t, i) →
      f t {i.succAbove j, i.succAbove k} = f (X.partner (t, i)).1
        {(X.partner (t, i)).2.succAbove j, (X.partner (t, i)).2.succAbove k})
    {t t' : X.Tet} {s s' : TetEdge} (he : X.edge t s = X.edge t' s') : f t s.1 = f t' s'.1 :=
  congrArg (Quot.lift (fun x : X.Tet × TetEdge => f x.1 x.2.1) fun x y hxy => by
    obtain ⟨i, j, k, hp, hu, hx, hy⟩ := hxy
    rw [hu, hx, hy]
    exact h x.1 i j k hp) he

lemma index01 : TetEdge.parameterIndex e01 = 0 := by decide

lemma index02 : TetEdge.parameterIndex e02 = 1 := by decide

lemma index03 : TetEdge.parameterIndex e03 = 2 := by decide

lemma index12 : TetEdge.parameterIndex e12 = 2 := by decide

lemma index13 : TetEdge.parameterIndex e13 = 1 := by decide

lemma index23 : TetEdge.parameterIndex e23 = 0 := by decide

/-! ## Faces, signs and the general properties -/

/-- Two sides form the same face exactly when they are equal or glued. -/
theorem face_eq_iff (X : OrderedTriangulation) (t u : X.Tet) (i k : Fin 4) :
    X.face t i = X.face u k ↔ (u, k) = (t, i) ∨ (u, k) = X.partner (t, i) := by
  constructor
  · intro h
    have key : ∀ a b : X.Tet × Fin 4, Relation.EqvGen (fun s s' => X.partner s = s') a b →
        b = a ∨ b = X.partner a := by
      intro a b hab
      induction hab with
      | rel a b h => exact Or.inr h.symm
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with h | h
        · exact Or.inl h.symm
        · exact Or.inr (by rw [h, X.partner_involutive])
      | trans a b c _ _ h₁ h₂ =>
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact Or.inl (h₂.trans h₁)
        · exact Or.inr (by rw [h₂, h₁])
        · exact Or.inr (h₂.trans h₁)
        · exact Or.inl (by rw [h₂, h₁, X.partner_involutive])
    exact key _ _ (Quot.eqvGen_exact h)
  · rintro (h | h)
    · rw [face, face, h]
    · exact Quot.sound h.symm

/-- Glued sides have opposite signs, so of two glued sides one is positive and one negative. -/
theorem sideSign_partner (X : OrderedTriangulation) {s : X.Tet × Fin 4} (h : X.partner s ≠ s) :
    X.sideSign (X.partner s) = -X.sideSign s :=
  X.sign_partner s h

/-- A triangulation is closed exactly when it has no boundary faces. -/
theorem isClosed_iff_isEmpty_boundaryFace (X : OrderedTriangulation) :
    X.IsClosed ↔ IsEmpty X.BoundaryFace :=
  ⟨fun h => ⟨fun s => h s.1 s.2⟩, fun h s hs => h.false ⟨s, hs⟩⟩

/-- The three edges of a boundary side are not internal. -/
theorem not_isInternalEdge_of_side (X : OrderedTriangulation) (t : X.Tet) (i : Fin 4)
    (hs : X.partner (t, i) = (t, i)) (j k : Fin 3) (hjk : j ≠ k) :
    ¬ X.IsInternalEdge (X.edge t ⟨{i.succAbove j, i.succAbove k},
      Finset.card_pair (Fin.succAbove_right_injective.ne hjk)⟩) :=
  fun h => h t i _ hs (by simp [Fin.ne_succAbove i]) rfl

/-- All edges are internal exactly when the triangulation is closed, so only a closed one can be
fully balanced. -/
theorem forall_isInternalEdge_iff_isClosed (X : OrderedTriangulation) :
    (∀ e, X.IsInternalEdge e) ↔ X.IsClosed :=
  ⟨fun h s hs => not_isInternalEdge_of_side X s.1 s.2 hs 0 1 (by decide) (h _),
    fun h _ t i _ ht => absurd ht (h (t, i))⟩

/-- Across a gluing, the edge from the `j`-th to the `k`-th vertex of a side is the edge from the
`j`-th to the `k`-th vertex of the side glued to it. -/
theorem edge_eq_of_glued_side (X : OrderedTriangulation) (t : X.Tet) (i : Fin 4)
    (hp : X.partner (t, i) ≠ (t, i)) (j k : Fin 3) (hjk : j ≠ k) :
    X.edge t ⟨{i.succAbove j, i.succAbove k},
        Finset.card_pair (Fin.succAbove_right_injective.ne hjk)⟩ =
      X.edge (X.partner (t, i)).1
        ⟨{(X.partner (t, i)).2.succAbove j, (X.partner (t, i)).2.succAbove k},
          Finset.card_pair (Fin.succAbove_right_injective.ne hjk)⟩ :=
  edge_eq_of_glue t _ _ _ i j k hp rfl rfl rfl

/-- Two sides of the same tetrahedron can only be glued if exactly one of their opposite vertices
is even: the gluing of the sides opposite to `0` and `2` is not allowed. -/
theorem self_gluing_parity (X : OrderedTriangulation) (t : X.Tet) :
    X.partner (t, 0) ≠ (t, 2) ∧ X.partner (t, 1) ≠ (t, 3) := by
  constructor <;> intro h <;>
    have := X.sign_partner _ (by rw [h]; simp) <;> rw [h] at this <;>
    rcases Int.units_eq_one_or (X.sign t) with e | e <;> simp [e] at this <;>
      exact absurd this (by decide)

/-- Tetrahedra glued along sides opposite to equal vertices have opposite signs. -/
theorem sign_of_same_index (X : OrderedTriangulation) {t u : X.Tet} {i : Fin 4}
    (h : X.partner (t, i) = (u, i)) (hne : u ≠ t) : X.sign u = -X.sign t := by
  have := X.sign_partner (t, i) (by rw [h]; simpa using hne)
  rw [h] at this
  rcases Int.units_eq_one_or (X.sign t) with e | e <;>
    rcases Int.units_eq_one_or (X.sign u) with e' | e' <;>
    rcases neg_one_pow_eq_or ℤˣ (i : ℕ) with e'' | e'' <;> simp_all

/-- The weights of all edges add up to `2π` for every tetrahedron. -/
theorem sum_weight (α : X.Shape) : ∑ e, α.weight e = 2 * Real.pi * Fintype.card X.Tet := by
  classical
  unfold Shape.weight
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  have h : ∀ t, ∑ s : TetEdge, α.angle t s.parameterIndex = 2 * Real.pi := by
    intro t
    have := α.sum_angle t
    rw [Fin.sum_univ_three] at this
    rw [sum_six]
    simp only [index01, index02, index03, index12, index13, index23]
    linarith
  simp [h, Finset.sum_const, mul_comm]

/-- The shape structures are exactly the assignments of positive numbers to the six edges of each
tetrahedron whose sums at the four vertices are `π`. -/
theorem shape_iff_vertex_sums (g : X.Tet → TetEdge → ℝ) :
    (∃! α : X.Shape, ∀ t s, α.angle t s.parameterIndex = g t s) ↔
      ∀ t, (∀ s, 0 < g t s) ∧ g t e01 + g t e02 + g t e03 = Real.pi ∧
        g t e01 + g t e12 + g t e13 = Real.pi ∧ g t e02 + g t e12 + g t e23 = Real.pi ∧
        g t e03 + g t e13 + g t e23 = Real.pi := by
  constructor
  · rintro ⟨α, hα, -⟩ t
    have h := α.sum_angle t
    rw [Fin.sum_univ_three] at h
    refine ⟨fun s => hα t s ▸ α.angle_pos _ _, ?_, ?_, ?_, ?_⟩ <;>
      simp only [← hα, index01, index02, index03, index12, index13, index23] <;> linarith
  · intro h
    refine ⟨⟨fun t => ![g t e01, g t e02, g t e03], fun t j => ?_, fun t => ?_⟩, ?_, ?_⟩
    · fin_cases j <;> simp <;> exact (h t).1 _
    · rw [Fin.sum_univ_three]
      simpa using (h t).2.1
    · intro t s
      obtain ⟨-, h0, h1, h2, h3⟩ := h t
      rcases six s with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [index01, index02, index03, index12, index13, index23] <;> simp <;> linarith
    · rintro ⟨a, b, c⟩ hβ
      simp only [Shape.mk.injEq]
      funext t j
      fin_cases j
      · simpa [index01] using hβ t e01
      · simpa [index02] using hβ t e02
      · simpa [index03] using hβ t e03

/-- Every triangulation has the shape with all angles `π / 3`. -/
def regularShape (X : OrderedTriangulation) : X.Shape where
  angle _ _ := Real.pi / 3
  angle_pos _ _ := div_pos Real.pi_pos (by norm_num)
  sum_angle _ := by simp; ring

/-- Shape structures always exist. -/
theorem exists_shape (X : OrderedTriangulation) : Nonempty X.Shape :=
  ⟨regularShape X⟩

/-- A degenerate choice of angles is not a shape. -/
theorem no_flat_shape (α : X.Shape) (t : X.Tet) : α.angle t ≠ ![Real.pi, 0, 0] := fun h => by
  simpa [h] using α.angle_pos t 1

/-- The one-vertex H-triangulation of the trefoil in the 3-sphere: one positive tetrahedron, the
side opposite to `i` glued to the side opposite to `3 - i`. -/
@[reducible] def trefoilH : OrderedTriangulation where
  Tet := Fin 1
  sign := ![1]
  partner := fun (t, i) => (t, i.rev)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The class of an edge of a tetrahedron in `trefoilH`. -/
def trefoilHClass : Fin 1 → Finset (Fin 4) → Bool :=
  fun _ s => decide (s = {0, 3})

theorem trefoilH_edge_eq_iff (t u : Fin 1) (s s' : TetEdge) :
    trefoilH.edge t s = trefoilH.edge u s' ↔
      trefoilHClass t s.1 = trefoilHClass u s'.1 := by
  refine ⟨fun h => eq_of_edge_eq (X := trefoilH) trefoilHClass
    (by unfold trefoilHClass; decide) h, fun h => ?_⟩
  have h012 : trefoilH.edge 0 e12 = trefoilH.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoilH) 0 0 e01 e12 3 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h002 : trefoilH.edge 0 e02 = trefoilH.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoilH) 0 0 e01 e02 2 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h023 : trefoilH.edge 0 e23 = trefoilH.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoilH) 0 0 e12 e23 3 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h012
  have h013 : trefoilH.edge 0 e13 = trefoilH.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoilH) 0 0 e02 e13 3 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h002
  obtain rfl : t = 0 := Subsingleton.elim _ _
  obtain rfl : u = 0 := Subsingleton.elim _ _
  rcases six s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases six s' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd h (by unfold trefoilHClass; decide)
      | rfl
      | simp [h012, h002, h023, h013]

/-- The triangulation of the complement of the trefoil: two positive tetrahedra, the side opposite
to `i` of one glued to the side opposite to `3 - i` of the other. -/
@[reducible] def trefoil : OrderedTriangulation where
  Tet := Fin 2
  sign := ![1, 1]
  partner := fun (t, i) => (t.rev, i.rev)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The class of an edge of a tetrahedron in `trefoil`. -/
def trefoilClass : Fin 2 → Finset (Fin 4) → Bool :=
  fun _ s => decide (s = {0, 3})

theorem trefoil_edge_eq_iff (t u : Fin 2) (s s' : TetEdge) :
    trefoil.edge t s = trefoil.edge u s' ↔
      trefoilClass t s.1 = trefoilClass u s'.1 := by
  refine ⟨fun h => eq_of_edge_eq (X := trefoil) trefoilClass
    (by unfold trefoilClass; decide) h, fun h => ?_⟩
  have h103 : trefoil.edge 1 e03 = trefoil.edge 0 e03 :=
    (edge_eq_of_glue (X := trefoil) 0 1 e03 e03 1 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h102 : trefoil.edge 1 e02 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 0 1 e01 e02 2 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h112 : trefoil.edge 1 e12 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 0 1 e01 e12 3 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h013 : trefoil.edge 0 e13 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 1 0 e02 e13 3 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h102
  have h023 : trefoil.edge 0 e23 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 1 0 e12 e23 3 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h112
  have h123 : trefoil.edge 1 e23 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 0 1 e13 e23 2 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h013
  have h113 : trefoil.edge 1 e13 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 0 1 e23 e13 1 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h023
  have h012 : trefoil.edge 0 e12 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 1 0 e23 e12 0 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h123
  have h002 : trefoil.edge 0 e02 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 1 0 e13 e02 0 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h113
  have h101 : trefoil.edge 1 e01 = trefoil.edge 0 e01 :=
    (edge_eq_of_glue (X := trefoil) 0 1 e12 e01 0 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h012
  fin_cases t <;> fin_cases u <;>
    rcases six s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases six s' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd h (by unfold trefoilClass; decide)
      | rfl
      | simp [h103, h102, h112, h013, h023, h123, h113, h012, h002, h101]

/-- The triangulation of the complement of the figure-eight knot: a positive and a negative
tetrahedron, the sides opposite to `0, 1, 2, 3` of one glued to those opposite to `2, 3, 0, 1` of
the other. -/
@[reducible] def figureEight : OrderedTriangulation where
  Tet := Fin 2
  sign := ![1, -1]
  partner := fun (t, i) => (t.rev, i + 2)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The class of an edge of a tetrahedron in `figureEight`. -/
def figureEightClass : Fin 2 → Finset (Fin 4) → Bool :=
  fun t s => decide (s ∈
    (![[{0, 1}, {0, 3}, {2, 3}], [{0, 2}, {1, 2}, {1, 3}]] t : List (Finset (Fin 4))))

theorem figureEight_edge_eq_iff (t u : Fin 2) (s s' : TetEdge) :
    figureEight.edge t s = figureEight.edge u s' ↔
      figureEightClass t s.1 = figureEightClass u s'.1 := by
  refine ⟨fun h => eq_of_edge_eq (X := figureEight) figureEightClass
    (by unfold figureEightClass; decide) h, fun h => ?_⟩
  have h112 : figureEight.edge 1 e12 = figureEight.edge 0 e01 :=
    (edge_eq_of_glue (X := figureEight) 0 1 e01 e12 2 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h102 : figureEight.edge 1 e02 = figureEight.edge 0 e01 :=
    (edge_eq_of_glue (X := figureEight) 0 1 e01 e02 3 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h023 : figureEight.edge 0 e23 = figureEight.edge 0 e01 :=
    (edge_eq_of_glue (X := figureEight) 1 0 e12 e23 3 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h112
  have h003 : figureEight.edge 0 e03 = figureEight.edge 0 e01 :=
    (edge_eq_of_glue (X := figureEight) 1 0 e02 e03 3 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h102
  have h113 : figureEight.edge 1 e13 = figureEight.edge 0 e01 :=
    (edge_eq_of_glue (X := figureEight) 0 1 e23 e13 0 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h023
  have h101 : figureEight.edge 1 e01 = figureEight.edge 0 e02 :=
    (edge_eq_of_glue (X := figureEight) 0 1 e02 e01 1 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h103 : figureEight.edge 1 e03 = figureEight.edge 0 e02 :=
    (edge_eq_of_glue (X := figureEight) 0 1 e02 e03 3 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h012 : figureEight.edge 0 e12 = figureEight.edge 0 e02 :=
    (edge_eq_of_glue (X := figureEight) 1 0 e01 e12 2 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h101
  have h013 : figureEight.edge 0 e13 = figureEight.edge 0 e02 :=
    (edge_eq_of_glue (X := figureEight) 1 0 e03 e13 2 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h103
  have h123 : figureEight.edge 1 e23 = figureEight.edge 0 e02 :=
    (edge_eq_of_glue (X := figureEight) 0 1 e12 e23 3 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h012
  fin_cases t <;> fin_cases u <;>
    rcases six s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases six s' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd h (by unfold figureEightClass; decide)
      | rfl
      | simp [h112, h102, h023, h003, h113, h101, h103, h012, h013, h123]

/-- One positive tetrahedron with its first two sides glued. -/
@[reducible] def oneGluing : OrderedTriangulation where
  Tet := Fin 1
  sign := ![1]
  partner := fun (t, i) => (t, ![1, 0, 2, 3] i)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The class of an edge of a tetrahedron in `oneGluing`. -/
def oneGluingClass : Fin 1 → Finset (Fin 4) → Fin 4 :=
  fun _ s => if s = {0, 1} then (0 : Fin 4) else if s = {2, 3} then 1
    else if (3 : Fin 4) ∈ s then 3 else 2

theorem oneGluing_edge_eq_iff (t u : Fin 1) (s s' : TetEdge) :
    oneGluing.edge t s = oneGluing.edge u s' ↔
      oneGluingClass t s.1 = oneGluingClass u s'.1 := by
  refine ⟨fun h => eq_of_edge_eq (X := oneGluing) oneGluingClass
    (by unfold oneGluingClass; decide) h, fun h => ?_⟩
  have h012 : oneGluing.edge 0 e12 = oneGluing.edge 0 e02 :=
    (edge_eq_of_glue (X := oneGluing) 0 0 e02 e12 1 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h013 : oneGluing.edge 0 e13 = oneGluing.edge 0 e03 :=
    (edge_eq_of_glue (X := oneGluing) 0 0 e03 e13 1 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm
  obtain rfl : t = 0 := Subsingleton.elim _ _
  obtain rfl : u = 0 := Subsingleton.elim _ _
  rcases six s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases six s' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd h (by unfold oneGluingClass; decide)
      | rfl
      | simp [h012, h013]

/-- One positive tetrahedron with its first and last sides glued. -/
@[reducible] def halfTrefoilH : OrderedTriangulation where
  Tet := Fin 1
  sign := ![1]
  partner := fun (t, i) => (t, ![3, 1, 2, 0] i)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The class of an edge of a tetrahedron in `halfTrefoilH`. -/
def halfTrefoilHClass : Fin 1 → Finset (Fin 4) → Fin 3 :=
  fun _ s => if s = {0, 3} then (0 : Fin 3) else if s = {0, 2} ∨ s = {1, 3} then 1 else 2

theorem halfTrefoilH_edge_eq_iff (t u : Fin 1) (s s' : TetEdge) :
    halfTrefoilH.edge t s = halfTrefoilH.edge u s' ↔
      halfTrefoilHClass t s.1 = halfTrefoilHClass u s'.1 := by
  refine ⟨fun h => eq_of_edge_eq (X := halfTrefoilH) halfTrefoilHClass
    (by unfold halfTrefoilHClass; decide) h, fun h => ?_⟩
  have h013 : halfTrefoilH.edge 0 e13 = halfTrefoilH.edge 0 e02 :=
    (edge_eq_of_glue (X := halfTrefoilH) 0 0 e02 e13 3 0 2 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h012 : halfTrefoilH.edge 0 e12 = halfTrefoilH.edge 0 e01 :=
    (edge_eq_of_glue (X := halfTrefoilH) 0 0 e01 e12 3 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h023 : halfTrefoilH.edge 0 e23 = halfTrefoilH.edge 0 e01 :=
    (edge_eq_of_glue (X := halfTrefoilH) 0 0 e12 e23 3 1 2 (by decide) (by decide)
      (by decide) (by decide)).symm.trans h012
  obtain rfl : t = 0 := Subsingleton.elim _ _
  obtain rfl : u = 0 := Subsingleton.elim _ _
  rcases six s with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases six s' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd h (by unfold halfTrefoilHClass; decide)
      | rfl
      | simp [h013, h012, h023]

/-- One positive tetrahedron with its first two and its last two sides glued: a triangulation of
the three-sphere with two vertices. -/
@[reducible] def twoVertexSphere : OrderedTriangulation where
  Tet := Fin 1
  sign := ![1]
  partner := fun (t, i) => (t, ![1, 0, 3, 2] i)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- One tetrahedron with no gluing at all. -/
@[reducible] def tetrahedron (ε : ℤˣ) : OrderedTriangulation where
  Tet := Fin 1
  sign _ := ε
  partner := id
  partner_involutive _ := rfl
  sign_partner _ h := absurd rfl h

/-! ## No tetrahedron, and several components -/

/-- The triangulation without tetrahedra is closed and has no edges. -/
theorem exists_isEmpty_tet :
    ∃ X : OrderedTriangulation, IsEmpty X.Tet ∧ X.IsClosed ∧ IsEmpty X.Edge :=
  ⟨{ Tet := Empty
     sign := fun t => t.elim
     partner := id
     partner_involutive := fun _ => rfl
     sign_partner := fun _ h => absurd rfl h },
    inferInstanceAs (IsEmpty Empty), fun s => s.1.elim, ⟨Quot.ind fun x => x.1.elim⟩⟩

/-- Two triangulations side by side are one triangulation, where each side is glued as before. -/
theorem exists_disjoint_union (X Y : OrderedTriangulation) :
    ∃ (Z : OrderedTriangulation) (f : X.Tet ⊕ Y.Tet ≃ Z.Tet),
      (∀ t i, Z.partner (f (.inl t), i) =
        (f (.inl (X.partner (t, i)).1), (X.partner (t, i)).2)) ∧
      ∀ t i, Z.partner (f (.inr t), i) = (f (.inr (Y.partner (t, i)).1), (Y.partner (t, i)).2) := by
  refine ⟨{
    Tet := X.Tet ⊕ Y.Tet
    sign := Sum.elim X.sign Y.sign
    partner := fun s => s.1.elim
      (fun t => (.inl (X.partner (t, s.2)).1, (X.partner (t, s.2)).2))
      fun t => (.inr (Y.partner (t, s.2)).1, (Y.partner (t, s.2)).2)
    partner_involutive := ?_
    sign_partner := ?_ }, Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨t | t, i⟩
    · simp [X.partner_involutive (t, i)]
    · simp [Y.partner_involutive (t, i)]
  · rintro ⟨t | t, i⟩ h
    · exact X.sign_partner (t, i) fun e => h (by simp [e])
    · exact Y.sign_partner (t, i) fun e => h (by simp [e])

/-! ## Values -/

/-- The faces of a positive tetrahedron opposite to `0` and `2` are outgoing, the other two
incoming; for a negative tetrahedron it is the other way round. -/
theorem tetrahedron_sideSign :
    List.ofFn (fun i => (tetrahedron 1).sideSign (0, i)) = [1, -1, 1, -1] ∧
      List.ofFn (fun i => (tetrahedron (-1)).sideSign (0, i)) = [-1, 1, -1, 1] := by
  decide

/-- A tetrahedron alone has four boundary faces, six edges, no internal edge, and is not closed;
the weight of an edge is its angle. -/
theorem tetrahedron_values (ε : ℤˣ) (α : (tetrahedron ε).Shape) :
    Nat.card (tetrahedron ε).BoundaryFace = 4 ∧ ¬ (tetrahedron ε).IsClosed ∧
      (∀ s s', (tetrahedron ε).edge 0 s = (tetrahedron ε).edge 0 s' → s = s') ∧
      (∀ e, ¬ (tetrahedron ε).IsInternalEdge e) ∧
      ∀ s, α.weight ((tetrahedron ε).edge 0 s) = α.angle 0 s.parameterIndex := by
  classical
  have inj : ∀ (t u : Fin 1) s s',
      (tetrahedron ε).edge t s = (tetrahedron ε).edge u s' → s = s' := fun t u s s' h =>
    Subtype.ext (eq_of_edge_eq (X := tetrahedron ε) (fun _ s => s)
      (fun _ _ _ _ hp => absurd rfl hp) h)
  refine ⟨?_, fun h => h (0, 0) rfl, inj 0 0, fun e he => ?_, fun s => ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv
      (p := fun s => (tetrahedron ε).partner s = s) fun _ => rfl)]
    simp
  · induction e using Quot.ind with
    | mk x =>
      obtain ⟨i, hi⟩ : ∃ i, i ∉ x.2.1 := by
        rcases six x.2 with h | h | h | h | h | h <;> rw [h] <;> decide
      exact he x.1 i x.2 rfl hi rfl
  · rw [Shape.weight, Finset.sum_eq_single (0, s)]
    · simp
    · rintro ⟨u, s'⟩ - hne
      rw [if_neg fun h => hne (by rw [inj u 0 s' s h, Subsingleton.elim u 0])]
    · simp

/-- In a single tetrahedron none of whose sides are glued, the weight of an edge is its angle. -/
theorem weight_lone : ∀ (X : OrderedTriangulation) (α : X.Shape) (t : X.Tet) (s : TetEdge),
    (∀ s, X.partner s = s) → Fintype.card X.Tet = 1 →
      α.weight (X.edge t s) = α.angle t s.parameterIndex := by
  intro X α t s hp hcard
  classical
  have : Subsingleton X.Tet := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  have inj : ∀ x : X.Tet × TetEdge, X.edge x.1 x.2 = X.edge t s → x = (t, s) := fun x hx =>
    Prod.ext (Subsingleton.elim _ _) (Subtype.ext (eq_of_edge_eq (X := X) (fun _ s => s)
      (fun _ _ _ _ h => absurd (hp _) h) hx))
  rw [Shape.weight, Finset.sum_eq_single (t, s) (fun b _ hb => if_neg fun he => hb (inj b he))
    (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl]

open Classical in
lemma weight_eq_sum {β : Type*} [DecidableEq β] (f : X.Tet → Finset (Fin 4) → β)
    (h : ∀ t u s s', X.edge t s = X.edge u s' ↔ f t s.1 = f u s'.1) (α : X.Shape) (t : X.Tet)
    (s : TetEdge) :
    α.weight (X.edge t s) =
      ∑ u, ∑ s' : TetEdge, if f u s'.1 = f t s.1 then α.angle u s'.parameterIndex else 0 := by
  rw [Shape.weight, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s' _ => by
    by_cases hu : f u s'.1 = f t s.1
    · rw [if_pos hu, if_pos ((h u t s' s).2 hu)]
    · rw [if_neg hu, if_neg (mt (h u t s' s).1 hu)]

/-- The H-triangulation of the trefoil is closed, and has two faces and two edges, of weights
`2πc` and `2π(1 - c)`, where `2πc` is the angle at the edge `03`. -/
theorem trefoilH_values (α : trefoilH.Shape) (c : ℝ) (hc : α.angle 0 2 = 2 * Real.pi * c) :
    trefoilH.IsClosed ∧ Nat.card trefoilH.Face = 2 ∧
      (∀ t s, trefoilH.edge t s = trefoilH.edge 0 e03 ∨
        trefoilH.edge t s = trefoilH.edge 0 e01) ∧
      α.weight (trefoilH.edge 0 e03) = 2 * Real.pi * c ∧
      α.weight (trefoilH.edge 0 e01) = 2 * Real.pi * (1 - c) := by
  have h := α.sum_angle 0
  rw [Fin.sum_univ_three] at h
  refine ⟨by unfold IsClosed; decide, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_eq_of_bijective (fun i : Fin 2 => trefoilH.face 0 (i.castLE (by norm_num))),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨fun i j hij => ?_, ?_⟩
    · revert hij; simp only [face_eq_iff]; revert i j; decide
    · rintro ⟨t, i⟩
      change ∃ j : Fin 2, trefoilH.face 0 _ = trefoilH.face t i
      simp only [face_eq_iff]
      revert t i; decide
  · intro t s
    simp only [trefoilH_edge_eq_iff]
    revert t s; unfold trefoilHClass; decide
  all_goals
    rw [weight_eq_sum trefoilHClass trefoilH_edge_eq_iff]
    simp +decide only [Fin.sum_univ_one, sum_six, trefoilHClass, index01, index02, index03,
      index12, index13, index23, if_true, if_false]
    linarith

/-- The complement of the trefoil: two edges, of weights `2π(c₁ + c₂)` and `2π(2 - c₁ - c₂)`. -/
theorem trefoil_weights (α : trefoil.Shape) :
    trefoil.IsClosed ∧ α.weight (trefoil.edge 0 e03) = α.angle 0 2 + α.angle 1 2 ∧
      α.weight (trefoil.edge 0 e01) = 4 * Real.pi - (α.angle 0 2 + α.angle 1 2) := by
  have h := α.sum_angle 0
  have h' := α.sum_angle 1
  rw [Fin.sum_univ_three] at h h'
  refine ⟨by unfold IsClosed; decide, ?_, ?_⟩
  all_goals
    rw [weight_eq_sum trefoilClass trefoil_edge_eq_iff]
    simp +decide only [Fin.sum_univ_two, sum_six, trefoilClass, index01, index02, index03,
      index12, index13, index23, if_true, if_false]
    linarith

/-- The complement of the figure-eight knot is closed and has two edges, `e₀` of weight
`2π(2a₊ + c₊ + 2b₋ + c₋)` and `e₁` with the rest; both are internal, and both are balanced for
the shape with all angles `π / 3`. -/
theorem figureEight_weights (α : figureEight.Shape) :
    figureEight.IsClosed ∧ (∀ e, figureEight.IsInternalEdge e) ∧
      (∀ t s, figureEight.edge t s = figureEight.edge 0 e01 ∨
        figureEight.edge t s = figureEight.edge 0 e02) ∧
      α.weight (figureEight.edge 0 e01) =
        2 * α.angle 0 0 + α.angle 0 2 + 2 * α.angle 1 1 + α.angle 1 2 ∧
      α.weight (figureEight.edge 0 e02) =
        4 * Real.pi - (2 * α.angle 0 0 + α.angle 0 2 + 2 * α.angle 1 1 + α.angle 1 2) ∧
      (regularShape figureEight).weight (figureEight.edge 0 e01) = 2 * Real.pi := by
  have h := α.sum_angle 0
  have h' := α.sum_angle 1
  rw [Fin.sum_univ_three] at h h'
  have hc : figureEight.IsClosed := by unfold IsClosed; decide
  refine ⟨hc, fun e t i s hb => absurd hb (hc _), ?_, ?_, ?_, ?_⟩
  · intro t s
    simp only [figureEight_edge_eq_iff]
    revert t s; unfold figureEightClass; decide
  all_goals
    rw [weight_eq_sum figureEightClass figureEight_edge_eq_iff]
    simp +decide only [Fin.sum_univ_two, sum_six, figureEightClass, index01, index02, index03,
      index12, index13, index23, if_true, if_false, regularShape]
    linarith

/-- The complement of the figure-eight knot has exactly two edges, and the tetrahedron alone has
six. -/
theorem natCard_edge :
    Nat.card (Edge figureEight) = 2 ∧ Nat.card (Edge (tetrahedron 1)) = 6 := by
  constructor
  · rw [← Nat.card_eq_of_bijective (fun i : Fin 2 => figureEight.edge 0 (![e01, e02] i)),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨fun i j hij => ?_, ?_⟩
    · revert hij; simp only [figureEight_edge_eq_iff]; revert i j; unfold figureEightClass; decide
    · rintro ⟨t, s⟩
      change ∃ i : Fin 2, figureEight.edge 0 _ = figureEight.edge t s
      simp only [figureEight_edge_eq_iff]
      revert t s; unfold figureEightClass; decide
  · rw [← Nat.card_eq_of_bijective (fun s : TetEdge => (tetrahedron 1).edge 0 s),
      Nat.card_eq_fintype_card]
    · decide
    · refine ⟨fun s s' h => Subtype.ext (eq_of_edge_eq (X := tetrahedron 1) (fun _ s => s)
        (fun _ _ _ _ hp => absurd rfl hp) h), ?_⟩
      rintro ⟨t, s⟩
      exact ⟨s, congrArg (fun u => (tetrahedron 1).edge u s) (Subsingleton.elim _ _)⟩

/-- The complements of the figure-eight knot and of the trefoil have four faces each, the sides
of one of their two tetrahedra. -/
theorem natCard_face_four :
    Nat.card (Face figureEight) = 4 ∧ Nat.card (Face trefoil) = 4 := by
  constructor
  · rw [← Nat.card_eq_of_bijective (fun i : Fin 4 => figureEight.face 0 i), Nat.card_fin]
    refine ⟨fun i j hij => ?_, ?_⟩
    · revert hij; simp only [face_eq_iff]; revert i j; decide
    · rintro ⟨t, i⟩
      change ∃ j : Fin 4, figureEight.face 0 _ = figureEight.face t i
      simp only [face_eq_iff]
      revert t i; decide
  · rw [← Nat.card_eq_of_bijective (fun i : Fin 4 => trefoil.face 0 i), Nat.card_fin]
    refine ⟨fun i j hij => ?_, ?_⟩
    · revert hij; simp only [face_eq_iff]; revert i j; decide
    · rintro ⟨t, i⟩
      change ∃ j : Fin 4, trefoil.face 0 _ = trefoil.face t i
      simp only [face_eq_iff]
      revert t i; decide

/-- Three tetrahedra around one edge: on the points `0, …, 4` the tetrahedra that contain `0` and
`1` and omit in turn `4`, `2` and `3`, the last with the opposite orientation, glued along the
three triangles through `0` and `1`. -/
@[reducible] def threeAround : OrderedTriangulation where
  Tet := Fin 3
  sign := ![1, 1, -1]
  partner := fun p =>
    (![![(0, 0), (0, 1), (1, 3), (2, 3)], ![(1, 0), (1, 1), (2, 2), (0, 2)],
      ![(2, 0), (2, 1), (1, 2), (0, 3)]] p.1 p.2 : Fin 3 × Fin 4)
  partner_involutive := by unfold Function.Involutive; decide
  sign_partner := by decide

/-- The pair of points of an edge of a tetrahedron in `threeAround`. -/
def threeAroundClass : Fin 3 → Finset (Fin 4) → Finset (Fin 5) :=
  fun t s => s.image ((![![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 1, 2, 4]] : Fin 3 → Fin 4 → Fin 5) t)

/-- Of three tetrahedra around one edge that edge is the only internal one, formed by the edge
`01` of each, with the sum of the three angles there as weight; the outer edges are in the
boundary. -/
theorem threeAround_values (α : threeAround.Shape) :
    (∀ t s, threeAround.IsInternalEdge (threeAround.edge t s) ↔ s = e01) ∧
      (∀ t, threeAround.edge t e01 = threeAround.edge 0 e01) ∧
      Nat.card threeAround.BoundaryFace = 6 ∧
      α.weight (threeAround.edge 0 e01) = α.angle 0 0 + α.angle 1 0 + α.angle 2 0 := by
  classical
  have h1 : threeAround.edge 1 e01 = threeAround.edge 0 e01 :=
    (edge_eq_of_glue (X := threeAround) 0 1 e01 e01 2 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have h2 : threeAround.edge 2 e01 = threeAround.edge 0 e01 :=
    (edge_eq_of_glue (X := threeAround) 0 2 e01 e01 3 0 1 (by decide) (by decide)
      (by decide) (by decide)).symm
  have hall : ∀ t, threeAround.edge t e01 = threeAround.edge 0 e01 := by
    intro t; fin_cases t <;> first | rfl | exact h1 | exact h2
  have hne : ∀ t u (s : TetEdge), threeAround.edge t s = threeAround.edge u e01 → s = e01 := by
    intro t u s h
    have hc := eq_of_edge_eq (X := threeAround) threeAroundClass
      (by unfold threeAroundClass; decide) h
    clear h; revert hc; revert t u s; unfold threeAroundClass; decide
  refine ⟨fun t s => ⟨fun h => ?_, ?_⟩, hall, by rw [Nat.card_eq_fintype_card]; decide, ?_⟩
  · by_contra hs
    obtain ⟨i, hi, hb⟩ : ∃ i, i ∉ s.1 ∧ threeAround.partner (t, i) = (t, i) := by
      clear h; revert hs; revert t s; decide
    exact h t i s hb hi rfl
  · rintro rfl u i s' hb hi he
    obtain rfl := hne u t s' he
    clear he; revert hb hi; revert u i; decide
  · rw [Shape.weight, Fintype.sum_prod_type]
    have he : ∀ u (s : TetEdge),
        threeAround.edge u s = threeAround.edge 0 e01 ↔ s = e01 :=
      fun u s => ⟨hne u 0 s, fun h => h ▸ hall u⟩
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.sum_univ_three, index01]

/-- With one gluing, of the first two sides, the only internal edge is the one joining the two
largest vertices, and its weight is the angle `2πa` at the edge `01`. -/
theorem oneGluing_values (α : oneGluing.Shape) :
    ¬ oneGluing.IsClosed ∧ Nat.card oneGluing.BoundaryFace = 2 ∧ Nat.card oneGluing.Face = 3 ∧
      (∀ s, oneGluing.IsInternalEdge (oneGluing.edge 0 s) ↔ s = e23) ∧
      α.weight (oneGluing.edge 0 e23) = α.angle 0 0 := by
  refine ⟨by unfold IsClosed; decide, by rw [Nat.card_eq_fintype_card]; decide, ?_,
    fun s => ?_, ?_⟩
  · rw [← Nat.card_eq_of_bijective (fun i : Fin 3 => oneGluing.face 0 i.succ),
      Nat.card_eq_fintype_card, Fintype.card_fin]
    refine ⟨fun i j hij => ?_, ?_⟩
    · revert hij; simp only [face_eq_iff]; revert i j; decide
    · rintro ⟨t, i⟩
      change ∃ j : Fin 3, oneGluing.face 0 _ = oneGluing.face t i
      simp only [face_eq_iff]
      revert t i; decide
  · simp only [IsInternalEdge, ne_eq, oneGluing_edge_eq_iff]
    revert s; unfold oneGluingClass; decide
  · rw [weight_eq_sum oneGluingClass oneGluing_edge_eq_iff]
    simp +decide only [Fin.sum_univ_one, sum_six, oneGluingClass, index01, index02, index03,
      index12, index13, index23, if_true, if_false]
    linarith

/-- An edge is not internal as soon as one of the edges of tetrahedra that form it lies in the
boundary, although others may not: when only the first and last sides of a tetrahedron are glued,
the edge `12` lies in two glued sides and yet is not internal, being identified with `01`. -/
theorem halfTrefoilH_not_internal :
    (∀ i, i ∉ e12.1 → halfTrefoilH.partner (0, i) ≠ (0, i)) ∧
      halfTrefoilH.edge 0 e12 = halfTrefoilH.edge 0 e01 ∧
      ¬ halfTrefoilH.IsInternalEdge (halfTrefoilH.edge 0 e12) ∧
      ¬ halfTrefoilH.IsInternalEdge (halfTrefoilH.edge 0 e03) := by
  refine ⟨by decide, (halfTrefoilH_edge_eq_iff _ _ _ _).2 (by unfold halfTrefoilHClass; decide),
    fun h => ?_, fun h => h 0 2 e03 rfl (by decide) rfl⟩
  exact h 0 2 e01 rfl (by decide)
    ((halfTrefoilH_edge_eq_iff _ _ _ _).2 (by unfold halfTrefoilHClass; decide))

/-- The knot edge of the trefoil H-triangulation is never
balanced. -/
theorem trefoilH_not_balanced (α : trefoilH.Shape) :
    α.weight (trefoilH.edge 0 e03) < 2 * Real.pi := by
  have h := α.sum_angle 0
  rw [Fin.sum_univ_three] at h
  have := α.angle_pos 0 0
  have := α.angle_pos 0 1
  have := Real.pi_pos
  rw [weight_eq_sum trefoilHClass trefoilH_edge_eq_iff]
  simp +decide only [Fin.sum_univ_one, sum_six, trefoilHClass, index01, index02, index03,
    index12, index13, index23, if_true, if_false]
  linarith

/-! ## Comparison with the triangulations by glued tetrahedra -/

/-- The bijection of the vertices that takes `i` to `i'` and keeps the order of the others. -/
def gluingPerm (i i' : Fin 4) : Equiv.Perm (Fin 4) :=
  (finSuccEquiv' i).trans (finSuccEquiv' i').symm

lemma gluingPerm_succAbove (i i' : Fin 4) (k : Fin 3) :
    gluingPerm i i' (i.succAbove k) = i'.succAbove k := by
  simp [gluingPerm]

lemma gluingPerm_self (i i' : Fin 4) : gluingPerm i i' i = i' := by
  simp [gluingPerm]

/-- The sides and faces of a closed ordered triangulation, the positive side of each face first. -/
def sideEquiv (hX : X.IsClosed) :
    {s // X.sideSign s = 1} × Bool ≃ X.Tet × Fin 4 where
  toFun p := if p.2 then X.partner p.1.1 else p.1.1
  invFun s := if h : X.sideSign s = 1 then (⟨s, h⟩, false)
    else (⟨X.partner s, by
      rw [sideSign_partner X (hX s), (Int.units_eq_one_or _).resolve_left h, neg_neg]⟩, true)
  left_inv := by
    rintro ⟨⟨s, hs⟩, b⟩
    cases b
    · simp [hs]
    · have : X.sideSign (X.partner s) = -1 := by rw [sideSign_partner X (hX s), hs]
      simp [this, X.partner_involutive s]
  right_inv s := by
    by_cases h : X.sideSign s = 1 <;> simp [h, X.partner_involutive s]

/-- A closed ordered triangulation as a triangulation by glued tetrahedra of the space it
glues. -/
def toGlued (hX : X.IsClosed) :
    GluedTetrahedra (GluedSpace (sideEquiv hX)
      (fun g => gluingPerm g.1.2 (X.partner g.1).2) fun _ _ => False) where
  Tet := X.Tet
  Face := {s // X.sideSign s = 1}
  side := sideEquiv hX
  perm f := gluingPerm f.1.2 (X.partner f.1).2
  perm_apex _ := gluingPerm_self _ _
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluings of an ordered triangulation reverse orientations: with the orientations given by
the signs, the extension of each gluing map to the vertices has the parity required. -/
theorem sign_gluingPerm (hX : X.IsClosed) (s : X.Tet × Fin 4) :
    Equiv.Perm.sign (gluingPerm s.2 (X.partner s).2) * X.sign s.1 * X.sign (X.partner s).1 =
      -1 := by
  have key : ∀ i i' : Fin 4,
      Equiv.Perm.sign (gluingPerm i i') = (-1) ^ (i : ℕ) * (-1) ^ (i' : ℕ) := by
    decide
  have h := X.sign_partner s (hX s)
  rw [key]
  rcases Int.units_eq_one_or (X.sign s.1) with e | e <;>
    rcases Int.units_eq_one_or (X.sign (X.partner s).1) with e' | e' <;>
    rcases neg_one_pow_eq_or ℤˣ (s.2 : ℕ) with a | a <;>
    rcases neg_one_pow_eq_or ℤˣ ((X.partner s).2 : ℕ) with b | b <;>
    simp_all

/-- The edges of a closed ordered triangulation are those of the triangulation by glued
tetrahedra with the same gluings. -/
theorem edge_eq_iff_toGlued (hX : X.IsClosed) (t u : X.Tet) (s s' : TetEdge) :
    X.edge t s = X.edge u s' ↔ (toGlued hX).edge t s = (toGlued hX).edge u s' := by
  have step : ∀ (t : X.Tet) (i : Fin 4) (j k : Fin 3) (x y : TetEdge),
      x.1 = {i.succAbove j, i.succAbove k} →
      y.1 = {(X.partner (t, i)).2.succAbove j, (X.partner (t, i)).2.succAbove k} →
      (toGlued hX).edge t x = (toGlued hX).edge (X.partner (t, i)).1 y := by
    intro t i j k x y hx hy
    by_cases h : X.sideSign (t, i) = 1
    · refine Quot.sound ⟨⟨(t, i), h⟩, rfl, ?_, rfl, ?_⟩
      · show i ∉ x.1
        simp [hx, (Fin.succAbove_ne i j).symm, (Fin.succAbove_ne i k).symm]
      · show y.1 = x.1.image (gluingPerm i (X.partner (t, i)).2)
        simp [hx, hy, gluingPerm_succAbove]
    · refine (Quot.sound ⟨⟨X.partner (t, i), by
        rw [sideSign_partner X (hX _), (Int.units_eq_one_or _).resolve_left h, neg_neg]⟩,
        rfl, ?_, ?_, ?_⟩).symm
      · show (X.partner (t, i)).2 ∉ y.1
        simp [hy, (Fin.succAbove_ne _ j).symm, (Fin.succAbove_ne _ k).symm]
      · show t = (X.partner (X.partner (t, i))).1
        rw [X.partner_involutive]
      · show x.1 = y.1.image (gluingPerm _ (X.partner (X.partner (t, i))).2)
        rw [X.partner_involutive]
        simp [hx, hy, gluingPerm_succAbove]
  constructor
  · intro h
    refine congrArg (Quot.lift (fun x : X.Tet × TetEdge => (toGlued hX).edge x.1 x.2)
      fun x y hxy => ?_) h
    obtain ⟨i, j, k, -, hu, hx, hy⟩ := hxy
    rw [hu]
    exact step x.1 i j k x.2 y.2 hx hy
  · intro h
    refine congrArg (Quot.lift (fun x : X.Tet × TetEdge => X.edge x.1 x.2)
      fun x y hxy => ?_) h
    obtain ⟨⟨⟨v, i⟩, hf⟩, h1, h2, h3, h4⟩ := hxy
    change x.1 = v at h1
    change i ∉ x.2.1 at h2
    change y.1 = (X.partner (v, i)).1 at h3
    change y.2.1 = x.2.1.image (gluingPerm i (X.partner (v, i)).2) at h4
    obtain ⟨p, q, -, hpq⟩ := Finset.card_eq_two.1 x.2.2
    rw [hpq] at h2
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (x := p) (y := i) (by rintro rfl; simp at h2)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := q) (y := i) (by rintro rfl; simp at h2)
    subst h1
    refine Quot.sound ⟨i, j, k, hX _, h3, hpq, ?_⟩
    rw [h4, hpq]
    simp [gluingPerm_succAbove]

end QuantumTeichmuller.OrderedTriangulation

end
