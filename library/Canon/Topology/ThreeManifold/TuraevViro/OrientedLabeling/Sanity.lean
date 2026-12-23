import Canon.Topology.ThreeManifold.TuraevViro.OrientedLabeling
import Canon.Topology.ThreeManifold.TuraevViro.StateSum
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.CircleSubdivision
import Canon.Lemmas.CWComplex.Prod
import Canon.Lemmas.GradedLines.Rigid
import Canon.Lemmas.CategoryTheory.ShiftedDual

/-!
# Tests for `Canon.Topology.ThreeManifold.TuraevViro.OrientedLabeling`

A labeling gives an object to every oriented edge, the reversed edge carrying the dual.

* In general: every label is equal to its double dual, and the labels of the two orientations
  of a 1-cell are duals of each other on both sides; a labeling is fixed by its labels on the
  edges oriented by their characteristic maps, and the objects that may be prescribed there are
  exactly those equal to their double duals; reversing all edges of a labeling gives a labeling
  again. Where every object is equal to its double dual, as in the source, the labels of one
  orientation of each 1-cell may be prescribed freely, also on the polytope decomposition of a
  combinatorial 3-manifold. The labelings are the labelings of 1-cells of
  `Topology.CellDecomposition.Labeling` whose objects are equal to their double duals, with
  their labels `Topology.CellDecomposition.Labeling.label`.
* Graded lines over `ZMod 3`, whose duals negate the degree: the degrees of the two labels of a
  1-cell are opposite; the circle with one edge has three labelings, with two edges nine, the
  3-torus `S¹ × S¹ × S¹` with its three edges twenty-seven; the same line of degree `1` on both
  orientations is no labeling, although over `ZMod 2` it is one.
* A category in which no object is equal to its double dual: the circle has no labeling at all,
  while a decomposition without edges has exactly one.
-/

namespace Topology.CellDecomposition.OrientedLabelingSanity

open CategoryTheory MonoidalCategory Set GradedLines

universe v u₁ u

section General

variable {M : Type u} [TopologicalSpace M] {S : CellDecomposition M}
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- Every label of a labeling is equal to its double dual. -/
theorem leftDual_leftDual_obj (L : S.OrientedLabeling C)
    (x : @CWComplex.cell M _ univ S 1 × Bool) : (ᘁ(ᘁ(L.obj x) : C) : C) = L.obj x := by
  obtain ⟨c, b⟩ := x
  rw [← L.obj_reversed c b, ← L.obj_reversed c (!b), Bool.not_not]

/-- The labels of the two orientations of a 1-cell are duals of each other on both sides: the
label of the reversed edge is a left dual of the label of the edge, and a right dual as well. -/
theorem nonempty_exactPairing_obj (L : S.OrientedLabeling C)
    (c : @CWComplex.cell M _ univ S 1) (b : Bool) :
    Nonempty (ExactPairing (L.obj (c, !b)) (L.obj (c, b))) ∧
      Nonempty (ExactPairing (L.obj (c, b)) (L.obj (c, !b))) := by
  have key : ∀ b : Bool, Nonempty (ExactPairing (L.obj (c, !b)) (L.obj (c, b))) := fun b => by
    rw [L.obj_reversed c b]
    exact ⟨inferInstance⟩
  refine ⟨key b, ?_⟩
  have h := key (!b)
  rwa [Bool.not_not] at h

/-- The labeling with prescribed labels, equal to their double duals, on the 1-cells oriented by
their characteristic maps: the reversed edges carry the left duals. -/
def ofChart (l : @CWComplex.cell M _ univ S 1 → C) (h : ∀ c, (ᘁ(ᘁ(l c) : C) : C) = l c) :
    S.OrientedLabeling C where
  obj x := bif x.2 then l x.1 else (ᘁ(l x.1) : C)
  obj_reversed c b := by
    cases b
    · exact (h c).symm
    · rfl

/-- A labeling is fixed by its labels on the edges oriented by their characteristic maps. -/
theorem eq_of_obj_true_eq {L₁ L₂ : S.OrientedLabeling C}
    (h : ∀ c, L₁.obj (c, true) = L₂.obj (c, true)) : L₁ = L₂ := by
  obtain ⟨f₁, h₁⟩ := L₁
  obtain ⟨f₂, h₂⟩ := L₂
  have hf : f₁ = f₂ := by
    funext ⟨c, b⟩
    cases b
    · exact (h₁ c true).trans ((congrArg (fun X : C => (ᘁX : C)) (h c)).trans (h₂ c true).symm)
    · exact h c
  subst hf
  rfl

/-- The objects that may be prescribed on the edges oriented by their characteristic maps are
exactly those equal to their double duals. -/
theorem exists_obj_true_eq_iff (l : @CWComplex.cell M _ univ S 1 → C) :
    (∃ L : S.OrientedLabeling C, ∀ c, L.obj (c, true) = l c) ↔
      ∀ c, (ᘁ(ᘁ(l c) : C) : C) = l c := by
  constructor
  · rintro ⟨L, hL⟩ c
    rw [← hL c]
    exact leftDual_leftDual_obj L (c, true)
  · exact fun h => ⟨ofChart l h, fun _ => rfl⟩

/-- Objects equal to their double duals, prescribed on the edges oriented by their
characteristic maps, are the labels of exactly one labeling. -/
theorem existsUnique_obj_true_eq (l : @CWComplex.cell M _ univ S 1 → C)
    (h : ∀ c, (ᘁ(ᘁ(l c) : C) : C) = l c) :
    ∃! L : S.OrientedLabeling C, ∀ c, L.obj (c, true) = l c :=
  ⟨ofChart l h, fun _ => rfl, fun _ hL => eq_of_obj_true_eq fun c => hL c⟩

/-- Reversing every edge of a labeling gives a labeling: which of the two orientations of a
1-cell is that of its characteristic map does not matter. -/
theorem exists_obj_eq_obj_not (L : S.OrientedLabeling C) :
    ∃ L' : S.OrientedLabeling C, ∀ c b, L'.obj (c, b) = L.obj (c, !b) :=
  ⟨⟨fun x => L.obj (x.1, !x.2), fun c b => L.obj_reversed c (!b)⟩, fun _ _ => rfl⟩

/-- The source's case, in which every object is equal to its double dual: the labels on the
edges oriented by their characteristic maps may be prescribed freely, and each prescription is
met by exactly one labeling. -/
theorem existsUnique_obj_true_eq_of_strict (h : ∀ X : C, (ᘁ(ᘁX : C) : C) = X)
    (l : @CWComplex.cell M _ univ S 1 → C) :
    ∃! L : S.OrientedLabeling C, ∀ c, L.obj (c, true) = l c :=
  existsUnique_obj_true_eq l fun c => h (l c)

/-- The source's case on the polytope decomposition of a combinatorial 3-manifold: where every
object is equal to its double dual, a labeling is the choice of an object for every 1-cell, the
label of the edge oriented by the characteristic map; the reversed edge carries the dual. -/
theorem existsUnique_obj_true_eq_combinatorialManifold
    [ChartedSpace (EuclideanHalfSpace 3) M] (X : CombinatorialManifold 3 M)
    (h : ∀ Y : C, (ᘁ(ᘁY : C) : C) = Y) (l : @CWComplex.cell M _ univ X.decomposition 1 → C) :
    ∃! L : X.decomposition.OrientedLabeling C,
      ∀ c, L.obj (c, true) = l c ∧ L.obj (c, false) = (ᘁ(l c) : C) := by
  obtain ⟨L, hL, hu⟩ := existsUnique_obj_true_eq_of_strict (S := X.decomposition) h l
  refine ⟨L, fun c => ⟨hL c, ?_⟩, fun L' hL' => hu L' fun c => (hL' c).1⟩
  rw [← hL c]
  exact L.obj_reversed c true

/-- Where no object is equal to its double dual, a cell decomposition with an edge has no
labeling. -/
theorem isEmpty_of_leftDual_leftDual_ne (h : ∀ X : C, (ᘁ(ᘁX : C) : C) ≠ X)
    (c : @CWComplex.cell M _ univ S 1) : IsEmpty (S.OrientedLabeling C) :=
  ⟨fun L => h _ (leftDual_leftDual_obj L (c, true))⟩

/-- A cell decomposition without edges has exactly one labeling, whatever the category. -/
theorem existsUnique_of_isEmpty [IsEmpty (@CWComplex.cell M _ univ S 1)] :
    ∃! _L : S.OrientedLabeling C, True :=
  ⟨ofChart isEmptyElim isEmptyElim, trivial, fun _ _ => eq_of_obj_true_eq isEmptyElim⟩

/-- The labels of a labeling are the labels `Labeling.label` of exactly one labeling of the
1-cells. -/
theorem existsUnique_labeling_label_eq_obj (L : S.OrientedLabeling C) :
    ∃! l : S.Labeling C, l.label = L.obj := by
  refine ⟨fun c => L.obj (c, true), ?_, fun l hl => ?_⟩
  · funext ⟨c, b⟩
    cases b
    · exact (L.obj_reversed c true).symm
    · rfl
  · funext c
    exact congrFun hl (c, true)

/-- The labels `Labeling.label` of a labeling of the 1-cells are the labels of a labeling of the
oriented edges exactly when its objects are equal to their double duals, and then of exactly
one. -/
theorem exists_obj_eq_label_iff (l : S.Labeling C) :
    (∃ L : S.OrientedLabeling C, L.obj = l.label) ↔ ∀ c, (ᘁ(ᘁ(l c) : C) : C) = l c := by
  constructor
  · rintro ⟨L, hL⟩ c
    have h := leftDual_leftDual_obj L (c, true)
    rw [hL] at h
    exact h
  · exact fun h => ⟨ofChart l h, by funext ⟨c, b⟩; cases b <;> rfl⟩

/-- Two labelings of the oriented edges with the same labels `Labeling.label` are equal. -/
theorem eq_of_obj_eq_label {l : S.Labeling C} {L₁ L₂ : S.OrientedLabeling C}
    (h₁ : L₁.obj = l.label) (h₂ : L₂.obj = l.label) : L₁ = L₂ :=
  eq_of_obj_true_eq fun c => by rw [h₁, h₂]

end General

section GradedLines

/-- Among graded lines over `ZMod 3` every line is equal to its double dual. -/
theorem leftDual_leftDual_lines (X : Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ)) :
    (ᘁ(ᘁX : Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ)) :
      Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ)) = X :=
  Lines.ext (neg_neg _)

/-- On the circle with one edge, labelled by graded lines over `ZMod 3`, the degrees of the two
labels of the edge are opposite. -/
theorem deg_obj_circle_false
    (L : OrientedLabeling UnitAddCircle.cwComplex
      (Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ))) :
    (L.obj ((), false)).deg = -(L.obj ((), true)).deg :=
  congrArg Lines.deg (L.obj_reversed () true)

/-- A labeling of the circle with one edge: the line of degree `1` on the edge and the line of
degree `2 = -1` on the reversed edge. -/
theorem exists_obj_circle :
    ∃ L : OrientedLabeling UnitAddCircle.cwComplex
        (Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ)),
      L.obj ((), true) = Lines.of _ 1 ∧ L.obj ((), false) = Lines.of _ 2 :=
  ⟨ofChart (fun _ => Lines.of _ 1) fun _ => leftDual_leftDual_lines _, rfl, rfl⟩

/-- The line of degree `1` over `ZMod 3` on both orientations of the edge of the circle is not a
labeling: its dual has degree `2`. -/
theorem not_exists_obj_eq_const :
    ¬∃ L : OrientedLabeling UnitAddCircle.cwComplex
        (Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ)),
      ∀ x, L.obj x = Lines.of _ 1 := by
  rintro ⟨L, hL⟩
  have h := deg_obj_circle_false L
  rw [hL, hL] at h
  exact absurd h (by decide)

/-- Over `ZMod 2` the line of degree `1` is its own dual, and it is a labeling of the circle
when put on both orientations of the edge. -/
theorem exists_obj_eq_const_two :
    ∃ L : OrientedLabeling UnitAddCircle.cwComplex
        (Lines (0 : ZMod 2 →+ ZMod 2 →+ Additive ℚˣ)),
      ∀ x, L.obj x = Lines.of _ 1 :=
  ⟨⟨fun _ => Lines.of _ 1, fun _ _ => Lines.ext (by decide : (1 : ZMod 2) = -1)⟩,
    fun _ => rfl⟩

/-- The labelings of the oriented edges by graded lines over `ZMod 3` correspond to the
functions from the 1-cells to `ZMod 3`, by the degrees of the labels of the edges oriented by
their characteristic maps. -/
def degEquiv {M : Type u} [TopologicalSpace M] (S : CellDecomposition M) :
    S.OrientedLabeling (Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ)) ≃
      (@CWComplex.cell M _ univ S 1 → ZMod 3) where
  toFun L c := (L.obj (c, true)).deg
  invFun f := ofChart (fun c => Lines.of _ (f c)) fun _ => leftDual_leftDual_lines _
  left_inv _ := eq_of_obj_true_eq fun _ => rfl
  right_inv _ := rfl

/-- The circle with one edge has three labelings by graded lines over `ZMod 3`, not the nine
functions on its two oriented edges. -/
theorem card_circle :
    Nat.card (OrientedLabeling UnitAddCircle.cwComplex
      (Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ))) = 3 := by
  rw [Nat.card_congr (degEquiv UnitAddCircle.cwComplex)]
  change Nat.card (Unit → ZMod 3) = 3
  rw [Nat.card_eq_fintype_card]
  rfl

/-- The circle with two edges has nine labelings by graded lines over `ZMod 3`. -/
theorem card_subdivided :
    Nat.card (OrientedLabeling UnitAddCircle.subdividedCWComplex
      (Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ))) = 9 := by
  rw [Nat.card_congr (degEquiv UnitAddCircle.subdividedCWComplex)]
  change Nat.card (Bool → ZMod 3) = 9
  rw [Nat.card_eq_fintype_card]
  rfl

end GradedLines

section Torus

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [cwX : CWComplex (Set.univ : Set X)] [cwY : CWComplex (Set.univ : Set Y)]

/-- The vertices of a product of two cell complexes are the pairs of vertices. -/
def cellPairZeroEquiv :
    CWComplex.CellPair X Y 0 ≃
      @CWComplex.cell X _ univ cwX 0 × @CWComplex.cell Y _ univ cwY 0 where
  toFun := fun ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, h⟩ =>
    match m, n, i, j, (h : m + n = 0) with
    | 0, 0, i, j, _ => (i, j)
    | 0, n + 1, _, _, h => False.elim (by have h' : 0 + (n + 1) = 0 := h; omega)
    | m + 1, n, _, _, h => False.elim (by have h' : m + 1 + n = 0 := h; omega)
  invFun := fun p => ⟨(⟨0, p.1⟩, ⟨0, p.2⟩), rfl⟩
  left_inv := fun ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, h⟩ => by
    match m, n, i, j, (h : m + n = 0) with
    | 0, 0, i, j, _ => rfl
    | 0, n + 1, _, _, h => exact False.elim (by have h' : 0 + (n + 1) = 0 := h; omega)
    | m + 1, n, _, _, h => exact False.elim (by have h' : m + 1 + n = 0 := h; omega)
  right_inv := fun _ => rfl

/-- The edges of a product of two cell complexes are the pairs of a vertex and an edge and the
pairs of an edge and a vertex. -/
def cellPairOneEquiv :
    CWComplex.CellPair X Y 1 ≃
      (@CWComplex.cell X _ univ cwX 0 × @CWComplex.cell Y _ univ cwY 1) ⊕
        (@CWComplex.cell X _ univ cwX 1 × @CWComplex.cell Y _ univ cwY 0) where
  toFun := fun ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, h⟩ =>
    match m, n, i, j, (h : m + n = 1) with
    | 0, 1, i, j, _ => Sum.inl (i, j)
    | 1, 0, i, j, _ => Sum.inr (i, j)
    | 0, 0, _, _, h => False.elim (by have h' : 0 + 0 = 1 := h; omega)
    | 0, n + 2, _, _, h => False.elim (by have h' : 0 + (n + 2) = 1 := h; omega)
    | 1, n + 1, _, _, h => False.elim (by have h' : 1 + (n + 1) = 1 := h; omega)
    | m + 2, n, _, _, h => False.elim (by have h' : m + 2 + n = 1 := h; omega)
  invFun := Sum.elim (fun p => ⟨(⟨0, p.1⟩, ⟨1, p.2⟩), rfl⟩)
    (fun p => ⟨(⟨1, p.1⟩, ⟨0, p.2⟩), rfl⟩)
  left_inv := fun ⟨⟨⟨m, i⟩, ⟨n, j⟩⟩, h⟩ => by
    match m, n, i, j, (h : m + n = 1) with
    | 0, 1, i, j, _ => rfl
    | 1, 0, i, j, _ => rfl
    | 0, 0, _, _, h => exact False.elim (by have h' : 0 + 0 = 1 := h; omega)
    | 0, n + 2, _, _, h => exact False.elim (by have h' : 0 + (n + 2) = 1 := h; omega)
    | 1, n + 1, _, _, h => exact False.elim (by have h' : 1 + (n + 1) = 1 := h; omega)
    | m + 2, n, _, _, h => exact False.elim (by have h' : m + 2 + n = 1 := h; omega)
  right_inv := fun p => by
    rcases p with p | p <;> rfl

/-- The torus `S¹ × S¹` with the product of the one-edge decompositions of the two circles. -/
@[reducible] noncomputable def torusTwo : CellDecomposition (UnitAddCircle × UnitAddCircle) :=
  @CWComplex.prod UnitAddCircle UnitAddCircle _ _ UnitAddCircle.cwComplex UnitAddCircle.cwComplex
    UnitAddCircle.finite_cwComplex UnitAddCircle.finite_cwComplex

/-- The 3-torus `S¹ × (S¹ × S¹)`, a closed 3-manifold, with the product of the one-edge
decompositions of the three circles. -/
@[reducible] noncomputable def torusThree :
    CellDecomposition (UnitAddCircle × UnitAddCircle × UnitAddCircle) :=
  @CWComplex.prod UnitAddCircle (UnitAddCircle × UnitAddCircle) _ _ UnitAddCircle.cwComplex
    torusTwo UnitAddCircle.finite_cwComplex
    (@CWComplex.finite_prod UnitAddCircle UnitAddCircle _ _ UnitAddCircle.cwComplex
      UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex UnitAddCircle.finite_cwComplex)

/-- The 3-torus has three edges, one along each circle. -/
theorem card_cell_one_torusThree : Nat.card (@CWComplex.cell _ _ univ torusThree 1) = 3 := by
  have e₁ : @CWComplex.cell _ _ univ torusThree 1 ≃
      (Unit × (Unit × Unit ⊕ Unit × Unit)) ⊕ (Unit × (Unit × Unit)) :=
    (@cellPairOneEquiv UnitAddCircle (UnitAddCircle × UnitAddCircle) _ _
      UnitAddCircle.cwComplex torusTwo).trans
      (Equiv.sumCongr
        (Equiv.prodCongr (Equiv.refl _) (@cellPairOneEquiv UnitAddCircle UnitAddCircle _ _
          UnitAddCircle.cwComplex UnitAddCircle.cwComplex))
        (Equiv.prodCongr (Equiv.refl _) (@cellPairZeroEquiv UnitAddCircle UnitAddCircle _ _
          UnitAddCircle.cwComplex UnitAddCircle.cwComplex)))
  rw [Nat.card_congr e₁, Nat.card_eq_fintype_card]
  rfl

/-- The 3-torus, with its three edges, has `3 ^ 3 = 27` labelings by graded lines over
`ZMod 3`: one free label for each 1-cell. -/
theorem card_torusThree :
    Nat.card (OrientedLabeling torusThree
      (Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ))) = 27 := by
  have : Finite (@CWComplex.cell _ _ univ torusThree 1) :=
    Nat.finite_of_card_ne_zero (by rw [card_cell_one_torusThree]; decide)
  rw [Nat.card_congr (degEquiv torusThree), Nat.card_fun, card_cell_one_torusThree,
    Nat.card_eq_fintype_card, ZMod.card]
  rfl

/-- On the 3-torus, labelled by graded lines over `ZMod 3`, the degrees of the two labels of
every 1-cell are opposite. -/
theorem deg_obj_torusThree_false
    (L : OrientedLabeling torusThree (Lines (0 : ZMod 3 →+ ZMod 3 →+ Additive ℚˣ)))
    (e : @CWComplex.cell _ _ univ torusThree 1) :
    (L.obj (e, false)).deg = -(L.obj (e, true)).deg :=
  congrArg Lines.deg (L.obj_reversed e true)

end Torus

section ShiftedDual

/-- In the category of integers with one morphism between any two, where the left dual of `n`
is `n + 1` and no object is equal to its double dual, the circle with one edge has no labeling:
the two labels of the edge would each be one more than the other. -/
theorem isEmpty_circle_shiftedDual :
    IsEmpty (OrientedLabeling UnitAddCircle.cwComplex ShiftedDual.Obj) :=
  isEmpty_of_leftDual_leftDual_ne ShiftedDual.leftDual_leftDual_ne ()

end ShiftedDual

end Topology.CellDecomposition.OrientedLabelingSanity
