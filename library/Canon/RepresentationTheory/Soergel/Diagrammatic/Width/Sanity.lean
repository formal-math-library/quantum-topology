import Canon.RepresentationTheory.Soergel.Diagrammatic.Width
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

universe u v

open CategoryTheory

namespace TemperleyLieb

/-- The circle closed by `e_1` is `−x` and the one closed by `e_2` is `−y`: `2TL_3` over `ℚ` with
`x = 2`, `y = 1/2` has a character with `e_1 ↦ −2`, `e_2 ↦ −1/2`.
Catalogue: rt-def-two-colored-temperley-lieb-algebra. -/
theorem exists_character_twoColored :
    ∃ φ : TwoColored ℚ 2 (1 / 2) 3 →ₐ[ℚ] ℚ,
      φ (TwoColored.gen ⟨0, by decide⟩) = -2 ∧ φ (TwoColored.gen ⟨1, by decide⟩) = -(1 / 2) := by
  refine ⟨RingQuot.liftAlgHom ℚ
    ⟨FreeAlgebra.lift ℚ fun i : Fin (3 - 1) ↦ if (i : ℕ) = 0 then (-2 : ℚ) else -(1 / 2), ?_⟩,
    ?_, ?_⟩
  · intro a b hab
    cases hab with
    | sq i =>
      obtain ⟨i, hi⟩ := i
      have : i < 2 := hi
      interval_cases i <;> norm_num [FreeAlgebra.lift_ι_apply]
    | adj i j hij =>
      obtain ⟨i, hi⟩ := i
      obtain ⟨j, hj⟩ := j
      have : i < 2 := hi
      have : j < 2 := hj
      interval_cases i <;> interval_cases j <;> first | omega | norm_num [FreeAlgebra.lift_ι_apply]
    | comm i j hij =>
      have := j.2
      omega
  · simp [TwoColored.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  · simp [TwoColored.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Degenerate case: on one strand there are no generators (`Fin (1 - 1)` is empty), so `2TL_1`
is `R`: its structure map is surjective.
Catalogue: rt-def-two-colored-temperley-lieb-algebra. -/
theorem surjective_algebraMap_twoColored_one (R : Type*) [CommRing R] (x y : R) :
    Function.Surjective (algebraMap R (TwoColored R x y 1)) := by
  intro a
  obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective R _ a
  induction f using FreeAlgebra.induction with
  | grade0 r => exact ⟨r, by simp⟩
  | grade1 i => exact i.elim0
  | mul a b ha hb =>
    obtain ⟨r, hr⟩ := ha; obtain ⟨t, ht⟩ := hb; exact ⟨r * t, by simp [hr, ht]⟩
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha; obtain ⟨t, ht⟩ := hb; exact ⟨r + t, by simp [hr, ht]⟩

end TemperleyLieb

namespace CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {R : Type v} (s : B)

/-- An end dot on a strand of colour `s`. -/
abbrev endDotGraph : M.PlanarGraph R [s] [] := .layer [] (GraphPiece.endDot s) [] (.id _)

/-- A start dot on a strand of colour `s`. -/
abbrev startDotGraph : M.PlanarGraph R [] [s] := .layer [] (GraphPiece.startDot s) [] (.id _)

/-- A split on a strand of colour `s`. -/
abbrev splitGraph : M.PlanarGraph R [s] [s, s] := .layer [] (GraphPiece.split s) [] (.id _)

/-- The barbell: a start dot, then an end dot. -/
abbrev widthBarbellGraph : M.PlanarGraph R [] [] :=
  .layer [] (GraphPiece.startDot s) [] (.layer [] (GraphPiece.endDot s) [] (.id _))

/-- A merge, then an end dot. -/
abbrev mergeDotGraph : M.PlanarGraph R [s, s] [] :=
  .layer [] (GraphPiece.merge s) [] (.layer [] (GraphPiece.endDot s) [] (.id _))

/-- A merge, then a split (cap-cup shape). -/
abbrev mergeSplitGraph : M.PlanarGraph R [s, s] [s, s] :=
  .layer [] (GraphPiece.merge s) [] (.layer [] (GraphPiece.split s) [] (.id _))

/-- A split, then a merge (the needle without its dot). -/
abbrev splitMergeGraph : M.PlanarGraph R [s] [s] :=
  .layer [] (GraphPiece.split s) [] (.layer [] (GraphPiece.merge s) [] (.id _))

/-- A start dot of colour `s` left of a strand `t`, then an end dot on `t`. -/
abbrev dotBesideGraph (t : B) : M.PlanarGraph R [t] [s] :=
  .layer [] (GraphPiece.startDot s) [t] (.layer [s] (GraphPiece.endDot t) [] (.id _))

/-- A box `f`. -/
abbrev boxGraph' (f : R) : M.PlanarGraph R [] [] := .layer [] (GraphPiece.poly f) [] (.id _)

/-- An end dot is a bottom boundary dot.
Catalogue: rt-def-boundary-dot. -/
theorem isBottomBoundaryDot_endDotGraph :
    (endDotGraph (M := M) (R := R) s).IsBottomBoundaryDot 0 := by
  simp [PlanarGraph.IsBottomBoundaryDot, GraphPiece.isEndDot]

/-- An edge from the boundary into a merge is not a boundary dot, though a dot sits above.
Catalogue: rt-def-boundary-dot. -/
theorem not_isBottomBoundaryDot_mergeDotGraph :
    ¬(mergeDotGraph (M := M) (R := R) s).IsBottomBoundaryDot 0 := by
  simp [PlanarGraph.IsBottomBoundaryDot, GraphPiece.isEndDot]

/-- A start dot is a top boundary dot.
Catalogue: rt-def-boundary-dot. -/
theorem isTopBoundaryDot_startDotGraph :
    (startDotGraph (M := M) (R := R) s).IsTopBoundaryDot 0 := by
  simp [PlanarGraph.IsTopBoundaryDot, PlanarGraph.adjoint, StringDiagram.comp, GraphPiece.flip,
    PlanarGraph.IsBottomBoundaryDot, GraphPiece.isEndDot]

/-- The identity strand has no bottom boundary dot.
Catalogue: rt-def-boundary-dot. -/
theorem not_isBottomBoundaryDot_id :
    ¬PlanarGraph.IsBottomBoundaryDot (StringDiagram.id [s] : M.PlanarGraph R [s] [s]) 0 :=
  fun h ↦ h

/-- The barbell is a double dot.
Catalogue: rt-def-double-dot. -/
theorem hasDoubleDot_barbellGraph : (widthBarbellGraph (M := M) (R := R) s).HasDoubleDot :=
  Or.inl ⟨rfl, isBottomBoundaryDot_endDotGraph s⟩

/-- A start dot beside an end dot on another strand is not a double dot.
Catalogue: rt-def-double-dot. -/
theorem not_hasDoubleDot_dotBesideGraph (t : B) :
    ¬(dotBesideGraph (M := M) (R := R) s t).HasDoubleDot := by
  simp [PlanarGraph.HasDoubleDot, PlanarGraph.IsBottomBoundaryDot, GraphPiece.isStartDot]

/-- Breaking the identity strand gives a bottom and a top boundary dot.
Catalogue: rt-def-breaking-edge. -/
theorem breakEdge_id_boundaryDots :
    (PlanarGraph.breakEdge (l := []) (r := []) (.id [s]) (.id [s]) :
        M.PlanarGraph R [s] [s]).IsBottomBoundaryDot 0 ∧
      (PlanarGraph.breakEdge (l := []) (r := []) (.id [s]) (.id [s]) :
        M.PlanarGraph R [s] [s]).IsTopBoundaryDot 0 := by
  simp [PlanarGraph.breakEdge, PlanarGraph.brokenEdge, PlanarGraph.IsTopBoundaryDot,
    PlanarGraph.adjoint, StringDiagram.comp, GraphPiece.flip, PlanarGraph.IsBottomBoundaryDot,
    GraphPiece.isEndDot]

/-- Breaking an edge adds two generators: the broken identity strand has height 2.
Catalogue: rt-def-breaking-edge. -/
theorem height_breakEdge_id :
    (PlanarGraph.breakEdge (l := []) (r := []) (.id [s]) (.id [s]) :
      M.PlanarGraph R [s] [s]).height = 2 := rfl

/-- An end dot (bottom boundary dot) and a merge are negative, a start dot and a split
positive, a box neutral; a cup is positive and a cap negative.
Catalogue: rt-def-positive-neutral-negative-generators. -/
theorem sign_generators (f : R) :
    (GraphPiece.endDot (M := M) (R := R) s).sign = .lt ∧
      (GraphPiece.merge (M := M) (R := R) s).sign = .lt ∧
      (GraphPiece.startDot (M := M) (R := R) s).sign = .gt ∧
      (GraphPiece.split (M := M) (R := R) s).sign = .gt ∧
      (GraphPiece.poly (M := M) f).sign = .eq ∧
      (GraphPiece.cup (M := M) (R := R) s).sign = .gt ∧
      (GraphPiece.cap (M := M) (R := R) s).sign = .lt :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The `2m_st`-valent vertex is neutral.
Catalogue: rt-def-positive-neutral-negative-generators. -/
theorem sign_vertex (t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
    (GraphPiece.vertex (R := R) s t hst hm).sign = .eq := by
  simp [GraphPiece.sign, M.symmetric t s]

/-- The barbell has negative height 1 and positive height 1.
Catalogue: rt-def-negative-height-positive-height. -/
theorem heights_barbellGraph : (widthBarbellGraph (M := M) (R := R) s).negativeHeight = 1 ∧
    (widthBarbellGraph (M := M) (R := R) s).positiveHeight = 1 := ⟨rfl, rfl⟩

/-- A box (neutral) has negative and positive height 0.
Catalogue: rt-def-negative-height-positive-height. -/
theorem heights_boxGraph (f : R) : (boxGraph' (M := M) f).negativeHeight = 0 ∧
    (boxGraph' (M := M) f).positiveHeight = 0 := ⟨rfl, rfl⟩

/-- Split-then-merge has maxwidth 2, attained inside, though both ends have width 1.
Catalogue: rt-def-width-maxwidth-soergel-graph. -/
theorem maxWidth_splitMergeGraph : (splitMergeGraph (M := M) (R := R) s).maxWidth = 2 := rfl

/-- A start dot `∅ → B_s` has maxwidth 1 (attained at the top).
Catalogue: rt-def-width-maxwidth-soergel-graph. -/
theorem maxWidth_startDotGraph : (startDotGraph (M := M) (R := R) s).maxWidth = 1 := rfl

/-- Merge-then-split on `B_s B_s` has initial width 2 and factors through width 1.
Catalogue: rt-con-negative-positive-decomposition-initial-width-crossingless-m. -/
theorem widths_mergeSplitGraph : (mergeSplitGraph (M := M) (R := R) s).initialWidth = 2 ∧
    (mergeSplitGraph (M := M) (R := R) s).minWidth = 1 := ⟨rfl, rfl⟩

/-- The initial width is the bottom width: a merge with a dot, `B_s B_s → ∅`, has initial width 2.
Catalogue: rt-con-negative-positive-decomposition-initial-width-crossingless-m. -/
theorem initialWidth_mergeDotGraph : (mergeDotGraph (M := M) (R := R) s).initialWidth = 2 := rfl

/-- Degenerate case (the identity matching, source p. 45: `k < m` only when the matching is not
the identity): the identity on a word has minimal width equal to its initial width, e.g. `2` on
`[s, t]`.
Catalogue: rt-con-negative-positive-decomposition-initial-width-crossingless-m. -/
theorem minWidth_id_eq_initialWidth (a : List B) :
    (StringDiagram.id a : M.PlanarGraph R a a).minWidth =
      (StringDiagram.id a : M.PlanarGraph R a a).initialWidth := by
  simp [StringDiagram.minWidth, StringDiagram.initialWidth, StringDiagram.widths,
    StringDiagram.levels]

/-- A merge followed by a split is strictly negative-positive.
Catalogue: rt-def-negative-positive-graph. -/
theorem isStrictlyNegativePositive_mergeSplitGraph :
    (mergeSplitGraph (M := M) (R := R) s).IsStrictlyNegativePositive :=
  ⟨by simp [PlanarGraph.IsNegativePositive, PlanarGraph.IsNonNegative, GraphPiece.sign]; decide,
    (by decide : 1 < 2), (by decide : 1 < 2)⟩

/-- A split followed by a merge (width up, then down) is not negative-positive.
Catalogue: rt-def-negative-positive-graph. -/
theorem not_isNegativePositive_splitMergeGraph :
    ¬(splitMergeGraph (M := M) (R := R) s).IsNegativePositive := by
  simp [PlanarGraph.IsNegativePositive, PlanarGraph.IsNonNegative, GraphPiece.sign]; decide

/-- The identity strand is not strictly negative-positive.
Catalogue: rt-def-negative-positive-graph. -/
theorem not_isStrictlyNegativePositive_id :
    ¬PlanarGraph.IsStrictlyNegativePositive (StringDiagram.id [s] : M.PlanarGraph R [s] [s]) :=
  fun h ↦ absurd h.2.1 (by decide : ¬1 < 1)

/-- A split alone is not strictly negative-positive: its width never drops below the bottom's.
Catalogue: rt-def-negative-positive-graph. -/
theorem not_isStrictlyNegativePositive_splitGraph :
    ¬(splitGraph (M := M) (R := R) s).IsStrictlyNegativePositive :=
  fun h ↦ absurd h.2.1 (by decide : ¬1 < 1)

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

/-- The identity of `B_s` has a negative-positive decomposition (the identity graph).
Catalogue: rt-def-negative-positive-decomposition. -/
theorem nonempty_negativePositiveDecomposition_id :
    Nonempty (NegativePositiveDecomposition G (𝟙 (StringDiagram.tensorWord G.obj [s]))) :=
  ⟨{ coeff := Finsupp.single ⟨.id [s], trivial⟩ 1
     isNegativePositive := fun d hd ↦ by
       rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hd)]
       trivial
     sum_eval := by
       rw [Finsupp.sum_single_index (by simp)]
       exact one_smul k _ }⟩

/-- A morphism with a negative-positive decomposition is in the `k`-span of the evaluations of
negative-positive Soergel graphs.
Catalogue: rt-def-negative-positive-decomposition. -/
theorem NegativePositiveDecomposition.mem_span {a b : List B}
    {φ : StringDiagram.tensorWord G.obj a ⟶ StringDiagram.tensorWord G.obj b}
    (D : NegativePositiveDecomposition G φ) :
    φ ∈ Submodule.span k (Set.range fun d : {d : M.SoergelGraph
      (SymmetricAlgebra k (Module.Dual k h)) a b // d.1.IsNegativePositive} ↦ d.1.1.eval G) := by
  rw [← D.sum_eval]
  exact Submodule.sum_mem _ fun d hd ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, D.isNegativePositive d hd⟩, rfl⟩)

end CoxeterMatrix

