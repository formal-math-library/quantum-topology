/-
Tests for isotopy of coloured ribbon graphs in the cube.
-/
import Canon.Published2.RibbonIsotopy
import Canon.Export.CGP.SpaceGraph
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.DumbbellSlide
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.TurnedAnnulus

/-!
# Tests for isotopy of ribbon graphs

* A smooth isotopy is a smooth family of ribbon graphs over `[0, 1]`; it keeps the graph and its
  colours.  Isotopy is an equivalence relation, and for closed ribbon graphs it is the library's
  `Export.IsIsotopic`.
* Ribbon graphs carried into each other by maps of the cube are isotopic, and so are the unions of
  two disjoint ribbon graphs in either order; a coupon may slide along a ribbon.
* The colour of an annulus cannot be changed, and a full turn of its framing cannot be undone.
-/

namespace Published2.RibbonIsotopySanity

open CategoryTheory MonoidalCategory Set RibbonGraphB Published2.RibbonIsotopy

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' X Y : Boundary C} {D D' : Diagram A B}

/-- A smooth isotopy is a smooth family of ribbon graphs over `[0, 1]`. -/
theorem isSmoothIsotopy_iff_exists_family : IsSmoothIsotopy D D' ↔
    ∃ F : Diagram.Family A B (Icc (0 : ℝ) 1), F.diagram 0 (left_mem_Icc.2 zero_le_one) = D ∧
      F.diagram 1 (right_mem_Icc.2 zero_le_one) = D' := by
  rw [IsSmoothIsotopy, Diagram.isDeformationStep_iff_exists_family]
  exact exists_congr fun F ↦ and_congr
    ⟨fun h ↦ (F.eq_diagram _ h).symm, fun h ↦ h ▸ F.shape_diagram _ _⟩
    ⟨fun h ↦ (F.eq_diagram _ h).symm, fun h ↦ h ▸ F.shape_diagram _ _⟩

/-- The identity is a smooth isotopy. -/
theorem isSmoothIsotopy_refl : IsSmoothIsotopy D D := by
  refine ⟨fun r p ↦ D.strand r p.2, fun r p ↦ D.framing r p.2, fun c p ↦ D.plaque c p.2,
    fun r ↦ ((D.strand_contDiff r).comp contDiff_snd).contDiffOn,
    fun r ↦ ((D.framing_contDiff r).comp contDiff_snd).contDiffOn,
    fun c ↦ ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn, fun _ _ ↦ ⟨D, rfl⟩, rfl, rfl⟩

/-- A smooth isotopy keeps the ribbon graph. -/
theorem graph_eq (h : IsSmoothIsotopy D D') : D'.graph = D.graph := by
  obtain ⟨F, rfl, rfl⟩ := isSmoothIsotopy_iff_exists_family.1 h
  rfl

/-- **Isotopy is an equivalence relation.** -/
theorem isIsotopic_equivalence : Equivalence (IsIsotopic (A := A) (B := B)) :=
  Relation.EqvGen.is_equivalence _

/-- A smooth isotopy makes isotopic. -/
theorem isIsotopic_of_isSmoothIsotopy (h : IsSmoothIsotopy D D') : IsIsotopic D D' :=
  .rel _ _ (.inr h)

/-- Isotopy is the library's deformability of ribbon graphs. -/
theorem isIsotopic_iff_isDeformableTo : IsIsotopic D D' ↔ D.IsDeformableTo D' :=
  Iff.rfl

/-- **For closed ribbon graphs** isotopy is the library's isotopy in space. -/
theorem isIsotopic_iff_export {G G' : Diagram (∅ : Boundary C) ∅} :
    IsIsotopic G G' ↔ Export.IsIsotopic G G' :=
  Iff.rfl

/-- Ribbon graphs that are carried into each other by isotopies of the cube are isotopic. -/
theorem isIsotopic_of_isomorphic (h : D.Isomorphic D') (hA : A.IsCentred) (hB : B.IsCentred) :
    IsIsotopic D D' :=
  h.isDeformableTo hA hB

/-- **The order of the union** of two disjoint ribbon graphs does not matter up to isotopy. -/
theorem isIsotopic_union_comm (F : Diagram A B) (G : Diagram A' B')
    (h : Disjoint F.support G.support) (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) :
    IsIsotopic (F.union G h hX hY : Diagram X Y)
      (G.union F h.symm (hX.trans (union_comm _ _)) (hY.trans (union_comm _ _))) := by
  refine .rel _ _ (.inl ?_)
  rw [Diagram.figure_union, Diagram.figure_union, sup_comm]

/-- **A ribbon may slide along the base of its coupon**, which no deformation of the cube does. -/
theorem isIsotopic_dumbbellSlide (col : (dumbbellGraph true).Colouring C) :
    IsIsotopic (Diagram.dumbbell (A := ∅) (B := ∅) rfl rfl true col)
        (Diagram.dumbbellSlide rfl rfl true col (1 / 6) (by norm_num)) ∧
      ¬ Relation.EqvGen (fun F G => ∃ H, F.IsIsotopy H G)
        (Diagram.dumbbell (A := ∅) (B := ∅) rfl rfl true col)
        (Diagram.dumbbellSlide rfl rfl true col (1 / 6) (by norm_num)) :=
  ⟨Diagram.isDeformableTo_dumbbellSlide rfl rfl true col,
    Diagram.not_eqvGen_isIsotopy_dumbbellSlide rfl rfl true col⟩

/-- **Isotopic annuli have the same colour.** -/
theorem colour_eq (V W : C)
    (h : IsIsotopic (Diagram.roundAnnulus V true) (Diagram.roundAnnulus W true)) : V = W := by
  have e := Diagram.IsDeformableTo.colours_eq h
  rw [Diagram.colours_figure_eq_range, Diagram.colours_figure_eq_range] at e
  obtain ⟨r, hr⟩ := e.le ⟨(0 : Fin 1), rfl⟩
  exact hr.symm

/-- **A full turn of the framing** of an annulus cannot be undone. -/
theorem not_isIsotopic_turnedAnnulus (V : C) :
    ¬ IsIsotopic (Diagram.roundAnnulus V true) (Diagram.turnedAnnulus V) :=
  Diagram.not_isDeformableTo_turnedAnnulus V

end Published2.RibbonIsotopySanity
