import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.HeightPath
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.PictureIsotopy
import Canon.Other.Proofs.Lemmas.Skein.SkeinStack
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph.IsotopyCategory

/-!
# Isotopy classes of ribbon diagrams as morphisms

Isotopic diagrams, and diagrams with one picture, give one morphism of the category of isotopy
classes, stacking is composition, vertical lines are identities, and every morphism is the class
of one diagram.

## Main results

* `Canon.RibbonIsotopyCategory.mk_eq_of_picture_eq`, `Canon.RibbonIsotopyCategory.mk_comp_mk`.
* `Canon.RibbonIsotopyCategory.exists_mk_eq`: every morphism is the class of a diagram.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Canon.RibbonIsotopyCategory

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y Z : SkeinObject V I S}

omit [FiniteDimensional ℝ E] in
/-- Isotopic diagrams are one morphism. -/
lemma mk_eq_mk {T T' : SkeinDiagram X Y} (h : T.IsIsotopic T') : mk T = mk T' :=
  CategoryTheory.Quotient.sound _ (.isotopy h)

omit [FiniteDimensional ℝ E] in
/-- Diagrams with one picture are one morphism. -/
lemma mk_eq_of_picture_eq [T2Space S] {T T' : SkeinDiagram X Y} (h : T.picture = T'.picture) :
    mk T = mk T' :=
  mk_eq_mk (SkeinDiagram.isIsotopic_of_picture_eq h)

omit [FiniteDimensional ℝ E] in
/-- A diagram that stacks two others is their composite, the first below. -/
lemma mk_comp_mk {T : SkeinDiagram X Y} {T' : SkeinDiagram Y Z} {U : SkeinDiagram X Z}
    (h : T.IsStack T' U) : mk T ≫ mk T' = mk U :=
  ((Quotient.functor _).map_comp _ _).symm.trans (CategoryTheory.Quotient.sound _ (.stack h))

omit [FiniteDimensional ℝ E] in
/-- Vertical lines are the identity. -/
lemma mk_eq_id {T : SkeinDiagram X X} (h : T.IsVerticalLines) : mk T = 𝟙 (obj X) :=
  (CategoryTheory.Quotient.sound _ (.identity h)).trans ((Quotient.functor _).map_id _)

omit [FiniteDimensional ℝ E] in
/-- The lines over an object are its identity. -/
lemma mk_lines (X : SkeinObject V I S) : mk (SkeinDiagram.lines X) = 𝟙 (obj X) :=
  mk_eq_id (SkeinDiagram.isVerticalLines_lines X)

omit [FiniteDimensional ℝ E] in
/-- Two diagrams with a stack isotopic to vertical lines compose to the identity. -/
lemma mk_comp_mk_eq_id {T : SkeinDiagram X Y} {T' : SkeinDiagram Y X} {U W : SkeinDiagram X X}
    (h : T.IsStack T' U) (hUW : U.IsIsotopic W) (hW : W.IsVerticalLines) :
    mk T ≫ mk T' = 𝟙 (obj X) :=
  (mk_comp_mk h).trans ((mk_eq_mk hUW).trans (mk_eq_id hW))

/-- Every morphism is the class of a diagram. -/
theorem exists_mk_eq [T2Space S] (f : obj X ⟶ obj Y) : ∃ T : SkeinDiagram X Y, mk T = f := by
  obtain ⟨p, rfl⟩ :=
    (Quotient.functor (SkeinDiagram.Relation (I := I) (S := S) (V := V))).map_surjective f
  suffices ∀ {A B : Paths (SkeinObject V I S)} (p : A ⟶ B),
      ∃ T : SkeinDiagram (A : SkeinObject V I S) B,
        mk T = (Quotient.functor (SkeinDiagram.Relation (I := I) (S := S) (V := V))).map p from
    this p
  intro A B p
  induction p with
  | nil => exact ⟨SkeinDiagram.lines _, mk_lines _⟩
  | cons p e ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨U, hU⟩ := T.exists_isStack e
    exact ⟨U, ((mk_comp_mk hU).symm.trans
      (congrArg (fun q => CategoryStruct.comp q (mk e)) hT)).trans
      ((Quotient.functor _).map_comp p (SkeinDiagram.pathOf e)).symm⟩

end Canon.RibbonIsotopyCategory

end
