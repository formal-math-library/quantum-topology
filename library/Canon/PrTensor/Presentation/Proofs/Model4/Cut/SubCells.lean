import Canon.PrTensor.Presentation.Proofs.Model4.Cut.SubGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CellData

/-!
# Cells of a sub-4-category in a subdiagram

When a local property of strings of grids holds of the labels of exactly the cells of a
sub-4-category, cell data of `BrTens` restrict to cell data of the sub-4-category in the
subdiagram.

## Main definitions

* `BraidedDualizability.BrTensModel.CellLabels4.IsCutBy`: the property matches the classes of
  cells.
* `CellData4.restrict`: the restricted cell data.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open PrTensor GridDiagram DiagramProperty

variable {k : Type u} [Field k] {G : GridDiagram.{u + 1}}

namespace CellLabels4

/-- A property of strings of grids holds of the label of a cell of `BrTens`, with sides in a
sub-4-category, exactly when the cell is in the sub-4-category. -/
structure IsCutBy (L : CellLabels4 (⊤ : SubBrTens k) G) (S : SubBrTens k)
    (P : DiagramProperty G) : Prop where
  /-- Objects. -/
  obj : ∀ X : (⊤ : SubBrTens k).Obj, P.atCat 1 0 0 0 (L.obj X) ↔ S.obj X.1
  /-- 1-morphisms. -/
  one : ∀ {X Y : S.Obj} (C : (⊤ : SubBrTens k).One (topObj X) (topObj Y)),
    P.atCat 1 1 0 0 (L.one C) ↔ S.one C.1
  /-- 2-morphisms. -/
  two : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : (⊤ : SubBrTens k).Two (topOne C) (topOne D)),
    P.atCat 1 1 1 0 (L.two M) ↔ S.two M.1
  /-- 3-morphisms. -/
  three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (F : (⊤ : SubBrTens k).Three (topTwo M) (topTwo N)),
    P.atCat 1 1 1 1 (L.three F) ↔ S.three F.1

variable {L : CellLabels4 (⊤ : SubBrTens k) G} {S : SubBrTens k} {P : DiagramProperty G}

/-- The labels of the cells of the sub-4-category in the subdiagram. -/
noncomputable def restrict (hS : L.IsCutBy S P) : CellLabels4 S P.sub where
  obj X := ⟨L.obj (topObj X), (hS.obj _).2 X.2⟩
  one C := ⟨L.one (topOne C), (hS.one _).2 C.2⟩
  one_faces C := ⟨ObjectProperty.FullSubcategory.ext (L.one_faces (topOne C)).1,
    ObjectProperty.FullSubcategory.ext (L.one_faces (topOne C)).2⟩
  two M := ⟨L.two (topTwo M), (hS.two _).2 M.2⟩
  two_faces M :=
    have h := L.two_faces (topTwo M)
    ⟨ObjectProperty.FullSubcategory.ext h.1, ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.1, ObjectProperty.FullSubcategory.ext h.2.2.2⟩
  three F := ⟨L.three (topThree F), (hS.three _).2 F.2⟩
  three_faces F :=
    have h := L.three_faces (topThree F)
    ⟨ObjectProperty.FullSubcategory.ext h.1, ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.1, ObjectProperty.FullSubcategory.ext h.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2⟩
  four {_ _ _ _ _ _ F F'} η :=
    ObjectProperty.homMk (L.four (F := topThree F) (F' := topThree F') η)
  four_id F := ObjectProperty.hom_ext _ (L.four_id (topThree F))
  four_comp {_ _ _ _ _ _ F F' F''} η θ := ObjectProperty.hom_ext _
    (L.four_comp (F := topThree F) (F' := topThree F') (F'' := topThree F'') η θ)
  four_fixesEnds {_ _ _ _ _ _ F F'} η :=
    let ⟨h₁, h₂, h₃⟩ := L.four_fixesEnds (F := topThree F) (F' := topThree F') η
    ⟨fixesP_of_hom h₁, fixesQ_of_hom h₂, fixesS_of_hom h₃⟩

variable (hS : L.IsCutBy S P) (hP : P.IsGridLocal)

include hP in
/-- The restricted labels reach all cells of the subdiagram. -/
theorem isExhaustive_restrict (hL : L.IsExhaustive) : (L.restrict hS).IsExhaustive where
  exists_obj x := by
    obtain ⟨X, f, hf, h₁, h₀⟩ := hL.exists_obj x.obj
    have pf : P.atCat 1 0 0 1 f := hP.of_invertible hf (by rw [h₁]; exact x.property)
    exact ⟨⟨X.1, (hS.obj X).1 (by rw [← h₀]; exact P.map _ _ pf)⟩, ⟨f, pf⟩,
      hP.isInvertibleString ⟨f, pf⟩ hf, ObjectProperty.FullSubcategory.ext h₁,
      ObjectProperty.FullSubcategory.ext h₀⟩
  exists_one {X Y} x hl hr := by
    obtain ⟨C, f, hf, h₁, h₀, h₂, h₃⟩ := hL.exists_one x.obj
      (congrArg ObjectProperty.FullSubcategory.obj hl)
      (congrArg ObjectProperty.FullSubcategory.obj hr)
    have pf : P.atCat 1 1 0 1 f := hP.of_invertible hf (by rw [h₁]; exact x.property)
    exact ⟨⟨C.1, (hS.one C).1 (by rw [← h₀]; exact P.map _ _ pf)⟩, ⟨f, pf⟩,
      hP.isInvertibleString ⟨f, pf⟩ hf, ObjectProperty.FullSubcategory.ext h₁,
      ObjectProperty.FullSubcategory.ext h₀, ObjectProperty.FullSubcategory.ext h₂,
      ObjectProperty.FullSubcategory.ext h₃⟩
  exists_two {X Y C D} x hs ht hl hr := by
    obtain ⟨M, f, hf, h₁, h₀, h₂, h₃, h₄, h₅⟩ := hL.exists_two x.obj
      (congrArg ObjectProperty.FullSubcategory.obj hs)
      (congrArg ObjectProperty.FullSubcategory.obj ht)
      (congrArg ObjectProperty.FullSubcategory.obj hl)
      (congrArg ObjectProperty.FullSubcategory.obj hr)
    have pf : P.atCat 1 1 1 1 f := hP.of_invertible hf (by rw [h₁]; exact x.property)
    exact ⟨⟨M.1, (hS.two M).1 (by rw [← h₀]; exact P.map _ _ pf)⟩, ⟨f, pf⟩,
      hP.isInvertibleString ⟨f, pf⟩ hf, ObjectProperty.FullSubcategory.ext h₁,
      ObjectProperty.FullSubcategory.ext h₀, ObjectProperty.FullSubcategory.ext h₂,
      ObjectProperty.FullSubcategory.ext h₃, ObjectProperty.FullSubcategory.ext h₄,
      ObjectProperty.FullSubcategory.ext h₅⟩
  exists_three x h₁ h₀ hs ht hl hr := by
    obtain ⟨F, e, hP', hQ', hS'⟩ := hL.exists_three x.obj
      (congrArg ObjectProperty.FullSubcategory.obj h₁)
      (congrArg ObjectProperty.FullSubcategory.obj h₀)
      (congrArg ObjectProperty.FullSubcategory.obj hs)
      (congrArg ObjectProperty.FullSubcategory.obj ht)
      (congrArg ObjectProperty.FullSubcategory.obj hl)
      (congrArg ObjectProperty.FullSubcategory.obj hr)
    exact ⟨⟨F.1, (hS.three F).1 (hP.of_iso e x.property)⟩, ObjectProperty.isoMk _ e,
      fixesP_of_hom hP', fixesQ_of_hom hQ', fixesS_of_hom hS'⟩
  four_bijective {_ _ _ _ _ _} F F' := by
    obtain ⟨hi, hs⟩ := hL.four_bijective (topThree F) (topThree F')
    refine ⟨fun η η' h ↦ hi (Subtype.ext ?_), fun v ↦ ?_⟩
    · exact congrArg (fun v ↦ InducedCategory.Hom.hom v.1) h
    · obtain ⟨η, hη⟩ := hs ⟨v.1.hom, fixesP_hom v.2.1, fixesQ_hom v.2.2.1, fixesS_hom v.2.2.2⟩
      exact ⟨η, Subtype.ext (ObjectProperty.hom_ext _ (congrArg Subtype.val hη))⟩

include hP in
/-- Composites of cells of the sub-4-category lie in the subdiagram. -/
noncomputable def Composites.restrict (C : L.Composites) : (L.restrict hS).Composites where
  oneComp {X Y Z C' D E} c :=
    ⟨C.oneComp (C := topOne C') (D := topOne D) (E := topOne E) c, hP.of_glueP zero_le_one _
      (by rw [(C.oneComp_faces _).1]; exact (hS.one _).2 C'.2)
      (by rw [(C.oneComp_faces _).2.1]; exact (hS.one _).2 D.2)⟩
  oneComp_faces {_ _ _ C' D E} c :=
    have h := C.oneComp_faces (C := topOne C') (D := topOne D) (E := topOne E) c
    ⟨ObjectProperty.FullSubcategory.ext h.1, ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2⟩
  twoHComp {X Y Z C₁ D₁ C₂ D₂ CC DD cC cD M N Q} c :=
    ⟨C.twoHComp (CC := topOne CC) (DD := topOne DD) (M := topTwo M) (N := topTwo N)
      (Q := topTwo Q) c, hP.of_glueP zero_le_one _
      (by rw [(C.twoHComp_faces _).1]; exact (hS.two _).2 M.2)
      (by rw [(C.twoHComp_faces _).2.1]; exact (hS.two _).2 N.2)⟩
  twoHComp_faces {_ _ _ _ _ _ _ CC DD _ _ M N Q} c :=
    have h := C.twoHComp_faces (CC := topOne CC) (DD := topOne DD) (M := topTwo M)
      (N := topTwo N) (Q := topTwo Q) c
    ⟨ObjectProperty.FullSubcategory.ext h.1, ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.1, ObjectProperty.FullSubcategory.ext h.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2⟩
  exists_threeHComp {X Y Z C₁ D₁ C₂ D₂ CC DD cC cD M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃}
      h₁ h₂ h₃ h := by
    obtain ⟨x, hx, hv⟩ := C.exists_threeHComp (CC := topOne CC) (DD := topOne DD)
      (M := topTwo M) (M' := topTwo M') (N := topTwo N) (N' := topTwo N') (Q := topTwo Q)
      (Q' := topTwo Q') (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial) h
    refine ⟨fun j ↦ ⟨x j, hP.of_glueP le_rfl _ ?_ ?_⟩, fun j ↦ ?_, fun {i j} s ↦ ?_⟩
    · rw [(hx j).1]; exact (hS.three _).2 (h₁ j)
    · rw [(hx j).2.1]; exact (hS.three _).2 (h₂ j)
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := hx j
      exact ⟨ObjectProperty.FullSubcategory.ext a₁, ObjectProperty.FullSubcategory.ext a₂,
        ObjectProperty.FullSubcategory.ext a₃, ObjectProperty.FullSubcategory.ext a₄,
        ObjectProperty.FullSubcategory.ext a₅, ObjectProperty.FullSubcategory.ext a₆,
        ObjectProperty.FullSubcategory.ext a₇⟩
    · obtain ⟨v, hQ', hS', e₁, e₂, e₃⟩ := hv s
      exact ⟨ObjectProperty.homMk v, fixesQ_of_hom hQ', fixesS_of_hom hS',
        hom_heq_of_hom (hx i).1 (hx j).1 e₁, hom_heq_of_hom (hx i).2.1 (hx j).2.1 e₂,
        hom_heq_of_hom (hx i).2.2.1 (hx j).2.2.1 e₃⟩
  twoComp {X Y C' D E M N Q} c :=
    ⟨C.twoComp (M := topTwo M) (N := topTwo N) (Q := topTwo Q) c, hP.of_glueQ zero_le_one _
      (by rw [(C.twoComp_faces _).1]; exact (hS.two _).2 M.2)
      (by rw [(C.twoComp_faces _).2.1]; exact (hS.two _).2 N.2)⟩
  twoComp_faces {_ _ _ _ _ M N Q} c :=
    have h := C.twoComp_faces (M := topTwo M) (N := topTwo N) (Q := topTwo Q) c
    ⟨ObjectProperty.FullSubcategory.ext h.1, ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.1, ObjectProperty.FullSubcategory.ext h.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2⟩
  exists_threeComp {X Y C' D E M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃} h₁ h₂ h₃ h := by
    obtain ⟨x, hx, hv⟩ := C.exists_threeComp (M := topTwo M) (M' := topTwo M')
      (N := topTwo N) (N' := topTwo N') (Q := topTwo Q) (Q' := topTwo Q')
      (fun _ ↦ trivial) (fun _ ↦ trivial) (fun _ ↦ trivial) h
    refine ⟨fun j ↦ ⟨x j, hP.of_glueQ le_rfl _ ?_ ?_⟩, fun j ↦ ?_, fun {i j} s ↦ ?_⟩
    · rw [(hx j).1]; exact (hS.three _).2 (h₁ j)
    · rw [(hx j).2.1]; exact (hS.three _).2 (h₂ j)
    · obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := hx j
      exact ⟨ObjectProperty.FullSubcategory.ext a₁, ObjectProperty.FullSubcategory.ext a₂,
        ObjectProperty.FullSubcategory.ext a₃, ObjectProperty.FullSubcategory.ext a₄,
        ObjectProperty.FullSubcategory.ext a₅, ObjectProperty.FullSubcategory.ext a₆,
        ObjectProperty.FullSubcategory.ext a₇⟩
    · obtain ⟨v, hP', hS', e₁, e₂, e₃⟩ := hv s
      exact ⟨ObjectProperty.homMk v, fixesP_of_hom hP', fixesS_of_hom hS',
        hom_heq_of_hom (hx i).1 (hx j).1 e₁, hom_heq_of_hom (hx i).2.1 (hx j).2.1 e₂,
        hom_heq_of_hom (hx i).2.2.1 (hx j).2.2.1 e₃⟩
  threeCompose F F' :=
    ⟨C.threeCompose (topThree F) (topThree F'), hP.of_stringTwo _
      (by rw [(C.threeCompose_faces _ _).1]; exact (hS.three _).2 F.2)
      (by rw [(C.threeCompose_faces _ _).2.1]; exact (hS.three _).2 F'.2)⟩
  threeCompose_faces F F' :=
    have h := C.threeCompose_faces (topThree F) (topThree F')
    ⟨ObjectProperty.FullSubcategory.ext h.1, ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.1, ObjectProperty.FullSubcategory.ext h.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2.2⟩
  exists_whisker {_ _ _ _ _ _ _ F F₁ F' F'₁} η θ := by
    obtain ⟨v, hP', hQ', e₁, e₂, e₃⟩ := C.exists_whisker (F := topThree F) (F₁ := topThree F₁)
      (F' := topThree F') (F'₁ := topThree F'₁) η θ
    have h := C.threeCompose_faces (topThree F) (topThree F')
    have h' := C.threeCompose_faces (topThree F₁) (topThree F'₁)
    exact ⟨ObjectProperty.homMk v, fixesP_of_hom hP', fixesQ_of_hom hQ',
      hom_heq_of_hom h.1 h'.1 e₁, hom_heq_of_hom h.2.1 h'.2.1 e₂,
      hom_heq_of_hom h.2.2.1 h'.2.2.1 e₃⟩

include hP in
/-- Products of cells of the sub-4-category and the unit lie in the subdiagram. -/
noncomputable def Products.restrict (L' : L.Products) : (L.restrict hS).Products where
  exists_unit x := by
    obtain ⟨f, hf, h₁, h₀⟩ := L'.exists_unit x.obj
    have pf : P.atCat 1 0 0 1 f :=
      hP.of_invertible hf (by rw [h₁]; exact P.map _ _ x.property)
    exact ⟨⟨f, pf⟩, hP.isInvertibleString ⟨f, pf⟩ hf, ObjectProperty.FullSubcategory.ext h₁,
      ObjectProperty.FullSubcategory.ext h₀⟩
  objProd {X X' XX} T :=
    ⟨L'.objProd (X := topObj X) (X' := topObj X') (XX := topObj XX) T, hP.of_pair zero_le_one _
      (by rw [(L'.objProd_faces _).1]; exact (hS.obj _).2 X.2)
      (by rw [(L'.objProd_faces _).2.1]; exact (hS.obj _).2 X'.2)⟩
  objProd_faces {X X' XX} T :=
    have h := L'.objProd_faces (X := topObj X) (X' := topObj X') (XX := topObj XX) T
    ⟨ObjectProperty.FullSubcategory.ext h.1,
      ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2⟩
  oneProd {X Y X' Y' XX YY C C' CC PX PY} PC :=
    ⟨L'.oneProd (XX := topObj XX) (YY := topObj YY) (C := topOne C) (C' := topOne C')
      (CC := topOne CC) PC, hP.of_pair zero_le_one _
      (by rw [(L'.oneProd_faces _).1]; exact (hS.one _).2 C.2)
      (by rw [(L'.oneProd_faces _).2.1]; exact (hS.one _).2 C'.2)⟩
  oneProd_faces {X Y X' Y' XX YY C C' CC PX PY} PC :=
    have h := L'.oneProd_faces (XX := topObj XX) (YY := topObj YY) (C := topOne C)
      (C' := topOne C') (CC := topOne CC) PC
    ⟨ObjectProperty.FullSubcategory.ext h.1,
      ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2⟩
  exists_flip {X Y XX P₁ P₂} h := by
    obtain ⟨x, a₁, a₂, a₃, a₄, a₅⟩ :=
      L'.exists_flip (X := topObj X) (Y := topObj Y) (XX := topObj XX) h
    exact ⟨⟨x, hP.of_pair zero_le_one x
      (by rw [a₁]; exact (hS.one (X := Y) (Y := Y) _).2 (S.one_regular Y.2))
      (by rw [a₂]; exact (hS.one (X := X) (Y := X) _).2 (S.one_regular X.2))⟩,
      ObjectProperty.FullSubcategory.ext a₁, ObjectProperty.FullSubcategory.ext a₂,
      ObjectProperty.FullSubcategory.ext a₃, ObjectProperty.FullSubcategory.ext a₄,
      ObjectProperty.FullSubcategory.ext a₅⟩
  twoProd {X Y X' Y' XX YY C D C' D' CC DD PX PY PC PD M M' Q} E :=
    ⟨L'.twoProd (XX := topObj XX) (YY := topObj YY) (CC := topOne CC) (DD := topOne DD)
      (M := topTwo M) (M' := topTwo M') (Q := topTwo Q) E, hP.of_pair zero_le_one _
      (by rw [(L'.twoProd_faces _).1]; exact (hS.two _).2 M.2)
      (by rw [(L'.twoProd_faces _).2.1]; exact (hS.two _).2 M'.2)⟩
  twoProd_faces {X Y X' Y' XX YY C D C' D' CC DD PX PY PC PD M M' Q} E :=
    have h := L'.twoProd_faces (XX := topObj XX) (YY := topObj YY) (CC := topOne CC)
      (DD := topOne DD) (M := topTwo M) (M' := topTwo M') (Q := topTwo Q) E
    ⟨ObjectProperty.FullSubcategory.ext h.1,
      ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2.2⟩
  threeProd {X Y X' Y' XX YY C D C' D' CC DD PX PY PC PD M N M' N' Q R E E' F F' H} e he :=
    ⟨L'.threeProd (XX := topObj XX) (YY := topObj YY) (CC := topOne CC) (DD := topOne DD)
      (Q := topTwo Q) (R := topTwo R) (F := topThree F) (F' := topThree F') (H := topThree H)
      e he, hP.of_pair le_rfl _
      (by rw [(L'.threeProd_faces _ _).1]; exact (hS.three _).2 F.2)
      (by rw [(L'.threeProd_faces _ _).2.1]; exact (hS.three _).2 F'.2)⟩
  threeProd_faces {X Y X' Y' XX YY C D C' D' CC DD PX PY PC PD M N M' N' Q R E E' F F' H}
      e he :=
    have h := L'.threeProd_faces (XX := topObj XX) (YY := topObj YY) (CC := topOne CC)
      (DD := topOne DD) (Q := topTwo Q) (R := topTwo R) (F := topThree F) (F' := topThree F')
      (H := topThree H) e he
    ⟨ObjectProperty.FullSubcategory.ext h.1,
      ObjectProperty.FullSubcategory.ext h.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2.2.2.1,
      ObjectProperty.FullSubcategory.ext h.2.2.2.2.2.2.2.2⟩
  exists_fourProd {X Y X' Y' XX YY C D C' D' CC DD PX PY PC PD M N M' N' Q R E E' F F₁ F' F'₁
      H H₁} e e₁ η η' ζ hζ := by
    have key := L'.exists_fourProd (X := topObj X)
      (Y := topObj Y) (X' := topObj X') (Y' := topObj Y') (XX := topObj XX)
      (YY := topObj YY) (C := topOne C) (D := topOne D) (C' := topOne C') (D' := topOne D')
      (CC := topOne CC) (DD := topOne DD) (PX := PX) (PY := PY) (PC := PC) (PD := PD)
      (M := topTwo M) (N := topTwo N) (M' := topTwo M') (N' := topTwo N')
      (Q := topTwo Q) (R := topTwo R) (E := E) (E' := E')
      (F := topThree F) (F₁ := topThree F₁) (F' := topThree F') (F'₁ := topThree F'₁)
      (H := topThree H) (H₁ := topThree H₁) e e₁ η η' ζ hζ
    obtain ⟨v, hv, v₁, v₂, v₃⟩ := key
    have a := L'.threeProd_faces (F := topThree F) (F' := topThree F') (H := topThree H) e hζ.1
    have b := L'.threeProd_faces (F := topThree F₁) (F' := topThree F'₁) (H := topThree H₁) e₁
      hζ.2.1
    refine ⟨ObjectProperty.homMk v, ?_, ?_, ?_, ?_⟩
    · exact ⟨fixesP_of_hom hv.1, fixesQ_of_hom hv.2.1, fixesS_of_hom hv.2.2⟩
    · refine hom_heq_of_hom ?_ ?_ v₁
      · exact a.1
      · exact b.1
    · refine hom_heq_of_hom ?_ ?_ v₂
      · exact a.2.1
      · exact b.2.1
    · refine hom_heq_of_hom ?_ ?_ v₃
      · exact a.2.2.1
      · exact b.2.2.1

end CellLabels4

/-- Cell data of `BrTens` restrict to a sub-4-category in the subdiagram that it cuts out. -/
noncomputable def CellData4.restrict (A : CellData4 (⊤ : SubBrTens k) G) {S : SubBrTens k}
    {P : DiagramProperty G} (hS : A.labels.IsCutBy S P) (hP : P.IsGridLocal) :
    CellData4 S P.sub where
  labels := A.labels.restrict hS
  exhaustive := CellLabels4.isExhaustive_restrict hS hP A.exhaustive
  composites := A.composites.restrict hS hP
  products := A.products.restrict hS hP

end BraidedDualizability.BrTensModel
