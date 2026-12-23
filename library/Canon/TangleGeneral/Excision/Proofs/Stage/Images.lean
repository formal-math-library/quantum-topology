import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.TangleGeneral.Excision.Proofs.Stage.Bar
import Canon.TangleGeneral.Local.Proofs.Degrees

/-!
# Marked arrows with images in a subdiagram

Let `Y` be a subdiagram whose simplices are marked by the largest mark `top`, and let a condition
on images single out `Y`.  Over every index the marked arrows under this condition contract onto
the simplices of `Y`: every arrow maps to the one given by its image with the mark `top` and the
identity.

The file adapts `CobordismLow.Structured.Proofs.Stage.Images` from diagrams with a monoidal
direction to diagrams in `N` directions alone.

## Main definitions

* `TangleGeneral.Local.barToImage`: the images of the marked arrows.
* `TangleGeneral.Local.imageToPoints`: the simplices of `Y` with the largest mark.

## Main results

* `TangleGeneral.Local.isLocal_barToImage`.
* `TangleGeneral.Local.barIncl_barToPoints`.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace TangleGeneral.Local

variable {N : ℕ} {X : Diagram N} {P : Type} [PartialOrder P] {G : Marking X P}
  {R R' V : StableMarking X P} {L : SimplexCategoryᵒᵖ} {d : Index N} {Y : Sub X}

section Image

variable (hY : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
  R.Holds y S → Y.Mem y)

/-- The image of a marked arrow, in the subdiagram. -/
def MarkedArrow.imageIn (x : MarkedArrow G R L d) : (Y.toDiagram.obj d).obj L :=
  ⟨x.image, hY x.target⟩

/-- The common image of the members of a chain of marked arrows. -/
theorem MarkedArrow.imageIn_obj {n : ℕ} (z : ComposableArrows (MarkedArrow G R L d) n)
    (i j : Fin (n + 1)) : (z.obj i).imageIn hY = (z.obj j).imageIn hY := by
  rcases le_total i j with h | h
  · exact Subtype.ext (MarkedArrow.image_eq (z.map (homOfLE h)))
  · exact (Subtype.ext (MarkedArrow.image_eq (z.map (homOfLE h)))).symm

/-- The chains of marked arrows to their images. -/
def nerveToImage (L : SimplexCategoryᵒᵖ) (d : Index N) :
    nerve (MarkedArrow G R L d) ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ((Y.toDiagram.obj d).obj
        L) where
  app a := ↾fun z ↦ MarkedArrow.imageIn hY (ComposableArrows.obj' z 0)
  naturality a b f := ConcreteCategory.hom_ext _ _ fun z ↦
    MarkedArrow.imageIn_obj hY z _ _

/-- The images of the marked arrows, as a map of simplicial diagrams. -/
def barToImage : barDiagram G R ⟶ degrees Y.toDiagram where
  app L :=
    { app := nerveToImage hY L
      naturality := fun d d' u ↦ NatTrans.ext (funext fun a ↦
        ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
          change (X.map ((ComposableArrows.obj' z 0).out ≫ u)).app L _ = _
          rw [X.map_comp]
          rfl)) }
  naturality L L' f := NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun a ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
      (NatTrans.naturality_apply (X.map (ComposableArrows.obj' z 0).out) f _)))

variable (top : P) (htop : ∀ S : P, S ≤ top)
  (hG : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L}, Y.Mem y → G.Holds y top)
  (hR : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L}, Y.Mem y → R.Holds y top)

/-- A simplex of the subdiagram with the largest mark and the identity. -/
def topArrow (y : (Y.toDiagram.obj d).obj L) : MarkedArrow G R L d where
  idx := d
  fam := y.1
  mark := top
  out := 𝟙 d
  source := hG y.2
  target := by
    rw [X.map_id]
    exact hR y.2

omit [PartialOrder P] in
/-- The image of a top arrow is its simplex. -/
theorem image_topArrow (y : (Y.toDiagram.obj d).obj L) :
    (topArrow top hG hR y).image = y.1 := by
  change (X.map (𝟙 d)).app L y.1 = y.1
  rw [X.map_id]
  rfl

/-- Marked arrows to the top arrows of their images. -/
def toTopArrow : MarkedArrow G R L d ⥤ MarkedArrow G R L d where
  obj x := topArrow top hG hR (x.imageIn hY)
  map {x y} g := ⟨𝟙 d, by
    change (X.map (𝟙 d)).app L x.image = y.image
    rw [X.map_id]
    exact MarkedArrow.image_eq g, Category.id_comp _, le_rfl⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (Category.id_comp _).symm

include htop in
/-- Every marked arrow maps to the top arrow of its image. -/
theorem nonempty_toTopArrow :
    Nonempty (𝟭 (MarkedArrow G R L d) ⟶ toTopArrow hY top hG hR) :=
  ⟨{ app := fun x ↦ ⟨x.out, rfl, Category.comp_id _, htop _⟩
     naturality := fun _ _ g ↦ Subtype.ext (g.2.2.1.trans (Category.comp_id _).symm) }⟩

/-- The top arrows of the simplices of the subdiagram, as constant chains. -/
def imageToNerve (L : SimplexCategoryᵒᵖ) (d : Index N) :
    (Functor.const SimplexCategoryᵒᵖ).obj ((Y.toDiagram.obj d).obj L) ⟶ nerve (MarkedArrow G R L
        d) where
  app a := ↾fun y ↦
    (show ComposableArrows (MarkedArrow G R L d) a.unop.len from
      (Functor.const _).obj (topArrow top hG hR y))
  naturality _ _ _ := rfl

/-- Taking images and then top arrows is the map of `toTopArrow`. -/
theorem nerveToImage_imageToNerve :
    nerveToImage hY L d ≫ imageToNerve top hG hR L d =
      nerveMap (toTopArrow hY top hG hR) :=
  NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    show ((Functor.const (Fin (a.unop.len + 1))).obj
        (topArrow top hG hR ((ComposableArrows.obj' z 0).imageIn hY)) :
        ComposableArrows (MarkedArrow G R L d) a.unop.len) =
      z ⋙ toTopArrow hY top hG hR from
    MarkedArrow.functor_ext
      (fun j ↦ congrArg (topArrow top hG hR) (MarkedArrow.imageIn_obj hY z _ j))
      fun _ ↦ HEq.rfl)

include htop hG hR in
/-- Over every index the marked arrows are equivalent to their images. -/
theorem isWeakEquivalence_nerveToImage (L : SimplexCategoryᵒᵖ) (d : Index N) :
    IsWeakEquivalence (nerveToImage (G := G) hY L d) :=
  isWeakEquivalence_of_homotopyInverse _ (imageToNerve top hG hR L d)
    (by
      rw [nerveToImage_imageToNerve, ← nerveMap_id]
      obtain ⟨α⟩ := nonempty_toTopArrow (G := G) (L := L) (d := d) hY top htop hG hR
      exact (homotopyClass_nerveMap_eq α).symm)
    (congrArg HomotopyClass.mk (NatTrans.ext (funext fun a ↦
      ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (image_topArrow top hG hR y))))

include htop hG hR in
/-- Taking images is local. -/
theorem isLocal_barToImage : IsLocal (diagonal.map (barToImage (G := G) hY)) :=
  isLocal_diagonal_map_of_levelwise _ fun L d ↦
    (HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_nerveToImage hY top htop hG hR L d)

end Image

/-- The simplices of the subdiagram with the largest mark, as constant chains of points. -/
def imageToPoints (top : P)
    (hV : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L}, Y.Mem y → V.Holds y top) :
    degrees Y.toDiagram ⟶ pointDiagram V where
  app L :=
    { app := fun d ↦
        { app := fun a ↦ ↾fun y ↦
            (show ComposableArrows (MarkedPoint V L d) a.unop.len from
              (Functor.const _).obj ⟨y.1, top, hV y.2⟩)
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ NatTrans.ext (funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦
          MarkedPoint.functor_ext (fun _ ↦ rfl) fun _ ↦ rfl) }
  naturality _ _ _ := NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    ConcreteCategory.hom_ext _ _ fun _ ↦ MarkedPoint.functor_ext (fun _ ↦ rfl) fun _ ↦ rfl))

/-- Where every mark is the largest one, the marked point of an arrow is its image. -/
theorem barIncl_barToPoints (top : P)
    (hY : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      R.Holds y S → Y.Mem y)
    (hV : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L}, Y.Mem y → V.Holds y top)
    (heq : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      R.Holds y S → S = top)
    (hR : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      R.Holds y S → R'.Holds y S)
    (hGV : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L} {S : P},
      G.Holds y S → V.Holds y S) :
    barIncl (G := G) hR ≫ barToPoints hGV = barToImage hY ≫ imageToPoints top hV :=
  NatTrans.ext (funext fun L ↦ NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun a ↦
    ConcreteCategory.hom_ext _ _ fun (z : ComposableArrows (MarkedArrow G R L d) a.unop.len) ↦
      MarkedPoint.functor_ext
        (fun j ↦ congrArg Subtype.val (MarkedArrow.imageIn_obj hY z j 0))
        fun j ↦ heq (z.obj j).target)))

end TangleGeneral.Local
