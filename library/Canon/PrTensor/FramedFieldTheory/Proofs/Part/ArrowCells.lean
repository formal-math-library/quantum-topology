/-
Arrows between new objects of a change of objects, read as pinned cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedEdges
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PartValues

/-!
# Arrows between new objects of a change of objects

An arrow of a change of objects between the objects of two new objects lies, up to a path, over a
cell whose reading is the pinned arrow of its image. In the homotopy bicategory of the space the
2-morphism of an arrow between arrows is that of the pinned cell under it, between isomorphisms.

* `BraidedDualizability.FramedPart.objectPoint`: the object of a new object.
* `BraidedDualizability.FramedPart.exists_repointed_of_arrow`: the cell of an arrow.
* `BraidedDualizability.Reading.exists_cell_markedHom`: the pinned cell of an arrow between arrows.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace BraidedDualizability.Reading

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}

/-- **The pinned cell of an arrow between arrows.** The 2-morphism of an arrow between arrows is
that of a pinned arrow in the component of its vertex, between isomorphisms. -/
theorem exists_cell_markedHom {f f' : (X.homSpace x y).Obj}
    (s : ((X.homSpace x y).homSpace f f').Obj) :
    ∃ (e : ((X.homSpace x y).zeroSlice _⦋1⦌) _⦋0⦌)
      (g g' : markedObj hX x ⟶ markedObj hX y) (ν : g ⟶ g')
      (i : (markedHom hX x y).obj (hoCat.mk f) ≅ g)
      (i' : g' ≅ (markedHom hX x y).obj (hoCat.mk f')),
      SSet.π₀.mk e = SSet.π₀.mk (arrowVertex s) ∧
        HoPoint.arrow ν = HoArrow.ofEdge (((pinHom X x y).app (op ⦋1⦌)).app (op ⦋0⦌) e) ∧
        (markedHom hX x y).map (hoCat.homMk s) = i.hom ≫ ν ≫ i'.hom := by
  have hH := isCompleteNFoldSegal_homSpace hX x y
  let Φ : HoPoint (isCompleteSegalSpace_zeroSlice hH).1 ⥤
      HoPoint ((isMarked_levelCells hX.1.1).isPinned.segal 1) := HoPoint.map (pinHom X x y)
  obtain ⟨e, p, q, hp, hq, a, b, ha, hb, he, hab⟩ := FFT.exists_edge_between_isos
    ((toPoints hH).map (hoCat.homMk s))
  let arr : ∀ z : HoPoint (isCompleteSegalSpace_zeroSlice hH).1,
      markedObj hX x ⟶ markedObj hX y := fun z =>
    { edge := ((pinHom X x y).app (op ⦋0⦌)).app (op ⦋0⦌) z.point
      start_eq := (marksOf_levelMap (SimplexCategory.δ (1 : Fin 2)) _ (0 : Fin 1)).trans
        (congrFun (marksOf_pinHom X x y z.point) 0)
      end_eq := (marksOf_levelMap (SimplexCategory.δ (0 : Fin 2)) _ (0 : Fin 1)).trans
        (congrFun (marksOf_pinHom X x y z.point) 1) }
  let ν : arr p ⟶ arr q := Φ.map (HoPoint.edgeHom e hp hq)
  let i : Φ.obj ((toPoints hH).obj (hoCat.mk f)) ≅ Φ.obj p := Φ.mapIso (asIso a)
  let i' : Φ.obj q ≅ Φ.obj ((toPoints hH).obj (hoCat.mk f')) := Φ.mapIso (asIso b)
  refine ⟨e, arr p, arr q, ν, ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩,
    ⟨i'.hom, i'.inv, i'.hom_inv_id, i'.inv_hom_id⟩, ?_, ?_, ?_⟩
  · refine he.trans ?_
    rw [toPoints_map_homMk]
    exact SSet.mapπ₀_mk _ s
  · refine (HoPoint.arrow_map _ _).trans ?_
    rw [HoPoint.arrow_edgeHom, HoArrow.map_ofEdge]
  · exact (congrArg Φ.map hab).trans ((Φ.map_comp a _).trans
      (congrArg (Φ.map a ≫ ·) (Φ.map_comp _ b)))

/-- The cell under a point of a space of arrows. -/
abbrev cellUnder {X : NUpleSimplicialSpace.{u} (n + 2)} {x y : X.Obj} {b : SimplexCategoryᵒᵖ}
    (w : ((X.homSpace x y).zeroSlice.obj b) _⦋0⦌) : (((X.cells 1).obj (op ⦋1⦌)).obj b) _⦋0⦌ :=
  ((cellsLevel X (op ⦋1⦌)).app b).app (op ⦋0⦌)
    (((homSpaceArrow X x y).app (placeIndex n b)).app (op ⦋0⦌) w)

/-- The marks of a pinned arrow, as a family over the point. -/
theorem const_pinHom_marksApp {X : NUpleSimplicialSpace.{u} (n + 2)} {x y : X.Obj}
    {b : SimplexCategoryᵒᵖ} (w : ((X.homSpace x y).zeroSlice.obj b) _⦋0⦌) :
    (SSet.const (((pinHom X x y).app b).app (op ⦋0⦌) w) : Δ[0] ⟶ _) ≫
        marksApp (op ⦋1⦌) b =
      (marksPoint X (a := 1) ![levelObject x, levelObject y]).app b := by
  refine (congrArg (· ≫ marksApp (op ⦋1⦌) b)
    (SSet.const_comp w ((pinHom X x y).app b)).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pinHom_components.2.1).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _))

/-- A family of marks over the point, vertex by vertex. -/
theorem lift_const_eq_marksPoint {X : NUpleSimplicialSpace.{u} (n + 2)} {b : SimplexCategoryᵒᵖ}
    (m m' : Fin 2 → levelPoint (X.cells 1) 0) (h : ∀ v, m v = m' v) :
    (vertexPower.lift (op ⦋1⦌) fun v => (SSet.const (m v) :
        Δ[0] ⟶ (discreteSpace (levelPoint (X.cells 1) 0)).obj b)) =
      (marksPoint X m').app b := by
  obtain rfl : m = m' := funext h
  exact vertexPower.hom_ext fun v => (vertexPower.lift_π _ v).trans rfl

/-- Along an equivalence of spaces of arrows a pinned edge between the objects over the image of
an arrow lies over a cell in the component of that of the arrow. -/
theorem π₀_mk_eq_cellUnder {X' X : NUpleSimplicialSpace.{u} (n + 1 + 1)} (r : X' ⟶ X)
    {x y : X'.Obj} {b : SimplexCategoryᵒᵖ}
    (hr : IsWeakEquivalence ((zeroSliceMap' (homSpaceMap r x y)).app b))
    (K : (((pinned (X'.cells 1)).obj (op ⦋1⦌)).obj b) _⦋0⦌)
    (hK : (SSet.const K : Δ[0] ⟶ _) ≫ marksApp (op ⦋1⦌) b =
      (marksPoint X' (a := 1) ![levelObject x, levelObject y]).app b)
    (w : ((X'.homSpace x y).zeroSlice.obj b) _⦋0⦌)
    {e : ((X.homSpace (objMap r x) (objMap r y)).zeroSlice.obj b) _⦋0⦌}
    (he : SSet.π₀.mk e =
      SSet.π₀.mk (((zeroSliceMap' (homSpaceMap r x y)).app b).app (op ⦋0⦌) w))
    (h : (((pinnedMap (Bridge.cellsMap 1 r)).app (op ⦋1⦌)).app b).app (op ⦋0⦌) K =
      ((pinHom X _ _).app b).app (op ⦋0⦌) e)
    {z : (((X'.cells 1).obj (op ⦋1⦌)).obj b) _⦋0⦌}
    (hz : (((pinnedι (X'.cells 1)).app (op ⦋1⦌)).app b).app (op ⦋0⦌) K = z) :
    SSet.π₀.mk z = SSet.π₀.mk (cellUnder w) := by
  subst hz
  obtain ⟨w₂, hw₂⟩ := exists_pinHom_eq K hK
  have hr' : ((zeroSliceMap' (homSpaceMap r x y)).app b).app (op ⦋0⦌) w₂ = e := by
    refine pinHom_app_injective ?_
    refine (congrArg (fun t => (t.app b).app (op ⦋0⦌) w₂)
      (pinHom_comp_pinnedMap r _ _)).trans ?_
    exact (congrArg ((((pinnedMap (Bridge.cellsMap 1 r)).app (op ⦋1⦌)).app b).app (op ⦋0⦌))
      hw₂).trans h
  have hw : SSet.π₀.mk w₂ = SSet.π₀.mk w := hr.bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ w₂).trans ((congrArg SSet.π₀.mk hr').trans
      (he.trans (SSet.mapπ₀_mk _ w).symm)))
  subst hw₂
  exact (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) w₂)
    (pinHom_components (X := X')).1)).trans (π₀_mk_app_eq
      ((cellsLevel X' (op ⦋1⦌)).app b) (π₀_mk_app_eq
        ((homSpaceArrow X' x y).app (placeIndex n b)) hw))

end BraidedDualizability.Reading

namespace BraidedDualizability.FramedPart

open BraidedDualizability.Reading BraidedDualizability.RigidField

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J)

/-- The object of a new object. -/
abbrev objectPoint (q : (Q.obj j) _⦋0⦌) : ((repointed A g).obj j).Obj :=
  markObj _ (objectVertex g j q)

/-- The mark of the object of a new object is its vertex. -/
theorem levelObject_objectPoint (q : (Q.obj j) _⦋0⦌) :
    levelObject (objectPoint g j q) = objectVertex g j q :=
  levelObject_markObj _

/-- The mark of the image of the object of a new object is the mark of the new object. -/
theorem levelObject_objMap_objectPoint (q : (Q.obj j) _⦋0⦌) :
    levelObject (objMap ((repointedι A g).app j) (objectPoint g j q)) = objectMark g j q := by
  rw [← mapPoint_levelObject, levelObject_objectPoint, mapPoint_objectVertex]

variable {g j}

/-- A pinned edge with the marks of the objects of two new objects is the reading of a cell with
these new objects. -/
theorem exists_repointed_of_marks {q₀ q₁ : (Q.obj j) _⦋0⦌} {b : ℕ}
    (e : (((pinned ((A.obj j).cells 1)) _⦋1⦌) _⦋b⦌) _⦋0⦌)
    (he : (SSet.const e : Δ[0] ⟶ _) ≫ marksApp (op ⦋1⦌) (op ⦋b⦌) =
      (marksPoint (A.obj j) (a := 1) ![
        levelObject (objMap ((repointedι A g).app j) (objectPoint g j q₀)),
        levelObject (objMap ((repointedι A g).app j) (objectPoint g j q₁))]).app (op ⦋b⦌)) :
    ∃ z : (((repointed A g).obj j).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))) _⦋0⦌,
      repointedPin z = e ∧ repointedObject z 0 = q₀ ∧ repointedObject z 1 = q₁ := by
  have hm : (SSet.const e : Δ[0] ⟶ _) ≫ marksApp (op ⦋1⦌) (op ⦋b⦌) =
      vertexPower.lift (op ⦋1⦌) fun v : Fin 2 => (SSet.const (objectMark g j (![q₀, q₁] v)) :
        Δ[0] ⟶ (discreteSpace (levelPoint ((A.obj j).cells 1) 0)).obj (op ⦋b⦌)) := by
    refine he.trans (lift_const_eq_marksPoint _ _ ?_).symm
    exact Fin.forall_fin_two.2 ⟨(levelObject_objMap_objectPoint g j q₀).symm,
      (levelObject_objMap_objectPoint g j q₁).symm⟩
  obtain ⟨z, hz, hq⟩ := exists_repointed_of_pin (g := g) (j := j) (a := 1) (b := b) e ![q₀, q₁] hm
  exact ⟨z, hz, hq 0, hq 1⟩

/-- The pinned cell of a cell with two new objects has the marks of their objects. -/
theorem exists_pinned_of_objects {q₀ q₁ : (Q.obj j) _⦋0⦌} {b : ℕ}
    (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))) _⦋0⦌)
    (h₀ : repointedObject z 0 = q₀) (h₁ : repointedObject z 1 = q₁) :
    ∃ K : (((pinned (((repointed A g).obj j).cells 1)) _⦋1⦌) _⦋b⦌) _⦋0⦌,
      (((pinnedι (((repointed A g).obj j).cells 1)).app (op ⦋1⦌)).app (op ⦋b⦌)).app
          (op ⦋0⦌) K = z ∧
        (SSet.const K : Δ[0] ⟶ _) ≫ marksApp (op ⦋1⦌) (op ⦋b⦌) =
          (marksPoint ((repointed A g).obj j) (a := 1) ![levelObject (objectPoint g j q₀),
            levelObject (objectPoint g j q₁)]).app (op ⦋b⦌) ∧
        (((pinnedMap (Bridge.cellsMap 1 ((repointedι A g).app j))).app (op ⦋1⦌)).app
            (op ⦋b⦌)).app (op ⦋0⦌) K = repointedPin z := by
  obtain ⟨K, hK₁, hK₂, hK₃⟩ := exists_repointedEdge z
  refine ⟨K, hK₁, hK₂.trans (lift_const_eq_marksPoint _ _ ?_), hK₃⟩
  exact Fin.forall_fin_two.2 ⟨(congrArg (objectVertex g j) h₀).trans
    (levelObject_objectPoint g j q₀).symm, (congrArg (objectVertex g j) h₁).trans
    (levelObject_objectPoint g j q₁).symm⟩

/-- **The cell of an arrow.** Over a point in the component of the image of an arrow between the
objects of two new objects lies a cell with these new objects, read as its pinned edge, in the
component of the cell of the arrow. -/
theorem exists_repointed_of_arrow {q₀ q₁ : (Q.obj j) _⦋0⦌} {b : ℕ}
    (hr : IsWeakEquivalence ((zeroSliceMap' (homSpaceMap ((repointedι A g).app j)
      (objectPoint g j q₀) (objectPoint g j q₁))).app (op ⦋b⦌)))
    (w : ((((repointed A g).obj j).homSpace (objectPoint g j q₀)
      (objectPoint g j q₁)).zeroSlice _⦋b⦌) _⦋0⦌)
    {e : (((A.obj j).homSpace (objMap ((repointedι A g).app j) (objectPoint g j q₀))
      (objMap ((repointedι A g).app j) (objectPoint g j q₁))).zeroSlice _⦋b⦌) _⦋0⦌}
    (he : SSet.π₀.mk e = SSet.π₀.mk (((zeroSliceMap' (homSpaceMap ((repointedι A g).app j)
      (objectPoint g j q₀) (objectPoint g j q₁))).app (op ⦋b⦌)).app (op ⦋0⦌) w)) :
    ∃ z : (((repointed A g).obj j).obj (op (cellIndex n ⦋1⦌ ⦋b⦌))) _⦋0⦌,
      repointedPin z = ((pinHom (A.obj j) _ _).app (op ⦋b⦌)).app (op ⦋0⦌) e ∧
      repointedObject z 0 = q₀ ∧ repointedObject z 1 = q₁ ∧
      SSet.π₀.mk (X := ((((repointed A g).obj j).cells 1) _⦋1⦌) _⦋b⦌) z =
        SSet.π₀.mk (cellUnder w) := by
  obtain ⟨z, hz, h₀, h₁⟩ := exists_repointed_of_marks _ (const_pinHom_marksApp e)
  obtain ⟨K, hK₁, hK₂, hK₃⟩ := exists_pinned_of_objects z h₀ h₁
  exact ⟨z, hz, h₀, h₁, π₀_mk_eq_cellUnder ((repointedι A g).app j) hr K hK₂ w he
    (hK₃.trans hz) hK₁⟩

end BraidedDualizability.FramedPart

end
