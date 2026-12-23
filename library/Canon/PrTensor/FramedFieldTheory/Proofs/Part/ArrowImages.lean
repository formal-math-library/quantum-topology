/-
Arrows between objects, the cells under them and their images.
-/
import Canon.Lemmas.HigherCat.ArrowVertex
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCellValues

/-!
# Arrows between objects and their images

The cells under arrows and under arrows between arrows, and the morphisms of the homotopy
bicategory of their images along a map, in a form independent of the number of directions. For a
change of objects the image of an arrow is the reading of a cell in the component of its cell,
classes between images of arrows are images, and every object is joined to that of a new object.

* `BraidedDualizability.Reading.imageOne`, `imageTwo`: the morphisms of images.
* `BraidedDualizability.FramedPart.exists_repointed_iso_image_two`: the cells of arrows.
* `BraidedDualizability.FramedPart.exists_newClass_eq`: classes below are images.
* `BraidedDualizability.FramedPart.exists_objectPoint_π₀_eq`: objects.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace BraidedDualizability.Reading

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)}

/-- The arrows between two objects. -/
abbrev ArrowsBetween (x y : X.Obj) : Type u := (X.homSpace x y).Obj

/-- The arrows between two arrows. -/
abbrev TwoBetween {x y : X.Obj} (c c' : ArrowsBetween x y) : Type u :=
  ((X.homSpace x y).homSpace c c').Obj

/-- The 2-cell under an arrow between arrows. -/
abbrev twoUnder {x y : X.Obj} {c c' : ArrowsBetween x y} (s : TwoBetween c c') :
    (X.obj (op (FramedPart.cellIndex n ⦋1⦌ ⦋1⦌))) _⦋0⦌ :=
  cellUnder (b := op ⦋1⦌) (arrowVertex s)

variable (hY : IsCompleteNFoldSegal Y) (f : X ⟶ Y) {x y : X.Obj} {c c' : ArrowsBetween x y}

/-- The 1-morphism of the image of an arrow. -/
abbrev imageOne (c : ArrowsBetween x y) :
    markedObj hY (objMap f x) ⟶ markedObj hY (objMap f y) :=
  (markedHom hY _ _).obj (hoCat.mk (objMap (homSpaceMap f x y) c))

/-- The 2-morphism of the image of an arrow between arrows. -/
abbrev imageTwo (s : TwoBetween c c') : imageOne hY f c ⟶ imageOne hY f c' :=
  (markedHom hY _ _).map (hoCat.homMk (objMap (homSpaceMap (homSpaceMap f x y) c c') s))

/-- The vertex of the image of an arrow is the image of its vertex in the slices. -/
theorem arrowVertex_objMap_homSpaceMap (s : TwoBetween c c') :
    arrowVertex (objMap (homSpaceMap (homSpaceMap f x y) c c') s) =
      ((zeroSliceMap' (homSpaceMap f x y)).app (op ⦋1⦌)).app (op ⦋0⦌) (arrowVertex s) :=
  FFT.arrowVertex_homSpaceMap (homSpaceMap f x y) s

/-- A pinned object is joined to its mark. -/
theorem π₀_mk_pinnedι_eq_mark {Z : SimplicialObject (SimplicialObject SSet.{u})}
    (K : (((pinned Z) _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    SSet.π₀.mk ((((pinnedι Z).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) K) =
      SSet.π₀.mk (X := (Z _⦋0⦌) _⦋0⦌)
        ((marksApp (op ⦋0⦌) (op ⦋0⦌)).app (op ⦋0⦌) K (0 : Fin 1)) := by
  have h := π₀_mk_app_eq (vertexPower.π (op ⦋0⦌) _ (0 : Fin 1))
    (hoPullback.π₀_mk_app_fst_eq (((vertexLeg Z).app (op ⦋0⦌)).app (op ⦋0⦌))
      (((markLeg Z).app (op ⦋0⦌)).app (op ⦋0⦌)) K)
  have h₁ : ((vertexLeg Z).app (op ⦋0⦌)).app (op ⦋0⦌) ≫
      vertexPower.π (op ⦋0⦌) _ (0 : Fin 1) = 𝟙 _ := by
    show (Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) = 𝟙 _
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  let K₁ := (hoPullback.fst (((vertexLeg Z).app (op ⦋0⦌)).app (op ⦋0⦌))
      (((markLeg Z).app (op ⦋0⦌)).app (op ⦋0⦌))).app (op ⦋0⦌) K
  refine ((congrArg SSet.π₀.mk (ConcreteCategory.congr_hom
    (congrArg (fun t => NatTrans.app t (op ⦋0⦌)) h₁) K₁)).symm.trans h).trans
      (congrArg SSet.π₀.mk ?_)
  show ((pointsMap (Z _⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) _ = _
  simp only [pointsMap, SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id,
    Category.comp_id]
  exact discreteVertexMap_app_zero id _

/-- Along a levelwise weak equivalence into a complete space the classes between images of
objects are images. -/
theorem exists_homMk_homSpaceMap_eq {m : ℕ} {H H' : NUpleSimplicialSpace.{u} (m + 1)} (ρ : H' ⟶ H)
    (hH : IsCompleteNFoldSegal H) (kH' : ∀ M, SSet.KanComplex (H'.obj M))
    (hρ : ∀ M, IsWeakEquivalence (ρ.app M)) {c c' : H'.Obj}
    (ψ : (hoCat.mk (objMap ρ c) : hoCat H) ⟶ hoCat.mk (objMap ρ c')) :
    ∃ s : (H'.homSpace c c').Obj, hoCat.homMk (objMap (homSpaceMap ρ c c') s) = ψ := by
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq hH.1.isSegalSpace_zeroSlice ψ
  obtain ⟨a, ha⟩ := (isWeakEquivalence_homSpaceMapOfEq_app ρ (x := c) (x' := c') rfl rfl kH'
    (fun M => hH.1.1.kanComplex_obj 0 M.unop) hρ (op (zeroIndex m))).bijective_mapπ₀.2
      (SSet.π₀.mk u)
  obtain ⟨s, rfl⟩ := a.mk_surjective
  exact ⟨s, hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ((SSet.mapπ₀_mk _ s).symm.trans ha))⟩

end BraidedDualizability.Reading

namespace BraidedDualizability.FramedPart

open BraidedDualizability.Reading

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace (n + 1)} {j : J} {q₀ q₁ : (Q.obj j) _⦋0⦌}

/-- The object under the object of a new object. -/
abbrev newUnderObj (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J) (q : (Q.obj j) _⦋0⦌) :
    (A.obj j).Obj :=
  objMap ((repointedι A g).app j) (objectPoint g j q)

/-- The arrows between the objects of two new objects. -/
abbrev NewArrows (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J) (q₀ q₁ : (Q.obj j) _⦋0⦌) : Type u :=
  ArrowsBetween (objectPoint g j q₀) (objectPoint g j q₁)

/-- The 1-morphism under an arrow between new objects. -/
abbrev newImageOne (hA : IsCompleteNFoldSegal (A.obj j)) (c : NewArrows g j q₀ q₁) :
    markedObj hA (newUnderObj g j q₀) ⟶ markedObj hA (newUnderObj g j q₁) :=
  imageOne hA ((repointedι A g).app j) c

/-- The arrows between two arrows between new objects. -/
abbrev NewTwo (c c' : NewArrows g j q₀ q₁) : Type u := TwoBetween c c'

/-- The image of an arrow between new objects. -/
abbrev newImageArrow (c : NewArrows g j q₀ q₁) :
    ArrowsBetween (newUnderObj g j q₀) (newUnderObj g j q₁) :=
  objMap (homSpaceMap ((repointedι A g).app j) (objectPoint g j q₀) (objectPoint g j q₁)) c

/-- The image of an arrow between arrows between new objects. -/
abbrev newTwoImage {c c' : NewArrows g j q₀ q₁} (s : NewTwo c c') :
    TwoBetween (newImageArrow c) (newImageArrow c') :=
  objMap (homSpaceMap (homSpaceMap ((repointedι A g).app j) _ _) c c') s

/-- The 2-morphism under an arrow between arrows between new objects. -/
abbrev newImageTwo (hA : IsCompleteNFoldSegal (A.obj j)) {c c' : NewArrows g j q₀ q₁}
    (s : NewTwo c c') : newImageOne hA c ⟶ newImageOne hA c' :=
  imageTwo hA ((repointedι A g).app j) s

/-- The class of the image of an arrow between arrows between new objects. -/
abbrev newClass {c c' : NewArrows g j q₀ q₁} (s : NewTwo c c') :
    (hoCat.mk (newImageArrow c) : hoCat ((A.obj j).homSpace (newUnderObj g j q₀)
      (newUnderObj g j q₁))) ⟶ hoCat.mk (newImageArrow c') :=
  hoCat.homMk (X := (A.obj j).homSpace (newUnderObj g j q₀) (newUnderObj g j q₁))
    (x := newImageArrow c) (y := newImageArrow c') (newTwoImage s)

/-- The 2-cell under an arrow between arrows between new objects. -/
abbrev newUnderTwo {c c' : NewArrows g j q₀ q₁} (s : NewTwo c c') :
    (((repointed A g).obj j).obj (op (FramedPart.cellIndex n ⦋1⦌ ⦋1⦌))) _⦋0⦌ :=
  twoUnder s

variable [SSet.KanComplex (Q.obj j)]

/-- **The cell of an arrow between arrows**, read as a pinned edge in the component of that of
its image. -/
theorem exists_repointed_of_image_two (hA : IsCompleteNFoldSegal (A.obj j))
    {c c' : NewArrows g j q₀ q₁} (s : NewTwo c c')
    {e : (((A.obj j).homSpace (objMap ((repointedι A g).app j) (objectPoint g j q₀))
      (objMap ((repointedι A g).app j) (objectPoint g j q₁))).zeroSlice _⦋1⦌) _⦋0⦌}
    (he : SSet.π₀.mk e = SSet.π₀.mk (arrowVertex (newTwoImage s))) :
    ∃ z : (((repointed A g).obj j).obj (op (FramedPart.cellIndex n ⦋1⦌ ⦋1⦌))) _⦋0⦌,
      repointedPin z = ((pinHom (A.obj j) _ _).app (op ⦋1⦌)).app (op ⦋0⦌) e ∧
      repointedObject z 0 = q₀ ∧ repointedObject z 1 = q₁ ∧
      SSet.π₀.mk z = SSet.π₀.mk (newUnderTwo s) :=
  exists_repointed_of_arrow (isWeakEquivalence_homSpaceMap_repointedι
    (fun K => hA.1.1.kanComplex_obj 0 K.unop) _ _ _) (arrowVertex s)
    (he.trans (congrArg SSet.π₀.mk (arrowVertex_objMap_homSpaceMap _ s)))

/-- The cell of an arrow between arrows, read as the edge of a 2-morphism that is the 2-morphism
of its image up to isomorphisms. -/
theorem exists_repointed_iso_image_two (hA : IsCompleteNFoldSegal (A.obj j))
    {c c' : NewArrows g j q₀ q₁} (s : NewTwo c c') :
    ∃ (z : (((repointed A g).obj j).obj (op (FramedPart.cellIndex n ⦋1⦌ ⦋1⦌))) _⦋0⦌)
      (f f' : markedObj hA (newUnderObj g j q₀) ⟶ markedObj hA (newUnderObj g j q₁)) (ν : f ⟶ f')
      (i : newImageOne hA c ≅ f) (i' : f' ≅ newImageOne hA c'),
      repointedObject z 0 = q₀ ∧ repointedObject z 1 = q₁ ∧
        SSet.π₀.mk z = SSet.π₀.mk (newUnderTwo s) ∧
        HoPoint.arrow ν = HoArrow.ofEdge (repointedPin z) ∧
        newImageTwo hA s = i.hom ≫ ν ≫ i'.hom := by
  obtain ⟨t, f, f', ν, i, i', ht, hν, he⟩ := exists_cell_markedHom hA (newTwoImage s)
  obtain ⟨z, hz, h₀, h₁, hπ⟩ := exists_repointed_of_image_two hA s ht
  exact ⟨z, f, f', ν, i, i', h₀, h₁, hπ, hν.trans (congrArg HoArrow.ofEdge hz).symm, he⟩

/-- Classes between images of arrows between new objects are images. -/
theorem exists_newClass_eq (hA : IsCompleteNFoldSegal (A.obj j))
    {c c' : NewArrows g j q₀ q₁}
    (ψ : (hoCat.mk (newImageArrow c) : hoCat _) ⟶ hoCat.mk (newImageArrow c')) :
    ∃ s : NewTwo c c', newClass s = ψ :=
  exists_homMk_homSpaceMap_eq (homSpaceMap ((repointedι A g).app j) (objectPoint g j q₀)
      (objectPoint g j q₁))
    (isCompleteNFoldSegal_homSpace hA _ _)
    (kanComplex_homSpace_obj
      (fun K => kanComplex_repointed (fun K => hA.1.1.kanComplex_obj 0 K.unop) K) _ _)
    (isWeakEquivalence_homSpaceMap_repointedι (fun K => hA.1.1.kanComplex_obj 0 K.unop) _ _) ψ

omit [SSet.KanComplex (Q.obj j)] in
/-- **Every object is joined to the object of a new object.** -/
theorem exists_objectPoint_π₀_eq (x : ((repointed A g).obj j).Obj) :
    ∃ q, SSet.π₀.mk (objectPoint g j q) = SSet.π₀.mk x := by
  obtain ⟨K, hK₁, hK₂, -⟩ := exists_repointedEdge (A := A) (g := g) (j := j) (a := 0) (b := 0)
    (levelObject x)
  refine ⟨repointedObject (levelObject x) 0, ?_⟩
  have hm := congrArg (fun t => SSet.yonedaEquiv t) hK₂
  have h' : SSet.π₀.mk (levelObject x) =
      SSet.π₀.mk (objectVertex g j (repointedObject (levelObject x) (0 : Fin 1))) := by
    refine ((congrArg SSet.π₀.mk hK₁).symm.trans (π₀_mk_pinnedι_eq_mark K)).trans
      (congrArg SSet.π₀.mk ?_)
    have hk := ((congrArg SSet.yonedaEquiv (SSet.const_comp K _)).trans
      (SSet.yonedaEquiv_const _)).symm.trans hm
    exact (congrFun hk (0 : Fin 1)).trans (by rfl)
  exact (π₀_mk_app_eq (((repointed A g).obj j).map (markIndexHom n).op) h'.symm).trans
    (congrArg SSet.π₀.mk (markObj_levelObject _ x))

end BraidedDualizability.FramedPart

end
