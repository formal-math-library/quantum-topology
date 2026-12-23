/-
Paths from the objects of a change of objects to the images of their new objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedClasses

/-!
# Objects and the images of their new objects

Over a symmetric monoidal complete space an object of a change of objects is isomorphic on points
to the image of its new object, by the path of its pin. These isomorphisms commute with the maps
of Segal's category.

* `BraidedDualizability.FramedPart.objectPathIso`: the isomorphism.
* `BraidedDualizability.FramedPart.arrow_objectPathIso_map`: naturality.
* `BraidedDualizability.FramedPart.exists_lineMap_eq`: surjectivity on objects passes to the first
  direction.
-/

noncomputable section

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.HoPoint HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open BraidedDualizability.FramedPointing (line lineMap lineAct hoPointsMap lineAct_comp_lineMap)

namespace BraidedDualizability.FramedPart

open Reading

variable {n : ℕ}

/-- The paths of pins in the first direction commute with maps. -/
theorem pinnedMap_comp_linePins {X X' : NUpleSimplicialSpace.{u} (n + 2)} (φ : X ⟶ X') :
    ((Bridge.pinnedMap (cellsMap 1 φ)).app (op ⦋0⦌)).app (op ⦋0⦌) ≫ linePins X' =
      linePins X ≫ (ihom Δ[1]).map
        ((Functor.whiskerLeft (sliceFunctor 0 (zeroIndex (n + 2))).op φ).app (op ⦋0⦌)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_path _ _ _
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)) (vertexLeg_naturality (cellsMap 1 φ)))
    (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌))
      (markLeg_naturality (cellsMap 1 φ))))).trans ?_)
  rw [linePins, Category.assoc, Category.assoc]
  refine congrArg (pinsApp (op ⦋0⦌) (op ⦋0⦌) ≫ ·) (((ihom Δ[1]).map_comp _ _).symm.trans
    (Eq.trans (congrArg (ihom Δ[1]).map ?_) ((ihom Δ[1]).map_comp _ _)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ lineCell X' 0)
    (vertexPower.map_π _ _)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (cellsMap_comp_lineCell φ 0)).trans (Category.assoc _ _ _).symm

/-- A map surjective on objects is surjective on the objects of the first direction. -/
theorem exists_lineMap_eq {D T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (ι : D ⟶ T)
    {m : ℕ} (h : ∀ y : (T.obj m).Obj, ∃ a : (D.obj m).Obj, objMap (ι.app m) a = y)
    (x : ((line T (m : SegalGamma)) _⦋0⦌) _⦋0⦌) :
    ∃ b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌,
      ((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌) b = x := by
  let K := (sliceFunctor (0 : Fin (n + 2)) (zeroIndex (n + 2))).obj ⦋0⦌
  have hK : ∀ i, K i = ⦋0⦌ := fun i => Fin.cases rfl (fun _ => rfl) i
  let w : zeroIndex (n + 2) ⟶ K := fun i => eqToHom (hK i).symm
  obtain ⟨a, ha⟩ := h (((T.obj m).map w.op).app (op ⦋0⦌) x)
  refine ⟨((D.obj m).map (toZero K).op).app (op ⦋0⦌) a, ?_⟩
  refine (congrArg (fun f => f.app (op ⦋0⦌) a) ((ι.app m).naturality (toZero K).op)).trans ?_
  refine (congrArg (((T.obj m).map (toZero K).op).app (op ⦋0⦌)) ha).trans ?_
  have hw : toZero K ≫ w = 𝟙 K := funext fun i => by
    have : Subsingleton (K i ⟶ K i) := by
      rw [hK i]
      exact ⟨fun f g => SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))⟩
    exact Subsingleton.elim _ _
  refine (map_app_map_app (T.obj m) _ _ x).trans ?_
  exact (congrArg (fun t => ((T.obj m).map (Quiver.Hom.op t)).app (op ⦋0⦌) x)
    hw).trans (congrArg (fun t => t.app (op ⦋0⦌) x) ((T.obj m).map_id _))

section Points

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hT : IsSymmetricMonoidalComplete T)
  {m : ℕ}

/-- The point of an object is its mark in the first direction. -/
theorem point_hoPointsFunctor (x : (T.obj m).Obj) :
    ((hoPointsFunctor hT m).obj (hoCat.mk x)).point =
      (lineCell (T.obj m) 0).app (op ⦋0⦌) (levelObject x) := by
  have key : ∀ {K : Fin (n + 2) → SimplexCategory} (f f' : K ⟶ zeroIndex (n + 2)),
      ((T.obj m).map f.op).app (op ⦋0⦌) x = ((T.obj m).map f'.op).app (op ⦋0⦌) x := fun f f' => by
    rw [hom_zeroIndex_ext f f']
  have e : ∀ {Z Z' : SimplicialObject SSet.{u}} (h : Z = Z') (z : (Z _⦋0⦌) _⦋0⦌),
      HEq (((eqToHom h).app (op ⦋0⦌)).app (op ⦋0⦌) z) z := by
    rintro _ _ rfl z
    rfl
  refine Eq.trans ?_ (map_app_map_app (T.obj m) _ _ x).symm
  refine eq_of_heq ((e (slice_zero_zeroIndex (T.obj m)).symm _).trans ?_)
  have hK : (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) =
      (sliceFunctor (0 : Fin (n + 2)) (zeroIndex (n + 2))).obj ⦋0⦌ :=
    (congrArg (fun F : SimplexCategory ⥤ (Fin (n + 2) → SimplexCategory) => F.obj ⦋0⦌)
      sliceFunctor_zero_zeroIndex).symm
  have hh : ∀ {K K' : Fin (n + 2) → SimplexCategory} (_ : K = K') (f : K ⟶ zeroIndex (n + 2))
      (f' : K' ⟶ zeroIndex (n + 2)),
      HEq (((T.obj m).map f.op).app (op ⦋0⦌) x) (((T.obj m).map f'.op).app (op ⦋0⦌) x) := by
    rintro _ _ rfl f f'
    rw [key f f']
  exact hh hK _ _

variable {Q : SegalGamma ⥤ SSet.{u}} (g : Q ⟶ T ⋙ objectSpace (n + 1))
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hD : IsSymmetricMonoidal D)
  (ι : D ⟶ repointed T g)

/-- The new object of an object. -/
abbrev objectNew (b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌) : (Q.obj m) _⦋0⦌ :=
  ((lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫ lineMark g (m : SegalGamma)).app (op ⦋0⦌) b

/-- The object of the image of the new object of an object. -/
abbrev objectEnd (b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌) : (T.obj m).Obj :=
  markObj (T.obj m) (objectMark g (m : SegalGamma) (objectNew g ι b))

variable [SSet.KanComplex (((T.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)]
  (hx : ∀ (j : levelPoint ((T.obj m).cells 1) 0), levelObject (markObj (T.obj m) j) = j)

include hx in
/-- The path from an object to the image of its new object. -/
theorem exists_objectPath (b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌) :
    ∃ w : (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).obj ⟨b⟩ ⟶
        (hoPointsFunctor hT m).obj (hoCat.mk (objectEnd g ι b)),
      arrow w = (pathSpaceArrow ((((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫
        lineMarkPins g (m : SegalGamma)).app (op ⦋0⦌) b)).map (constMap _) := by
  refine exists_arrow_eq _ ?_ ?_
  · refine (constMap_app_zero_apply (line T (m : SegalGamma)) _).trans
      ((src_pathSpaceArrow _).trans ?_)
    exact congrArg (fun f => f.app (op ⦋0⦌) b) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (lineMarkPins_ev_zero g (m : SegalGamma))))
  · refine (constMap_app_zero_apply (line T (m : SegalGamma)) _).trans
      ((tgt_pathSpaceArrow _).trans ?_)
    refine (congrArg (fun f => f.app (op ⦋0⦌) b) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (lineMarkPins_ev_one g (m : SegalGamma))))).trans ?_
    exact ((point_hoPointsFunctor hT _).trans
      (congrArg (fun q => (lineCell (T.obj m) 0).app (op ⦋0⦌) q) (hx _))).symm

/-- The isomorphism from the image of an object to the image of its new object. -/
def objectPathIso (b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌) :
    (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).obj ⟨b⟩ ≅
      (hoPointsFunctor hT m).obj (hoCat.mk (objectEnd g ι b)) :=
  @asIso _ _ _ _ (exists_objectPath hT g hD ι hx b).choose
    (isIso_of_arrow_eq_pathSpaceArrow _ (exists_objectPath hT g hD ι hx b).choose_spec)

/-- Its arrow is the path of the pin. -/
theorem arrow_objectPathIso (b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌) :
    arrow (objectPathIso hT g hD ι hx b).hom = (pathSpaceArrow ((((lineMap ι (m : SegalGamma)).app
      (op ⦋0⦌)) ≫ lineMarkPins g (m : SegalGamma)).app (op ⦋0⦌) b)).map (constMap _) :=
  (exists_objectPath hT g hD ι hx b).choose_spec

end Points

section Natural

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {Q : SegalGamma ⥤ SSet.{u}}
  (g : Q ⟶ T ⋙ objectSpace (n + 1)) {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (ι : D ⟶ repointed T g) {m m' : ℕ} (φ : @Quiver.Hom SegalGamma _ m m')
  (b : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌)

/-- Every object in the first direction is a cell of objects. -/
theorem exists_lineCell_eq {X : NUpleSimplicialSpace.{u} (n + 2)}
    (b : ((X.slice 0 (zeroIndex (n + 2))) _⦋0⦌) _⦋0⦌) :
    ∃ z, (lineCell X 0).app (op ⦋0⦌) z = b :=
  ⟨(inv (lineCell X 0)).app (op ⦋0⦌) b,
    congrArg (fun f => f.app (op ⦋0⦌) b) (IsIso.inv_hom_id (lineCell X 0))⟩

/-- The image of an object over a cell of objects lies over the image of the cell. -/
theorem lineMap_lineAct {z : (((repointed T g).obj m).obj (op (cellIndex n ⦋0⦌ ⦋0⦌))) _⦋0⦌}
    (hz : (lineCell ((repointed T g).obj m) 0).app (op ⦋0⦌) z =
      ((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌) b) :
    ((lineMap ι (m' : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((lineAct D φ).app (op ⦋0⦌)).app (op ⦋0⦌) b) =
      (lineCell ((repointed T g).obj m') 0).app (op ⦋0⦌) (imagePoint φ z) :=
  (congrArg (fun f => (f.app (op ⦋0⦌)).app (op ⦋0⦌) b) (lineAct_comp_lineMap ι φ)).trans
    ((congrArg (fun q => ((lineAct (repointed T g) φ).app (op ⦋0⦌)).app (op ⦋0⦌) q) hz.symm).trans
      (congrArg (fun f => f.app (op ⦋0⦌) z)
        (cellsMap_comp_lineCell ((repointed T g).map φ) 0)).symm)

/-- The image of the new object is the new object of the image. -/
theorem objectNew_map : objectNew g ι (((lineAct D φ).app (op ⦋0⦌)).app (op ⦋0⦌) b) =
    (Q.map φ).app (op ⦋0⦌) (objectNew g ι b) := by
  obtain ⟨z, hz⟩ := exists_lineCell_eq (((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌) b)
  have e := lineMap_lineAct g ι φ b hz
  refine (congrArg (fun q => (lineMark g (m' : SegalGamma)).app (op ⦋0⦌) q) e).trans
    ((lineMark_lineCell _).trans ((repointedObject_imagePoint φ z 0).trans ?_))
  exact congrArg (fun q => (Q.map φ).app (op ⦋0⦌) q) ((lineMark_lineCell z).symm.trans
    (congrArg (fun q => (lineMark g (m : SegalGamma)).app (op ⦋0⦌) q) hz))

/-- The image of the path is the path of the image. -/
theorem lineMarkPins_map :
    (((lineMap ι (m' : SegalGamma)).app (op ⦋0⦌)) ≫ lineMarkPins g (m' : SegalGamma)).app (op ⦋0⦌)
        (((lineAct D φ).app (op ⦋0⦌)).app (op ⦋0⦌) b) =
      ((ihom Δ[1]).map ((lineAct T φ).app (op ⦋0⦌))).app (op ⦋0⦌)
        ((((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫ lineMarkPins g (m : SegalGamma)).app
          (op ⦋0⦌) b) := by
  obtain ⟨z, hz⟩ := exists_lineCell_eq (((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌) b)
  have e := lineMap_lineAct g ι φ b hz
  refine (congrArg (fun q => (lineMarkPins g (m' : SegalGamma)).app (op ⦋0⦌) q) e).trans
    ((lineMarkPins_lineCell _).trans
      ((congrArg (fun q => (linePins (T.obj m')).app (op ⦋0⦌) q)
        (repointedPin_imagePoint φ z)).trans ?_))
  refine (congrArg (fun f => f.app (op ⦋0⦌) (repointedPin z))
    (pinnedMap_comp_linePins (T.map φ))).trans ?_
  exact congrArg (fun q => ((ihom Δ[1]).map ((lineAct T φ).app (op ⦋0⦌))).app (op ⦋0⦌) q)
    ((lineMarkPins_lineCell z).symm.trans
      (congrArg (fun q => (lineMarkPins g (m : SegalGamma)).app (op ⦋0⦌) q) hz))

variable (hT : IsSymmetricMonoidalComplete T) (hD : IsSymmetricMonoidal D)
  [∀ m : ℕ, SSet.KanComplex (((T.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)]
  (hx : ∀ (m : ℕ) (j : levelPoint ((T.obj m).cells 1) 0), levelObject (markObj (T.obj m) j) = j)

/-- **The paths commute with the maps of Segal's category.** -/
theorem arrow_objectPathIso_map :
    arrow ((gammaPr (hoPointsDiagram hT.1) φ).map (objectPathIso hT g hD ι (hx m) b).hom) =
      arrow (objectPathIso hT g hD ι (hx m')
        (((lineAct D φ).app (op ⦋0⦌)).app (op ⦋0⦌) b)).hom := by
  refine (arrow_map (lineAct T φ) _).trans ?_
  rw [arrow_objectPathIso, arrow_objectPathIso, HoArrow.map_map, ← constMap_naturality,
    ← HoArrow.map_map, pathSpaceArrow_map, lineMarkPins_map g ι φ b]

end Natural

end BraidedDualizability.FramedPart

end
