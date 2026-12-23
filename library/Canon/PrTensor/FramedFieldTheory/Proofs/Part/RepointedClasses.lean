/-
Morphisms over the first direction of a change of objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.LineClasses
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathReading
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PartObjects

/-!
# Morphisms of a change of objects, from pinned cells

An object of a change of objects is determined up to isomorphism by its new object, and the path
to the image of that object is an isomorphism on points. So a vertex of the change of objects
whose pinned cell is that of a 1-morphism gives, between any two objects with the new objects of
its ends, a morphism carried to the class of the 1-morphism between these paths.

* `BraidedDualizability.FramedPart.lineMark`, `lineMarkPins`: new objects and paths.
* `BraidedDualizability.FramedPart.exists_isIso_of_marks`: objects with equal marks are isomorphic.
* `BraidedDualizability.FramedPart.exists_hom_of_pin`: the morphism.
-/

noncomputable section

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.HoPoint HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FramedPointing (objAt pathImage pathClass arrow_pathClass
  pathClass_natural
  arrow_pathImage arrow_map_pathImage pathImage_comp arrow_comp_congr line lineMap hoPointsMap)

namespace BraidedDualizability.FramedPart

open Reading

/-- Points with equal marks, along a map that is an equivalence to the marks, are isomorphic
compatibly with paths from their images to the images of the marks. -/
theorem exists_isIso_of_marks {Z Z' : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {hZ' : IsSegalSpace Z'} (φ : Z ⟶ Z') {Q : SSet.{u}} [SSet.KanComplex Q]
    [SSet.KanComplex (Z' _⦋0⦌)] (μ : Z _⦋0⦌ ⟶ Q) (hμ : IsWeakEquivalence μ) (τ : Q ⟶ Z' _⦋0⦌)
    (P : Z _⦋0⦌ ⟶ pathSpace (Z' _⦋0⦌)) (h₀ : P ≫ pathSpace.ev _ 0 = φ.app (op ⦋0⦌))
    (h₁ : P ≫ pathSpace.ev _ 1 = μ ≫ τ) {s t : HoPoint hZ}
    (hst : μ.app (op ⦋0⦌) s.point = μ.app (op ⦋0⦌) t.point) {x : HoPoint hZ'}
    (u : (HoPoint.map (hZ' := hZ') φ).obj s ⟶ x) (v : (HoPoint.map (hZ' := hZ') φ).obj t ⟶ x)
    (hu : arrow u = (pathSpaceArrow (P.app (op ⦋0⦌) s.point)).map (constMap Z'))
    (hv : arrow v = (pathSpaceArrow (P.app (op ⦋0⦌) t.point)).map (constMap Z')) :
    ∃ r : s ⟶ t, IsIso r ∧ (HoPoint.map φ).map r ≫ v = u := by
  have := hZ.1 0
  let hK : IsSegalSpace (constSimplicialSpace (Z _⦋0⦌)) := isSegalSpace_const _
  let hQ : IsSegalSpace (constSimplicialSpace Q) := isSegalSpace_const _
  let a : HoPoint hK := ⟨s.point⟩
  let b : HoPoint hK := ⟨t.point⟩
  have hab : (HoPoint.map (hZ' := hQ) (constSpaceMap μ)).obj a =
      (HoPoint.map (hZ' := hQ) (constSpaceMap μ)).obj b := congrArg HoPoint.mk hst
  obtain ⟨r₀, hr₀⟩ := (mapSpace.bijective_mapπ₀_map (constSpaceMap μ) (fun _ => this)
    (fun _ => ‹SSet.KanComplex Q›) (fun _ => hμ) s.point t.point).2 (eqToHom hab)
  let f : a ⟶ b := r₀
  have hτ : pathImage hZ' (μ ≫ τ) f =
      eqToHom (congrArg (fun q => (⟨τ.app (op ⦋0⦌) q⟩ : HoPoint hZ')) hst) := by
    refine (pathImage_comp (hK' := hQ) μ τ f).trans ?_
    rw [show (HoPoint.map (hZ' := hQ) (constSpaceMap μ)).map f = eqToHom hab from hr₀]
    simp [FramedPointing.pathImage, eqToHom_map]
    rfl
  let r : objAt hZ (𝟙 (Z _⦋0⦌)) a ⟶ objAt hZ (𝟙 (Z _⦋0⦌)) b := pathImage hZ (𝟙 _) f
  have hr : IsIso r := FramedPointing.isIso_pathImage (hZ := hZ) (𝟙 (Z _⦋0⦌)) f
  refine Exists.intro r ⟨hr, arrow_injective ?_⟩
  refine (arrow_comp_congr (f' := pathImage hZ' (φ.app (op ⦋0⦌)) f)
    (g' := pathClass hZ' P h₀ h₁ b) ?_ (hv.trans (arrow_pathClass P h₀ h₁ b).symm)).trans ?_
  · exact (arrow_map_pathImage φ (𝟙 _) f).trans
      (congrArg (fun k => arrow (pathImage hZ' k f)) (Category.id_comp _))
  · rw [← pathClass_natural, hτ]
    refine Eq.trans ?_ ((arrow_pathClass (hZ := hZ') P h₀ h₁ a).trans hu.symm)
    exact (congrArg arrow (Category.id_comp _).symm).trans
      (arrow_eqToHom_comp_comp_eqToHom rfl _ (pathClass hZ' P h₀ h₁ a))

variable {n : ℕ}

/-- Cells in the first direction commute with maps. -/
theorem cellsMap_comp_lineCell {X X' : NUpleSimplicialSpace.{u} (n + 2)} (φ : X ⟶ X') (a : ℕ) :
    ((cellsMap 1 φ).app (op ⦋a⦌)).app (op ⦋0⦌) ≫ lineCell X' a =
      lineCell X a ≫ φ.app _ :=
  (φ.naturality _).symm

/-- Vertices of the point are determined by their constant maps. -/
theorem eq_of_const_eq {K : SSet.{u}} {a b : K _⦋0⦌}
    (h : (SSet.const a : Δ[0] ⟶ K) = SSet.const b) : a = b :=
  (SSet.yonedaEquiv_const a).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const b))

instance isIso_lineCell (X : NUpleSimplicialSpace.{u} (n + 2)) (a : ℕ) : IsIso (lineCell X a) := by
  exact Functor.map_isIso X (eqToHom (lineIndex_eq n ⦋a⦌)).op

section Marks

variable {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J)

/-- The new object of an object in the first direction. -/
def lineMark : (((repointed A g).obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌ ⟶ Q.obj j :=
  inv (lineCell ((repointed A g).obj j) 0) ≫ repointedObjectMap (g := g) (0 : Fin 1)

/-- The path from the image of an object in the first direction to that of its new object. -/
def lineMarkPins : (((repointed A g).obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌ ⟶
    pathSpace (((A.obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌) :=
  inv (lineCell ((repointed A g).obj j) 0) ≫ repointedPinsMap (g := g) (0 : Fin 1) ≫
    (ihom Δ[1]).map (lineCell (A.obj j) 0)

/-- It starts at the image. -/
theorem lineMarkPins_ev_zero : lineMarkPins g j ≫ pathSpace.ev _ 0 =
    ((repointedι A g).app j).app _ := by
  refine (Category.assoc _ _ _).trans ((congrArg
    (@inv _ _ _ _ _ (isIso_lineCell ((repointed A g).obj j) 0) ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (repointedPinsMap (g := g) (0 : Fin 1) ≫ ·) (pathSpace.map_ev _ _)))).trans ?_)
  refine (@IsIso.inv_comp_eq _ _ _ _ _ _ (isIso_lineCell ((repointed A g).obj j) 0) _ _).2
    ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ lineCell (A.obj j) 0) (repointedPinsMap_ev_zero (g := g) _).symm).trans ?_
  refine (congrArg (· ≫ lineCell (A.obj j) 0) ?_).trans
    (cellsMap_comp_lineCell ((repointedι A g).app j) 0)
  refine (congrArg (_ ≫ ·) (?_ : _ = 𝟙 _)).trans (Category.comp_id _)
  change (((A.obj j).cells 1).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) = 𝟙 _
  rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- It ends at the image of the new object. -/
theorem lineMarkPins_ev_one : lineMarkPins g j ≫ pathSpace.ev _ 1 =
    lineMark g j ≫ objectMarkMap g j ≫ lineCell (A.obj j) 0 := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (@inv _ _ _ _ _ (isIso_lineCell ((repointed A g).obj j) 0) ≫ ·) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pathSpace.map_ev _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ lineCell (A.obj j) 0) (repointedPinsMap_ev_one (g := g) _).symm).trans ?_)
  refine (congrArg (· ≫ lineCell (A.obj j) 0) ((congrArg (_ ≫ ·) markDegeneracy_zero).trans
    (Category.comp_id _))).trans (Category.assoc _ _ _)

/-- The new objects are equivalent to the objects. -/
theorem isWeakEquivalence_lineMark : IsWeakEquivalence (lineMark g j) := by
  have : IsIso (vertexLegAt A j (op ⦋0⦌)
      (op fun i : Fin (n + 1) => cellIndex n ⦋0⦌ ⦋0⦌ i.succ)) :=
    isIso_vertexMaps_app_app_zero _ _
  have := isIso_vertexPower_π_zero (Q.obj j)
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp (isWeakEquivalence_of_isIso _))

variable {g j} (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋0⦌ ⦋0⦌))) _⦋0⦌)

/-- The new object of a cell of objects. -/
theorem lineMark_lineCell :
    (lineMark g j).app (op ⦋0⦌) ((lineCell _ 0).app (op ⦋0⦌) z) = repointedObject z 0 :=
  congrArg (fun f : _ ⟶ Q.obj j => (fun q => f.app (op ⦋0⦌) q) z)
    (IsIso.hom_inv_id_assoc (lineCell ((repointed A g).obj j) 0)
      (repointedObjectMap (g := g) (0 : Fin 1)))

/-- The path of a cell of objects is that of its pin. -/
theorem lineMarkPins_lineCell :
    (lineMarkPins g j).app (op ⦋0⦌) ((lineCell _ 0).app (op ⦋0⦌) z) =
      (linePins (A.obj j)).app (op ⦋0⦌) (repointedPin z) := by
  refine (congrArg (fun f : _ ⟶ pathSpace (((A.obj j).slice 0 (zeroIndex (n + 2))) _⦋0⦌) =>
    (fun q => f.app (op ⦋0⦌) q) z) (IsIso.hom_inv_id_assoc (lineCell ((repointed A g).obj j) 0)
      (repointedPinsMap (g := g) (0 : Fin 1) ≫ (ihom Δ[1]).map (lineCell (A.obj j) 0)))).trans ?_
  refine congrArg (fun q => ((ihom Δ[1]).map (lineCell (A.obj j) 0)).app (op ⦋0⦌) q)
    (eq_of_const_eq ((SSet.const_comp _ _).symm.trans
      ((const_repointedPin_pins z (0 : Fin 1)).symm.trans (SSet.const_comp _ _)))) |>.trans ?_
  rw [linePins, CategoryTheory.Functor.map_comp]
  rfl

end Marks

section Morphisms

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {Q : SegalGamma ⥤ SSet.{u}}
  {g : Q ⟶ T ⋙ objectSpace (n + 1)} {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (ι : D ⟶ repointed T g) {m : ℕ} (z : ((D.obj m).obj (op (cellIndex n ⦋1⦌ ⦋0⦌))) _⦋0⦌)

/-- The end of a cell of the shape of 1-cells, in the first direction. -/
abbrev lineEnd (v : Fin 2) : ((line D (m : SegalGamma)) _⦋0⦌) _⦋0⦌ :=
  (lineCell (D.obj m) 0).app (op ⦋0⦌)
    (((D.obj m).map (cellIndexMap n (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) z)

omit g ι in
/-- The ends of the edge of a cell. -/
theorem lineCell_ends (v : Fin 2) :
    ((line D (m : SegalGamma)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌)
        ((lineCell (D.obj m) 1).app (op ⦋0⦌) z) = lineEnd z v :=
  (congrArg (fun f : _ ⟶ (line D (m : SegalGamma)) _⦋0⦌ => (fun q => f.app (op ⦋0⦌) q) z)
    (lineCell_naturality (D.obj m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v))).symm

/-- The image of an end is the cell of an end of the image. -/
theorem lineMap_lineEnd (v : Fin 2) :
    ((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌) (lineEnd z v) =
      (lineCell ((repointed T g).obj m) 0).app (op ⦋0⦌)
        (restrictPoint (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)
          (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z)) :=
  (congrArg (fun f : _ ⟶ (line (repointed T g) (m : SegalGamma)) _⦋0⦌ =>
      (fun q => f.app (op ⦋0⦌) q)
        (((D.obj m).map (cellIndexMap n (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).op).app
          (op ⦋0⦌) z)) (cellsMap_comp_lineCell (ι.app m) 0)).symm.trans
    (congrArg (fun q => (lineCell ((repointed T g).obj m) 0).app (op ⦋0⦌) q)
      (congrArg (fun f => f.app (op ⦋0⦌) z)
        ((ι.app m).naturality (cellIndexMap n (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋0⦌)).op)))

/-- The mark of an end is the new object of the vertex. -/
theorem lineMark_lineEnd (v : Fin 2) :
    (((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫ lineMark g (m : SegalGamma)).app (op ⦋0⦌)
        (lineEnd z v) =
      repointedObject (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z) v :=
  (congrArg (fun q => (lineMark g (m : SegalGamma)).app (op ⦋0⦌) q) (lineMap_lineEnd ι z v)).trans
    ((lineMark_lineCell _).trans (repointedObject_restrictPoint _ _ _ 0))

/-- The path of an end is that of the pin of the vertex. -/
theorem lineMarkPins_lineEnd (v : Fin 2) :
    (((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫ lineMarkPins g (m : SegalGamma)).app (op ⦋0⦌)
        (lineEnd z v) =
      (linePins (T.obj m)).app (op ⦋0⦌) (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
        (repointedPin (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z))) := by
  refine (congrArg (fun q => (lineMarkPins g (m : SegalGamma)).app (op ⦋0⦌) q)
    (lineMap_lineEnd ι z v)).trans ((lineMarkPins_lineCell _).trans
      (congrArg _ ((repointedPin_restrictPoint _ _ _).trans ?_)))
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The edge of a cell lies over the edge of its pinned cell. -/
theorem lineMap_lineCell :
    ((lineMap (ι ≫ repointedι T g) (m : SegalGamma)).app (op ⦋1⦌)).app (op ⦋0⦌)
        ((lineCell (D.obj m) 1).app (op ⦋0⦌) z) =
      (lineCell (T.obj m) 1).app (op ⦋0⦌) (mapPoint (pinnedι _)
        (repointedPin (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z))) := by
  refine (congrArg (fun f : _ ⟶ (line T (m : SegalGamma)) _⦋1⦌ =>
    (fun q => f.app (op ⦋0⦌) q) z)
      (cellsMap_comp_lineCell ((ι ≫ repointedι T g).app m) 1)).symm.trans
      (congrArg (fun q => (lineCell (T.obj m) 1).app (op ⦋0⦌) q) ?_)
  exact (eq_of_const_eq ((SSet.const_comp _ _).symm.trans
    ((const_repointedPin_cell _).trans (SSet.const_comp _ _)))).symm

variable (hT : IsSymmetricMonoidalComplete T) (hD : IsSymmetricMonoidal D)
  [SSet.KanComplex (Q.obj m)] [SSet.KanComplex (((T.obj m).slice 0 (zeroIndex (n + 2))) _⦋0⦌)]

/-- An end of a cell is isomorphic to every object with its mark, compatibly with the paths to
the image of the mark. -/
theorem exists_isIso_lineEnd
    (hμ : IsWeakEquivalence ((lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫
      lineMark g (m : SegalGamma)))
    (v : Fin 2) {r : gammaLevel (hoPointsDiagram hD) m} {c : gammaLevel (hoPointsDiagram hT.1) m}
    {k : (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).obj r ⟶ c}
    (hr : (((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫ lineMark g (m : SegalGamma)).app (op ⦋0⦌)
      r.point = repointedObject (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z) v)
    (hk : arrow k = (pathSpaceArrow ((((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫
      lineMarkPins g (m : SegalGamma)).app (op ⦋0⦌) r.point)).map (constMap _)) :
    ∃ (i : (⟨lineEnd z v⟩ : gammaLevel (hoPointsDiagram hD) m) ⟶ r)
      (k₀ : (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).obj ⟨lineEnd z v⟩ ⟶ c),
      IsIso i ∧ (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).map i ≫ k = k₀ ∧
        arrow k₀ = (pathSpaceArrow ((linePins (T.obj m)).app (op ⦋0⦌)
          (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)
            (repointedPin (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z))))).map
              (constMap _) := by
  let P := (lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫ lineMarkPins g (m : SegalGamma)
  let τ := objectMarkMap g (m : SegalGamma) ≫ lineCell (T.obj m) 0
  have hP₀ : P ≫ pathSpace.ev _ 0 =
      (lineMap (ι ≫ repointedι T g) (m : SegalGamma)).app (op ⦋0⦌) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lineMarkPins_ev_zero g (m : SegalGamma)))
  have hP₁ : P ≫ pathSpace.ev _ 1 =
      ((lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫ lineMark g (m : SegalGamma)) ≫ τ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lineMarkPins_ev_one g (m : SegalGamma))).trans
      (Category.assoc _ _ _).symm)
  have src_eq : ∀ q, ((pathSpaceArrow (P.app (op ⦋0⦌) q)).map
      (constMap (line T (m : SegalGamma)))).src =
        ((lineMap (ι ≫ repointedι T g) (m : SegalGamma)).app (op ⦋0⦌)).app (op ⦋0⦌) q := fun q =>
    (constMap_app_zero_apply (line T (m : SegalGamma)) _).trans ((src_pathSpaceArrow _).trans
      (congrArg (fun f => f.app (op ⦋0⦌) q) hP₀))
  have tgt_eq : ∀ q, ((pathSpaceArrow (P.app (op ⦋0⦌) q)).map
      (constMap (line T (m : SegalGamma)))).tgt = τ.app (op ⦋0⦌)
        (((lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫
          lineMark g (m : SegalGamma)).app (op ⦋0⦌) q) :=
    fun q => (constMap_app_zero_apply (line T (m : SegalGamma)) _).trans
      ((tgt_pathSpaceArrow _).trans
      (congrArg (fun f => f.app (op ⦋0⦌) q) hP₁))
  have hm := (lineMark_lineEnd ι z v).trans hr.symm
  obtain ⟨k₀, hk₀⟩ := exists_arrow_eq
    (p := (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).obj ⟨lineEnd z v⟩) (q := c)
    ((pathSpaceArrow (P.app (op ⦋0⦌) (lineEnd z v))).map (constMap _)) (src_eq _)
    ((tgt_eq _).trans ((congrArg (fun q => τ.app (op ⦋0⦌) q) hm).trans
      ((tgt_eq r.point).symm.trans (congrArg (·.tgt) hk).symm)))
  obtain ⟨i, hi, e⟩ := exists_isIso_of_marks (lineMap (ι ≫ repointedι T g) (m : SegalGamma)) _ hμ τ
    P hP₀ hP₁ (s := (⟨lineEnd z v⟩ : gammaLevel (hoPointsDiagram hD) m)) (t := r) hm k₀ k hk₀ hk
  exact ⟨i, k₀, hi, e,
    hk₀.trans
      (congrArg (fun R => (pathSpaceArrow R).map (constMap _)) (lineMarkPins_lineEnd ι z v))⟩

/-- **A vertex over a pinned 1-morphism gives a morphism.** Its image is the class of the
1-morphism between the paths to the images of the new objects. -/
theorem exists_hom_of_pin
    (hμ : IsWeakEquivalence ((lineMap ι (m : SegalGamma)).app (op ⦋0⦌) ≫
      lineMark g (m : SegalGamma)))
    {x y : (T.obj m).Obj} (a : ((T.obj m).homSpace x y).Obj)
    (hz : repointedPin (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z) =
      ((markedHom (hT.2 m) x y).obj (hoCat.mk a)).edge)
    {s t : gammaLevel (hoPointsDiagram hD) m}
    (hs : (((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫ lineMark g (m : SegalGamma)).app (op ⦋0⦌)
      s.point =
      repointedObject (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z) (0 : Fin 2))
    (ht : (((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫ lineMark g (m : SegalGamma)).app (op ⦋0⦌)
      t.point =
      repointedObject (((ι.app m).app (op (cellIndex n ⦋1⦌ ⦋0⦌))).app (op ⦋0⦌) z) (1 : Fin 2))
    {u : (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).obj s ⟶
      (hoPointsFunctor hT m).obj (hoCat.mk x)}
    {w : (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).obj t ⟶
      (hoPointsFunctor hT m).obj (hoCat.mk y)}
    (hu : arrow u = (pathSpaceArrow ((((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫
      lineMarkPins g (m : SegalGamma)).app (op ⦋0⦌) s.point)).map (constMap _))
    (hw : arrow w = (pathSpaceArrow ((((lineMap ι (m : SegalGamma)).app (op ⦋0⦌)) ≫
      lineMarkPins g (m : SegalGamma)).app (op ⦋0⦌) t.point)).map (constMap _)) :
    ∃ f : s ⟶ t, (gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m).map f ≫ w =
      u ≫ (hoPointsFunctor hT m).map (hoCat.homMk a) := by
  let G := gammaFunctor (hoPointsMap hD hT.1 (ι ≫ repointedι T g)) m
  obtain ⟨i, u₀, hi, hiu, hu₀⟩ := exists_isIso_lineEnd ι z hT hD hμ 0 hs hu
  obtain ⟨i', w₀, hi', hiw, hw₀⟩ := exists_isIso_lineEnd ι z hT hD hμ 1 ht hw
  rw [hz, (levelMap_ends _).1] at hu₀
  rw [hz, (levelMap_ends _).2] at hw₀
  let e := (lineCell (D.obj m) 1).app (op ⦋0⦌) z
  let f₀ : (⟨lineEnd z 0⟩ : gammaLevel (hoPointsDiagram hD) m) ⟶ ⟨lineEnd z 1⟩ :=
    HoPoint.edgeHom e (lineCell_ends z 0) (lineCell_ends z 1)
  let e' := (lineCell (T.obj m) 1).app (op ⦋0⦌) (mapPoint (pinnedι _)
    ((markedHom (hT.2 m) x y).obj (hoCat.mk a)).edge)
  have he : ((lineMap (ι ≫ repointedι T g) (m : SegalGamma)).app (op ⦋1⦌)).app (op ⦋0⦌) e = e' :=
    (lineMap_lineCell ι z).trans (congrArg (fun q => (lineCell (T.obj m) 1).app (op ⦋0⦌)
      (mapPoint (pinnedι _) q)) hz)
  have hends : ∀ v : Fin 2, ((line T (m : SegalGamma)).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) e' =
        (G.obj ⟨lineEnd z v⟩).point := fun v =>
    (congrArg _ he.symm).trans ((congrArg (fun f => f.app (op ⦋0⦌) e)
      ((lineMap (ι ≫ repointedι T g) (m : SegalGamma)).naturality
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm.trans
      (congrArg (fun q => ((lineMap (ι ≫ repointedι T g) (m : SegalGamma)).app (op ⦋0⦌)).app
        (op ⦋0⦌) q) (lineCell_ends z v)))
  have hG : G.map f₀ ≫ w₀ = u₀ ≫ (hoPointsFunctor hT m).map (hoCat.homMk a) := by
    refine Eq.trans (congrArg (· ≫ w₀) (arrow_injective ?_))
      (edgeHom_comp_markedHom hT a (hends 0) (hends 1) hu₀ hw₀)
    exact (arrow_map _ _).trans ((congrArg (HoArrow.map _) (arrow_edgeHom e _ _)).trans
      ((HoArrow.map_ofEdge _ e).trans ((congrArg HoArrow.ofEdge he).trans
        (arrow_edgeHom e' _ _).symm)))
  obtain ⟨j, -, hj⟩ := hi.out
  refine ⟨j ≫ f₀ ≫ i', ?_⟩
  calc G.map (j ≫ f₀ ≫ i') ≫ w = G.map j ≫ G.map f₀ ≫ G.map i' ≫ w :=
        (congrArg (· ≫ w) ((G.map_comp j _).trans (congrArg (_ ≫ ·) (G.map_comp f₀ i')))).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    _ = G.map j ≫ (G.map i ≫ u) ≫ (hoPointsFunctor hT m).map (hoCat.homMk a) := by
        rw [hiw, hG, ← hiu]
    _ = u ≫ (hoPointsFunctor hT m).map (hoCat.homMk a) :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ u) ((G.map_comp j i).symm.trans
            ((congrArg G.map hj).trans (G.map_id _)))).trans (Category.id_comp u))))

end Morphisms

end BraidedDualizability.FramedPart

end
