/-
The change of objects of a symmetric monoidal 3-fold Segal space along its pointings.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Gamma
import Canon.HigherCat.LoopGamma
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedObjects
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.GoodLevels
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.PathClasses

/-!
# Pointed objects of a symmetric monoidal 3-fold Segal space

An object `e` at `⟨0⟩` has an image at every `⟨m⟩`; a pointing is an edge with a path from its
source to that image. The pointings are a diagram over Segal's category with the target as a map
to the objects, and the change of objects along it has, at every object `b`, the class of the
pointing as a morphism out of the image of `e`. This morphism is natural along paths of objects
and strictly natural over Segal's category.

* `BraidedDualizability.FramedPointing.pointings`, `pointedSpace`: the two diagrams.
* `pointing`, `push_pointing`: the morphism of an object and its images.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.HoPoint BraidedDualizability.FramedPart

namespace BraidedDualizability.FramedPointing

/-- The indices in the first direction. -/
abbrev firstIndex (a : ℕ) : Fin 3 → SimplexCategory :=
  (sliceFunctor 0 (zeroIndex 3)).obj ⦋a⦌

/-- Every entry of the index of the objects is `⦋0⦌`. -/
theorem firstIndex_zero_apply (i : Fin 3) : firstIndex 0 i = ⦋0⦌ := by
  fin_cases i <;> rfl

/-- Maps to the index of the objects are unique. -/
theorem hom_firstIndex_zero_ext {K : Fin 3 → SimplexCategory} (f g : K ⟶ firstIndex 0) : f = g :=
  funext fun i => by
    have : Subsingleton (K i ⟶ firstIndex 0 i) := by
      rw [firstIndex_zero_apply]
      infer_instance
    exact Subsingleton.elim _ _

/-- The index of the objects read after splitting off the first one, to that of the objects. -/
def toFirstIndex : (consFunctor 2).obj (⦋0⦌, zeroIndex 2) ⟶ firstIndex 0 :=
  fun i => eqToHom ((by fin_cases i <;> rfl :
    ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) i = ⦋0⦌).trans
    (firstIndex_zero_apply i).symm)

variable (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)

/-- The first direction of the values. -/
abbrev firstDirection : SegalGamma ⥤ SimplicialObject SSet.{u} :=
  T ⋙ (Functor.whiskeringLeft _ _ _).obj (sliceFunctor 0 (zeroIndex 3)).op

/-- The edges of the first direction. -/
abbrev edges : SegalGamma ⥤ SSet.{u} :=
  firstDirection T ⋙ (evaluation _ _).obj (op ⦋1⦌)

/-- The objects of the first direction. -/
abbrev objects : SegalGamma ⥤ SSet.{u} :=
  firstDirection T ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- The ends of edges. -/
abbrev endMap (i : Fin 2) : edges T ⟶ objects T :=
  Functor.whiskerLeft (firstDirection T)
    ((evaluation _ _).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)

variable (e : (((firstDirection T).obj (0 : ℕ)) _⦋0⦌) _⦋0⦌)

/-- The image of the object at `⟨m⟩`. -/
abbrev baseObj (m : SegalGamma) : (((firstDirection T).obj m) _⦋0⦌) _⦋0⦌ :=
  (((firstDirection T).map (SegalGamma.unitHom m)).app (op ⦋0⦌)).app (op ⦋0⦌) e

/-- The images of the object, as a map from the point. -/
def baseNat : (Functor.const SegalGamma).obj (Δ[0] : SSet.{u}) ⟶ objects T where
  app m := SSet.const (baseObj T e m)
  naturality m m' f := by
    have h : SegalGamma.unitHom m ≫ f = SegalGamma.unitHom m' := SegalGamma.hom_zero_ext _ _
    show 𝟙 _ ≫ SSet.const (baseObj T e m') =
      SSet.const (baseObj T e m) ≫ ((firstDirection T).map f).app (op ⦋0⦌)
    rw [Category.id_comp, SSet.const_comp]
    refine congrArg SSet.const ?_
    rw [baseObj, baseObj, ← h, Functor.map_comp]
    rfl

/-- The pointings: an edge and a path from its source to the image of the object. -/
abbrev pointings : SegalGamma ⥤ SSet.{u} :=
  hoPullbackFunctor (endMap T 0) (baseNat T e)

/-- The objects, read after splitting off the first index. -/
def objectsToSplit : objects T ⟶ T ⋙ objectSpace 2 where
  app m := (T.obj m).map toFirstIndex.op
  naturality _ _ f := ((T.map f).naturality toFirstIndex.op).symm

/-- The target of a pointing, among the objects read after splitting off the first index. -/
def targetMap : pointings T e ⟶ T ⋙ objectSpace 2 :=
  hoPullbackFunctor.fst (endMap T 0) (baseNat T e) ≫ endMap T 1 ≫ objectsToSplit T

/-- The change of objects along the targets. -/
abbrev pointedSpace : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3 :=
  repointed T (targetMap T e)

variable (m : SegalGamma)

/-- The later entries of the index of the objects. -/
abbrev laterIndex : (Fin 2 → SimplexCategory)ᵒᵖ :=
  op fun i => firstIndex 0 i.succ

/-- The relabelling of the index of the objects. -/
def splitIndex : firstIndex 0 ⟶ (consFunctor 2).obj (⦋0⦌, fun i => firstIndex 0 i.succ) :=
  relabelFirst 2 (firstIndex 0)

/-- The objects read at the relabelled index, among the objects. -/
abbrev fromSplit : (((splitFirst 2).obj (T.obj m)).obj (op ⦋0⦌)).obj laterIndex ⟶
    ((firstDirection T).obj m).obj (op ⦋0⦌) :=
  (T.obj m).map splitIndex.op

/-- The objects of the change of objects. -/
abbrev pointedObjects : SSet.{u} :=
  hoPullback (vertexLegAt T m (op ⦋0⦌) laterIndex)
    ((vertexPower.obj (op ⦋0⦌)).map (markAt T (targetMap T e) m laterIndex))

/-- The object under a pointed one. -/
abbrev underlying : pointedObjects T e m ⟶ ((firstDirection T).obj m).obj (op ⦋0⦌) :=
  ((repointedι T (targetMap T e)).app m).app (op (firstIndex 0))

/-- The pointing of a pointed object. -/
def mark : pointedObjects T e m ⟶ hoPullback ((endMap T 0).app m) ((baseNat T e).app m) :=
  hoPullback.snd _ _ ≫ vertexPower.π (op ⦋0⦌) ((pointings T e).obj m) 0

/-- The edge of a pointed object. -/
def markEdge : pointedObjects T e m ⟶ ((firstDirection T).obj m).obj (op ⦋1⦌) :=
  mark T e m ≫ hoPullback.fst ((endMap T 0).app m) ((baseNat T e).app m)

/-- The path from the source of its edge. -/
def sourcePath : pointedObjects T e m ⟶ pathSpace (((firstDirection T).obj m).obj (op ⦋0⦌)) :=
  mark T e m ≫ hoPullback.path ((endMap T 0).app m) ((baseNat T e).app m)

/-- The path from the object to the target of its edge. -/
def targetPath : pointedObjects T e m ⟶ pathSpace (((firstDirection T).obj m).obj (op ⦋0⦌)) :=
  hoPullback.path _ _ ≫ (ihom Δ[1]).map
    (vertexPower.π (op ⦋0⦌) _ 0 ≫ fromSplit T m)

theorem sourcePath_zero : sourcePath T e m ≫ pathSpace.ev _ 0 =
    markEdge T e m ≫ (endMap T 0).app m :=
  (Category.assoc _ _ _).trans ((congrArg (mark T e m ≫ ·)
    (hoPullback.condition₀ _ _).symm).trans (Category.assoc _ _ _).symm)

theorem sourcePath_one : sourcePath T e m ≫ pathSpace.ev _ 1 = SSet.const (baseObj T e m) :=
  (Category.assoc _ _ _).trans ((congrArg (mark T e m ≫ ·)
    (hoPullback.condition₁ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      (SSet.comp_const _ _)))

theorem vertexLegAt_π :
    vertexLegAt T m (op ⦋0⦌) laterIndex ≫ vertexPower.π _ _ 0 = 𝟙 _ := by
  change ((((splitFirst 2).obj (T.obj m)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app _) = 𝟙 _
  have h0 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 _))
  rw [h0]
  simp

theorem underlying_eq : underlying T e m =
    hoPullback.fst _ _ ≫ fromSplit T m :=
  repointedι_app_app T (targetMap T e) m (op (firstIndex 0))

theorem targetPath_zero : targetPath T e m ≫ pathSpace.ev _ 0 = underlying T e m := by
  rw [underlying_eq, targetPath, Category.assoc, pathSpace.map_ev, ← Category.assoc,
    ← hoPullback.condition₀, Category.assoc]
  refine congrArg (hoPullback.fst _ _ ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fromSplit T m) (vertexLegAt_π T m)).trans
      (Category.id_comp _))

theorem markAt_fromSplit : markAt T (targetMap T e) m laterIndex ≫ fromSplit T m =
    hoPullback.fst ((endMap T 0).app m) ((baseNat T e).app m) ≫ (endMap T 1).app m := by
  let v : (consFunctor 2).obj (⦋0⦌, fun i => firstIndex 0 i.succ) ⟶
      (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    (consFunctor 2).map ((𝟙 _, toZero fun i => firstIndex 0 i.succ) : _ × _)
  have h : (T.obj m).map toFirstIndex.op ≫ (T.obj m).map v.op ≫ (T.obj m).map splitIndex.op =
      𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      hom_firstIndex_zero_ext (_ ≫ toFirstIndex) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  change ((hoPullback.fst ((endMap T 0).app m) ((baseNat T e).app m) ≫ (endMap T 1).app m ≫
    (T.obj m).map toFirstIndex.op) ≫ (T.obj m).map v.op) ≫ (T.obj m).map splitIndex.op = _
  simp only [Category.assoc]
  exact congrArg (hoPullback.fst _ _ ≫ ·)
    ((congrArg ((endMap T 1).app m ≫ ·) h).trans (Category.comp_id _))

theorem targetPath_one : targetPath T e m ≫ pathSpace.ev _ 1 =
    markEdge T e m ≫ (endMap T 1).app m := by
  rw [targetPath, Category.assoc, pathSpace.map_ev, ← Category.assoc, ← hoPullback.condition₁,
    Category.assoc, markEdge, mark]
  exact ((congrArg (hoPullback.snd _ _ ≫ ·)
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fromSplit T m) (vertexPower.map_π _ 0))).trans
      ((Category.assoc _ _ _).trans
        (congrArg (vertexPower.π _ _ 0 ≫ ·) (markAt_fromSplit T e m))))).trans
    (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

section Classes

open BraidedDualizability.TensBridge.LabelData (zeroImage push zeroImage_map)

variable {T} (hT : IsSymmetricMonoidal T) {m : ℕ}

/-- The object `e` as an object at `⟨0⟩`. -/
abbrev baseLevel : gammaLevel (hoPointsDiagram hT) 0 :=
  ⟨e⟩

include hT in
/-- The first direction is a Segal space. -/
theorem isSegalSpace_firstDirection : IsSegalSpace ((firstDirection T).obj m) :=
  isSegalSpace_firstSlice hT m

include hT in
/-- The levels of the first direction are Kan complexes. -/
theorem kanComplex_firstDirection (a : ℕ) :
    SSet.KanComplex (((firstDirection T).obj m).obj (op ⦋a⦌)) :=
  (isSegalSpace_firstSlice hT m).1 a

include hT in
/-- The spaces of pointings are Kan complexes. -/
theorem kanComplex_pointings (m : SegalGamma) : SSet.KanComplex ((pointings T e).obj m) :=
  @kanComplex_hoPullback _ _ _ ((endMap T 0).app m) ((baseNat T e).app m)
    ((isSegalSpace_firstSlice hT m).1 1) kanComplex_stdSimplex_zero
    ((isSegalSpace_firstSlice hT m).1 0)

include hT in
/-- The spaces of pointed objects are Kan complexes. -/
theorem kanComplex_pointedObjects : SSet.KanComplex (pointedObjects T e m) :=
  @kanComplex_repointed _ _ _ T _ (targetMap T e) m (kanComplex_pointings e hT m)
    (fun K => (hT.1 m).1.kanComplex_obj 0 K.unop) (op (firstIndex 0))

include hT in
/-- The paths of pointed objects. -/
theorem isSegalSpace_pointedObjects :
    IsSegalSpace (constSimplicialSpace (pointedObjects T e m)) :=
  @isSegalSpace_const _ (kanComplex_pointedObjects e hT)

/-- The object at `⟨m⟩` under a pointed one. -/
abbrev pointedObj (b : (pointedObjects T e m) _⦋0⦌) : gammaLevel (hoPointsDiagram hT) m :=
  ⟨(underlying T e m).app (op ⦋0⦌) b⟩

/-- The pointed object as a parameter. -/
abbrev param (b : (pointedObjects T e m) _⦋0⦌) :
    HoPoint (isSegalSpace_pointedObjects e hT (m := m)) :=
  ⟨b⟩

/-- The class of the pointing of a pointed object. -/
def pointing (b : (pointedObjects T e m) _⦋0⦌) :
    zeroImage (baseLevel e hT) m ⟶ pointedObj e hT b :=
  have := kanComplex_pointedObjects e hT (m := m)
  have := kanComplex_firstDirection hT (m := m) 0
  eqToHom (congrArg HoPoint.mk (const_app_vertex (baseObj T e m) b).symm) ≫
    (pathIso (isSegalSpace_firstDirection hT (m := m)) (sourcePath T e m) (sourcePath_zero T e m)
      (sourcePath_one T e m) (param e hT b)).inv ≫
    edgeClass (isSegalSpace_firstDirection hT (m := m)) (markEdge T e m) rfl rfl (param e hT b) ≫
    (pathIso (isSegalSpace_firstDirection hT (m := m)) (targetPath T e m) (targetPath_zero T e m)
      (targetPath_one T e m) (param e hT b)).inv

/-- Pointings move along paths of pointed objects. -/
theorem pointing_natural {b b' : (pointedObjects T e m) _⦋0⦌}
    (t : param e hT b ⟶ param e hT b') :
    pointing e hT b ≫ pathImage (isSegalSpace_firstDirection hT (m := m)) (underlying T e m) t =
      pointing e hT b' := by
  have := kanComplex_pointedObjects e hT (m := m)
  have := kanComplex_firstDirection hT (m := m) 0
  have key : ∀ {C : Type u} [Category.{u} C] {z a a' c c' x x' y y' : C} (η : z ⟶ a) (η' : z ⟶ a')
      (A : x ≅ a) (A' : x' ≅ a') (E : x ⟶ y) (E' : x' ⟶ y') (F : c ≅ y) (F' : c' ≅ y')
      (ic : a ⟶ a') (ia : x ⟶ x') (ig : y ⟶ y') (iu : c ⟶ c'),
      η ≫ ic = η' → A.hom ≫ ic = ia ≫ A'.hom → E ≫ ig = ia ≫ E' → F.hom ≫ ig = iu ≫ F'.hom →
        (η ≫ A.inv ≫ E ≫ F.inv) ≫ iu = η' ≫ A'.inv ≫ E' ≫ F'.inv := by
    intro C _ z a a' c c' x x' y y' η η' A A' E E' F F' ic ia ig iu h₀ h₁ h₂ h₃
    rw [← Iso.comp_inv_eq, Category.assoc] at h₁
    have h₃' : F.inv ≫ iu = ig ≫ F'.inv := by
      rw [Iso.inv_comp_eq, reassoc_of% h₃, Iso.hom_inv_id, Category.comp_id]
    simp only [Category.assoc]
    rw [h₃', reassoc_of% h₂, ← h₁, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      reassoc_of% h₀]
  refine key _ _ _ _ _ _ _ _
    (pathImage (isSegalSpace_firstDirection hT (m := m)) (SSet.const (baseObj T e m)) t) _ _ _ ?_
    (pathClass_natural (hZ := isSegalSpace_firstDirection hT (m := m)) (sourcePath T e m)
      (sourcePath_zero T e m) (sourcePath_one T e m) t)
    (edgeClass_natural (hZ := isSegalSpace_firstDirection hT (m := m)) (markEdge T e m) rfl rfl t)
    (pathClass_natural (hZ := isSegalSpace_firstDirection hT (m := m)) (targetPath T e m)
      (targetPath_zero T e m) (targetPath_one T e m) t)
  rw [pathImage_const]
  exact eqToHom_trans _ _

/-- Pointed objects in one component are carried to each other by an isomorphism. -/
theorem exists_iso_of_π₀_eq {b b' : (pointedObjects T e m) _⦋0⦌}
    (h : SSet.π₀.mk b = SSet.π₀.mk b') :
    ∃ i : pointedObj e hT b ≅ pointedObj e hT b', pointing e hT b ≫ i.hom = pointing e hT b' := by
  have := kanComplex_pointedObjects e hT (m := m)
  obtain ⟨t⟩ := nonempty_iso_of_π₀_eq (hZ := isSegalSpace_pointedObjects e hT)
    (p := param e hT b) (q := param e hT b') h
  exact ⟨pathImageIso (isSegalSpace_firstDirection hT (m := m)) (underlying T e m) t.hom,
    pointing_natural e hT t.hom⟩

section Gamma

variable {k : ℕ} (h : @Quiver.Hom SegalGamma _ m k)

/-- The map of pointed objects of a map of Segal's category. -/
abbrev pointedMap : pointedObjects T e m ⟶ pointedObjects T e k :=
  ((pointedSpace T e).map h).app (op (firstIndex 0))

theorem pointedMap_underlying : pointedMap e h ≫ underlying T e k =
    underlying T e m ≫ ((firstDirection T).map h).app (op ⦋0⦌) :=
  congrArg (fun t => t.app (op (firstIndex 0))) ((repointedι T (targetMap T e)).naturality h)

/-- The object under the image is the image of the object. -/
theorem pointedObj_pointedMap (b : (pointedObjects T e m) _⦋0⦌) :
    pointedObj e hT ((pointedMap e h).app (op ⦋0⦌) b) =
      (gammaPr (hoPointsDiagram hT) h).obj (pointedObj e hT b) :=
  congrArg HoPoint.mk (congrArg (fun t => t.app (op ⦋0⦌) b) (pointedMap_underlying e h))

theorem pointedMap_mark :
    pointedMap e h ≫ mark T e k = mark T e m ≫ (pointings T e).map h := by
  have hs : ∀ j : SegalGamma,
      ((repointedMarks T (targetMap T e)).app j).app (op (firstIndex 0)) =
        hoPullback.snd (vertexLegAt T j (op ⦋0⦌) laterIndex)
          ((vertexPower.obj (op ⦋0⦌)).map (markAt T (targetMap T e) j laterIndex)) := fun j => by
    refine Eq.trans (b := (hoPullback.snd _ _ ≫ 𝟙 _) ≫ 𝟙 _) rfl ?_
    rw [Category.comp_id, Category.comp_id]
    rfl
  have hn := congrArg (fun t => t.app (op (firstIndex 0)))
    ((repointedMarks T (targetMap T e)).naturality h)
  rw [NatTrans.comp_app, NatTrans.comp_app, hs, hs] at hn
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ vertexPower.π (op ⦋0⦌) _ 0) hn).trans
    ((Category.assoc _ _ _).trans ((congrArg (hoPullback.snd _ _ ≫ ·)
      (vertexPower.map_π ((pointings T e).map h) 0)).trans (Category.assoc _ _ _).symm)))

theorem pointedMap_markEdge : pointedMap e h ≫ markEdge T e k =
    markEdge T e m ≫ ((firstDirection T).map h).app (op ⦋1⦌) := by
  rw [markEdge, ← Category.assoc, pointedMap_mark]
  exact (Category.assoc _ _ _).trans ((congrArg (mark T e m ≫ ·)
    ((hoPullbackFunctor.fst (endMap T 0) (baseNat T e)).naturality h)).trans
    (Category.assoc _ _ _).symm)

theorem pointedMap_sourcePath : pointedMap e h ≫ sourcePath T e k =
    sourcePath T e m ≫ (ihom Δ[1]).map (((firstDirection T).map h).app (op ⦋0⦌)) := by
  rw [sourcePath, ← Category.assoc, pointedMap_mark]
  exact (Category.assoc _ _ _).trans
    ((congrArg (mark T e m ≫ ·) (hoPullback.map_path _ _ _ ((endMap T 0).naturality h).symm
      ((baseNat T e).naturality h).symm)).trans (Category.assoc _ _ _).symm)

theorem pointedMap_targetPath : pointedMap e h ≫ targetPath T e k =
    targetPath T e m ≫ (ihom Δ[1]).map (((firstDirection T).map h).app (op ⦋0⦌)) := by
  let c : ((T ⋙ splitFirst 2).obj m).obj (op ⦋0⦌) ⟶ ((T ⋙ splitFirst 2).obj k).obj (op ⦋0⦌) :=
    ((T ⋙ splitFirst 2).map h).app (op ⦋0⦌)
  have hp : pointedMap e h ≫
      hoPullback.path (vertexLegAt T k (op ⦋0⦌) laterIndex)
        ((vertexPower.obj (op ⦋0⦌)).map (markAt T (targetMap T e) k laterIndex)) =
      hoPullback.path _ _ ≫
        (ihom Δ[1]).map ((vertexPower.obj (op ⦋0⦌)).map (c.app laterIndex)) := by
    refine (hoPullback.map_path _ _ _
      ((vertexLegs T).naturality (Prod.mkHom (Prod.mkHom h (𝟙 (op ⦋0⦌))) (𝟙 laterIndex))).symm
      ((markLegs T (targetMap T e)).naturality
        (Prod.mkHom (Prod.mkHom h (𝟙 (op ⦋0⦌))) (𝟙 laterIndex))).symm).trans ?_
    refine congrArg (fun t => hoPullback.path _ _ ≫ (ihom Δ[1]).map t) ?_
    simp [c]
    rfl
  rw [targetPath, targetPath, ← Category.assoc, hp, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (fun t => hoPullback.path _ _ ≫ (ihom Δ[1]).map t) ?_
  rw [← Category.assoc, vertexPower.map_π, Category.assoc, Category.assoc]
  exact congrArg (vertexPower.π _ _ 0 ≫ ·) ((T.map h).naturality splitIndex.op).symm

/-- The image of a pointing is the pointing of the image. -/
theorem push_pointing (b : (pointedObjects T e m) _⦋0⦌) :
    push h (pointing e hT b) ≫ eqToHom (pointedObj_pointedMap e hT h b).symm =
      pointing e hT ((pointedMap e h).app (op ⦋0⦌) b) := by
  have := kanComplex_pointedObjects e hT (m := m)
  have := kanComplex_pointedObjects e hT (m := k)
  have := kanComplex_firstDirection hT (m := m) 0
  have := kanComplex_firstDirection hT (m := k) 0
  let φ := (firstDirection T).map h
  let F := HoPoint.map (hZ := isSegalSpace_firstDirection hT (m := m))
    (hZ' := isSegalSpace_firstDirection hT (m := k)) φ
  refine arrow_injective ?_
  refine ((congrArg arrow (Category.assoc _ _ _)).trans
    (arrow_eqToHom_comp_comp_eqToHom _ _ _)).trans ?_
  have key : ∀ {z a x y c : HoPoint (isSegalSpace_firstDirection hT (m := m))}
      {z' a' x' y' c' : HoPoint (isSegalSpace_firstDirection hT (m := k))} (η : z ⟶ a) (A : x ≅ a)
      (E : x ⟶ y) (B : c ≅ y) (η' : z' ⟶ a') (A' : x' ≅ a') (E' : x' ⟶ y') (B' : c' ≅ y'),
      arrow (F.map η) = arrow η' → arrow (F.map A.hom) = arrow A'.hom →
      arrow (F.map E) = arrow E' → arrow (F.map B.hom) = arrow B'.hom →
        arrow (F.map (η ≫ A.inv ≫ E ≫ B.inv)) = arrow (η' ≫ A'.inv ≫ E' ≫ B'.inv) := by
    intro z a x y c z' a' x' y' c' η A E B η' A' E' B' h₁ h₂ h₃ h₄
    simp only [F.map_comp]
    exact arrow_comp_congr h₁ (arrow_comp_congr (arrow_inv_congr (f := F.mapIso A) h₂)
      (arrow_comp_congr h₃ (arrow_inv_congr (f := F.mapIso B) h₄)))
  refine key _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · refine (congrArg arrow (eqToHom_map F _)).trans
      ((arrow_eqToHom _).trans (Eq.trans ?_ (arrow_eqToHom _).symm))
    exact congrArg (fun x => HoArrow.id x.point) (zeroImage_map (baseLevel e hT) h)
  · exact arrow_map_pathClass _ (sourcePath_zero T e m) (sourcePath_one T e m) φ (pointedMap e h)
      (sourcePath_zero T e k) (sourcePath_one T e k) (pointedMap_sourcePath e h) _ _ rfl
  · refine (arrow_map _ _).trans ?_
    rw [arrow_edgeClass, arrow_edgeClass, HoArrow.map_ofEdge]
    exact congrArg (fun t => HoArrow.ofEdge (t.app (op ⦋0⦌) b))
      (pointedMap_markEdge e h).symm
  · exact arrow_map_pathClass _ (targetPath_zero T e m) (targetPath_one T e m) φ (pointedMap e h)
      (targetPath_zero T e k) (targetPath_one T e k) (pointedMap_targetPath e h) _ _ rfl

end Gamma

end Classes

end BraidedDualizability.FramedPointing

end
