import Canon.PrTensor.Presentation.Proofs.TensPort.Anchor
import Canon.PrTensor.Presentation.Proofs.TensPort.DataPoints
import Canon.PrTensor.Presentation.Proofs.TensPort.MorphismClass
import Canon.PrTensor.Presentation.Proofs.TensPort.FirstLine
import Canon.PrTensor.Presentation.Proofs.TensPort.LevelFibrant
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ObjectComponents
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StagesVertices
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StageSpaces

/-!
# Cells of diagrams of strings in the replaced and anchored spaces

Vertices and faces of anchored cells, their images in the replaced spaces of strings, and the
comparison of their classes with those of the strings.
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.Universe

open Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open MultiSimplicialSpace GammaSpace

section

/-- The face of the image of a morphism between triangles is the image of its face. -/
theorem MultiSimplicialSpace.mapCell₁_faceMap_map {n : ℕ} {Y W : MultiSimplicialSpace.{w} (n + 2)}
    (F : Y ⟶ W) {ω : Simplices (Y.slice.obj (op ⦋2⦌)) 1} (i : Fin 3)
    {c : Simplices (Y.slice.obj (op ⦋1⦌)) 1} (e : mapCell₁ (faceMap _ i) ω = c) :
    mapCell₁ (faceMap _ i) (mapCell₁ (sliceMap F _) ω) = mapCell₁ (sliceMap F _) c :=
  (congrArg (fun G ↦ mapCell₁ G ω) (faceMap_comp_sliceMap F i).symm).trans
    (congrArg (mapCell₁ (sliceMap F _)) e)

/-- The face of the image of a morphism between squares is the image of its face. -/
theorem MultiSimplicialSpace.mapCell₂_faceMap_map {n : ℕ} {Y W : MultiSimplicialSpace.{w} (n + 3)}
    (F : Y ⟶ W) {ω : Simplices ((Y.slice.obj (op ⦋2⦌)).slice.obj (op ⦋1⦌)) 1} (i : Fin 3)
    {c : Simplices ((Y.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1}
    (e : mapCell₂ (faceMap _ i) ω = c) :
    mapCell₂ (faceMap _ i) (mapCell₂ (sliceMap F _) ω) = mapCell₂ (sliceMap F _) c :=
  (congrArg (fun G ↦ mapCell₂ G ω) (faceMap_comp_sliceMap F i).symm).trans
    (congrArg (mapCell₂ (sliceMap F _)) e)

end

section

namespace MultiSimplicialSpace

open Canon.MultiSimplicialSpace

variable {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} {x y : X.Object}

/-- The degenerate triangle at the first vertex exhibits a morphism as its composite with an
identity. -/
theorem isComposite_degeneracy_zero (f : (Hom x y).Object) :
    IsComposite (identity x) f f (degeneracy 0 f.1) := by
  have comp : ∀ {θ θ' : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌}, θ = θ' →
      Object.map (X.slice.map θ.op) f.1 = Object.map (X.slice.map θ'.op) f.1 := by
    rintro θ _ rfl
    rfl
  have face_eq : ∀ (i : Fin 3), face i (degeneracy 0 f.1) =
      Object.map (X.slice.map (SimplexCategory.δ i ≫ SimplexCategory.σ 0).op) f.1 := fun i ↦ by
    rw [op_comp, Functor.map_comp]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ((face_eq 2).trans (comp (θ' := SimplexCategory.σ 0 ≫ SimplexCategory.δ 1)
      (by decide))).trans ?_
    have hs : face 1 f.1 = objectSimplex x (MultiSimplex.zero n) := by
      obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 f.2.1
      rw [Subsingleton.elim θ (𝟙 _), op_id, CategoryTheory.Functor.map_id] at hθ
      exact hθ.symm
    rw [op_comp, Functor.map_comp]
    exact (congrArg (degeneracy 0) hs).trans (degeneracy_degenerate x 0)
  · refine ((face_eq 0).trans (comp (θ' := 𝟙 _) (by decide))).trans ?_
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  · refine ((face_eq 1).trans (comp (θ' := 𝟙 _) (by decide))).trans ?_
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl

end MultiSimplicialSpace

end

section

variable {Y Z : GammaSpace.{w} 3} (η : Y ⟶ Z)

/-- The level at one point of a map of diagrams. -/
abbrev mapLevel (m : ℕ) : Y.level m ⟶ Z.level m :=
  (Functor.curry.map η).app (SegalGamma.mk m)

/-- A weak equivalence of Kan complexes carries a contractible component to one. -/
theorem isWeakEquivalence_terminal_componentsSubcomplex {S T : SSet.{w}} [SSet.KanComplex S]
    [SSet.KanComplex T] {Φ : S ⟶ T} (hΦ : IsWeakEquivalence Φ) (x : S _⦋0⦌)
    (h : IsWeakEquivalence
      (terminal.from (componentsSubcomplex S {SSet.π₀.mk x} : SSet))) :
    IsWeakEquivalence
      (terminal.from (componentsSubcomplex T {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)} : SSet)) := by
  have hs : SSet.mapπ₀ Φ (SSet.π₀.mk x) = SSet.π₀.mk (Φ.app (op ⦋0⦌) x) := SSet.mapπ₀_mk Φ x
  let a : (componentsSubcomplex S {SSet.π₀.mk x} : SSet) ⟶
      (componentsSubcomplex T {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)} : SSet) :=
    componentsLift _ ((componentsSubcomplex S {SSet.π₀.mk x}).ι ≫ Φ) fun y ↦
      ((SSet.mapπ₀_mk Φ _).symm.trans ((congrArg (SSet.mapπ₀ Φ)
        (π₀_mk_mem_of_componentsSubcomplex {SSet.π₀.mk x} y)).trans hs) :)
  have ha : IsWeakEquivalence a := isWeakEquivalence_componentsLift hΦ (S := {SSet.π₀.mk x})
    (T := {SSet.π₀.mk (Φ.app (op ⦋0⦌) x)})
    (fun c ↦ ⟨fun hc ↦ (congrArg (SSet.mapπ₀ Φ) hc).trans hs,
      fun hc ↦ hΦ.bijective_mapπ₀.1 (hc.trans hs.symm)⟩) (componentsLift_ι _ _ _)
  refine (IsWeakEquivalence.comp_iff_right ha).1 ?_
  rw [terminal.comp_from]
  exact h

end

section

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram.{w})

/-- Anchored strings give points of the space of the diagram. -/
noncomputable def anchoredMap : (anchored P.stringSpace) ⟶ P.moritaSpace :=
  discreteLift (i := 0)
      (discreteLift (i := 1)
          ((anchoredInclusion P.stringSpace) ≫ InjectiveReplacement.unit P.stringSpace)
          (hasConstantObjects_constantPart _ _ (by simp)) ≫
        InjectiveReplacement.unit P.columnStage)
      (hasConstantObjects_constantPart _ _ (by simp)) ≫
    InjectiveReplacement.unit P.edgeStage

/-- The strings over one point in their replacement. -/
noncomputable abbrev toReplacedStrings : P.stringSpace.level 1 ⟶ P.replacedStrings.level 1 :=
  mapLevel (Z := P.replacedStrings) (InjectiveReplacement.unit P.stringSpace) 1

/-- The strings over one point are weakly equivalent to their replacement. -/
theorem isLevelwiseWeakEquivalence_toReplacedStrings :
    IsLevelwiseWeakEquivalence P.toReplacedStrings := fun k ↦
  InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.stringSpace (SegalGamma.mk 1, k)

end TensorMoritaDiagram

end

section

/-- A map of diagrams of simplicial sets commutes with restriction on vertices. -/
theorem NatTrans.app_naturality_vertex {J : Type} [Category J] {A B : J ⥤ SSet.{w}} (τ : A ⟶ B)
    {a b : J} (q : a ⟶ b) (e : (A.obj a) _⦋0⦌) :
    (τ.app b).app (op ⦋0⦌) ((A.map q).app (op ⦋0⦌) e) =
      (B.map q).app (op ⦋0⦌) ((τ.app a).app (op ⦋0⦌) e) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality q) (op ⦋0⦌)) e

/-- Over no point the objects of a symmetric monoidal space form one component. -/
theorem GammaSpace.IsSymmetricMonoidalNFoldSegalSpace.subsingleton_π₀_zero {n : ℕ}
    {Z : GammaSpace.{w} n} (hZ : Z.IsSymmetricMonoidalNFoldSegalSpace)
    (k : (MultiSimplex n)ᵒᵖ) : Subsingleton (SSet.π₀ ((Z.level 0).obj k)) := by
  refine ⟨fun a b ↦ (hZ.segal 0 k).bijective_mapπ₀.1 ?_⟩
  obtain ⟨v, rfl⟩ := a.mk_surjective
  obtain ⟨w, rfl⟩ := b.mk_surjective
  exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i ↦ i.elim0))

end

section

open TensorMoritaDiagram

/-- A vertex at the vanishing index as an object of the injectively fibrant replacement. -/
noncomputable abbrev GammaSpace.replaceObject (Y : GammaSpace.{w} 3)
    (v : (Y.obj (SegalGamma.mk 1, op (MultiSimplex.zero 3))) _⦋0⦌) :
    (GammaSpace.level (InjectiveReplacement.obj Y) 1).Object :=
  ((InjectiveReplacement.unit Y).app (SegalGamma.mk 1, op (MultiSimplex.zero 3))).app (op ⦋0⦌) v

/-- Replacement respects components of objects. -/
theorem GammaSpace.π₀_mk_replaceObject (Y : GammaSpace.{w} 3)
    {v v' : (Y.obj (SegalGamma.mk 1, op (MultiSimplex.zero 3))) _⦋0⦌}
    (h : SSet.π₀.mk v = SSet.π₀.mk v') :
    SSet.π₀.mk (replaceObject Y v) = SSet.π₀.mk (replaceObject Y v') :=
  congrArg (SSet.mapπ₀ ((InjectiveReplacement.unit Y).app
    (SegalGamma.mk 1, op (MultiSimplex.zero 3)))) h

/-- A lift to a classification takes an anchored object to the object at its image. -/
theorem GammaSpace.discreteLift_anchorObj {X A W : GammaSpace.{w} 3} (i : Fin 3)
    (f : (anchored X) ⟶ A) (g : GammaSpace.classify i A ⟶ W)
    (hT : HasConstantObjects i (constantPart (vertexSets X) {0, 1}))
    [∀ k, SSet.Quasicategory ((directionVertices i (A.level 1)).obj k)]
    (x : (X.level 1).Object) :
    Object.map ((Functor.curry.map (discreteLift f hT ≫ g)).app (SegalGamma.mk 1)) (anchorObj x) =
      (g.app (SegalGamma.mk 1, op (MultiSimplex.zero 3))).app (op ⦋0⦌)
        (classifyObject i (X := A.level 1)
          (Object.map ((Functor.curry.map f).app (SegalGamma.mk 1)) (anchorObj x))) :=
  congrArg ((g.app (SegalGamma.mk 1, op (MultiSimplex.zero 3))).app (op ⦋0⦌))
    (discreteLift_object f hT (SegalGamma.mk 1) _)

/-- Anchored objects include as objects. -/
theorem GammaSpace.anchoredInclusion_anchorObj {X Y : GammaSpace.{w} 3} (g : X ⟶ Y)
    (x : (X.level 1).Object) :
    Object.map ((Functor.curry.map ((anchoredInclusion X) ≫ g)).app (SegalGamma.mk 1))
      (anchorObj x) = Object.map ((Functor.curry.map g).app (SegalGamma.mk 1)) x :=
  congrArg ((g.app (SegalGamma.mk 1, op (MultiSimplex.zero 3))).app (op ⦋0⦌))
    (ofVertices_app_zero _ _)

namespace TensorMoritaDiagram

variable {P : TensorMoritaDiagram.{w}} (hS₁ : IsSegalAlong 1 (P.replacedStrings.level 1))
  (hS₀ : IsSegalAlong 0 (P.replacedColumns.level 1))

include hS₁ hS₀

/-- The image of an anchored object is the object of the two classifications at it. -/
theorem anchoredMap_anchorObj (x : (P.stringSpace.level 1).Object) :
    have := quasicategory_directionVertices hS₁
    have := quasicategory_directionVertices hS₀
    Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1)) (anchorObj x) =
      replaceObject P.edgeStage (classifyObject 0 (X := P.replacedColumns.level 1)
        (replaceObject P.columnStage (classifyObject 1 (X := P.replacedStrings.level 1)
          (replaceObject P.stringSpace x)))) := by
  have := quasicategory_directionVertices hS₁
  have := quasicategory_directionVertices hS₀
  exact (discreteLift_anchorObj (A := P.replacedColumns) 0 _ _ _ x).trans
    (congrArg (fun w ↦ replaceObject P.edgeStage
        (classifyObject 0 (X := P.replacedColumns.level 1) w))
      ((discreteLift_anchorObj (A := P.replacedStrings) 1 _ _ _ x).trans
        (congrArg (fun w ↦ replaceObject P.columnStage
            (classifyObject 1 (X := P.replacedStrings.level 1) w))
          (anchoredInclusion_anchorObj _ x))))

omit hS₀ in
/-- The ends of a string over a point give one component after classification. -/
theorem π₀_mk_classifyObject_string (h : P.IsStringDiagram) (f : P.cat 1 0 1) :
    have := quasicategory_directionVertices hS₁
    SSet.π₀.mk (classifyObject 1 (X := P.replacedStrings.level 1)
        (replaceObject P.stringSpace
          (objPoint ((P.restrB 1 0 (SimplexCategory.δ 1)).obj f)
              : (P.stringSpace.level 1).Object))) =
      SSet.π₀.mk (classifyObject 1 (X := P.replacedStrings.level 1)
        (replaceObject P.stringSpace
          (objPoint ((P.restrB 1 0 (SimplexCategory.δ 0)).obj f)
              : (P.stringSpace.level 1).Object))) := by
  have := quasicategory_directionVertices hS₁
  let z₀ := MultiSimplex.zero 3
  let T : P.stringSpace.level 1 ⟶ P.replacedStrings.level 1 :=
    (Functor.curry.map (InjectiveReplacement.unit P.stringSpace)).app (SegalGamma.mk 1)
  let F : (P.stringSpace.level 1).direction 1 z₀ ⟶ (P.replacedStrings.level 1).direction 1 z₀ :=
    Functor.whiskerLeft _ T
  let g : ((columnSpace (P.column (SegalGamma.mk 1) (op (z₀ 0))) (op (z₀ 2))) _⦋1⦌) _⦋0⦌ :=
    objPoint f
  have hend : ∀ j : Fin 2,
      (((P.stringSpace.level 1).direction 1 z₀).δ j).app (op ⦋0⦌)
          (((P.stringDirectionIso 1 z₀).hom.app (op ⦋1⦌)).app _ g) =
        degenerate (show (P.stringSpace.level 1).Object from
          objPoint ((P.restrB 1 0 (SimplexCategory.δ j)).obj f))
          ((directionFunctor 1 z₀).obj ⦋0⦌) := fun j ↦
    (coreNerve_map_objPoint _ _ _).trans ((congrArg objPoint
      (show _ = (P.restrB 1 0 (SimplexCategory.δ j)).obj f from rfl)).trans
        (Eq.symm ((coreNerve_map_objPoint _ _ _).trans
          (congrArg objPoint (restr_zero_obj _ _ _)))))
  have hend' : ∀ j : Fin 2, (((P.replacedStrings.level 1).direction 1 z₀).δ j).app (op ⦋0⦌)
      ((F.app (op ⦋1⦌)).app _ (((P.stringDirectionIso 1 z₀).hom.app (op ⦋1⦌)).app _ g)) =
      objectVertex 1 (X := P.replacedStrings.level 1) (replaceObject P.stringSpace
        (objPoint ((P.restrB 1 0 (SimplexCategory.δ j)).obj f) : (P.stringSpace.level 1).Object))
        (op z₀) := fun j ↦
    ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.naturality (SimplexCategory.δ j).op) _) _).symm.trans
        (congrArg ((F.app (op ⦋0⦌)).app _) (hend j))).trans (map_degenerate T _ _)
  exact π₀_mk_classifyObject_eq_of_isInvertibleEdge hS₁ _
    (((h.isInvertibleEdge_point 1 _ g).map (P.stringDirectionIso 1 z₀).hom).map F)
    (hend' 1) (hend' 0)

/-- Every component of objects is that of an object of the diagram of strings. -/
theorem exists_π₀_mk_anchoredMap (hK : ∀ p, SSet.KanComplex (P.columnStage.obj p))
    (z : (P.moritaSpace.level 1).Object) :
    ∃ x : P.cat 1 0 0, SSet.π₀.mk
      (Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1))
        (anchorObj (objPoint x : (P.stringSpace.level 1).Object))) = SSet.π₀.mk z := by
  have := quasicategory_directionVertices hS₁
  have := quasicategory_directionVertices hS₀
  let j : SegalGamma × (MultiSimplex 3)ᵒᵖ := (SegalGamma.mk 1, op (MultiSimplex.zero 3))
  have surj : ∀ (Y : GammaSpace.{w} 3)
      (w : (GammaSpace.level (InjectiveReplacement.obj Y) 1).Object),
      ∃ v, SSet.π₀.mk (replaceObject Y v) = SSet.π₀.mk w := fun Y w ↦ by
    obtain ⟨c, hc⟩ :=
      (InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y j).bijective_mapπ₀.2 (SSet.π₀.mk w)
    obtain ⟨v, rfl⟩ := c.mk_surjective
    exact ⟨v, hc⟩
  obtain ⟨w, hw⟩ := surj P.edgeStage z
  obtain ⟨v, rfl⟩ := exists_classifyObject (i := 0) (X := P.replacedColumns.level 1) w
  obtain ⟨c, hc⟩ := surj P.columnStage v
  obtain ⟨u, rfl⟩ := exists_classifyObject (i := 1) (X := P.replacedStrings.level 1) c
  obtain ⟨s, hs⟩ := surj P.stringSpace u
  obtain ⟨x, rfl⟩ : ∃ x : P.cat 1 0 0, (objPoint x : (P.stringSpace.level 1).Object) = s :=
    ⟨(ComposableArrows.obj' (show ComposableArrows (Core (ComposableArrows (P.cat 1 0 0) 0)) 0
      from s) 0).of.obj (0 : Fin 1), ComposableArrows.ext₀
        (congrArg Core.mk (ComposableArrows.ext₀ rfl))⟩
  refine ⟨x, ?_⟩
  refine (congrArg SSet.π₀.mk (anchoredMap_anchorObj hS₁ hS₀ _)).trans ?_
  refine Eq.trans (π₀_mk_replaceObject P.edgeStage ?_) hw
  refine π₀_mk_classifyObject_of_π₀ (Y := P.replacedColumns.level 1) (isInjectivelyFibrant_level
    (InjectiveReplacement.isInjectivelyFibrant hK) 1) hS₀ ?_
  refine Eq.trans (π₀_mk_replaceObject P.columnStage ?_) hc
  exact π₀_mk_classifyObject_of_π₀ (Y := P.replacedStrings.level 1) (isInjectivelyFibrant_level
    (InjectiveReplacement.isInjectivelyFibrant P.kanComplex_stringSpace) 1) hS₁ hs

/-- The ends of a string over a point give one component of objects. -/
theorem π₀_mk_anchoredMap_string (h : P.IsStringDiagram)
    (hK : ∀ p, SSet.KanComplex (P.columnStage.obj p)) (f : P.cat 1 0 1) :
    SSet.π₀.mk (Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1))
        (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 1)).obj f) :
          (P.stringSpace.level 1).Object))) =
      SSet.π₀.mk (Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 1))
        (anchorObj (objPoint ((P.restrB 1 0 (SimplexCategory.δ 0)).obj f) :
          (P.stringSpace.level 1).Object))) := by
  have := quasicategory_directionVertices hS₁
  have := quasicategory_directionVertices hS₀
  refine (congrArg SSet.π₀.mk (anchoredMap_anchorObj hS₁ hS₀ _)).trans
    (Eq.trans ?_ (congrArg SSet.π₀.mk (anchoredMap_anchorObj hS₁ hS₀ _)).symm)
  refine π₀_mk_replaceObject P.edgeStage ?_
  refine π₀_mk_classifyObject_of_π₀ (Y := P.replacedColumns.level 1) (isInjectivelyFibrant_level
    (InjectiveReplacement.isInjectivelyFibrant hK) 1) hS₀ ?_
  exact π₀_mk_replaceObject P.columnStage
    (π₀_mk_classifyObject_string hS₁ h f)

end TensorMoritaDiagram

end

section

namespace TensorMoritaDiagram

variable {P : TensorMoritaDiagram.{w}}

/-- The image of an anchored vertex over one point in the space of the diagram. -/
theorem exists_anchoredMap_app {k : MultiSimplex 3}
    (x : (GammaSpace.constantPart (vertexSets P.stringSpace) {0, 1}).obj (SegalGamma.mk 1, op k)) :
    ∃ (w₁ : ((classify 1 (P.replacedStrings.level 1)).obj (op k)) _⦋0⦌)
      (w₂ : ((classify 0 (P.replacedColumns.level 1)).obj (op k)) _⦋0⦌),
      w₁.1 = ihomVertex (selfSimplex 1 (X := P.replacedStrings.level 1)
        (((InjectiveReplacement.unit P.stringSpace).app (SegalGamma.mk 1, op k)).app
          (op ⦋0⦌) x.1)) ∧
      w₂.1 = ihomVertex (selfSimplex 0 ((P.toReplacedColumns.app (op k)).app (op ⦋0⦌) w₁)) ∧
      (P.anchoredMap.app (SegalGamma.mk 1, op k)).app (op ⦋0⦌) x =
        (P.toMoritaSpace.app (op k)).app (op ⦋0⦌) w₂ := by
  let p : SegalGamma × (MultiSimplex 3)ᵒᵖ := (SegalGamma.mk 1, op k)
  let f₁ := (anchoredInclusion P.stringSpace) ≫ InjectiveReplacement.unit P.stringSpace
  let L₁ := GammaSpace.discreteLift (i := 1) f₁
    (GammaSpace.hasConstantObjects_constantPart _ _ (by simp))
  let L₀ := GammaSpace.discreteLift (i := 0) (L₁ ≫ InjectiveReplacement.unit P.columnStage)
    (GammaSpace.hasConstantObjects_constantPart _ _ (by simp))
  refine ⟨(L₁.app p).app (op ⦋0⦌) x, (L₀.app p).app (op ⦋0⦌) x, ?_, ?_, rfl⟩
  · refine (congrArg Subtype.val (ofVertices_app_zero (X := (GammaSpace.classify 1
      P.replacedStrings).obj p) _ x)).trans ?_
    exact congrArg (fun z ↦ ihomVertex (selfSimplex 1 (X := P.replacedStrings.level 1)
      (((InjectiveReplacement.unit P.stringSpace).app p).app (op ⦋0⦌) z)))
        (ofVertices_app_zero (X := P.stringSpace.obj p) Subtype.val x)
  · exact congrArg Subtype.val
      (ofVertices_app_zero (X := (GammaSpace.classify 0 P.replacedColumns).obj p) _ x)

end TensorMoritaDiagram

end

section

variable {n : ℕ} {A B W : MultiSimplicialSpace.{w} (n + 1 + 1)} {η : classify 1 A ⟶ B}
  {θ : classify 0 B ⟶ W}
  [∀ l, SSet.Quasicategory ((directionVertices 1 A).obj l)]
  [∀ l, SSet.Quasicategory ((directionVertices 0 B).obj l)]
  [∀ (x y : A.Object) l, SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l)]
  (hX : IsInjectivelyFibrant A) (hB : IsInjectivelyFibrant B)

/-- A vertex between two morphisms carried through two classifications. -/
theorem stagesHomHom_app_zero_of {x y : A.Object}
    {M N : (Hom x y).Object} {l : MultiSimplex n} (e : ((Hom M N).obj (op l)) _⦋0⦌)
    (w₁ : ((classify 1 A).obj
      (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, (MultiSimplex.cons n).obj (⦋1⦌, l))))) _⦋0⦌)
    (h₁ : w₁.1 = ihomVertex (selfSimplex 1
      (k := (MultiSimplex.cons (n + 1)).obj (⦋1⦌, (MultiSimplex.cons n).obj (⦋1⦌, l))) e.1.1))
    (w₂ : ((classify 0 B).obj
      (op ((MultiSimplex.cons (n + 1)).obj (⦋1⦌, (MultiSimplex.cons n).obj (⦋1⦌, l))))) _⦋0⦌)
    (h₂ : w₂.1 = ihomVertex (selfSimplex 0 ((η.app _).app (op ⦋0⦌) w₁))) :
    (((stagesHomHom η θ hB x y hX M N).app (op l)).app
        (op ⦋0⦌) e).1.1 =
      (θ.app _).app (op ⦋0⦌) w₂ :=
  stagesClassifiedHom_app_zero η θ hB _ e.1
    ((homToClassify_app_zero M N (isInjectivelyFibrant_hom x y hX) (op l) e).trans
      (congrArg ihomVertex (yonedaEquiv_symm_sliceVerticesIso (Hom x y) (op l) e.1))) w₁ h₁ w₂ h₂

end

section

open TensorMoritaDiagram

variable {P : TensorMoritaDiagram.{w}}
  [∀ l, SSet.Quasicategory ((directionVertices 1 (P.replacedStrings.level 1)).obj l)]
  [∀ l, SSet.Quasicategory ((directionVertices 0 (P.replacedColumns.level 1)).obj l)]
  [∀ (x y : (P.replacedStrings.level 1).Object) l,
    SSet.Quasicategory ((directionVertices 0 (Hom x y)).obj l)]
  (hX : IsInjectivelyFibrant (P.replacedStrings.level 1))
  (hB : IsInjectivelyFibrant (P.replacedColumns.level 1))

/-- A vertex between two morphisms carried through the stages. -/
theorem stagesHomHom_app_zero {x y : (P.replacedStrings.level 1).Object}
    {M N : (Hom x y).Object} {l : MultiSimplex 1} (e : ((Hom M N).obj (op l)) _⦋0⦌)
    (w₁ : ((classify 1 (P.replacedStrings.level 1)).obj
      (op ((MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))))) _⦋0⦌)
    (h₁ : w₁.1 = ihomVertex (selfSimplex 1
      (k := (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))) e.1.1))
    (w₂ : ((classify 0 (P.replacedColumns.level 1)).obj
      (op ((MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, l))))) _⦋0⦌)
    (h₂ : w₂.1 = ihomVertex (selfSimplex 0 ((P.toReplacedColumns.app _).app (op ⦋0⦌) w₁))) :
    (((stagesHomHom P.toReplacedColumns P.toMoritaSpace hB x y hX M N).app (op l)).app
        (op ⦋0⦌) e).1.1 =
      (P.toMoritaSpace.app _).app (op ⦋0⦌) w₂ :=
  stagesHomHom_app_zero_of hX hB e w₁ h₁ w₂ h₂

end

end BraidedDualizability.BrTensModel.Universe
