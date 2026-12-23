import Canon.PrTensor.Presentation.Proofs.Model.Spine.HomGlueComparison

/-!
# Axioms for a glued morphism

The comparison isomorphisms on the new categories satisfy naturality, associativity and unitality,
since on pairs meeting at the shared point both sides of each law restrict to the same
transformations.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.CollageHom

open Canon

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {B B' : Collage k (WithTop (WithTop I))}
  (s : CollageHom (B.restrict (Tail.oldPoints I)) (B'.restrict (Tail.oldPoints I)))
  (t : CollageHom (B.restrict (Tail.lastPoints I)) (B'.restrict (Tail.lastPoints I)))
  (ξ : atJunctionOld s ≅ atJunctionLast t) (hB : B.IsMoritaDiagram)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

open PairPresentation

variable {x y z : WithTop I}

/-- The extended functor on a new category. -/
abbrev newHom (x : WithTop I) : B.Cell (x : WithTop (WithTop I)) ⊤ le_top ⥤
    B'.Cell (x : WithTop (WithTop I)) ⊤ le_top :=
  (newPresentation s t ξ hB x).functor

/-- The chosen comparison for left composition. -/
def newμLast (h : (x : WithTop (WithTop I)) ≤ y) (X : B.Cell (x : WithTop (WithTop I)) y h) :
    newHom s t ξ hB y ⋙ (B'.comp h le_top).obj ((oldHom s h).obj X) ≅
      (B.comp h le_top).obj X ⋙ newHom s t ξ hB x :=
  (exists_μLast s t ξ hB h X).choose

/-- The left comparison is presented on pairs by the comparisons of the halves. -/
theorem isPresented_newμLast (h : (x : WithTop (WithTop I)) ≤ y)
    (X : B.Cell (x : WithTop (WithTop I)) y h) :
    IsPresented
      ((newPresentation s t ξ hB y).comp
        (B'.leftPresentation h (le_junction y) le_top ((oldHom s h).obj X)))
      ((B.leftPresentation h (le_junction y) le_top X).comp (newPresentation s t ξ hB x))
      (newμLast s t ξ hB h X).hom
      (fun W ↦ (s.μ (i := x) (j := y) (l := ⊤) (WithTop.coe_le_coe.1 h) le_top X W).hom)
      fun _ ↦ 𝟙 _ :=
  (exists_μLast s t ξ hB h X).choose_spec

/-- The chosen comparison for right composition. -/
def newμFirst (x : WithTop I) (d : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    newHom s t ξ hB x ⋙
        (B'.comp (i := (x : WithTop (WithTop I))) le_top le_rfl).flip.obj ((endApp s t ξ).obj d) ≅
      (B.comp (i := (x : WithTop (WithTop I))) le_top le_rfl).flip.obj d ⋙ newHom s t ξ hB x :=
  (exists_μFirst s t ξ hB x d).choose

/-- The right comparison is presented on pairs by the comparisons of the halves. -/
theorem isPresented_newμFirst (x : WithTop I)
    (d : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    IsPresented
      ((newPresentation s t ξ hB x).comp
        (B'.rightPresentation (le_junction x) le_top le_rfl ((endApp s t ξ).obj d)))
      ((B.rightPresentation (le_junction x) le_top le_rfl d).comp (newPresentation s t ξ hB x))
      (newμFirst s t ξ hB x d).hom (fun _ ↦ 𝟙 _)
      fun n ↦ ((rightHom s t ξ).μ (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl n d).hom :=
  (exists_μFirst s t ξ hB x d).choose_spec

/-- The left comparisons are natural. -/
theorem newμLast_naturality (h : (x : WithTop (WithTop I)) ≤ y)
    {X X' : B.Cell (x : WithTop (WithTop I)) y h} (f : X ⟶ X')
    (Z : B.Cell (y : WithTop (WithTop I)) ⊤ le_top) :
    B'.mulRight h le_top ((oldHom s h).map f) ((newHom s t ξ hB y).obj Z) ≫
        (newμLast s t ξ hB h X').hom.app Z =
      (newμLast s t ξ hB h X).hom.app Z ≫
        (newHom s t ξ hB x).map (B.mulRight h le_top f Z) :=
  NatTrans.congr_app (IsPresented.unique (universal_junction hB y)
    (((B'.isPresented_leftMap h (le_junction y) le_top ((oldHom s h).map f)).whiskerLeft
      (newPresentation s t ξ hB y)).comp (isPresented_newμLast s t ξ hB h X'))
    ((isPresented_newμLast s t ξ hB h X).comp
      ((B.isPresented_leftMap h (le_junction y) le_top f).whiskerRight
        (newPresentation s t ξ hB x)))
    (fun W ↦ s.μ_naturality_left (i := x) (j := y) (l := ⊤) (WithTop.coe_le_coe.1 h) le_top f W)
    (fun n ↦ congrArg (𝟙 _ ≫ ·) ((newApp s t ξ).map_id n).symm)) Z

/-- The right comparisons are natural. -/
theorem newμFirst_naturality (x : WithTop I) (Z : B.Cell (x : WithTop (WithTop I)) ⊤ le_top)
    {d d' : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl} (e : d ⟶ d') :
    B'.mulLeft le_top le_rfl ((newHom s t ξ hB x).obj Z) ((endApp s t ξ).map e) ≫
        (newμFirst s t ξ hB x d').hom.app Z =
      (newμFirst s t ξ hB x d).hom.app Z ≫
        (newHom s t ξ hB x).map (B.mulLeft le_top le_rfl Z e) :=
  NatTrans.congr_app (IsPresented.unique (universal_junction hB x)
    (((B'.isPresented_rightMap (le_junction x) le_top le_rfl
      ((endApp s t ξ).map e)).whiskerLeft (newPresentation s t ξ hB x)).comp
        (isPresented_newμFirst s t ξ hB x d'))
    ((isPresented_newμFirst s t ξ hB x d).comp
      ((B.isPresented_rightMap (le_junction x) le_top le_rfl e).whiskerRight
        (newPresentation s t ξ hB x)))
    (fun W ↦ congrArg (𝟙 _ ≫ ·) ((oldApp s x).map_id W).symm)
    (fun n ↦ (rightHom s t ξ).μ_naturality_right (i := firstLast) (j := ⊤) (l := ⊤) le_top le_rfl n
      e)) Z

/-- Associativity with two cells composed on the left. -/
theorem newμLast_assoc (h : (x : WithTop (WithTop I)) ≤ y) (h' : (y : WithTop (WithTop I)) ≤ z)
    (X : B.Cell (x : WithTop (WithTop I)) y h) (Y : B.Cell (y : WithTop (WithTop I)) z h')
    (Z : B.Cell (z : WithTop (WithTop I)) ⊤ le_top) :
    B'.mulRight (h.trans h') le_top
          (s.μ (i := x) (j := y) (l := z) (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') X
            Y).hom
          ((newHom s t ξ hB z).obj Z) ≫
        (newμLast s t ξ hB (h.trans h') (B.mul h h' X Y)).hom.app Z ≫
          (newHom s t ξ hB x).map (B.assoc h h' le_top X Y Z).hom =
      (B'.assoc h h' le_top ((oldHom s h).obj X) ((oldHom s h').obj Y)
          ((newHom s t ξ hB z).obj Z)).hom ≫
        B'.mulLeft h le_top ((oldHom s h).obj X) ((newμLast s t ξ hB h' Y).hom.app Z) ≫
          (newμLast s t ξ hB h X).hom.app (B.mul h' le_top Y Z) := by
  have e := NatTrans.congr_app (IsPresented.unique (universal_junction hB z)
    ((((B'.isPresented_leftMap (h.trans h') (le_junction z) le_top
        (s.μ (i := x) (j := y) (l := z) (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') X
          Y).hom).whiskerLeft (newPresentation s t ξ hB z)).comp
      (isPresented_newμLast s t ξ hB (h.trans h') (B.mul h h' X Y))).comp
      ((B.isPresented_assocLast h h' (le_junction z) le_top X Y).whiskerRight
        (newPresentation s t ξ hB x)))
    ((((((B'.isPresented_assocLast h h' (le_junction z) le_top ((oldHom s h).obj X)
        ((oldHom s h').obj Y)).whiskerLeft (newPresentation s t ξ hB z)).comp
      (isPresented_associator_inv _ _ _)).comp
      ((isPresented_newμLast s t ξ hB h' Y).whiskerRight
        (B'.leftPresentation h (le_junction y) le_top ((oldHom s h).obj X)))).comp
      (isPresented_associator _ _ _)).comp
      (((isPresented_newμLast s t ξ hB h X).whiskerLeft
        (B.leftPresentation h' (le_junction z) le_top Y)).comp (isPresented_associator_inv _ _ _)))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Collage.assocLastIso, NatTrans.comp_app, Functor.whiskerRight_app,
      NatIso.ofComponents_hom_app, Category.assoc, Functor.whiskerLeft_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Category.comp_id,
      Category.id_comp] at e
    exact (Category.assoc _ _ _).symm.trans e
  · simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Category.comp_id, Category.assoc]
    exact (Category.assoc _ _ _).trans ((s.μ_assoc (i := x) (j := y) (l := z) (p := ⊤)
      (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') le_top X Y V).trans
        (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm)))
  · simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

/-- Associativity with a cell composed on each side. -/
theorem newμMiddle_assoc (h : (x : WithTop (WithTop I)) ≤ y)
    (X : B.Cell (x : WithTop (WithTop I)) y h) (Z : B.Cell (y : WithTop (WithTop I)) ⊤ le_top)
    (d : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    B'.mulRight le_top le_rfl ((newμLast s t ξ hB h X).hom.app Z) ((endApp s t ξ).obj d) ≫
        (newμFirst s t ξ hB x d).hom.app (B.mul h le_top X Z) ≫
          (newHom s t ξ hB x).map (B.assoc h le_top le_rfl X Z d).hom =
      (B'.assoc h le_top le_rfl ((oldHom s h).obj X) ((newHom s t ξ hB y).obj Z)
          ((endApp s t ξ).obj d)).hom ≫
        B'.mulLeft h le_top ((oldHom s h).obj X) ((newμFirst s t ξ hB y d).hom.app Z) ≫
          (newμLast s t ξ hB h X).hom.app (B.mul le_top le_rfl Z d) := by
  have e := NatTrans.congr_app (IsPresented.unique (universal_junction hB y)
    ((((((isPresented_newμLast s t ξ hB h X).whiskerRight
        (B'.rightPresentation (le_junction x) le_top le_rfl ((endApp s t ξ).obj d))).comp
      (isPresented_associator _ _ _)).comp
      ((isPresented_newμFirst s t ξ hB x d).whiskerLeft
        (B.leftPresentation h (le_junction y) le_top X))).comp
      (isPresented_associator_inv _ _ _)).comp
      ((B.isPresented_assocMiddle h (le_junction y) le_top le_rfl X d).whiskerRight
        (newPresentation s t ξ hB x)))
    (((((isPresented_associator _ _ _).comp
      ((B'.isPresented_assocMiddle h (le_junction y) le_top le_rfl ((oldHom s h).obj X)
        ((endApp s t ξ).obj d)).whiskerLeft (newPresentation s t ξ hB y))).comp
      (isPresented_associator_inv _ _ _)).comp
      ((isPresented_newμFirst s t ξ hB y d).whiskerRight
        (B'.leftPresentation h (le_junction y) le_top ((oldHom s h).obj X)))).comp
      (((isPresented_associator _ _ _).comp
        ((isPresented_newμLast s t ξ hB h X).whiskerLeft
          (B.rightPresentation (le_junction y) le_top le_rfl d))).comp
        (isPresented_associator_inv _ _ _)))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Collage.rightPresentation, Functor.flip_obj_obj, Category.assoc, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.flip_obj_map, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id] at e
    exact e
  · simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Collage.rightPresentation, Functor.flip_obj_obj, Category.comp_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.id_comp _).symm
  · simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Collage.rightPresentation, Functor.flip_obj_obj, Category.comp_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).symm

/-- Associativity with two cells composed on the right. -/
theorem newμFirst_assoc (x : WithTop I) (Z : B.Cell (x : WithTop (WithTop I)) ⊤ le_top)
    (d d' : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    B'.mulRight le_top le_rfl ((newμFirst s t ξ hB x d).hom.app Z) ((endApp s t ξ).obj d') ≫
        (newμFirst s t ξ hB x d').hom.app (B.mul le_top le_rfl Z d) ≫
          (newHom s t ξ hB x).map (B.assoc le_top le_rfl le_rfl Z d d').hom =
      (B'.assoc le_top le_rfl le_rfl ((newHom s t ξ hB x).obj Z) ((endApp s t ξ).obj d)
          ((endApp s t ξ).obj d')).hom ≫
        B'.mulLeft le_top le_rfl ((newHom s t ξ hB x).obj Z)
            ((rightHom s t ξ).μ (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl d d').hom ≫
          (newμFirst s t ξ hB x (B.mul le_rfl le_rfl d d')).hom.app Z := by
  have e := NatTrans.congr_app (IsPresented.unique (universal_junction hB x)
    ((((((isPresented_newμFirst s t ξ hB x d).whiskerRight
        (B'.rightPresentation (le_junction x) le_top le_rfl ((endApp s t ξ).obj d'))).comp
      (isPresented_associator _ _ _)).comp
      ((isPresented_newμFirst s t ξ hB x d').whiskerLeft
        (B.rightPresentation (le_junction x) le_top le_rfl d))).comp
      (isPresented_associator_inv _ _ _)).comp
      ((B.isPresented_assocFirst (le_junction x) le_top le_rfl le_rfl d d').whiskerRight
        (newPresentation s t ξ hB x)))
    ((((isPresented_associator _ _ _).comp
      ((B'.isPresented_assocFirst (le_junction x) le_top le_rfl le_rfl ((endApp s t ξ).obj d)
        ((endApp s t ξ).obj d')).whiskerLeft (newPresentation s t ξ hB x))).comp
      ((B'.isPresented_rightMap (le_junction x) le_top le_rfl
        ((rightHom s t ξ).μ (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl d d').hom).whiskerLeft
          (newPresentation s t ξ hB x))).comp
      (isPresented_newμFirst s t ξ hB x (B.mul le_rfl le_rfl d d')))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp [Collage.rightPresentation, PairPresentation.comp] at e
    exact e.trans ((congrArg (· ≫ _) (congrArg (· ≫ _) (Category.id_comp _))).trans
      (Category.assoc _ _ _))
  · simp [Collage.rightPresentation, PairPresentation.comp]
  · simp only [Collage.rightPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Functor.flip_obj_obj, Category.comp_id, Category.id_comp]
    exact (Category.assoc _ _ _).trans (((rightHom s t ξ).μ_assoc (i := firstLast) (j := ⊤) (l := ⊤)
      (p := ⊤) le_top le_rfl le_rfl n d d').trans (Category.assoc _ _ _).symm)

/-- The left comparisons respect units. -/
theorem newμLast_unit (x : WithTop I) (Z : B.Cell (x : WithTop (WithTop I)) ⊤ le_top) :
    B'.mulRight le_rfl le_top (s.ε x).hom ((newHom s t ξ hB x).obj Z) ≫
        (newμLast s t ξ hB le_rfl (B.unit (x : WithTop (WithTop I)))).hom.app Z ≫
          (newHom s t ξ hB x).map (B.lu le_top Z).hom =
      (B'.lu le_top ((newHom s t ξ hB x).obj Z)).hom := by
  have e := NatTrans.congr_app (IsPresented.unique (universal_junction hB x)
    ((((B'.isPresented_leftMap le_rfl (le_junction x) le_top (s.ε x).hom).whiskerLeft
        (newPresentation s t ξ hB x)).comp
      (isPresented_newμLast s t ξ hB le_rfl (B.unit (x : WithTop (WithTop I))))).comp
      (((B.isPresented_leftUnitor (le_junction x) le_top).whiskerRight
        (newPresentation s t ξ hB x)).comp (PairPresentation.isPresented_leftUnitor _)))
    (((B'.isPresented_leftUnitor (le_junction x) le_top).whiskerLeft
      (newPresentation s t ξ hB x)).comp (PairPresentation.isPresented_rightUnitor _))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      PairPresentation.id, NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      Category.comp_id, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at e
    exact (Category.assoc _ _ _).symm.trans e
  · simp only [Collage.leftPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      PairPresentation.id, Iso.app_hom, Category.comp_id]
    exact (Category.assoc _ _ _).trans (s.μ_lu (i := x) (j := ⊤) le_top V)
  · simp [Collage.leftPresentation, PairPresentation.comp, PairPresentation.id]

/-- The right comparisons respect units. -/
theorem newμFirst_unit (x : WithTop I) (Z : B.Cell (x : WithTop (WithTop I)) ⊤ le_top) :
    B'.mulLeft le_top le_rfl ((newHom s t ξ hB x).obj Z) ((rightHom s t ξ).ε ⊤).hom ≫
        (newμFirst s t ξ hB x (B.unit ⊤)).hom.app Z ≫
          (newHom s t ξ hB x).map (B.ru le_top Z).hom =
      (B'.ru le_top ((newHom s t ξ hB x).obj Z)).hom := by
  have e := NatTrans.congr_app (IsPresented.unique (universal_junction hB x)
    ((((B'.isPresented_rightMap (le_junction x) le_top le_rfl
        ((rightHom s t ξ).ε ⊤).hom).whiskerLeft (newPresentation s t ξ hB x)).comp
      (isPresented_newμFirst s t ξ hB x (B.unit ⊤))).comp
      (((B.isPresented_rightUnitor (le_junction x) le_top).whiskerRight
        (newPresentation s t ξ hB x)).comp (PairPresentation.isPresented_leftUnitor _)))
    (((B'.isPresented_rightUnitor (le_junction x) le_top).whiskerLeft
      (newPresentation s t ξ hB x)).comp (PairPresentation.isPresented_rightUnitor _))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [Collage.rightPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Functor.flip_obj_obj, PairPresentation.id, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, Category.comp_id, Functor.whiskerLeft_app,
      Functor.rightUnitor_hom_app] at e
    exact (Category.assoc _ _ _).symm.trans e
  · simp [Collage.rightPresentation, PairPresentation.comp, PairPresentation.id]
  · simp only [Collage.rightPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Functor.flip_obj_obj, PairPresentation.id, Iso.app_hom, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((rightHom s t ξ).μ_ru (i := firstLast) (j := ⊤) le_top n)

end BraidedDualizability.TensModel.CollageHom

end
