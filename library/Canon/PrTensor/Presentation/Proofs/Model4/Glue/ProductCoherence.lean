import Canon.PrTensor.Presentation.Proofs.Model4.Glue.ProductCross
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.QuadWhiskering

/-!
# Laws for the exchange on crossing cells

The exchange of glued products with composition is natural, associative and unital on crossing
cells: both sides of each law have the same components on the two sides of the shared point.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel.ProductGlue

open Canon TensModel
open TensModel.CollageHom (firstLast junction le_junction universal_junction)
open QuadPresentation (IsPresented)

universe u

/-- A transformation of bifunctors is natural in both variables at once. -/
theorem bimap_naturality {C D E : Type*} [Category C] [Category D] [Category E]
    {H H' : C ⥤ D ⥤ E} (η : H ⟶ H') {X X' : C} (f : X ⟶ X') {Y Y' : D} (g : Y ⟶ Y') :
    bimap H f g ≫ (η.app X').app Y' = (η.app X).app Y ≫ bimap H' f g := by
  simp only [bimap, Category.assoc]
  rw [(η.app X').naturality, ← NatTrans.comp_app_assoc, η.naturality, NatTrans.comp_app_assoc]

/-- An equation of composites padded with identities is one without them. -/
theorem padded₃_iff {C : Type*} [Category C] {W X Y Z X' Y' : C} {a : W ⟶ X} {b : X ⟶ Y}
    {c : Y ⟶ Z} {p : W ⟶ X'} {q : X' ⟶ Y'} {r : Y' ⟶ Z} :
    (a ≫ b) ≫ c = ((((p ≫ 𝟙 X') ≫ q) ≫ 𝟙 Y') ≫ r) ≫ 𝟙 Z ↔ a ≫ b ≫ c = p ≫ q ≫ r := by
  simp

/-- The padded form of the law relating the two exchanges. -/
theorem paddedMiddle_iff {C : Type*} [Category C] {W X Y Z V Y' : C} {a : W ⟶ X} {b : X ⟶ Y}
    {c : Y ⟶ Z} {p : W ⟶ V} {q : V ⟶ Y'} {r : Y' ⟶ Z} :
    (((a ≫ 𝟙 X) ≫ b) ≫ 𝟙 Y) ≫ c =
        (((((𝟙 W ≫ p) ≫ 𝟙 V) ≫ q) ≫ 𝟙 Y') ≫ r) ≫ 𝟙 Z ↔
      a ≫ b ≫ c = p ≫ q ≫ r := by
  simp

/-- A morphism padded with identities on either side. -/
theorem padded_one {C : Type*} [Category C] {W X : C} {f : W ⟶ X} {g : X ⟶ X} {i : W ⟶ W}
    (hg : g = 𝟙 X) (hi : i = 𝟙 W) : f ≫ 𝟙 X ≫ g = 𝟙 W ≫ i ≫ f := by
  simp [hg, hi]

/-- The padded form of associativity at the new point. -/
theorem paddedFirst_iff {C : Type*} [Category C] {W X Y Z V Y' : C} {a : W ⟶ X} {b : X ⟶ Y}
    {c : Y ⟶ Z} {p : W ⟶ V} {q : V ⟶ Y'} {r : Y' ⟶ Z} :
    (((a ≫ 𝟙 X) ≫ b) ≫ 𝟙 Y) ≫ c = ((𝟙 W ≫ p) ≫ q) ≫ r ↔ a ≫ b ≫ c = p ≫ q ≫ r := by
  simp

/-- The padded form of a law of units. -/
theorem paddedUnit_iff {C : Type*} [Category C] {W X Y Z : C} {a : W ⟶ X} {b : X ⟶ Y}
    {c : Y ⟶ Z} {p : W ⟶ Z} :
    ((a ≫ b) ≫ c) ≫ 𝟙 Z = p ≫ 𝟙 Z ↔ a ≫ b ≫ c = p := by
  simp

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {A B C : Collage k (WithTop (WithTop I))}
  (Φo : CollageProduct (A.restrict (Tail.oldPoints I)) (B.restrict (Tail.oldPoints I))
    (C.restrict (Tail.oldPoints I)))
  (Φl : CollageProduct (A.restrict (Tail.lastPoints I)) (B.restrict (Tail.lastPoints I))
    (C.restrict (Tail.lastPoints I)))
  (hj : atJunctionOld Φo = atJunctionLast Φl) (hA : A.IsMoritaDiagram) (hB : B.IsMoritaDiagram)

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

variable {x y z : WithTop I}

/-- The left exchange is natural in the cells between old points. -/
theorem interchangeLast_map (h : x ≤ y) {X X' : A.Cell x y (WithTop.coe_le_coe.2 h)} (f : X ⟶ X')
    {Y Y' : B.Cell x y (WithTop.coe_le_coe.2 h)} (g : Y ⟶ Y')
    (Z : A.Cell (y : WithTop (WithTop I)) ⊤ le_top)
    (W : B.Cell (y : WithTop (WithTop I)) ⊤ le_top) :
    C.mulRight (WithTop.coe_le_coe.2 h) le_top (Φo.map h f g)
          (((crossObj Φo Φl hj hA hB y).obj Z).obj W) ≫
        ((interchangeLast Φo Φl hj hA hB h X' Y').hom.app Z).app W =
      ((interchangeLast Φo Φl hj hA hB h X Y).hom.app Z).app W ≫
        bimap (crossObj Φo Φl hj hA hB x) (A.mulRight (WithTop.coe_le_coe.2 h) le_top f Z)
          (B.mulRight (WithTop.coe_le_coe.2 h) le_top g W) :=
  NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique (universal_junction hA y)
    (universal_junction hB y)
    ((QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB y)
      (C.isPresented_leftMap (WithTop.coe_le_coe.2 h) (le_junction y) le_top
        (Φo.map h f g))).comp (isPresented_interchangeLast Φo Φl hj hA hB h X' Y'))
    ((isPresented_interchangeLast Φo Φl hj hA hB h X Y).comp
      (QuadPresentation.IsPresented.precompMap (cross Φo Φl hj hA hB x)
        (A.isPresented_leftMap (WithTop.coe_le_coe.2 h) (le_junction y) le_top f)
        (B.isPresented_leftMap (WithTop.coe_le_coe.2 h) (le_junction y) le_top g)))
    (fun m m' ↦ by
      have e := Φo.interchange_naturality (i := x) (j := y) (l := ⊤) h le_top f g (𝟙 m) (𝟙 m')
      erw [bimap_id, Collage.mulHom_id_right, Collage.mulHom_id_right,
        Collage.mulHom_id_right] at e
      exact e)
    fun n n' ↦ congrArg (𝟙 _ ≫ ·) (bimap_id _ _ _).symm) Z) W

/-- The left exchange is natural. -/
theorem interchangeLast_naturality (h : x ≤ y) {X X' : A.Cell x y (WithTop.coe_le_coe.2 h)}
    (f : X ⟶ X') {Y Y' : B.Cell x y (WithTop.coe_le_coe.2 h)} (g : Y ⟶ Y')
    {Z Z' : A.Cell (y : WithTop (WithTop I)) ⊤ le_top} (f' : Z ⟶ Z')
    {W W' : B.Cell (y : WithTop (WithTop I)) ⊤ le_top} (g' : W ⟶ W') :
    C.mulHom (WithTop.coe_le_coe.2 h) le_top (Φo.map h f g)
          (bimap (crossObj Φo Φl hj hA hB y) f' g') ≫
        ((interchangeLast Φo Φl hj hA hB h X' Y').hom.app Z').app W' =
      ((interchangeLast Φo Φl hj hA hB h X Y).hom.app Z).app W ≫
        bimap (crossObj Φo Φl hj hA hB x) (A.mulHom (WithTop.coe_le_coe.2 h) le_top f f')
          (B.mulHom (WithTop.coe_le_coe.2 h) le_top g g') := by
  have e := bimap_naturality (interchangeLast Φo Φl hj hA hB h X' Y').hom f' g'
  erw [map_bimap, bimap_precomp] at e
  unfold Collage.mulHom
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (interchangeLast_map Φo Φl hj hA hB h f g Z W)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (bimap_comp _ _ _ _ _))))))

/-- The right exchange is natural in the cells at the new point. -/
theorem interchangeFirst_map (x : WithTop I) {t t' : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl}
    (f : t ⟶ t') {u u' : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl} (g : u ⟶ u')
    (Z : A.Cell (x : WithTop (WithTop I)) ⊤ le_top)
    (W : B.Cell (x : WithTop (WithTop I)) ⊤ le_top) :
    C.mulLeft le_top le_rfl (((crossObj Φo Φl hj hA hB x).obj Z).obj W)
          ((lastProduct Φo Φl hj).map (i := ⊤) (j := ⊤) le_rfl f g) ≫
        ((interchangeFirst Φo Φl hj hA hB x t' u').hom.app Z).app W =
      ((interchangeFirst Φo Φl hj hA hB x t u).hom.app Z).app W ≫
        bimap (crossObj Φo Φl hj hA hB x) (A.mulLeft le_top le_rfl Z f)
          (B.mulLeft le_top le_rfl W g) :=
  NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique (universal_junction hA x)
    (universal_junction hB x)
    ((QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB x)
      (C.isPresented_rightMap (le_junction x) le_top le_rfl
        ((lastProduct Φo Φl hj).map (i := ⊤) (j := ⊤) le_rfl f g))).comp
      (isPresented_interchangeFirst Φo Φl hj hA hB x t' u'))
    ((isPresented_interchangeFirst Φo Φl hj hA hB x t u).comp
      (QuadPresentation.IsPresented.precompMap (cross Φo Φl hj hA hB x)
        (A.isPresented_rightMap (le_junction x) le_top le_rfl f)
        (B.isPresented_rightMap (le_junction x) le_top le_rfl g)))
    (fun m m' ↦ congrArg (𝟙 _ ≫ ·) (bimap_id _ _ _).symm)
    fun n n' ↦ by
      have e := (lastProduct Φo Φl hj).interchange_naturality (i := firstLast) (j := ⊤) (l := ⊤)
        le_top le_rfl (𝟙 n) (𝟙 n') f g
      erw [bimap_id, Collage.mulHom_id_left, Collage.mulHom_id_left, Collage.mulHom_id_left] at e
      exact e) Z) W

/-- The right exchange is natural. -/
theorem interchangeFirst_naturality (x : WithTop I)
    {Z Z' : A.Cell (x : WithTop (WithTop I)) ⊤ le_top} (f' : Z ⟶ Z')
    {W W' : B.Cell (x : WithTop (WithTop I)) ⊤ le_top} (g' : W ⟶ W')
    {t t' : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl} (f : t ⟶ t')
    {u u' : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl} (g : u ⟶ u') :
    C.mulHom le_top le_rfl (bimap (crossObj Φo Φl hj hA hB x) f' g')
          ((lastProduct Φo Φl hj).map (i := ⊤) (j := ⊤) le_rfl f g) ≫
        ((interchangeFirst Φo Φl hj hA hB x t' u').hom.app Z').app W' =
      ((interchangeFirst Φo Φl hj hA hB x t u).hom.app Z).app W ≫
        bimap (crossObj Φo Φl hj hA hB x) (A.mulHom le_top le_rfl f' f)
          (B.mulHom le_top le_rfl g' g) := by
  have e := bimap_naturality (interchangeFirst Φo Φl hj hA hB x t u).hom f' g'
  erw [map_bimap, bimap_precomp] at e
  unfold Collage.mulHom
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (interchangeFirst_map Φo Φl hj hA hB x f g Z' W')).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (bimap_comp _ _ _ _ _))))))

/-- The left exchange is associative over three old points. -/
theorem interchangeLast_assoc (h : x ≤ y) (h' : y ≤ z) (X : A.Cell x y (WithTop.coe_le_coe.2 h))
    (Y : B.Cell x y (WithTop.coe_le_coe.2 h)) (X' : A.Cell y z (WithTop.coe_le_coe.2 h'))
    (Y' : B.Cell y z (WithTop.coe_le_coe.2 h'))
    (Z : A.Cell (z : WithTop (WithTop I)) ⊤ le_top)
    (W : B.Cell (z : WithTop (WithTop I)) ⊤ le_top) :
    C.mulRight (WithTop.coe_le_coe.2 (h.trans h')) le_top
          (Φo.interchange h h' X Y X' Y').hom (((crossObj Φo Φl hj hA hB z).obj Z).obj W) ≫
        ((interchangeLast Φo Φl hj hA hB (h.trans h')
          (A.mul (WithTop.coe_le_coe.2 h) (WithTop.coe_le_coe.2 h') X X')
          (B.mul (WithTop.coe_le_coe.2 h) (WithTop.coe_le_coe.2 h') Y Y')).hom.app Z).app W ≫
          bimap (crossObj Φo Φl hj hA hB x)
            (A.assoc (WithTop.coe_le_coe.2 h) (WithTop.coe_le_coe.2 h') le_top X X' Z).hom
            (B.assoc (WithTop.coe_le_coe.2 h) (WithTop.coe_le_coe.2 h') le_top Y Y' W).hom =
      (C.assoc (WithTop.coe_le_coe.2 h) (WithTop.coe_le_coe.2 h') le_top (Φo.obj h X Y)
          (Φo.obj h' X' Y') (((crossObj Φo Φl hj hA hB z).obj Z).obj W)).hom ≫
        C.mulLeft (WithTop.coe_le_coe.2 h) le_top (Φo.obj h X Y)
            (((interchangeLast Φo Φl hj hA hB h' X' Y').hom.app Z).app W) ≫
          ((interchangeLast Φo Φl hj hA hB h X Y).hom.app
            (A.mul (WithTop.coe_le_coe.2 h') le_top X' Z)).app
              (B.mul (WithTop.coe_le_coe.2 h') le_top Y' W) := by
  have hc := WithTop.coe_le_coe.2 h
  have hc' := WithTop.coe_le_coe.2 h'
  let lA := A.leftPresentation hc (le_junction y) le_top X
  let lB := B.leftPresentation hc (le_junction y) le_top Y
  let lA' := A.leftPresentation hc' (le_junction z) le_top X'
  let lB' := B.leftPresentation hc' (le_junction z) le_top Y'
  let lC := C.leftPresentation hc (le_junction y) le_top (Φo.obj h X Y)
  let lC' := C.leftPresentation hc' (le_junction z) le_top (Φo.obj h' X' Y')
  have e := NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique (universal_junction hA z)
    (universal_junction hB z)
    (((QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB z)
        (C.isPresented_leftMap (hc.trans hc') (le_junction z) le_top
          (Φo.interchange h h' X Y X' Y').hom)).comp
      (isPresented_interchangeLast Φo Φl hj hA hB (h.trans h') (A.mul hc hc' X X')
        (B.mul hc hc' Y Y'))).comp
      (QuadPresentation.IsPresented.precompMap (cross Φo Φl hj hA hB x)
        (A.isPresented_assocLast hc hc' (le_junction z) le_top X X')
        (B.isPresented_assocLast hc hc' (le_junction z) le_top Y Y')))
    ((((((QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB z)
        (C.isPresented_assocLast hc hc' (le_junction z) le_top (Φo.obj h X Y)
          (Φo.obj h' X' Y'))).comp
      (QuadPresentation.isPresented_comp_postcomp _ lC' lC)).comp
      ((isPresented_interchangeLast Φo Φl hj hA hB h' X' Y').postcomp lC)).comp
      (QuadPresentation.isPresented_precomp_postcomp _ lC lA' lB')).comp
      ((isPresented_interchangeLast Φo Φl hj hA hB h X Y).precomp lA' lB')).comp
      (QuadPresentation.isPresented_precomp_comp _ lA lB lA' lB'))
    (fun m m' ↦ ?_) fun n n' ↦ ?_) Z) W
  · exact padded₃_iff.mp e
  · exact padded₃_iff.mpr
      (Φo.interchange_assoc (i := x) (j := y) (l := z) (p := ⊤) h h' le_top X Y X' Y' m m')
  · exact padded₃_iff.mpr (congrArg (fun e ↦ 𝟙 _ ≫ 𝟙 _ ≫ e) (bimap_id _ _ _))

/-- The two exchanges are compatible with associators. -/
theorem interchangeMiddle_assoc (h : x ≤ y) (X : A.Cell x y (WithTop.coe_le_coe.2 h))
    (Y : B.Cell x y (WithTop.coe_le_coe.2 h)) (Z : A.Cell (y : WithTop (WithTop I)) ⊤ le_top)
    (W : B.Cell (y : WithTop (WithTop I)) ⊤ le_top)
    (t : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    C.mulRight le_top le_rfl (((interchangeLast Φo Φl hj hA hB h X Y).hom.app Z).app W)
          ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u) ≫
        ((interchangeFirst Φo Φl hj hA hB x t u).hom.app
          (A.mul (WithTop.coe_le_coe.2 h) le_top X Z)).app
            (B.mul (WithTop.coe_le_coe.2 h) le_top Y W) ≫
          bimap (crossObj Φo Φl hj hA hB x)
            (A.assoc (WithTop.coe_le_coe.2 h) le_top le_rfl X Z t).hom
            (B.assoc (WithTop.coe_le_coe.2 h) le_top le_rfl Y W u).hom =
      (C.assoc (WithTop.coe_le_coe.2 h) le_top le_rfl (Φo.obj h X Y)
          (((crossObj Φo Φl hj hA hB y).obj Z).obj W)
          ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u)).hom ≫
        C.mulLeft (WithTop.coe_le_coe.2 h) le_top (Φo.obj h X Y)
            (((interchangeFirst Φo Φl hj hA hB y t u).hom.app Z).app W) ≫
          ((interchangeLast Φo Φl hj hA hB h X Y).hom.app (A.mul le_top le_rfl Z t)).app
            (B.mul le_top le_rfl W u) := by
  have hc := WithTop.coe_le_coe.2 h
  let lA := A.leftPresentation hc (le_junction y) le_top X
  let lB := B.leftPresentation hc (le_junction y) le_top Y
  let lC := C.leftPresentation hc (le_junction y) le_top (Φo.obj h X Y)
  let rA := A.rightPresentation (le_junction y) le_top le_rfl t
  let rB := B.rightPresentation (le_junction y) le_top le_rfl u
  let rA' := A.rightPresentation (le_junction x) le_top le_rfl t
  let rB' := B.rightPresentation (le_junction x) le_top le_rfl u
  let rC := C.rightPresentation (le_junction y) le_top le_rfl
    ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u)
  let rC' := C.rightPresentation (le_junction x) le_top le_rfl
    ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u)
  have e := NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique (universal_junction hA y)
    (universal_junction hB y)
    ((((((isPresented_interchangeLast Φo Φl hj hA hB h X Y).postcomp rC').comp
      (QuadPresentation.isPresented_precomp_postcomp _ rC' lA lB)).comp
      ((isPresented_interchangeFirst Φo Φl hj hA hB x t u).precomp lA lB)).comp
      (QuadPresentation.isPresented_precomp_comp _ rA' rB' lA lB)).comp
      (QuadPresentation.IsPresented.precompMap (cross Φo Φl hj hA hB x)
        (A.isPresented_assocMiddle hc (le_junction y) le_top le_rfl X t)
        (B.isPresented_assocMiddle hc (le_junction y) le_top le_rfl Y u)))
    (((((((QuadPresentation.isPresented_postcomp_comp _ lC rC').comp
      (QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB y)
        (C.isPresented_assocMiddle hc (le_junction y) le_top le_rfl (Φo.obj h X Y)
          ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u)))).comp
      (QuadPresentation.isPresented_comp_postcomp _ rC lC)).comp
      ((isPresented_interchangeFirst Φo Φl hj hA hB y t u).postcomp lC)).comp
      (QuadPresentation.isPresented_precomp_postcomp _ lC rA rB)).comp
      ((isPresented_interchangeLast Φo Φl hj hA hB h X Y).precomp rA rB)).comp
      (QuadPresentation.isPresented_precomp_comp _ lA lB rA rB))
    (fun m m' ↦ ?_) fun n n' ↦ ?_) Z) W
  · exact paddedMiddle_iff.mp e
  · refine paddedMiddle_iff.mpr ?_
    exact padded_one (bimap_id _ _ _) (CategoryTheory.Functor.map_id _ _)
  · refine paddedMiddle_iff.mpr ?_
    exact congrArg₂ (fun e e' ↦ e ≫ _ ≫ e') (CategoryTheory.Functor.map_id _ _) (bimap_id _ _ _)

/-- The right exchange is associative over two cells at the new point. -/
theorem interchangeFirst_assoc (x : WithTop I) (Z : A.Cell (x : WithTop (WithTop I)) ⊤ le_top)
    (W : B.Cell (x : WithTop (WithTop I)) ⊤ le_top)
    (t : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (t' : A.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl)
    (u' : B.Cell (⊤ : WithTop (WithTop I)) ⊤ le_rfl) :
    C.mulRight le_top le_rfl (((interchangeFirst Φo Φl hj hA hB x t u).hom.app Z).app W)
          ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t' u') ≫
        ((interchangeFirst Φo Φl hj hA hB x t' u').hom.app (A.mul le_top le_rfl Z t)).app
            (B.mul le_top le_rfl W u) ≫
          bimap (crossObj Φo Φl hj hA hB x) (A.assoc le_top le_rfl le_rfl Z t t').hom
            (B.assoc le_top le_rfl le_rfl W u u').hom =
      (C.assoc le_top le_rfl le_rfl (((crossObj Φo Φl hj hA hB x).obj Z).obj W)
          ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u)
          ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t' u')).hom ≫
        C.mulLeft le_top le_rfl (((crossObj Φo Φl hj hA hB x).obj Z).obj W)
            ((lastProduct Φo Φl hj).interchange (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl
              t u t' u').hom ≫
          ((interchangeFirst Φo Φl hj hA hB x (A.mul le_rfl le_rfl t t')
            (B.mul le_rfl le_rfl u u')).hom.app Z).app W := by
  let rA := A.rightPresentation (le_junction x) le_top le_rfl t
  let rB := B.rightPresentation (le_junction x) le_top le_rfl u
  let rA' := A.rightPresentation (le_junction x) le_top le_rfl t'
  let rB' := B.rightPresentation (le_junction x) le_top le_rfl u'
  let rC := C.rightPresentation (le_junction x) le_top le_rfl
    ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u)
  let rC' := C.rightPresentation (le_junction x) le_top le_rfl
    ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t' u')
  have e := NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique (universal_junction hA x)
    (universal_junction hB x)
    ((((((isPresented_interchangeFirst Φo Φl hj hA hB x t u).postcomp rC').comp
      (QuadPresentation.isPresented_precomp_postcomp _ rC' rA rB)).comp
      ((isPresented_interchangeFirst Φo Φl hj hA hB x t' u').precomp rA rB)).comp
      (QuadPresentation.isPresented_precomp_comp _ rA' rB' rA rB)).comp
      (QuadPresentation.IsPresented.precompMap (cross Φo Φl hj hA hB x)
        (A.isPresented_assocFirst (le_junction x) le_top le_rfl le_rfl t t')
        (B.isPresented_assocFirst (le_junction x) le_top le_rfl le_rfl u u')))
    ((((QuadPresentation.isPresented_postcomp_comp _ rC rC').comp
      (QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB x)
        (C.isPresented_assocFirst (le_junction x) le_top le_rfl le_rfl
          ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t u)
          ((lastProduct Φo Φl hj).obj (i := ⊤) (j := ⊤) le_rfl t' u')))).comp
      (QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB x)
        (C.isPresented_rightMap (le_junction x) le_top le_rfl
          ((lastProduct Φo Φl hj).interchange (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl
            t u t' u').hom))).comp
      (isPresented_interchangeFirst Φo Φl hj hA hB x (A.mul le_rfl le_rfl t t')
        (B.mul le_rfl le_rfl u u')))
    (fun m m' ↦ ?_) fun n n' ↦ ?_) Z) W
  · exact paddedFirst_iff.mp e
  · refine paddedFirst_iff.mpr ?_
    exact congrArg₂ (fun e e' ↦ e ≫ _ ≫ e') (CategoryTheory.Functor.map_id _ _) (bimap_id _ _ _)
  · exact paddedFirst_iff.mpr ((lastProduct Φo Φl hj).interchange_assoc (i := firstLast) (j := ⊤)
      (l := ⊤) (p := ⊤) le_top le_rfl le_rfl n n' t u t' u')

/-- The left exchange respects units. -/
theorem interchangeLast_unit (x : WithTop I) (Z : A.Cell (x : WithTop (WithTop I)) ⊤ le_top)
    (W : B.Cell (x : WithTop (WithTop I)) ⊤ le_top) :
    C.mulRight le_rfl le_top (Φo.unitIso x).hom (((crossObj Φo Φl hj hA hB x).obj Z).obj W) ≫
        ((interchangeLast Φo Φl hj hA hB le_rfl (A.unit (x : WithTop (WithTop I)))
          (B.unit (x : WithTop (WithTop I)))).hom.app Z).app W ≫
          bimap (crossObj Φo Φl hj hA hB x) (A.lu le_top Z).hom (B.lu le_top W).hom =
      (C.lu le_top (((crossObj Φo Φl hj hA hB x).obj Z).obj W)).hom := by
  have e := NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique (universal_junction hA x)
    (universal_junction hB x)
    ((((QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB x)
        (C.isPresented_leftMap le_rfl (le_junction x) le_top (Φo.unitIso x).hom)).comp
      (isPresented_interchangeLast Φo Φl hj hA hB le_rfl (A.unit (x : WithTop (WithTop I)))
        (B.unit (x : WithTop (WithTop I))))).comp
      (QuadPresentation.IsPresented.precompMap (cross Φo Φl hj hA hB x)
        (A.isPresented_leftUnitor (le_junction x) le_top)
        (B.isPresented_leftUnitor (le_junction x) le_top))).comp
      (QuadPresentation.isPresented_precomp_id _))
    ((QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB x)
        (C.isPresented_leftUnitor (le_junction x) le_top)).comp
      (QuadPresentation.isPresented_postcomp_id _))
    (fun m m' ↦ ?_) fun n n' ↦ ?_) Z) W
  · exact paddedUnit_iff.mp e
  · exact paddedUnit_iff.mpr (Φo.interchange_lu (i := x) (j := ⊤) le_top m m')
  · exact paddedUnit_iff.mpr ((Category.id_comp _).trans ((Category.id_comp _).trans
      (bimap_id _ _ _)))

/-- The right exchange respects units. -/
theorem interchangeFirst_unit (x : WithTop I) (Z : A.Cell (x : WithTop (WithTop I)) ⊤ le_top)
    (W : B.Cell (x : WithTop (WithTop I)) ⊤ le_top) :
    C.mulLeft le_top le_rfl (((crossObj Φo Φl hj hA hB x).obj Z).obj W)
          ((lastProduct Φo Φl hj).unitIso ⊤).hom ≫
        ((interchangeFirst Φo Φl hj hA hB x (A.unit ⊤) (B.unit ⊤)).hom.app Z).app W ≫
          bimap (crossObj Φo Φl hj hA hB x) (A.ru le_top Z).hom (B.ru le_top W).hom =
      (C.ru le_top (((crossObj Φo Φl hj hA hB x).obj Z).obj W)).hom := by
  have e := NatTrans.congr_app (NatTrans.congr_app (IsPresented.unique (universal_junction hA x)
    (universal_junction hB x)
    ((((QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB x)
        (C.isPresented_rightMap (le_junction x) le_top le_rfl
          ((lastProduct Φo Φl hj).unitIso ⊤).hom)).comp
      (isPresented_interchangeFirst Φo Φl hj hA hB x (A.unit ⊤) (B.unit ⊤))).comp
      (QuadPresentation.IsPresented.precompMap (cross Φo Φl hj hA hB x)
        (A.isPresented_rightUnitor (le_junction x) le_top)
        (B.isPresented_rightUnitor (le_junction x) le_top))).comp
      (QuadPresentation.isPresented_precomp_id _))
    ((QuadPresentation.IsPresented.postcompMap (cross Φo Φl hj hA hB x)
        (C.isPresented_rightUnitor (le_junction x) le_top)).comp
      (QuadPresentation.isPresented_postcomp_id _))
    (fun m m' ↦ ?_) fun n n' ↦ ?_) Z) W
  · exact paddedUnit_iff.mp e
  · exact paddedUnit_iff.mpr ((Category.id_comp _).trans ((Category.id_comp _).trans
      (bimap_id _ _ _)))
  · exact paddedUnit_iff.mpr ((lastProduct Φo Φl hj).interchange_ru (i := firstLast) (j := ⊤)
      le_top n n')

end BraidedDualizability.BrTensModel.ProductGlue

end
