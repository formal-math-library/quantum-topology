import Canon.PrTensor.Presentation.Proofs.GridPoints.GridPoint
import Canon.PrTensor.Presentation.Proofs.GridPoints.PlanePush
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom

/-!
# Images of points of grids

A morphism of grids sends points to points, functorially, and an icon gives a transformation.

## Main definitions

* `BraidedDualizability.BrTensModel.GridPoint.push`: the images of points.
* `BraidedDualizability.BrTensModel.GridPoint.pushIcon`: the transformation of an icon.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel.GridPoint

open TensModel

variable {k : Type u} [Field k] {n : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L L' L'' : GridData k n P Q}

/-- The image of a point under a morphism of grids. -/
@[simps]
def pushObj (F : GridHom L L') (x : GridPoint L) : GridPoint L' where
  point S := PlanePoint.pushObj (F.hom S) (x.point S)
  mulIso {_ _ W} s _ _ h _ _ g := F.ν s g h _ _ ≪≫ (F.box W g h).mapIso (x.mulIso s h g)
  oneIso {E} hE _ _ h _ _ g := F.oneIso hE g h ≪≫ (F.box E g h).mapIso (x.oneIso hE h g)
  mulIso_comp {T U W} s i j l h h' p q g := by
    change ((((L'.prod s).row p q g).interchange h h' _ _ _ _).hom ≫ (L'.prod s).map g (h.trans h')
        ((((F.hom T).row p q g).μ h h' _ _).hom ≫ (F.box T g (h.trans h')).map _)
        ((((F.hom U).row p q g).μ h h' _ _).hom ≫ (F.box U g (h.trans h')).map _)) ≫
          (F.ν s g (h.trans h') _ _).hom ≫ (F.box W g (h.trans h')).map _ =
      ((L'.plane W).row p q g).mulHom h h' ((F.ν s g h _ _).hom ≫ (F.box W g h).map _)
          ((F.ν s g h' _ _).hom ≫ (F.box W g h').map _) ≫
        (((F.hom W).row p q g).μ h h' _ _).hom ≫ (F.box W g (h.trans h')).map _
    rw [← PlaneProduct.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (F.ν_naturality s g (h.trans h') _ _), reassoc_of% (F.ν_comp s g h h' _ _ _ _),
      ← ((L'.plane W).row p q g).mulHom_comp, Category.assoc,
      ((F.hom W).row p q g).μ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [← x.mulIso_comp s h h' g, Category.assoc]
  mulIso_unit {T U W} s i p q g := by
    change ((((L'.prod s).row p q g).unitIso i).hom ≫ (L'.prod s).map g le_rfl
        ((((F.hom T).row p q g).ε i).hom ≫ (F.box T g le_rfl).map _)
        ((((F.hom U).row p q g).ε i).hom ≫ (F.box U g le_rfl).map _)) ≫
          (F.ν s g le_rfl _ _).hom ≫ (F.box W g le_rfl).map _ =
      (((F.hom W).row p q g).ε i).hom ≫ (F.box W g le_rfl).map _
    rw [← PlaneProduct.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (F.ν_naturality s g le_rfl _ _), reassoc_of% (F.ν_unit s g i)]
    simp only [← Functor.map_comp]
    rw [← x.mulIso_unit s i g, Category.assoc]
  mulIso_vcomp {T U W} s i j h p q r g g' := by
    change (((L'.prod s).vinterchange g g' h _ _ _ _).hom ≫ (L'.prod s).map (g.trans g') h
        (((F.hom T).vμ g g' h _ _).hom ≫ (F.box T (g.trans g') h).map _)
        (((F.hom U).vμ g g' h _ _).hom ≫ (F.box U (g.trans g') h).map _)) ≫
          (F.ν s (g.trans g') h _ _).hom ≫ (F.box W (g.trans g') h).map _ =
      ((L'.plane W).vprod g g').map h ((F.ν s g h _ _).hom ≫ (F.box W g h).map _)
          ((F.ν s g' h _ _).hom ≫ (F.box W g' h).map _) ≫
        ((F.hom W).vμ g g' h _ _).hom ≫ (F.box W (g.trans g') h).map _
    rw [← PlaneProduct.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (F.ν_naturality s (g.trans g') h _ _), reassoc_of% (F.ν_vcomp s g g' h _ _ _ _),
      ← CollageProduct.map_comp, Category.assoc, (F.hom W).vμ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [← x.mulIso_vcomp s h g g', Category.assoc]
  mulIso_vunit {T U W} s i j h p := by
    change (((L'.prod s).vunitIso p h).hom ≫ (L'.prod s).map le_rfl h
        (((F.hom T).vε p h).hom ≫ (F.box T le_rfl h).map _)
        (((F.hom U).vε p h).hom ≫ (F.box U le_rfl h).map _)) ≫
          (F.ν s le_rfl h _ _).hom ≫ (F.box W le_rfl h).map _ =
      ((F.hom W).vε p h).hom ≫ (F.box W le_rfl h).map _
    rw [← PlaneProduct.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (F.ν_naturality s le_rfl h _ _), reassoc_of% (F.ν_vunit s p h)]
    simp only [← Functor.map_comp]
    rw [← x.mulIso_vunit s h p, Category.assoc]
  oneIso_comp {E} hE i j l h h' p q g := by
    change _ ≫ (F.oneIso hE g (h.trans h')).hom ≫ (F.box E g (h.trans h')).map _ =
      ((L'.plane E).row p q g).mulHom h h' ((F.oneIso hE g h).hom ≫ (F.box E g h).map _)
          ((F.oneIso hE g h').hom ≫ (F.box E g h').map _) ≫
        (((F.hom E).row p q g).μ h h' _ _).hom ≫ (F.box E g (h.trans h')).map _
    rw [reassoc_of% (F.oneIso_comp hE g h h'), ← ((L'.plane E).row p q g).mulHom_comp,
      Category.assoc, ((F.hom E).row p q g).μ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [x.oneIso_comp hE h h' g]
  oneIso_unit {E} hE i p q g := by
    change _ ≫ (F.oneIso hE g le_rfl).hom ≫ (F.box E g le_rfl).map _ =
      (((F.hom E).row p q g).ε i).hom ≫ (F.box E g le_rfl).map _
    rw [reassoc_of% (F.oneIso_unit hE g i), ← Functor.map_comp, x.oneIso_unit hE i g]
  oneIso_vcomp {E} hE i j h p q r g g' := by
    change _ ≫ (F.oneIso hE (g.trans g') h).hom ≫ (F.box E (g.trans g') h).map _ =
      ((L'.plane E).vprod g g').map h ((F.oneIso hE g h).hom ≫ (F.box E g h).map _)
          ((F.oneIso hE g' h).hom ≫ (F.box E g' h).map _) ≫
        ((F.hom E).vμ g g' h _ _).hom ≫ (F.box E (g.trans g') h).map _
    rw [reassoc_of% (F.oneIso_vcomp hE g g' h), ← CollageProduct.map_comp, Category.assoc,
      (F.hom E).vμ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [x.oneIso_vcomp hE h g g']
  oneIso_vunit {E} hE i j h p := by
    change _ ≫ (F.oneIso hE le_rfl h).hom ≫ (F.box E le_rfl h).map _ =
      ((F.hom E).vε p h).hom ≫ (F.box E le_rfl h).map _
    rw [reassoc_of% (F.oneIso_vunit hE p h), ← Functor.map_comp, x.oneIso_vunit hE h p]
  mulIso_α {T U V TU UV W} a b c d i j h p q g := by
    change (L'.prod b).map g h ((F.ν a g h _ _).hom ≫ (F.box TU g h).map _) (𝟙 _) ≫
        (F.ν b g h _ _).hom ≫ (F.box W g h).map _ =
      (L'.α a b c d g h _ _ _).hom ≫
        (L'.prod d).map g h (𝟙 _) ((F.ν c g h _ _).hom ≫ (F.box UV g h).map _) ≫
          (F.ν d g h _ _).hom ≫ (F.box W g h).map _
    rw [PlaneProduct.map_comp_left, PlaneProduct.map_comp_right, Category.assoc, Category.assoc,
      ← (F.box V g h).map_id, ← (F.box T g h).map_id, reassoc_of% (F.ν_naturality b g h _ _),
      reassoc_of% (F.ν_naturality d g h _ _), (F.box V g h).map_id, (F.box T g h).map_id,
      ← reassoc_of% (F.ν_α a b c d g h _ _ _)]
    simp only [← Functor.map_comp]
    rw [x.mulIso_α a b c d h g]
  mulIso_σ {T U W} a b i j h p q g := by
    change (L'.σ a b g h _ _).hom ≫ (F.ν b g h _ _).hom ≫ (F.box W g h).map _ =
      (F.ν a g h _ _).hom ≫ (F.box W g h).map _
    rw [← reassoc_of% (F.ν_σ a b g h _ _), ← Functor.map_comp, x.mulIso_σ a b h g]
  mulIso_υ {E S} hE a i j h p q g := by
    change (L'.prod a).map g h ((F.oneIso hE g h).hom ≫ (F.box E g h).map _) (𝟙 _) ≫
        (F.ν a g h _ _).hom ≫ (F.box S g h).map _ = (L'.υ hE a g h _).hom
    rw [PlaneProduct.map_comp_left, Category.assoc, ← (F.box S g h).map_id,
      reassoc_of% (F.ν_naturality a g h _ _), (F.box S g h).map_id, ← F.ν_υ hE a g h _]
    simp only [← Functor.map_comp]
    rw [x.mulIso_υ hE a h g]

/-- The images of points under a morphism of grids. -/
@[simps]
def push (F : GridHom L L') : GridPoint L ⥤ GridPoint L' where
  obj := pushObj F
  map u :=
    { app := fun S => (PlanePoint.push (F.hom S)).map (u.app S)
      mulIso_comm := fun {T U W} s i j h p q g => by
        change ((F.ν s g h _ _).hom ≫ (F.box W g h).map _) ≫ (F.box W g h).map _ =
          (L'.prod s).map g h ((F.box T g h).map _) ((F.box U g h).map _) ≫
            (F.ν s g h _ _).hom ≫ (F.box W g h).map _
        rw [reassoc_of% (F.ν_naturality s g h _ _), Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, u.mulIso_comm]
      oneIso_comm := fun {E} hE i j h p q g => by
        change ((F.oneIso hE g h).hom ≫ (F.box E g h).map _) ≫ (F.box E g h).map _ =
          (F.oneIso hE g h).hom ≫ (F.box E g h).map _
        rw [Category.assoc, ← Functor.map_comp, u.oneIso_comm] }
  map_id x := hom_ext fun S => (PlanePoint.push (F.hom S)).map_id (x.point S)
  map_comp u v := hom_ext fun S => (PlanePoint.push (F.hom S)).map_comp (u.app S) (v.app S)

/-- The transformation of the images of points that an icon gives. -/
@[simps]
def pushIcon {F G : GridHom L L'} (η : F ⟶ G) : push F ⟶ push G where
  app x :=
    { app := fun S => (PlanePoint.pushIcon (η.app S)).app (x.point S)
      mulIso_comm := fun {T U W} s i j h p q g => by
        change ((F.ν s g h _ _).hom ≫ (F.box W g h).map _) ≫ GridHom.Icon.cellApp η W g h _ =
          (L'.prod s).map g h (GridHom.Icon.cellApp η T g h _) (GridHom.Icon.cellApp η U g h _) ≫
            (G.ν s g h _ _).hom ≫ (G.box W g h).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.ν_comm s g h _ _)]
      oneIso_comm := fun {E} hE i j h p q g => by
        change ((F.oneIso hE g h).hom ≫ (F.box E g h).map _) ≫ GridHom.Icon.cellApp η E g h _ =
          (G.oneIso hE g h).hom ≫ (G.box E g h).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.oneIso_comm hE g h)] }
  naturality _ _ u := hom_ext fun S => (PlanePoint.pushIcon (η.app S)).naturality (u.app S)

/-- The images of points, as a functor of the morphism of grids. -/
@[simps]
def pushFunctor : GridHom L L' ⥤ GridPoint L ⥤ GridPoint L' where
  obj := push
  map := pushIcon

/-- Points with the same points of planes and the same comparisons are equal. -/
theorem ext_of_comparisons {x y : GridPoint L} (point : x.point = y.point)
    (hm : ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) {p q : Q}
      (g : p ≤ q), x.mulIso s h g ≍ y.mulIso s h g)
    (ho : ∀ {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q),
      x.oneIso hE h g ≍ y.oneIso hE h g) : x = y := by
  obtain ⟨r, μ, ε⟩ := x
  obtain ⟨r', μ', ε'⟩ := y
  cases point
  obtain rfl : @μ = @μ' := by
    funext T U W s i j h p q g
    exact eq_of_heq (hm s h g)
  obtain rfl : @ε = @ε' := by
    funext E hE i j h p q g
    exact eq_of_heq (ho hE h g)
  rfl

/-- The image of a point under a composite is the image of its image. -/
theorem pushObj_comp (F : GridHom L L') (G : GridHom L' L'') (x : GridPoint L) :
    pushObj G (pushObj F x) = pushObj (F.comp G) x :=
  ext_of_comparisons (funext fun _ => PlanePoint.pushObj_comp _ _ _)
    (fun _ _ _ _ _ _ _ => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·)
      ((G.box _ _ _).map_comp _ _)).trans (Category.assoc _ _ _).symm)))
    fun _ _ _ _ _ _ _ => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·)
      ((G.box _ _ _).map_comp _ _)).trans (Category.assoc _ _ _).symm))

/-- The image of a point under the identity is the point. -/
theorem pushObj_id (x : GridPoint L) : pushObj (GridHom.id L) x = x :=
  ext_of_comparisons (funext fun _ => PlanePoint.pushObj_id _)
    (fun _ _ _ _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    fun _ _ _ _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _))

end BraidedDualizability.BrTensModel.GridPoint
