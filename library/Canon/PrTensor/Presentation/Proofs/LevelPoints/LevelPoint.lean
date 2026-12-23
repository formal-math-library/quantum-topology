import Canon.PrTensor.Presentation.Proofs.GridPoints.RowLevel
import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPush
import Canon.PrTensor.Presentation.Proofs.Model.LevelHom

/-!
# Points of level diagrams

A point of a level diagram is a compatible family of points of its collages, one for every subset.
Points are restricted strictly along maps of subsets and of indices, a morphism of level diagrams
sends points to points, functorially, and an icon gives a transformation.

## Main definitions

* `BraidedDualizability.TensModel.LevelPoint`: the category of points of a level diagram.
* `BraidedDualizability.TensModel.LevelPoint.restrict`: the restriction of points.
* `BraidedDualizability.TensModel.LevelPoint.push`: the images of points.
* `BraidedDualizability.TensModel.LevelPoint.pushIcon`: the transformation of an icon.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

variable {k : Type u} [Field k] {n n' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

/-- A *point* of a level diagram: a point of every collage, with isomorphisms from the products of
cells to cells that respect all the structure. -/
structure LevelPoint (L : LevelData k n P) where
  /-- The point of the collage of a subset. -/
  point (S : Fin n → Bool) : CollagePoint (L.collage S)
  /-- The product of two cells. -/
  mulIso {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) :
    (L.prod s).obj h ((point T).cell i j h) ((point U).cell i j h) ≅ (point W).cell i j h
  /-- The unit cell. -/
  oneIso {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) :
    (L.one hE).cell i j h ≅ (point E).cell i j h
  mulIso_comp {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (((L.prod s).interchange h h' _ _ _ _).hom ≫ (L.prod s).map (h.trans h')
        ((point T).compIso h h').hom ((point U).compIso h h').hom) ≫ (mulIso s (h.trans h')).hom =
      (L.collage W).mulHom h h' (mulIso s h).hom (mulIso s h').hom ≫ ((point W).compIso h h').hom
  mulIso_unit {T U W : Fin n → Bool} (s : IsColourSum T U W) (i : P) :
    (((L.prod s).unitIso i).hom ≫ (L.prod s).map le_rfl
        ((point T).unitIso i).hom ((point U).unitIso i).hom) ≫ (mulIso s (le_refl i)).hom =
      ((point W).unitIso i).hom
  oneIso_comp {E : Fin n → Bool} (hE : IsColourEmpty E) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    ((L.one hE).compIso h h').hom ≫ (oneIso hE (h.trans h')).hom =
      (L.collage E).mulHom h h' (oneIso hE h).hom (oneIso hE h').hom ≫
        ((point E).compIso h h').hom
  oneIso_unit {E : Fin n → Bool} (hE : IsColourEmpty E) (i : P) :
    ((L.one hE).unitIso i).hom ≫ (oneIso hE (le_refl i)).hom = ((point E).unitIso i).hom
  mulIso_α {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
    (c : IsColourSum U V UV) (d : IsColourSum T UV W) {i j : P} (h : i ≤ j) :
    (L.prod b).map h (mulIso a h).hom (𝟙 ((point V).cell i j h)) ≫ (mulIso b h).hom =
      (L.α a b c d h _ _ _).hom ≫ (L.prod d).map h (𝟙 ((point T).cell i j h)) (mulIso c h).hom ≫
        (mulIso d h).hom
  mulIso_σ {T U W : Fin n → Bool} (a : IsColourSum T U W) (b : IsColourSum U T W) {i j : P}
    (h : i ≤ j) : (L.σ a b h _ _).hom ≫ (mulIso b h).hom = (mulIso a h).hom
  mulIso_υ {E S : Fin n → Bool} (hE : IsColourEmpty E) (a : IsColourSum E S S) {i j : P}
    (h : i ≤ j) :
    (L.prod a).map h (oneIso hE h).hom (𝟙 ((point S).cell i j h)) ≫ (mulIso a h).hom =
      (L.υ hE a h _).hom

namespace LevelPoint

variable {L L' L'' : LevelData k n P}

/-- The cell of a point at a subset and a pair of indices. -/
abbrev cell (x : LevelPoint L) (S : Fin n → Bool) {i j : P} (h : i ≤ j) :
    (L.collage S).Cell i j h :=
  (x.point S).cell i j h

/-- A morphism of points of a level diagram. -/
@[ext]
structure Hom (x y : LevelPoint L) where
  /-- The morphism of the points of the collage of a subset. -/
  app (S : Fin n → Bool) : x.point S ⟶ y.point S
  mulIso_comm {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) :
    (x.mulIso s h).hom ≫ (app W).app i j h =
      (L.prod s).map h ((app T).app i j h) ((app U).app i j h) ≫ (y.mulIso s h).hom
  oneIso_comm {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) :
    (x.oneIso hE h).hom ≫ (app E).app i j h = (y.oneIso hE h).hom

attribute [reassoc] Hom.mulIso_comm Hom.oneIso_comm

instance : Category (LevelPoint L) where
  Hom := Hom
  id x :=
    { app := fun S => 𝟙 (x.point S)
      mulIso_comm := fun s i j h => by
        rw [CollagePoint.id_app, CollagePoint.id_app, CollagePoint.id_app, CollageProduct.map_id,
          Category.id_comp, Category.comp_id]
      oneIso_comm := fun _ _ _ _ => Category.comp_id _ }
  comp f g :=
    { app := fun S => f.app S ≫ g.app S
      mulIso_comm := fun s i j h => by
        rw [CollagePoint.comp_app, CollagePoint.comp_app, CollagePoint.comp_app,
          ← CollageProduct.map_comp, f.mulIso_comm_assoc, g.mulIso_comm, Category.assoc]
      oneIso_comm := fun hE i j h => by
        rw [CollagePoint.comp_app, f.oneIso_comm_assoc, g.oneIso_comm] }
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- Morphisms of points of level diagrams are equal if their components are. -/
@[ext]
theorem hom_ext {x y : LevelPoint L} {f g : x ⟶ y} (h : ∀ S, f.app S = g.app S) : f = g :=
  Hom.ext (funext h)

variable (L) in
/-- The restriction of the points of a level diagram along a map of subsets and a monotone map. -/
@[simps]
def restrict (φ : ColourMap n' n) (f : Q →o P) : LevelPoint L ⥤ LevelPoint (L.pullback φ f) where
  obj x :=
    { point := fun S => (x.point (φ.toFun S)).restrict f
      mulIso := fun s i j h => x.mulIso (φ.map_sum s) (f.monotone h)
      oneIso := fun hE i j h => x.oneIso (φ.map_empty hE) (f.monotone h)
      mulIso_comp := fun s i j l h h' =>
        x.mulIso_comp (φ.map_sum s) (f.monotone h) (f.monotone h')
      mulIso_unit := fun s i => x.mulIso_unit (φ.map_sum s) (f i)
      oneIso_comp := fun hE i j l h h' =>
        x.oneIso_comp (φ.map_empty hE) (f.monotone h) (f.monotone h')
      oneIso_unit := fun hE i => x.oneIso_unit (φ.map_empty hE) (f i)
      mulIso_α := fun a b c d i j h => x.mulIso_α (φ.map_sum a) (φ.map_sum b) (φ.map_sum c)
        (φ.map_sum d) (f.monotone h)
      mulIso_σ := fun a b i j h => x.mulIso_σ (φ.map_sum a) (φ.map_sum b) (f.monotone h)
      mulIso_υ := fun hE a i j h => x.mulIso_υ (φ.map_empty hE) (φ.map_sum a) (f.monotone h) }
  map u :=
    { app := fun S => (CollagePoint.restrictFunctor _ f).map (u.app (φ.toFun S))
      mulIso_comm := fun s i j h => u.mulIso_comm (φ.map_sum s) (f.monotone h)
      oneIso_comm := fun hE i j h => u.oneIso_comm (φ.map_empty hE) (f.monotone h) }

/-! ### Images of points -/

/-- The image of a point under a morphism of level diagrams. -/
@[simps]
def pushObj (F : LevelHom L L') (x : LevelPoint L) : LevelPoint L' where
  point S := CollagePoint.pushObj (F.hom S) (x.point S)
  mulIso {_ _ W} s i j h := F.ν s h _ _ ≪≫ ((F.hom W).app i j h).mapIso (x.mulIso s h)
  oneIso {E} hE i j h := F.oneIso hE h ≪≫ ((F.hom E).app i j h).mapIso (x.oneIso hE h)
  mulIso_comp {T U W} s i j l h h' := by
    change (((L'.prod s).interchange h h' _ _ _ _).hom ≫ (L'.prod s).map (h.trans h')
        (((F.hom T).μ h h' _ _).hom ≫ ((F.hom T).app i l (h.trans h')).map _)
        (((F.hom U).μ h h' _ _).hom ≫ ((F.hom U).app i l (h.trans h')).map _)) ≫
          (F.ν s (h.trans h') _ _).hom ≫ ((F.hom W).app i l (h.trans h')).map _ =
      (L'.collage W).mulHom h h' ((F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _)
          ((F.ν s h' _ _).hom ≫ ((F.hom W).app j l h').map _) ≫
        ((F.hom W).μ h h' _ _).hom ≫ ((F.hom W).app i l (h.trans h')).map _
    rw [← CollageProduct.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (F.ν_naturality s (h.trans h') _ _), reassoc_of% (F.ν_comp s h h' _ _ _ _),
      ← (L'.collage W).mulHom_comp, Category.assoc, (F.hom W).μ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [← x.mulIso_comp s h h', Category.assoc]
  mulIso_unit {T U W} s i := by
    change (((L'.prod s).unitIso i).hom ≫ (L'.prod s).map le_rfl
        (((F.hom T).ε i).hom ≫ ((F.hom T).app i i le_rfl).map _)
        (((F.hom U).ε i).hom ≫ ((F.hom U).app i i le_rfl).map _)) ≫
          (F.ν s le_rfl _ _).hom ≫ ((F.hom W).app i i le_rfl).map _ =
      ((F.hom W).ε i).hom ≫ ((F.hom W).app i i le_rfl).map _
    rw [← CollageProduct.map_comp, Category.assoc, Category.assoc,
      reassoc_of% (F.ν_naturality s le_rfl _ _), reassoc_of% (F.ν_unit s i)]
    simp only [← Functor.map_comp]
    rw [← x.mulIso_unit s i, Category.assoc]
  oneIso_comp {E} hE i j l h h' := by
    change _ ≫ (F.oneIso hE (h.trans h')).hom ≫ ((F.hom E).app i l (h.trans h')).map _ =
      (L'.collage E).mulHom h h' ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _)
          ((F.oneIso hE h').hom ≫ ((F.hom E).app j l h').map _) ≫
        ((F.hom E).μ h h' _ _).hom ≫ ((F.hom E).app i l (h.trans h')).map _
    rw [reassoc_of% (F.oneIso_comp hE h h'), ← (L'.collage E).mulHom_comp, Category.assoc,
      (F.hom E).μ_naturality_assoc]
    simp only [← Functor.map_comp]
    rw [x.oneIso_comp hE h h']
  oneIso_unit {E} hE i := by
    change _ ≫ (F.oneIso hE le_rfl).hom ≫ ((F.hom E).app i i le_rfl).map _ =
      ((F.hom E).ε i).hom ≫ ((F.hom E).app i i le_rfl).map _
    rw [reassoc_of% (F.oneIso_unit hE i), ← Functor.map_comp, x.oneIso_unit hE i]
  mulIso_α {T U V TU UV W} a b c d i j h := by
    change (L'.prod b).map h ((F.ν a h _ _).hom ≫ ((F.hom TU).app i j h).map _) (𝟙 _) ≫
        (F.ν b h _ _).hom ≫ ((F.hom W).app i j h).map _ =
      (L'.α a b c d h _ _ _).hom ≫
        (L'.prod d).map h (𝟙 _) ((F.ν c h _ _).hom ≫ ((F.hom UV).app i j h).map _) ≫
          (F.ν d h _ _).hom ≫ ((F.hom W).app i j h).map _
    rw [CollageProduct.map_comp_left, CollageProduct.map_comp_right, Category.assoc, Category.assoc,
      ← ((F.hom V).app i j h).map_id, ← ((F.hom T).app i j h).map_id,
      reassoc_of% (F.ν_naturality b h _ _), reassoc_of% (F.ν_naturality d h _ _),
      ((F.hom V).app i j h).map_id, ((F.hom T).app i j h).map_id,
      ← reassoc_of% (F.ν_α a b c d h _ _ _)]
    simp only [← Functor.map_comp]
    rw [x.mulIso_α a b c d h]
  mulIso_σ {T U W} a b i j h := by
    change (L'.σ a b h _ _).hom ≫ (F.ν b h _ _).hom ≫ ((F.hom W).app i j h).map _ =
      (F.ν a h _ _).hom ≫ ((F.hom W).app i j h).map _
    rw [← reassoc_of% (F.ν_σ a b h _ _), ← Functor.map_comp, x.mulIso_σ a b h]
  mulIso_υ {E S} hE a i j h := by
    change (L'.prod a).map h ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _) (𝟙 _) ≫
        (F.ν a h _ _).hom ≫ ((F.hom S).app i j h).map _ = (L'.υ hE a h _).hom
    rw [CollageProduct.map_comp_left, Category.assoc, ← ((F.hom S).app i j h).map_id,
      reassoc_of% (F.ν_naturality a h _ _), ((F.hom S).app i j h).map_id, ← F.ν_υ hE a h _]
    simp only [← Functor.map_comp]
    rw [x.mulIso_υ hE a h]

/-- The images of points under a morphism of level diagrams. -/
@[simps]
def push (F : LevelHom L L') : LevelPoint L ⥤ LevelPoint L' where
  obj := pushObj F
  map u :=
    { app := fun S => (CollagePoint.push (F.hom S)).map (u.app S)
      mulIso_comm := fun {T U W} s i j h => by
        change ((F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _) ≫ ((F.hom W).app i j h).map _ =
          (L'.prod s).map h (((F.hom T).app i j h).map _) (((F.hom U).app i j h).map _) ≫
            (F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _
        rw [reassoc_of% (F.ν_naturality s h _ _), Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, u.mulIso_comm]
      oneIso_comm := fun {E} hE i j h => by
        change ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _) ≫ ((F.hom E).app i j h).map _ =
          (F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _
        rw [Category.assoc, ← Functor.map_comp, u.oneIso_comm] }
  map_id x := hom_ext fun S => (CollagePoint.push (F.hom S)).map_id (x.point S)
  map_comp u v := hom_ext fun S => (CollagePoint.push (F.hom S)).map_comp (u.app S) (v.app S)

/-- The transformation of the images of points that an icon gives. -/
@[simps]
def pushIcon {F G : LevelHom L L'} (η : F ⟶ G) : push F ⟶ push G where
  app x :=
    { app := fun S => (CollagePoint.pushIcon (η.app S)).app (x.point S)
      mulIso_comm := fun {T U W} s i j h => by
        change ((F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map _) ≫ ((η.app W).app i j h).app _ =
          (L'.prod s).map h (((η.app T).app i j h).app _) (((η.app U).app i j h).app _) ≫
            (G.ν s h _ _).hom ≫ ((G.hom W).app i j h).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.ν_comm s h _ _)]
      oneIso_comm := fun {E} hE i j h => by
        change ((F.oneIso hE h).hom ≫ ((F.hom E).app i j h).map _) ≫ ((η.app E).app i j h).app _ =
          (G.oneIso hE h).hom ≫ ((G.hom E).app i j h).map _
        rw [Category.assoc, NatTrans.naturality, reassoc_of% (η.oneIso_comm hE h)] }
  naturality _ _ u := hom_ext fun S => (CollagePoint.pushIcon (η.app S)).naturality (u.app S)

/-- Points with the same points of collages and the same comparisons are equal. -/
theorem ext_of_comparisons {x y : LevelPoint L} (point : x.point = y.point)
    (hm : ∀ {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j),
      x.mulIso s h ≍ y.mulIso s h)
    (ho : ∀ {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j),
      x.oneIso hE h ≍ y.oneIso hE h) : x = y := by
  obtain ⟨r, μ, ε⟩ := x
  obtain ⟨r', μ', ε'⟩ := y
  cases point
  obtain rfl : @μ = @μ' := by
    funext T U W s i j h
    exact eq_of_heq (hm s h)
  obtain rfl : @ε = @ε' := by
    funext E hE i j h
    exact eq_of_heq (ho hE h)
  rfl

/-- The image of a point under a composite is the image of its image. -/
theorem pushObj_comp (F : LevelHom L L') (G : LevelHom L' L'') (x : LevelPoint L) :
    pushObj G (pushObj F x) = pushObj (F.comp G) x :=
  ext_of_comparisons (funext fun _ => CollagePoint.pushObj_comp _ _ _)
    (fun _ _ _ _ => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·)
      (((G.hom _).app _ _ _).map_comp _ _)).trans (Category.assoc _ _ _).symm)))
    fun _ _ _ _ => heq_of_eq (Iso.ext ((congrArg (_ ≫ ·)
      (((G.hom _).app _ _ _).map_comp _ _)).trans (Category.assoc _ _ _).symm))

/-- The image of a point under the identity is the point. -/
theorem pushObj_id (x : LevelPoint L) : pushObj (LevelHom.id L) x = x :=
  ext_of_comparisons (funext fun _ => CollagePoint.pushObj_id _)
    (fun _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    fun _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _))

end LevelPoint

end BraidedDualizability.TensModel
