/-
Spans of pure cells at the colours of a family of collages.
-/
import Canon.PrTensor.Presentation.Proofs.Model.BaseProduct
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductExists
import Canon.PrTensor.Presentation.Proofs.Model.SpanningBase
import Canon.PrTensor.Presentation.Proofs.Model.TupleCell
import Canon.PrTensor.Presentation.Proofs.Model.UnitMorita

/-!
# Spans at colours

For a family of presentable collages and a colour, a span is a collage of the Morita 3-category
that receives the pointwise tuples as pure cells, compatibly with composition and units, so that
pure cells detect and prescribe transformations and span. It is complete when pure cells are
multilinear and multilinear functors into locally presentable categories extend along them; it is
then a Deligne–Kelly product of the collages at the points.

## Main definitions

* `BraidedDualizability.TensModel.CollageSpan`: spans at a colour.
* `BraidedDualizability.TensModel.CollageSpan.IsComplete`: the universal ones.
* `BraidedDualizability.TensModel.CollageSpan.trivial`, `CollageSpan.single`, `CollageSpan.prod`:
  spans at no point, at one point and at the union of two colours.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k]

/-- A property of vector spaces closed under small colimits that holds of the unit holds of all:
a space is the sum of copies of the unit indexed by a basis. -/
theorem UnitVect.prop_of_unit {Q : (UnitVect.code k).Obj → Prop}
    (hQ : ∀ (J : Type u) [SmallCategory J] (K : J ⥤ (UnitVect.code k).Obj) (c : Cocone K),
      IsColimit c → (∀ j, Q (K.obj j)) → Q c.pt)
    (h : Q (𝟙_ (UnitVect.code k).Obj)) (V : (UnitVect.code k).Obj) : Q V := by
  let b := Module.Free.chooseBasis k (UnitVect.Elem V)
  refine hQ _ (Discrete.functor fun _ : Module.Free.ChooseBasisIndex k (UnitVect.Elem V) ↦
    𝟙_ (UnitVect.code k).Obj) (Cofan.mk V fun i ↦ b i)
    (Cofan.IsColimit.mk _ (fun s ↦ (UnitVect.homEquiv V s.pt).symm (b.constr k fun i ↦ s.inj i))
      (fun s i ↦ ?_) fun s f hf ↦ ?_) fun _ ↦ h
  · exact (UnitVect.comp_homEquiv_symm _ _).trans (b.constr_basis k _ i)
  · refine (LinearEquiv.eq_symm_apply _).2 (b.ext fun i ↦ ?_)
    rw [UnitVect.homEquiv_apply, b.constr_basis]
    exact hf i

variable {m : ℕ} {P : Type} [Preorder P]

/-- A span at a colour: a collage of the Morita 3-category with pure cells for the tuples. -/
structure CollageSpan (B : Fin m → Collage k P) (S : Fin m → Bool) where
  /-- The collage. -/
  collage : Collage k P
  /-- It is a diagram of the Morita 3-category. -/
  isMoritaDiagram : collage.IsMoritaDiagram
  /-- The pure cell of a tuple. -/
  pure : ∀ (i j : P) (h : i ≤ j), TupleCell B S i j h ⥤ collage.Cell i j h
  /-- Composites of pure cells are pure. -/
  μ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B S i j h)
    (y : TupleCell B S j l h'), collage.mul h h' ((pure i j h).obj x) ((pure j l h').obj y) ≅
      (pure i l (h.trans h')).obj (TupleCell.mul h h' x y)
  /-- The comparison of composites is natural. -/
  μ_naturality : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) {x x' : TupleCell B S i j h}
    (f : x ⟶ x') {y y' : TupleCell B S j l h'} (g : y ⟶ y'),
    collage.mulHom h h' ((pure i j h).map f) ((pure j l h').map g) ≫ (μ h h' x' y').hom =
      (μ h h' x y).hom ≫ (pure i l (h.trans h')).map (TupleCell.mulHom h h' f g)
  /-- Units are pure. -/
  ε : ∀ i, collage.unit i ≅ (pure i i le_rfl).obj (TupleCell.unit B S i)
  /-- The comparison of composites is associative. -/
  μ_assoc : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (x : TupleCell B S i j h)
    (y : TupleCell B S j l h') (z : TupleCell B S l p h''),
    collage.mulHom (h.trans h') h'' (μ h h' x y).hom (𝟙 ((pure l p h'').obj z)) ≫
        (μ (h.trans h') h'' (TupleCell.mul h h' x y) z).hom ≫
          (pure i p ((h.trans h').trans h'')).map (TupleCell.assoc h h' h'' x y z).hom =
      (collage.assoc h h' h'' _ _ _).hom ≫
        collage.mulHom h (h'.trans h'') (𝟙 ((pure i j h).obj x)) (μ h' h'' y z).hom ≫
          (μ h (h'.trans h'') x (TupleCell.mul h' h'' y z)).hom
  /-- The comparison of composites is unital on the left. -/
  μ_lu : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B S i j h),
    collage.mulHom le_rfl h (ε i).hom (𝟙 ((pure i j h).obj x)) ≫
        (μ le_rfl h (TupleCell.unit B S i) x).hom ≫ (pure i j h).map (TupleCell.lu h x).hom =
      (collage.lu h ((pure i j h).obj x)).hom
  /-- The comparison of composites is unital on the right. -/
  μ_ru : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B S i j h),
    collage.mulHom h le_rfl (𝟙 ((pure i j h).obj x)) (ε j).hom ≫
        (μ h le_rfl x (TupleCell.unit B S j)).hom ≫ (pure i j h).map (TupleCell.ru h x).hom =
      (collage.ru h ((pure i j h).obj x)).hom
  /-- Transformations are determined and prescribed on pure cells. -/
  isTransformationBase : ∀ i j h, IsBase k (pure i j h)
  /-- Pure cells span. -/
  isSpanningBase : ∀ i j h, IsSpanningBase k (pure i j h)

namespace CollageSpan

variable {B : Fin m → Collage k P} {S T U W : Fin m → Bool}

/-- A span has the universal property of a Deligne–Kelly product. -/
structure IsComplete (X : CollageSpan B S) : Prop where
  /-- Pure cells are multilinear. -/
  isMultilinear : ∀ i j h, TupleCell.IsMultilinear (X.pure i j h)
  /-- Multilinear functors extend along pure cells. -/
  isMultilinearBase : ∀ i j h, TupleCell.IsMultilinearBase (X.pure i j h)

variable (B) in
/-- The span at the empty colour: the trivial collage, every pure cell the unit. -/
def trivial (hS : IsColourEmpty S) : CollageSpan B S where
  collage := UnitVect.trivialCollage k P
  isMoritaDiagram := UnitVect.isMoritaDiagram_trivialCollage
  pure i j h := (Functor.const _).obj (𝟙_ (UnitVect.code k).Obj)
  μ _ _ _ _ := λ_ (𝟙_ (UnitVect.code k).Obj)
  μ_naturality {i j l} h h' _ _ _ _ _ _ := by
    simp only [Functor.const_obj_map]
    change (UnitVect.trivialCollage k P).mulHom h h' (𝟙 _) (𝟙 _) ≫ _ = _ ≫ 𝟙 _
    rw [Collage.mulHom_id, Category.id_comp, Category.comp_id]
  ε _ := Iso.refl _
  μ_assoc {i j l p} h h' h'' _ _ _ := by
    simp only [Functor.const_obj_map]
    rw [Collage.mulHom_id_right, Collage.mulHom_id_left]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((UnitVect.trivialPoint k P).compIso_assoc h h' h'')
  μ_lu {i j} h _ := by
    simp only [Functor.const_obj_map]
    rw [Collage.mulHom_id_right]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((UnitVect.trivialPoint k P).compIso_lu h)
  μ_ru {i j} h _ := by
    simp only [Functor.const_obj_map]
    rw [Collage.mulHom_id_left]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((UnitVect.trivialPoint k P).compIso_ru h)
  isTransformationBase i j h :=
    have : IsEmpty { s : Fin m // S s = true } := ⟨fun s ↦ by simpa [hS s.1] using s.2⟩
    { bijective := fun A _ _ _ _ G G' hG hG' ↦ by
        have hb := UnitVect.bijective_app_unit hG hG'
        refine ⟨fun η θ e ↦ hb.1 (congr_app e (fun s ↦ isEmptyElim s)), fun θ ↦ ?_⟩
        obtain ⟨η, hη⟩ := hb.2 (θ.app (fun s ↦ isEmptyElim s))
        refine ⟨η, NatTrans.ext (funext fun x ↦ ?_)⟩
        obtain rfl := Subsingleton.elim x (fun s ↦ isEmptyElim s)
        exact hη
      generates := fun Q hQ hx ↦ UnitVect.prop_of_unit hQ (hx (fun s ↦ isEmptyElim s)) }
  isSpanningBase i j h :=
    have : IsEmpty { s : Fin m // S s = true } := ⟨fun s ↦ by simpa [hS s.1] using s.2⟩
    fun A _ _ _ G hG Z W f g e ↦
    (UnitVect.bijective_mapLinearMap hG Z W).1
      (LinearMap.ext (e (fun s ↦ isEmptyElim s)))

/-- At a single point evaluation is an equivalence of tuples with cells. -/
theorem isEquivalence_eval (hS : ∀ s, S s = true → ∀ t, S t = true → s = t) (a : Fin m)
    (ha : S a = true) (i j : P) (h : i ≤ j) :
    (Pi.eval (fun s : { s : Fin m // S s = true } ↦ (B s.1).Cell i j h) ⟨a, ha⟩).IsEquivalence where
  faithful := ⟨fun {x y f g} e ↦ funext fun ⟨s, hs⟩ ↦ by
    obtain rfl := hS s hs a ha
    exact e⟩
  full := ⟨fun {x y} f ↦ ⟨fun ⟨s, hs⟩ ↦ by
    obtain rfl := hS s hs a ha
    exact f, rfl⟩⟩
  essSurj := ⟨fun y ↦ ⟨fun ⟨s, hs⟩ ↦ by
    obtain rfl := hS s hs a ha
    exact y, ⟨Iso.refl _⟩⟩⟩

/-- The span at a single point: the collage there. -/
def single (a : Fin m) (ha : S a = true) (hS : ∀ s, S s = true → ∀ t, S t = true → s = t)
    (hB : (B a).IsMoritaDiagram) : CollageSpan B S where
  collage := B a
  isMoritaDiagram := hB
  pure i j h := Pi.eval _ (⟨a, ha⟩ : { s : Fin m // S s = true })
  μ _ _ _ _ := Iso.refl _
  μ_naturality h h' _ _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  ε _ := Iso.refl _
  μ_assoc h h' h'' x y z := by
    simp only [Iso.refl_hom]
    erw [Collage.mulHom_id, Collage.mulHom_id, Category.id_comp, Category.id_comp, Category.id_comp,
      Category.comp_id]
    rfl
  μ_lu h x := by
    simp only [Iso.refl_hom]
    erw [Collage.mulHom_id, Category.id_comp, Category.id_comp]
    rfl
  μ_ru h x := by
    simp only [Iso.refl_hom]
    erw [Collage.mulHom_id, Category.id_comp, Category.id_comp]
    rfl
  isTransformationBase i j h :=
    have := isEquivalence_eval (B := B) hS a ha i j h
    ((isBase_id (k := k) (P := (B a).Cell i j h)).equivalence_comp
      (Pi.eval (fun s : { s : Fin m // S s = true } ↦ (B s.1).Cell i j h) ⟨a, ha⟩)).of_iso
        (Functor.rightUnitor _)
  isSpanningBase i j h :=
    have := isEquivalence_eval (B := B) hS a ha i j h
    isSpanningBase_of_essSurj

/-- The span at a single point is complete. -/
theorem isComplete_single (a : Fin m) (ha : S a = true)
    (hS : ∀ s, S s = true → ∀ t, S t = true → s = t) (hB : (B a).IsMoritaDiagram) :
    (single a ha hS hB).IsComplete where
  isMultilinear i j h s ι h₁ _ := by
    obtain rfl : s = ⟨a, ha⟩ := Subtype.ext (hS s.1 s.2 a ha)
    have hid : IsCocontinuousLinear k (𝟭 ((B a).Cell i j h)) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    exact hid.of_iso h₁.some.symm
  isMultilinearBase i j h A _ _ _ _ F hF := by
    have := isEquivalence_eval (B := B) hS a ha i j h
    let R := Pi.eval (fun s : { s : Fin m // S s = true } ↦ (B s.1).Cell i j h) ⟨a, ha⟩
    refine ⟨R.inv ⋙ F, hF ⟨a, ha⟩ R.inv ⟨R.asEquivalence.counitIso⟩
      fun t ht ↦ absurd (Subtype.ext (hS t.1 t.2 a ha)) ht, ⟨?_⟩⟩
    exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight R.asEquivalence.unitIso.symm F ≪≫ F.leftUnitor

section Product

variable (X : CollageSpan B T) (Y : CollageSpan B U) (d : IsColourSum T U W) {C : Collage k P}
  (Φ : CollageProduct X.collage Y.collage C) (hC : C.IsMoritaDiagram)
  (hΦ : ∀ i j h, IsBase k (Φ.pairs i j h))
  (hD : ∀ i j h, IsDeligneKellyProduct k (Φ.functor i j h))

/-- The pure cells of a product of spans. -/
def prodPure (i j : P) (h : i ≤ j) : TupleCell B W i j h ⥤ C.Cell i j h where
  obj x := Φ.obj h ((X.pure i j h).obj ((TupleCell.left d i j h).obj x)) ((Y.pure i j h).obj
    ((TupleCell.right d i j h).obj x))
  map f := Φ.map h ((X.pure i j h).map ((TupleCell.left d i j h).map f)) ((Y.pure i j h).map
    ((TupleCell.right d i j h).map f))
  map_id x := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, CollageProduct.map_id]
  map_comp f g := by
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      ← CollageProduct.map_comp]

/-- The pure cells of a product of spans factor through the pairs. -/
def prodPureIso (i j : P) (h : i ≤ j) :
    TupleCell.split B d i j h ⋙ (X.pure i j h).prod (Y.pure i j h) ⋙ Φ.pairs i j h ≅
      prodPure X Y d Φ i j h :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

include hΦ in
theorem isTransformationBase_prodPure (i j : P) (h : i ≤ j) :
    IsBase k (prodPure X Y d Φ i j h) :=
  (((X.isTransformationBase i j h).prod (Y.isTransformationBase i j h)
    ⟨Φ.cocontinuous_left i j h, Φ.cocontinuous_right i j h⟩ (hΦ i j h)).equivalence_comp
      (TupleCell.split B d i j h)).of_iso
    (prodPureIso X Y d Φ i j h)

include hD in
theorem isSpanningBase_prodPure (i j : P) (h : i ≤ j) :
    IsSpanningBase k (prodPure X Y d Φ i j h) := fun A _ _ _ G hG Z W f g e ↦ by
  refine (isSpanningBase_uncurry (hD i j h)).hom_ext hG fun z a ↦ ?_
  let T := Φ.functor i j h ⋙ (Functor.whiskeringRight _ _ A).obj G
  refine (X.isSpanningBase i j h).hom_ext₂ (Y.isSpanningBase i j h) (T := T)
    (fun c ↦ (Φ.cocontinuous_left i j h c).comp hG)
    (fun c ↦ (Φ.cocontinuous_right i j h c).comp hG) fun x u y v ↦ ?_
  let R := TupleCell.split B d i j h
  let r := R.objObjPreimageIso (x, y)
  let i₀ : (prodPure X Y d Φ i j h).obj (R.objPreimage (x, y)) ≅
      Φ.obj h ((X.pure i j h).obj x) ((Y.pure i j h).obj y) :=
    Φ.mapIso h ((X.pure i j h).mapIso ((CategoryTheory.Prod.fst _ _).mapIso r))
      ((Y.pure i j h).mapIso ((CategoryTheory.Prod.snd _ _).mapIso r))
  have hw := e _ (i₀.hom ≫ Φ.map h u v ≫ a)
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    Category.assoc] at hw
  have hw' := (cancel_epi (G.map i₀.hom)).1 hw
  simp only [T, Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map,
    Functor.whiskeringRight_obj_map, Functor.whiskerRight_app] at hw' ⊢
  rw [CollageProduct.map, bimap, Functor.map_comp, Category.assoc, Category.assoc] at hw'
  exact hw'

/-- The span at the whole of a splitting given by a product of collages. -/
def prod : CollageSpan B W where
  collage := C
  isMoritaDiagram := hC
  pure := prodPure X Y d Φ
  μ {i j l} h h' x y := Φ.interchange h h' _ _ _ _ ≪≫
    Φ.mapIso (h.trans h') (X.μ h h' ((TupleCell.left d i j h).obj x)
      ((TupleCell.left d j l h').obj y))
      (Y.μ h h' ((TupleCell.right d i j h).obj x) ((TupleCell.right d j l h').obj y))
  μ_naturality {i j l} h h' {x x'} f {y y'} g := by
    have e₁ := X.μ_naturality h h' ((TupleCell.left d i j h).map f)
      ((TupleCell.left d j l h').map g)
    have e₂ := Y.μ_naturality h h' ((TupleCell.right d i j h).map f)
      ((TupleCell.right d j l h').map g)
    have n := Φ.interchange_naturality h h' ((X.pure i j h).map ((TupleCell.left d i j h).map f))
      ((Y.pure i j h).map ((TupleCell.right d i j h).map f)) ((X.pure j l h').map
        ((TupleCell.left d j l h').map g))
      ((Y.pure j l h').map ((TupleCell.right d j l h').map g))
    change C.mulHom h h' (Φ.map h _ _) (Φ.map h' _ _) ≫ (Φ.interchange h h' _ _ _ _).hom ≫
        Φ.map (h.trans h') (X.μ h h' _ _).hom (Y.μ h h' _ _).hom =
      ((Φ.interchange h h' _ _ _ _).hom ≫
        Φ.map (h.trans h') (X.μ h h' _ _).hom (Y.μ h h' _ _).hom) ≫
        Φ.map (h.trans h') ((X.pure i l (h.trans h')).map (TupleCell.mulHom h h' _ _))
          ((Y.pure i l (h.trans h')).map (TupleCell.mulHom h h' _ _))
    rw [reassoc_of% n, Φ.map_comp, Category.assoc, Φ.map_comp]
    rw [e₁, e₂]
    rfl
  ε i := Φ.unitIso i ≪≫ Φ.mapIso le_rfl (X.ε i) (Y.ε i)
  μ_assoc {i j l p} h h' h'' x y z := by
    have e₁ := X.μ_assoc h h' h'' ((TupleCell.left d i j h).obj x)
      ((TupleCell.left d j l h').obj y) ((TupleCell.left d l p h'').obj z)
    have e₂ := Y.μ_assoc h h' h'' ((TupleCell.right d i j h).obj x)
      ((TupleCell.right d j l h').obj y) ((TupleCell.right d l p h'').obj z)
    change C.mulHom (h.trans h') h'' ((Φ.interchange h h' _ _ _ _).hom ≫
          Φ.map (h.trans h') (X.μ h h' _ _).hom (Y.μ h h' _ _).hom) (𝟙 (Φ.obj h'' _ _)) ≫
        ((Φ.interchange (h.trans h') h'' _ _ _ _).hom ≫
          Φ.map ((h.trans h').trans h'')
            (X.μ (h.trans h') h'' (TupleCell.mul h h' _ _) _).hom
            (Y.μ (h.trans h') h'' (TupleCell.mul h h' _ _) _).hom) ≫
          Φ.map ((h.trans h').trans h'')
            ((X.pure i p _).map (TupleCell.assoc h h' h'' _ _ _).hom)
            ((Y.pure i p _).map (TupleCell.assoc h h' h'' _ _ _).hom) =
      (C.assoc h h' h'' _ _ _).hom ≫
        C.mulHom h (h'.trans h'') (𝟙 (Φ.obj h _ _)) ((Φ.interchange h' h'' _ _ _ _).hom ≫
          Φ.map (h'.trans h'') (X.μ h' h'' _ _).hom (Y.μ h' h'' _ _).hom) ≫
          (Φ.interchange h (h'.trans h'') _ _ _ _).hom ≫
            Φ.map (h.trans (h'.trans h'')) (X.μ h (h'.trans h'') _ (TupleCell.mul h' h'' _ _)).hom
              (Y.μ h (h'.trans h'') _ (TupleCell.mul h' h'' _ _)).hom
    rw [← Category.comp_id (𝟙 (Φ.obj h'' _ _)), ← Collage.mulHom_comp,
      ← Category.comp_id (𝟙 (Φ.obj h _ _)), ← Collage.mulHom_comp]
    simp only [Category.assoc]
    have n₁ := Φ.interchange_naturality (h.trans h') h''
      (X.μ h h' ((TupleCell.left d i j h).obj x) ((TupleCell.left d j l h').obj y)).hom
      (Y.μ h h' ((TupleCell.right d i j h).obj x) ((TupleCell.right d j l h').obj y)).hom
      (𝟙 ((X.pure l p h'').obj ((TupleCell.left d l p h'').obj z))) (𝟙 ((Y.pure l p h'').obj
        ((TupleCell.right d l p h'').obj z)))
    have n₂ := Φ.interchange_naturality h (h'.trans h'')
      (𝟙 ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))) (𝟙 ((Y.pure i j h).obj
        ((TupleCell.right d i j h).obj x)))
      (X.μ h' h'' ((TupleCell.left d j l h').obj y) ((TupleCell.left d l p h'').obj z)).hom
      (Y.μ h' h'' ((TupleCell.right d j l h').obj y) ((TupleCell.right d l p h'').obj z)).hom
    rw [bimap_id] at n₁ n₂
    have e := Φ.interchange_assoc h h' h'' ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))
      ((Y.pure i j h).obj ((TupleCell.right d i j h).obj x)) ((X.pure j l h').obj
        ((TupleCell.left d j l h').obj y))
      ((Y.pure j l h').obj ((TupleCell.right d j l h').obj y)) ((X.pure l p h'').obj
        ((TupleCell.left d l p h'').obj z))
      ((Y.pure l p h'').obj ((TupleCell.right d l p h'').obj z))
    rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left] at e
    rw [reassoc_of% n₁, Φ.map_comp, Φ.map_comp, reassoc_of% n₂]
    rw [e₁, e₂, ← Φ.map_comp, ← Φ.map_comp, reassoc_of% e, Φ.map_comp]
  μ_lu {i j} h x := by
    have e₁ := X.μ_lu h ((TupleCell.left d i j h).obj x)
    have e₂ := Y.μ_lu h ((TupleCell.right d i j h).obj x)
    change C.mulHom le_rfl h ((Φ.unitIso i).hom ≫ Φ.map le_rfl (X.ε i).hom (Y.ε i).hom)
          (𝟙 (Φ.obj h _ _)) ≫
        ((Φ.interchange le_rfl h _ _ _ _).hom ≫
          Φ.map h (X.μ le_rfl h (TupleCell.unit B T i) _).hom
            (Y.μ le_rfl h (TupleCell.unit B U i) _).hom) ≫
          Φ.map h ((X.pure i j h).map (TupleCell.lu h _).hom)
            ((Y.pure i j h).map (TupleCell.lu h _).hom) =
      (C.lu h (Φ.obj h _ _)).hom
    rw [← Category.comp_id (𝟙 (Φ.obj h _ _)), ← Collage.mulHom_comp]
    have n := Φ.interchange_naturality le_rfl h (X.ε i).hom (Y.ε i).hom
      (𝟙 ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))) (𝟙 ((Y.pure i j h).obj
        ((TupleCell.right d i j h).obj x)))
    rw [bimap_id] at n
    have e := Φ.interchange_lu h ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))
      ((Y.pure i j h).obj ((TupleCell.right d i j h).obj x))
    rw [← Collage.mulHom_id_right] at e
    simp only [Category.assoc]
    rw [reassoc_of% n, Φ.map_comp, Φ.map_comp, e₁, e₂]
    exact e
  μ_ru {i j} h x := by
    have e₁ := X.μ_ru h ((TupleCell.left d i j h).obj x)
    have e₂ := Y.μ_ru h ((TupleCell.right d i j h).obj x)
    change C.mulHom h le_rfl (𝟙 (Φ.obj h _ _))
          ((Φ.unitIso j).hom ≫ Φ.map le_rfl (X.ε j).hom (Y.ε j).hom) ≫
        ((Φ.interchange h le_rfl _ _ _ _).hom ≫
          Φ.map h (X.μ h le_rfl _ (TupleCell.unit B T j)).hom
            (Y.μ h le_rfl _ (TupleCell.unit B U j)).hom) ≫
          Φ.map h ((X.pure i j h).map (TupleCell.ru h _).hom)
            ((Y.pure i j h).map (TupleCell.ru h _).hom) =
      (C.ru h (Φ.obj h _ _)).hom
    rw [← Category.comp_id (𝟙 (Φ.obj h _ _)), ← Collage.mulHom_comp]
    have n := Φ.interchange_naturality h le_rfl
      (𝟙 ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))) (𝟙 ((Y.pure i j h).obj
        ((TupleCell.right d i j h).obj x)))
      (X.ε j).hom (Y.ε j).hom
    rw [bimap_id] at n
    have e := Φ.interchange_ru h ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))
      ((Y.pure i j h).obj ((TupleCell.right d i j h).obj x))
    rw [← Collage.mulHom_id_left] at e
    simp only [Category.assoc]
    rw [reassoc_of% n, Φ.map_comp, Φ.map_comp, e₁, e₂]
    exact e
  isTransformationBase := isTransformationBase_prodPure X Y d Φ hΦ
  isSpanningBase := isSpanningBase_prodPure X Y d Φ hD

variable {X Y}

/-- A product of complete spans is complete. -/
theorem isComplete_prod (hX : X.IsComplete) (hY : Y.IsComplete) :
    (prod X Y d Φ hC hΦ hD).IsComplete where
  isMultilinear i j h := (TupleCell.IsMultilinear.prod (hX.isMultilinear i j h)
    (hY.isMultilinear i j h) (Φ.cocontinuous_left i j h) (Φ.cocontinuous_right i j h)
      d).of_iso (prodPureIso _ _ d Φ i j h)
  isMultilinearBase i j h A _ _ _ _ F hF := by
    let R := TupleCell.split B d i j h
    let F' := Functor.curry.obj (R.inv ⋙ F)
    obtain ⟨T, hT, hT', e, he₁, he₂⟩ := (X.isTransformationBase i j h).exists_bifunctor
      (Y.isTransformationBase i j h) F'
      (fun x ↦ hY.isMultilinearBase i j h A _ (hF.curry_obj d x))
      (fun y ↦ hX.isMultilinearBase i j h A _ (hF.curry_flip_obj d y))
    obtain ⟨G, hG, ⟨g⟩⟩ := (hD i j h).exists_functor T ⟨hT, hT'⟩
    refine ⟨G, hG, ⟨?_⟩⟩
    let i₁ : (X.pure i j h).prod (Y.pure i j h) ⋙ Φ.pairs i j h ⋙ G ≅ R.inv ⋙ F :=
      NatIso.ofComponents
        (fun z ↦ (g.app ((X.pure i j h).obj z.1)).app ((Y.pure i j h).obj z.2) ≪≫ e z.1 z.2)
        fun {z z'} f ↦ by
          have a₁ : G.map (((Φ.functor i j h).map ((X.pure i j h).map f.1)).app _) ≫
              (g.hom.app _).app ((Y.pure i j h).obj z.2) =
            (g.hom.app _).app _ ≫ (T.map ((X.pure i j h).map f.1)).app _ :=
            congr_app (g.hom.naturality _) _
          have a₂ : G.map (((Φ.functor i j h).obj _).map ((Y.pure i j h).map f.2)) ≫
              (g.hom.app ((X.pure i j h).obj z'.1)).app ((Y.pure i j h).obj z'.2) =
            (g.hom.app _).app _ ≫ (T.obj _).map ((Y.pure i j h).map f.2) :=
            (g.hom.app _).naturality _
          have b : (F'.map f.1).app z.2 ≫ (F'.obj z'.1).map f.2 = (R.inv ⋙ F).map f := by
            simp only [F', Functor.curry_obj_map_app, Functor.curry_obj_obj_map]
            rw [← Functor.map_comp]
            exact congrArg _ (Prod.ext (Category.comp_id f.1) (Category.id_comp f.2))
          change G.map (_ ≫ _) ≫ (_ ≫ (e z'.1 z'.2).hom) = (_ ≫ (e z.1 z.2).hom) ≫ _
          rw [Functor.map_comp, Category.assoc, ← b]
          erw [reassoc_of% a₂]
          rw [he₂]
          erw [reassoc_of% a₁]
          rw [reassoc_of% (he₁ f.1 z.2)]
          simp
    exact Functor.isoWhiskerRight (prodPureIso _ _ d Φ i j h).symm G ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft R i₁ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight R.asEquivalence.unitIso.symm F ≪≫ F.leftUnitor

end Product

/-- Every colour with a point has a complete span, the collage there if it has only one. -/
theorem exists_isComplete (hB : ∀ a, (B a).IsMoritaDiagram) (S : Fin m → Bool)
    (hne : ¬ IsColourEmpty S) :
    ∃ X : CollageSpan B S, X.IsComplete ∧
      ∀ a, S a = true → (∀ s, S s = true → s = a) → X.collage = B a := by
  suffices ∀ (n : ℕ) (S : Fin m → Bool), (Finset.univ.filter fun s ↦ S s = true).card = n →
      ¬ IsColourEmpty S → ∃ X : CollageSpan B S, X.IsComplete ∧
        ∀ a, S a = true → (∀ s, S s = true → s = a) → X.collage = B a from this _ S rfl hne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hne
    obtain ⟨a, ha⟩ : ∃ a, S a = true := by
      by_contra h
      exact hne fun s ↦ Bool.eq_false_iff.2 fun hs ↦ h ⟨s, hs⟩
    by_cases hone : ∀ s, S s = true → s = a
    · have hS : ∀ s, S s = true → ∀ t, S t = true → s = t := fun s hs t ht ↦
        (hone s hs).trans (hone t ht).symm
      refine ⟨single a ha hS (hB a), isComplete_single a ha hS (hB a), fun b hb _ ↦ ?_⟩
      obtain rfl := hone b hb
      rfl
    · have hs : IsSingleColour fun (b : Fin m) x ↦ decide (x = b) := fun b x ↦ by simp
      obtain ⟨S', d, hS'⟩ := hs.exists_rest ha
      have hlt : ∀ {T : Fin m → Bool}, (∀ s, T s = true → S s = true) →
          (∃ s, S s = true ∧ T s = false) →
            (Finset.univ.filter fun s ↦ T s = true).card < n := fun {T} hle ⟨s, h₁, h₂⟩ ↦ hn ▸
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hle x hx).2 ⟨s, by simp [h₁], by simp [h₂]⟩)
      simp only [not_forall] at hone
      obtain ⟨b, hb, hba⟩ := hone
      obtain ⟨X, hX, -⟩ := ih _ (hlt (fun _ ↦ d.apply_left) ⟨b, hb, by simp [hba]⟩) _ rfl
        (hs.not_isColourEmpty a)
      have hb' : S' b = true := (d.apply_or hb).resolve_left (by simp [hba])
      obtain ⟨Y, hY, -⟩ := ih _ (hlt (fun _ ↦ d.apply_right) ⟨a, ha, hS'⟩) _ rfl
        fun e ↦ Bool.noConfusion ((e b).symm.trans hb')
      obtain ⟨C, Φ, hC, hD, hΦ⟩ := exists_collageProduct X.isMoritaDiagram Y.isMoritaDiagram
      exact ⟨prod X Y d Φ hC hΦ hD, isComplete_prod d Φ hC hΦ hD hX hY,
        fun c _ hc ↦ absurd ((hc b hb).trans (hc a ha).symm) hba⟩

end CollageSpan

end BraidedDualizability.TensModel

end
