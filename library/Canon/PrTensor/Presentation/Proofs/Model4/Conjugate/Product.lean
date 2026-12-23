import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model.BalancedTransport
import Canon.PrTensor.Presentation.Proofs.Model.CollageConjugate
import Canon.PrTensor.Presentation.Proofs.Model.CollageInverse

/-!
# Products and points of collages pulled back along equivalences

Given morphisms of collages `F : A ⟶ A'`, `G : B ⟶ B'`, `H : C ⟶ C'`, the last one of
equivalences, and a product of the targets, every family of bifunctors of the sources which the
morphisms carry to this product up to a natural comparison is a product of collages in exactly
one way that makes the comparison a product of the three morphisms. Points of collages pull back
in the same way.

## Main definitions

* `BraidedDualizability.BrTensModel.ProductTarget`: prescribed bifunctors with comparisons.
* `BraidedDualizability.BrTensModel.ProductTarget.product`: their product of collages, with
  `BraidedDualizability.BrTensModel.ProductTarget.toHom` the product of the three morphisms.
* `BraidedDualizability.BrTensModel.PointTarget`: prescribed cells, with
  `BraidedDualizability.BrTensModel.PointTarget.point` their point.

## Main results

* `BraidedDualizability.BrTensModel.ProductTarget.product_ofHom`,
  `BraidedDualizability.BrTensModel.PointTarget.point_mk`: they are unique.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel

open Canon TensModel

universe u

variable {k : Type u} [Field k] {P P' : Type} [Preorder P] [Preorder P']
  {A B C A' B' C' : Collage k P}

/-- Bifunctors on the cells of the sources of three morphisms of collages, compared with a
product of the targets. -/
structure ProductTarget (Φ : CollageProduct A' B' C') (F : CollageHom A A')
    (G : CollageHom B B') (H : CollageHom C C') where
  /-- The bifunctor on cells. -/
  functor : ∀ (i j : P) (h : i ≤ j), A.Cell i j h ⥤ B.Cell i j h ⥤ C.Cell i j h
  /-- The comparison with the given product. -/
  ν : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
    Φ.obj h ((F.app i j h).obj X) ((G.app i j h).obj Y) ≅
      (H.app i j h).obj (((functor i j h).obj X).obj Y)
  /-- The comparison is natural. -/
  ν_naturality : ∀ {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y'),
    Φ.map h ((F.app i j h).map f) ((G.app i j h).map g) ≫ (ν h X' Y').hom =
      (ν h X Y).hom ≫ (H.app i j h).map (bimap (functor i j h) f g)

/-- Products of collages are equal if their bifunctors, exchanges and units are. -/
theorem collageProduct_ext {Φ Ψ : CollageProduct A B C} (e : Φ.functor = Ψ.functor)
    (hι : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Y : B.Cell i j h)
      (X' : A.Cell j l h') (Y' : B.Cell j l h'),
      HEq (Φ.interchange h h' X Y X' Y') (Ψ.interchange h h' X Y X' Y'))
    (hu : ∀ i, HEq (Φ.unitIso i) (Ψ.unitIso i)) : Φ = Ψ := by
  obtain ⟨f, _, _, ι, υ, _, _, _, _⟩ := Φ
  obtain ⟨f', _, _, ι', υ', _, _, _, _⟩ := Ψ
  cases e
  have e₁ : @ι = @ι' := by
    funext i j l h h' X Y X' Y'
    exact eq_of_heq (hι h h' X Y X' Y')
  have e₂ : υ = υ' := funext fun i ↦ eq_of_heq (hu i)
  cases e₁
  cases e₂
  rfl

/-- Points of collages are equal if their cells, composites and units are. -/
theorem collagePoint_ext {e e' : CollagePoint B} (h : e.cell = e'.cell)
    (hc : ∀ {i j l : P} (g : i ≤ j) (g' : j ≤ l), HEq (e.compIso g g') (e'.compIso g g'))
    (hu : ∀ i, HEq (e.unitIso i) (e'.unitIso i)) : e = e' := by
  obtain ⟨f, c, υ, _, _, _⟩ := e
  obtain ⟨f', c', υ', _, _, _⟩ := e'
  cases h
  have e₁ : @c = @c' := by
    funext i j l g g'
    exact eq_of_heq (hc g g')
  have e₂ : υ = υ' := funext fun i ↦ eq_of_heq (hu i)
  cases e₁
  cases e₂
  rfl

namespace ProductTarget

variable {Φ : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'}
  {H : CollageHom C C'}

/-- The bifunctors and comparisons of a product of three morphisms. -/
def ofHom {Ψ : CollageProduct A B C} (K : CollageProductHom Ψ Φ F G H) :
    ProductTarget Φ F G H where
  functor := Ψ.functor
  ν := K.iso
  ν_naturality := K.iso_naturality

/-- Restriction along a monotone map of points. -/
def restrict (T : ProductTarget Φ F G H) (f : P' →o P) :
    ProductTarget (Φ.restrict f) (F.restrict f) (G.restrict f) (H.restrict f) where
  functor i j h := T.functor (f i) (f j) (f.monotone h)
  ν h := T.ν (f.monotone h)
  ν_naturality h := T.ν_naturality (f.monotone h)

variable (T : ProductTarget Φ F G H)

/-- The prescribed product of two cells. -/
abbrev obj {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) : C.Cell i j h :=
  ((T.functor i j h).obj X).obj Y

/-- The prescribed product of two morphisms of cells. -/
abbrev map {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X') {Y Y' : B.Cell i j h}
    (g : Y ⟶ Y') : T.obj h X Y ⟶ T.obj h X' Y' :=
  bimap (T.functor i j h) f g

/-- The prescribed bifunctors preserve identities. -/
theorem map_id {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    T.map h (𝟙 X) (𝟙 Y) = 𝟙 (T.obj h X Y) :=
  bimap_id _ X Y

variable [∀ i j h, (H.app i j h).IsEquivalence]

/-- The prescribed bifunctors are cocontinuous linear in the second variable. -/
theorem cocontinuous_left (i j : P) (h : i ≤ j) (X : A.Cell i j h) :
    IsCocontinuousLinear k ((T.functor i j h).obj X) := by
  let e : (T.functor i j h).obj X ⋙ H.app i j h ≅
      G.app i j h ⋙ (Φ.functor i j h).obj ((F.app i j h).obj X) :=
    NatIso.ofComponents (fun Y ↦ (T.ν h X Y).symm) fun {Y Y'} g ↦ by
      have := T.ν_naturality h (𝟙 X) g
      simp only [CollageProduct.map, bimap, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp] at this
      rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact this.symm
  exact (((G.cocontinuous i j h).comp (Φ.cocontinuous_left i j h _)).of_iso e.symm |>.comp
    (H.cocontinuous i j h).inv).of_iso (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (H.app i j h).asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)

/-- The prescribed bifunctors are cocontinuous linear in the first variable. -/
theorem cocontinuous_right (i j : P) (h : i ≤ j) (Y : B.Cell i j h) :
    IsCocontinuousLinear k ((T.functor i j h).flip.obj Y) := by
  let e : (T.functor i j h).flip.obj Y ⋙ H.app i j h ≅
      F.app i j h ⋙ (Φ.functor i j h).flip.obj ((G.app i j h).obj Y) :=
    NatIso.ofComponents (fun X ↦ (T.ν h X Y).symm) fun {X X'} f ↦ by
      have := T.ν_naturality h f (𝟙 Y)
      simp only [CollageProduct.map, bimap, CategoryTheory.Functor.map_id, Category.comp_id]
        at this
      rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact this.symm
  exact (((F.cocontinuous i j h).comp (Φ.cocontinuous_right i j h _)).of_iso e.symm |>.comp
    (H.cocontinuous i j h).inv).of_iso (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (H.app i j h).asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _)

/-- The exchange of the prescribed products with composition. -/
def interchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Y : B.Cell i j h)
    (X' : A.Cell j l h') (Y' : B.Cell j l h') :
    C.mul h h' (T.obj h X Y) (T.obj h' X' Y') ≅
      T.obj (h.trans h') (A.mul h h' X X') (B.mul h h' Y Y') :=
  (H.app i l (h.trans h')).preimageIso ((H.μ h h' _ _).symm ≪≫
    C'.mulIso h h' (T.ν h X Y).symm (T.ν h' X' Y').symm ≪≫ Φ.interchange h h' _ _ _ _ ≪≫
      Φ.mapIso (h.trans h') (F.μ h h' X X') (G.μ h h' Y Y') ≪≫ T.ν (h.trans h') _ _)

/-- The exchange makes the comparison commute with composition. -/
theorem ν_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Y : B.Cell i j h)
    (X' : A.Cell j l h') (Y' : B.Cell j l h') :
    (Φ.interchange h h' _ _ _ _).hom ≫
        Φ.map (h.trans h') (F.μ h h' X X').hom (G.μ h h' Y Y').hom ≫
          (T.ν (h.trans h') _ _).hom =
      C'.mulHom h h' (T.ν h X Y).hom (T.ν h' X' Y').hom ≫ (H.μ h h' _ _).hom ≫
        (H.app i l (h.trans h')).map (T.interchange h h' X Y X' Y').hom := by
  simp only [interchange, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Iso.symm_hom, Collage.mulIso_hom, CollageProduct.mapIso_hom, Iso.hom_inv_id_assoc,
    Collage.mulHom_comp_assoc, Iso.hom_inv_id, Collage.mulHom_id, Category.id_comp]

/-- The exchange is natural. -/
theorem interchange_naturality {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X₁ X₂ : A.Cell i j h} (f : X₁ ⟶ X₂) {Y₁ Y₂ : B.Cell i j h} (g : Y₁ ⟶ Y₂)
    {X₁' X₂' : A.Cell j l h'} (f' : X₁' ⟶ X₂') {Y₁' Y₂' : B.Cell j l h'} (g' : Y₁' ⟶ Y₂') :
    C.mulHom h h' (T.map h f g) (T.map h' f' g') ≫ (T.interchange h h' X₂ Y₂ X₂' Y₂').hom =
      (T.interchange h h' X₁ Y₁ X₁' Y₁').hom ≫
        T.map (h.trans h') (A.mulHom h h' f f') (B.mulHom h h' g g') := by
  apply (H.app i l (h.trans h')).map_injective
  rw [← cancel_epi (H.μ h h' _ _).hom,
    ← cancel_epi (C'.mulHom h h' (T.ν h X₁ Y₁).hom (T.ν h' X₁' Y₁').hom)]
  simp only [Functor.map_comp]
  rw [← reassoc_of% (H.μ_naturality h h' (T.map h f g) (T.map h' f' g')),
    ← reassoc_of% (T.ν_comp h h' X₁ Y₁ X₁' Y₁'), Collage.mulHom_comp_assoc,
    ← T.ν_naturality h f g, ← T.ν_naturality h' f' g', ← Collage.mulHom_comp_assoc, ← T.ν_comp]
  erw [reassoc_of% (Φ.interchange_naturality h h' ((F.app i j h).map f) ((G.app i j h).map g)
    ((F.app j l h').map f') ((G.app j l h').map g'))]
  rw [CollageProduct.map_comp_assoc, F.μ_naturality, G.μ_naturality,
    ← CollageProduct.map_comp_assoc, T.ν_naturality]

/-- The product of units. -/
def unitIso (i : P) : C.unit i ≅ T.obj le_rfl (A.unit i) (B.unit i) :=
  (H.app i i le_rfl).preimageIso ((H.ε i).symm ≪≫ Φ.unitIso i ≪≫
    Φ.mapIso le_rfl (F.ε i) (G.ε i) ≪≫ T.ν le_rfl _ _)

/-- The product of units makes the comparison respect units. -/
theorem ν_unit (i : P) :
    (Φ.unitIso i).hom ≫ Φ.map le_rfl (F.ε i).hom (G.ε i).hom ≫ (T.ν le_rfl _ _).hom =
      (H.ε i).hom ≫ (H.app i i le_rfl).map (T.unitIso i).hom := by
  simp only [unitIso, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Iso.symm_hom, CollageProduct.mapIso_hom, Iso.hom_inv_id_assoc]

/-- The exchange respects associators. -/
theorem interchange_assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h')
    (X'' : A.Cell l p h'') (Y'' : B.Cell l p h'') :
    C.mulRight (h.trans h') h'' (T.interchange h h' X Y X' Y').hom (T.obj h'' X'' Y'') ≫
        (T.interchange (h.trans h') h'' (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'').hom ≫
          T.map ((h.trans h').trans h'') (A.assoc h h' h'' X X' X'').hom
            (B.assoc h h' h'' Y Y' Y'').hom =
      (C.assoc h h' h'' _ _ _).hom ≫
        C.mulLeft h (h'.trans h'') (T.obj h X Y) (T.interchange h' h'' X' Y' X'' Y'').hom ≫
          (T.interchange h (h'.trans h'') X Y (A.mul h' h'' X' X'')
            (B.mul h' h'' Y' Y'')).hom := by
  apply (H.app i p _).map_injective
  rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left,
    ← cancel_epi (H.μ (h.trans h') h'' _ _).hom,
    ← cancel_epi (C'.mulHom (h.trans h') h'' (H.μ h h' _ _).hom (𝟙 _)),
    ← cancel_epi (C'.mulHom (h.trans h') h''
      (C'.mulHom h h' (T.ν h X Y).hom (T.ν h' X' Y').hom) (T.ν h'' X'' Y'').hom)]
  simp only [Functor.map_comp]
  have L : C'.mulHom (h.trans h') h''
      (C'.mulHom h h' (T.ν h X Y).hom (T.ν h' X' Y').hom) (T.ν h'' X'' Y'').hom ≫
      C'.mulHom (h.trans h') h'' (H.μ h h' _ _).hom (𝟙 _) ≫
        C'.mulHom (h.trans h') h'' ((H.app i l _).map (T.interchange h h' X Y X' Y').hom)
          ((H.app l p h'').map (𝟙 _)) =
      C'.mulHom (h.trans h') h'' (Φ.interchange h h' _ _ _ _).hom (𝟙 _) ≫
        C'.mulHom (h.trans h') h''
            (Φ.map (h.trans h') (F.μ h h' X X').hom (G.μ h h' Y Y').hom)
            (Φ.map h'' (𝟙 _) (𝟙 _)) ≫
          C'.mulHom (h.trans h') h'' (T.ν _ _ _).hom (T.ν h'' X'' Y'').hom := by
    rw [Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp,
      T.ν_comp, CollageProduct.map_id, CategoryTheory.Functor.map_id]
    simp
  have R : C'.mulHom h (h'.trans h'') (T.ν h X Y).hom
      (C'.mulHom h' h'' (T.ν h' X' Y').hom (T.ν h'' X'' Y'').hom) ≫
      C'.mulHom h (h'.trans h'') (𝟙 _) (H.μ h' h'' _ _).hom ≫
        C'.mulHom h (h'.trans h'') ((H.app i j h).map (𝟙 _))
          ((H.app j p _).map (T.interchange h' h'' X' Y' X'' Y'').hom) =
      C'.mulHom h (h'.trans h'') (𝟙 _) (Φ.interchange h' h'' _ _ _ _).hom ≫
        C'.mulHom h (h'.trans h'') (Φ.map h (𝟙 _) (𝟙 _))
            (Φ.map (h'.trans h'') (F.μ h' h'' X' X'').hom (G.μ h' h'' Y' Y'').hom) ≫
          C'.mulHom h (h'.trans h'') (T.ν h X Y).hom (T.ν _ _ _).hom := by
    rw [Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp,
      T.ν_comp, CollageProduct.map_id, CategoryTheory.Functor.map_id]
    simp
  have aH := H.μ_assoc h h' h'' (T.obj h X Y) (T.obj h' X' Y') (T.obj h'' X'' Y'')
  have aF := F.μ_assoc h h' h'' X X' X''
  have aG := G.μ_assoc h h' h'' Y Y' Y''
  have eΦ := Φ.interchange_assoc h h' h'' ((F.app i j h).obj X) ((G.app i j h).obj Y)
    ((F.app j l h').obj X') ((G.app j l h').obj Y') ((F.app l p h'').obj X'')
    ((G.app l p h'').obj Y'')
  simp only [← Collage.mulHom_id_right, ← Collage.mulHom_id_left] at aH aF aG eΦ
  rw [← reassoc_of% (H.μ_naturality (h.trans h') h''
      (T.interchange h h' X Y X' Y').hom (𝟙 (T.obj h'' X'' Y''))),
    reassoc_of% L, ← reassoc_of% (T.ν_comp (h.trans h') h'' _ _ X'' Y''), ← T.ν_naturality,
    reassoc_of% aH, reassoc_of% (C'.assoc_naturality h h' h'' _ _ _),
    ← reassoc_of% (H.μ_naturality h (h'.trans h'') (𝟙 (T.obj h X Y))
      (T.interchange h' h'' X' Y' X'' Y'').hom),
    reassoc_of% R, ← T.ν_comp]
  erw [reassoc_of% (Φ.interchange_naturality (h.trans h') h'' _ _ _ _),
    reassoc_of% (Φ.interchange_naturality h (h'.trans h'') _ _ _ _)]
  simp only [CollageProduct.map_comp_assoc]
  rw [aF, aG, ← CollageProduct.map_comp_assoc]
  erw [reassoc_of% eΦ]

/-- The exchange respects left unitors. -/
theorem interchange_lu {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    C.mulRight le_rfl h (T.unitIso i).hom (T.obj h X Y) ≫
        (T.interchange le_rfl h (A.unit i) (B.unit i) X Y).hom ≫
          T.map h (A.lu h X).hom (B.lu h Y).hom =
      (C.lu h (T.obj h X Y)).hom := by
  apply (H.app i j h).map_injective
  rw [← Collage.mulHom_id_right, ← cancel_epi (H.μ le_rfl h (C.unit i) _).hom,
    ← cancel_epi (C'.mulHom le_rfl h (H.ε i).hom (𝟙 _)),
    ← cancel_epi (C'.mulHom le_rfl h (𝟙 (C'.unit i)) (T.ν h X Y).hom)]
  simp only [Functor.map_comp]
  have L : C'.mulHom le_rfl h (𝟙 (C'.unit i)) (T.ν h X Y).hom ≫
      C'.mulHom le_rfl h (H.ε i).hom (𝟙 _) ≫
        C'.mulHom le_rfl h ((H.app i i le_rfl).map (T.unitIso i).hom)
          ((H.app i j h).map (𝟙 _)) =
      C'.mulHom le_rfl h (Φ.unitIso i).hom (𝟙 _) ≫
        C'.mulHom le_rfl h (Φ.map le_rfl (F.ε i).hom (G.ε i).hom) (Φ.map h (𝟙 _) (𝟙 _)) ≫
          C'.mulHom le_rfl h (T.ν _ _ _).hom (T.ν h X Y).hom := by
    rw [Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp,
      T.ν_unit, CollageProduct.map_id, CategoryTheory.Functor.map_id]
    simp
  have aH := H.μ_lu h (T.obj h X Y)
  have aF := F.μ_lu h X
  have aG := G.μ_lu h Y
  have eΦ := Φ.interchange_lu h ((F.app i j h).obj X) ((G.app i j h).obj Y)
  simp only [← Collage.mulHom_id_right] at aH aF aG eΦ
  rw [← reassoc_of% (H.μ_naturality le_rfl h (T.unitIso i).hom (𝟙 (T.obj h X Y))),
    reassoc_of% L, ← reassoc_of% (T.ν_comp le_rfl h _ _ X Y), ← T.ν_naturality, aH,
    Collage.mulHom_id_left, C'.lu_naturality]
  erw [reassoc_of% (Φ.interchange_naturality le_rfl h _ _ _ _)]
  simp only [CollageProduct.map_comp_assoc]
  rw [aF, aG]
  erw [reassoc_of% eΦ]

/-- The exchange respects right unitors. -/
theorem interchange_ru {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    C.mulLeft h le_rfl (T.obj h X Y) (T.unitIso j).hom ≫
        (T.interchange h le_rfl X Y (A.unit j) (B.unit j)).hom ≫
          T.map h (A.ru h X).hom (B.ru h Y).hom =
      (C.ru h (T.obj h X Y)).hom := by
  apply (H.app i j h).map_injective
  rw [← Collage.mulHom_id_left, ← cancel_epi (H.μ h le_rfl _ (C.unit j)).hom,
    ← cancel_epi (C'.mulHom h le_rfl (𝟙 _) (H.ε j).hom),
    ← cancel_epi (C'.mulHom h le_rfl (T.ν h X Y).hom (𝟙 (C'.unit j)))]
  simp only [Functor.map_comp]
  have L : C'.mulHom h le_rfl (T.ν h X Y).hom (𝟙 (C'.unit j)) ≫
      C'.mulHom h le_rfl (𝟙 _) (H.ε j).hom ≫
        C'.mulHom h le_rfl ((H.app i j h).map (𝟙 _))
          ((H.app j j le_rfl).map (T.unitIso j).hom) =
      C'.mulHom h le_rfl (𝟙 _) (Φ.unitIso j).hom ≫
        C'.mulHom h le_rfl (Φ.map h (𝟙 _) (𝟙 _)) (Φ.map le_rfl (F.ε j).hom (G.ε j).hom) ≫
          C'.mulHom h le_rfl (T.ν h X Y).hom (T.ν _ _ _).hom := by
    rw [Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp,
      T.ν_unit, CollageProduct.map_id, CategoryTheory.Functor.map_id]
    simp
  have aH := H.μ_ru h (T.obj h X Y)
  have aF := F.μ_ru h X
  have aG := G.μ_ru h Y
  have eΦ := Φ.interchange_ru h ((F.app i j h).obj X) ((G.app i j h).obj Y)
  simp only [← Collage.mulHom_id_left] at aH aF aG eΦ
  rw [← reassoc_of% (H.μ_naturality h le_rfl (𝟙 (T.obj h X Y)) (T.unitIso j).hom),
    reassoc_of% L, ← reassoc_of% (T.ν_comp h le_rfl X Y _ _), ← T.ν_naturality, aH,
    Collage.mulHom_id_right, C'.ru_naturality]
  erw [reassoc_of% (Φ.interchange_naturality h le_rfl _ _ _ _)]
  simp only [CollageProduct.map_comp_assoc]
  rw [aF, aG]
  erw [reassoc_of% eΦ]

/-- The product of collages of prescribed bifunctors. -/
def product : CollageProduct A B C where
  functor := T.functor
  cocontinuous_left := T.cocontinuous_left
  cocontinuous_right := T.cocontinuous_right
  interchange := T.interchange
  unitIso := T.unitIso
  interchange_naturality := T.interchange_naturality
  interchange_assoc := T.interchange_assoc
  interchange_lu := T.interchange_lu
  interchange_ru := T.interchange_ru

/-- The comparison is a product of the three morphisms. -/
def toHom : CollageProductHom T.product Φ F G H where
  iso := T.ν
  iso_naturality := T.ν_naturality
  iso_comp := T.ν_comp
  iso_unit := T.ν_unit

/-- Restriction commutes with the product. -/
theorem product_restrict (f : P' →o P)
    [∀ i j h, ((H.restrict f).app i j h).IsEquivalence] :
    (T.restrict f).product = T.product.restrict f :=
  rfl

omit T in
/-- A product of the sources is the one of its bifunctors and comparisons. -/
theorem product_ofHom {Ψ : CollageProduct A B C} (K : CollageProductHom Ψ Φ F G H) :
    (ofHom K).product = Ψ := by
  refine collageProduct_ext rfl (fun {i j l} h h' X Y X' Y' ↦ heq_of_eq (Iso.ext ?_))
    fun i ↦ heq_of_eq (Iso.ext ?_)
  · exact (H.app i l (h.trans h')).map_injective ((cancel_epi (H.μ h h' _ _).hom).mp
      ((cancel_epi (C'.mulHom h h' (K.iso h X Y).hom (K.iso h' X' Y').hom)).mp
        (((ofHom K).ν_comp h h' X Y X' Y').symm.trans (K.iso_comp h h' X Y X' Y'))))
  · exact (H.app i i le_rfl).map_injective ((cancel_epi (H.ε i).hom).mp
      (((ofHom K).ν_unit i).symm.trans (K.iso_unit i)))

end ProductTarget

/-- Cells of the source of a morphism of collages carried by it to those of a point of the
target. -/
structure PointTarget (e : CollagePoint B') (H : CollageHom B B') where
  /-- The cells. -/
  cell : ∀ (i j : P) (h : i ≤ j), B.Cell i j h
  /-- The comparison with the given point. -/
  cellIso : ∀ {i j : P} (h : i ≤ j), e.cell i j h ≅ (H.app i j h).obj (cell i j h)

namespace PointTarget

variable {e : CollagePoint B'} {H : CollageHom B B'}

/-- Restriction along a monotone map of points. -/
def restrict (T : PointTarget e H) (f : P' →o P) :
    PointTarget (e.restrict f) (H.restrict f) where
  cell i j h := T.cell (f i) (f j) (f.monotone h)
  cellIso h := T.cellIso (f.monotone h)

variable (T : PointTarget e H) [∀ i j h, (H.app i j h).IsEquivalence]

/-- The composites of the prescribed cells. -/
def compIso {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    B.mul h h' (T.cell i j h) (T.cell j l h') ≅ T.cell i l (h.trans h') :=
  (H.app i l (h.trans h')).preimageIso ((H.μ h h' _ _).symm ≪≫
    B'.mulIso h h' (T.cellIso h).symm (T.cellIso h').symm ≪≫ e.compIso h h' ≪≫
      T.cellIso (h.trans h'))

/-- The comparison commutes with composites. -/
theorem cellIso_comp {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (e.compIso h h').hom ≫ (T.cellIso (h.trans h')).hom =
      B'.mulHom h h' (T.cellIso h).hom (T.cellIso h').hom ≫ (H.μ h h' _ _).hom ≫
        (H.app i l (h.trans h')).map (T.compIso h h').hom := by
  simp only [compIso, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Iso.symm_hom, Collage.mulIso_hom, Iso.hom_inv_id_assoc, Collage.mulHom_comp_assoc,
    Iso.hom_inv_id, Collage.mulHom_id, Category.id_comp]

/-- The units as prescribed cells. -/
def unitIso (i : P) : B.unit i ≅ T.cell i i le_rfl :=
  (H.app i i le_rfl).preimageIso ((H.ε i).symm ≪≫ e.unitIso i ≪≫ T.cellIso le_rfl)

/-- The comparison respects units. -/
theorem cellIso_unit (i : P) :
    (e.unitIso i).hom ≫ (T.cellIso le_rfl).hom =
      (H.ε i).hom ≫ (H.app i i le_rfl).map (T.unitIso i).hom := by
  simp only [unitIso, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Iso.symm_hom, Iso.hom_inv_id_assoc]

/-- The composites of the prescribed cells are associative. -/
theorem compIso_assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) :
    B.mulRight (h.trans h') h'' (T.compIso h h').hom (T.cell l p h'') ≫
        (T.compIso (h.trans h') h'').hom =
      (B.assoc h h' h'' _ _ _).hom ≫
        B.mulLeft h (h'.trans h'') (T.cell i j h) (T.compIso h' h'').hom ≫
          (T.compIso h (h'.trans h'')).hom := by
  apply (H.app i p _).map_injective
  rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left,
    ← cancel_epi (H.μ (h.trans h') h'' _ _).hom,
    ← cancel_epi (B'.mulHom (h.trans h') h'' (H.μ h h' _ _).hom (𝟙 _)),
    ← cancel_epi (B'.mulHom (h.trans h') h''
      (B'.mulHom h h' (T.cellIso h).hom (T.cellIso h').hom) (T.cellIso h'').hom)]
  simp only [Functor.map_comp]
  have L : B'.mulHom (h.trans h') h''
      (B'.mulHom h h' (T.cellIso h).hom (T.cellIso h').hom) (T.cellIso h'').hom ≫
      B'.mulHom (h.trans h') h'' (H.μ h h' _ _).hom (𝟙 _) ≫
        B'.mulHom (h.trans h') h'' ((H.app i l _).map (T.compIso h h').hom)
          ((H.app l p h'').map (𝟙 _)) =
      B'.mulHom (h.trans h') h'' (e.compIso h h').hom (𝟙 _) ≫
        B'.mulHom (h.trans h') h'' (T.cellIso _).hom (T.cellIso h'').hom := by
    rw [Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp,
      T.cellIso_comp, CategoryTheory.Functor.map_id]
    simp
  have R : B'.mulHom h (h'.trans h'') (T.cellIso h).hom
      (B'.mulHom h' h'' (T.cellIso h').hom (T.cellIso h'').hom) ≫
      B'.mulHom h (h'.trans h'') (𝟙 _) (H.μ h' h'' _ _).hom ≫
        B'.mulHom h (h'.trans h'') ((H.app i j h).map (𝟙 _))
          ((H.app j p _).map (T.compIso h' h'').hom) =
      B'.mulHom h (h'.trans h'') (𝟙 _) (e.compIso h' h'').hom ≫
        B'.mulHom h (h'.trans h'') (T.cellIso h).hom (T.cellIso _).hom := by
    rw [Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp,
      T.cellIso_comp, CategoryTheory.Functor.map_id]
    simp
  have aH := H.μ_assoc h h' h'' (T.cell i j h) (T.cell j l h') (T.cell l p h'')
  have eP := e.compIso_assoc h h' h''
  simp only [← Collage.mulHom_id_right, ← Collage.mulHom_id_left] at aH eP
  rw [← reassoc_of% (H.μ_naturality (h.trans h') h'' (T.compIso h h').hom
      (𝟙 (T.cell l p h''))), reassoc_of% L, ← T.cellIso_comp, reassoc_of% aH,
    reassoc_of% (B'.assoc_naturality h h' h'' _ _ _),
    ← reassoc_of% (H.μ_naturality h (h'.trans h'') (𝟙 (T.cell i j h))
      (T.compIso h' h'').hom), reassoc_of% R, ← T.cellIso_comp, reassoc_of% eP]

/-- The composites of the prescribed cells are unital on the left. -/
theorem compIso_lu {i j : P} (h : i ≤ j) :
    B.mulRight le_rfl h (T.unitIso i).hom (T.cell i j h) ≫ (T.compIso le_rfl h).hom =
      (B.lu h (T.cell i j h)).hom := by
  apply (H.app i j h).map_injective
  rw [← Collage.mulHom_id_right, ← cancel_epi (H.μ le_rfl h (B.unit i) _).hom,
    ← cancel_epi (B'.mulHom le_rfl h (H.ε i).hom (𝟙 _)),
    ← cancel_epi (B'.mulHom le_rfl h (𝟙 (B'.unit i)) (T.cellIso h).hom)]
  simp only [Functor.map_comp]
  have L : B'.mulHom le_rfl h (𝟙 (B'.unit i)) (T.cellIso h).hom ≫
      B'.mulHom le_rfl h (H.ε i).hom (𝟙 _) ≫
        B'.mulHom le_rfl h ((H.app i i le_rfl).map (T.unitIso i).hom)
          ((H.app i j h).map (𝟙 _)) =
      B'.mulHom le_rfl h (e.unitIso i).hom (𝟙 _) ≫
        B'.mulHom le_rfl h (T.cellIso _).hom (T.cellIso h).hom := by
    rw [Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp,
      T.cellIso_unit, CategoryTheory.Functor.map_id]
    simp
  have aH := H.μ_lu h (T.cell i j h)
  have eP := e.compIso_lu h
  simp only [← Collage.mulHom_id_right] at aH eP
  rw [← reassoc_of% (H.μ_naturality le_rfl h (T.unitIso i).hom (𝟙 (T.cell i j h))),
    reassoc_of% L, ← T.cellIso_comp, reassoc_of% eP, aH, Collage.mulHom_id_left,
    B'.lu_naturality]

/-- The composites of the prescribed cells are unital on the right. -/
theorem compIso_ru {i j : P} (h : i ≤ j) :
    B.mulLeft h le_rfl (T.cell i j h) (T.unitIso j).hom ≫ (T.compIso h le_rfl).hom =
      (B.ru h (T.cell i j h)).hom := by
  apply (H.app i j h).map_injective
  rw [← Collage.mulHom_id_left, ← cancel_epi (H.μ h le_rfl _ (B.unit j)).hom,
    ← cancel_epi (B'.mulHom h le_rfl (𝟙 _) (H.ε j).hom),
    ← cancel_epi (B'.mulHom h le_rfl (T.cellIso h).hom (𝟙 (B'.unit j)))]
  simp only [Functor.map_comp]
  have L : B'.mulHom h le_rfl (T.cellIso h).hom (𝟙 (B'.unit j)) ≫
      B'.mulHom h le_rfl (𝟙 _) (H.ε j).hom ≫
        B'.mulHom h le_rfl ((H.app i j h).map (𝟙 _))
          ((H.app j j le_rfl).map (T.unitIso j).hom) =
      B'.mulHom h le_rfl (𝟙 _) (e.unitIso j).hom ≫
        B'.mulHom h le_rfl (T.cellIso h).hom (T.cellIso _).hom := by
    rw [Collage.mulHom_comp, Collage.mulHom_comp, Collage.mulHom_comp,
      T.cellIso_unit, CategoryTheory.Functor.map_id]
    simp
  have aH := H.μ_ru h (T.cell i j h)
  have eP := e.compIso_ru h
  simp only [← Collage.mulHom_id_left] at aH eP
  rw [← reassoc_of% (H.μ_naturality h le_rfl (𝟙 (T.cell i j h)) (T.unitIso j).hom),
    reassoc_of% L, ← T.cellIso_comp, reassoc_of% eP, aH, Collage.mulHom_id_right,
    B'.ru_naturality]

/-- The point of prescribed cells. -/
def point : CollagePoint B where
  cell := T.cell
  compIso := T.compIso
  unitIso := T.unitIso
  compIso_assoc := T.compIso_assoc
  compIso_lu := T.compIso_lu
  compIso_ru := T.compIso_ru

/-- Restriction commutes with the point. -/
theorem point_restrict (f : P' →o P) [∀ i j h, ((H.restrict f).app i j h).IsEquivalence] :
    (T.restrict f).point = T.point.restrict f :=
  rfl

omit T in
/-- A point of the source is the one of its cells and a comparison compatible with composites and
units. -/
theorem point_mk (d : CollagePoint B)
    (o : ∀ {i j : P} (h : i ≤ j), e.cell i j h ≅ (H.app i j h).obj (d.cell i j h))
    (hc : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      (e.compIso h h').hom ≫ (o (h.trans h')).hom =
        B'.mulHom h h' (o h).hom (o h').hom ≫ (H.μ h h' _ _).hom ≫
          (H.app i l (h.trans h')).map (d.compIso h h').hom)
    (hu : ∀ i, (e.unitIso i).hom ≫ (o le_rfl).hom =
      (H.ε i).hom ≫ (H.app i i le_rfl).map (d.unitIso i).hom) :
    (PointTarget.mk (e := e) (H := H) d.cell o).point = d := by
  refine collagePoint_ext rfl (fun {i j l} h h' ↦ heq_of_eq (Iso.ext ?_))
    fun i ↦ heq_of_eq (Iso.ext ?_)
  · exact (H.app i l (h.trans h')).map_injective ((cancel_epi (H.μ h h' _ _).hom).mp
      ((cancel_epi (B'.mulHom h h' (o h).hom (o h').hom)).mp
        (((PointTarget.mk (e := e) (H := H) d.cell o).cellIso_comp h h').symm.trans (hc h h'))))
  · exact (H.app i i le_rfl).map_injective ((cancel_epi (H.ε i).hom).mp
      (((PointTarget.mk (e := e) (H := H) d.cell o).cellIso_unit i).symm.trans (hu i)))

end PointTarget

end BraidedDualizability.BrTensModel

end
