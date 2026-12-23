import Canon.PrTensor.Presentation.Proofs.Model.UnitData

/-!
# Products of collages with replaced functors

The bifunctors of a product of collages can be replaced by isomorphic ones; replacing by equal
ones changes nothing.

## Main definitions

* `BraidedDualizability.BrTensModel.CollageProductConj.conj`: the product with the given functors.
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.BrTensModel.CollageProductConj

open Canon TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}
  (Φ : CollageProduct A B C) (G : ∀ i j h, A.Cell i j h ⥤ B.Cell i j h ⥤ C.Cell i j h)
  (e : ∀ i j h, Φ.functor i j h ≅ G i j h)

/-- The comparison of a product with its replacement on a pair of cells. -/
def pairIso {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h) :
    Φ.obj h X Y ≅ ((G i j h).obj X).obj Y :=
  ((e i j h).app X).app Y

/-- The comparison with the replacement is natural in both cells. -/
@[reassoc]
theorem pairIso_naturality {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    Φ.map h f g ≫ (pairIso Φ G e h X' Y').hom =
      (pairIso Φ G e h X Y).hom ≫ bimap (G i j h) f g := by
  simp only [CollageProduct.map, bimap, Category.assoc, pairIso, Iso.app_hom]
  rw [NatTrans.naturality, ← NatTrans.comp_app_assoc, (e i j h).hom.naturality,
    NatTrans.comp_app_assoc]

/-- A composite of invertible morphisms of cells is invertible. -/
instance isIso_mulHom (C : Collage k P) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' : C.Cell i j h} (f : X ⟶ X') [IsIso f] {Y Y' : C.Cell j l h'} (g : Y ⟶ Y') [IsIso g] :
    IsIso (C.mulHom h h' f g) :=
  inferInstanceAs (IsIso (C.mulIso h h' (asIso f) (asIso g)).hom)

/-- The exchange of the replaced product. -/
def conjInterchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h) (Y : B.Cell i j h)
    (X' : A.Cell j l h') (Y' : B.Cell j l h') :
    C.mul h h' (((G i j h).obj X).obj Y) (((G j l h').obj X').obj Y') ≅
      ((G i l (h.trans h')).obj (A.mul h h' X X')).obj (B.mul h h' Y Y') :=
  (C.mulIso h h' (pairIso Φ G e h X Y) (pairIso Φ G e h' X' Y')).symm ≪≫
    Φ.interchange h h' X Y X' Y' ≪≫ pairIso Φ G e (h.trans h') _ _

/-- The replaced exchange commutes with the comparisons. -/
@[reassoc]
theorem conjInterchange_hom {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : A.Cell i j h)
    (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h') :
    C.mulHom h h' (pairIso Φ G e h X Y).hom (pairIso Φ G e h' X' Y').hom ≫
        (conjInterchange Φ G e h h' X Y X' Y').hom =
      (Φ.interchange h h' X Y X' Y').hom ≫ (pairIso Φ G e (h.trans h') _ _).hom := by
  rw [← Collage.mulIso_hom, conjInterchange]
  simp

/-- The product with the given functors. -/
def conj : CollageProduct A B C where
  functor := G
  cocontinuous_left i j h X := (Φ.cocontinuous_left i j h X).of_iso ((e i j h).app X)
  cocontinuous_right i j h Y :=
    (Φ.cocontinuous_right i j h Y).of_iso (((flipFunctor _ _ _).mapIso (e i j h)).app Y)
  interchange := conjInterchange Φ G e
  unitIso i := Φ.unitIso i ≪≫ pairIso Φ G e le_rfl (A.unit i) (B.unit i)
  interchange_naturality {i j l} h h' {X₁ X₂} f {Y₁ Y₂} g {X₁' X₂'} f' {Y₁' Y₂'} g' := by
    rw [← cancel_epi (C.mulHom h h' (pairIso Φ G e h X₁ Y₁).hom (pairIso Φ G e h' X₁' Y₁').hom),
      Collage.mulHom_comp_assoc, ← pairIso_naturality, ← pairIso_naturality,
      ← Collage.mulHom_comp_assoc, conjInterchange_hom,
      reassoc_of% (Φ.interchange_naturality h h' f g f' g'), conjInterchange_hom_assoc]
    exact congrArg (_ ≫ ·) (pairIso_naturality Φ G e (h.trans h') _ _)
  interchange_assoc {i j l p} h h' h'' X Y X' Y' X'' Y'' := by
    rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left,
      ← cancel_epi (C.mulHom (h.trans h') h''
        (C.mulHom h h' (pairIso Φ G e h X Y).hom (pairIso Φ G e h' X' Y').hom)
          (pairIso Φ G e h'' X'' Y'').hom),
      Collage.assoc_naturality_assoc, Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc,
      conjInterchange_hom, conjInterchange_hom, Category.comp_id, Category.comp_id,
      ← Category.id_comp (pairIso Φ G e h'' X'' Y'').hom, ← Collage.mulHom_comp_assoc,
      conjInterchange_hom_assoc, ← pairIso_naturality,
      ← Category.id_comp (pairIso Φ G e h X Y).hom, ← Collage.mulHom_comp_assoc,
      conjInterchange_hom, Collage.mulHom_id_right, Collage.mulHom_id_left,
      reassoc_of% (Φ.interchange_assoc h h' h'' X Y X' Y' X'' Y'')]
  interchange_lu {i j} h X Y := by
    have n : C.mulHom le_rfl h (𝟙 (C.unit i)) (pairIso Φ G e h X Y).hom ≫
        (C.lu h (((G i j h).obj X).obj Y)).hom = (C.lu h (Φ.obj h X Y)).hom ≫
          (pairIso Φ G e h X Y).hom := by
      rw [Collage.mulHom_id_left]; exact C.lu_naturality h _
    rw [← Collage.mulHom_id_right,
      ← cancel_epi (C.mulHom le_rfl h (𝟙 (C.unit i)) (pairIso Φ G e h X Y).hom), n,
      Collage.mulHom_comp_assoc, Category.id_comp, Category.comp_id, Iso.trans_hom,
      ← Category.id_comp (pairIso Φ G e h X Y).hom, ← Collage.mulHom_comp_assoc,
      conjInterchange_hom_assoc, ← pairIso_naturality, Collage.mulHom_id_right,
      Category.id_comp, reassoc_of% (Φ.interchange_lu h X Y)]
  interchange_ru {i j} h X Y := by
    have n : C.mulHom h le_rfl (pairIso Φ G e h X Y).hom (𝟙 (C.unit j)) ≫
        (C.ru h (((G i j h).obj X).obj Y)).hom = (C.ru h (Φ.obj h X Y)).hom ≫
          (pairIso Φ G e h X Y).hom := by
      rw [Collage.mulHom_id_right]; exact C.ru_naturality h _
    rw [← Collage.mulHom_id_left,
      ← cancel_epi (C.mulHom h le_rfl (pairIso Φ G e h X Y).hom (𝟙 (C.unit j))), n,
      Collage.mulHom_comp_assoc, Category.id_comp, Category.comp_id, Iso.trans_hom,
      ← Category.id_comp (pairIso Φ G e h X Y).hom, ← Collage.mulHom_comp_assoc,
      conjInterchange_hom_assoc, ← pairIso_naturality, Collage.mulHom_id_left,
      Category.id_comp, reassoc_of% (Φ.interchange_ru h X Y)]


/-- Replacing the functors by equal ones changes nothing. -/
theorem conj_eq (h : Φ.functor = G)
    (he : e = fun i j g ↦ eqToIso (congrFun (congrFun (congrFun h i) j) g)) :
    conj Φ G e = Φ := by
  subst he
  subst h
  refine CollageProduct.ext_of_heq rfl (fun g g' X Y X' Y' ↦ heq_of_eq (Iso.ext ?_))
    fun i ↦ heq_of_eq (Iso.ext ?_)
  · simp [conj, conjInterchange, pairIso, Collage.mulIso]
  · simp [conj, pairIso]

end BraidedDualizability.BrTensModel.CollageProductConj

end
