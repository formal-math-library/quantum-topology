import Canon.PrTensor.Presentation.Proofs.Model.LevelBases
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.ProductHomFunctor
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.ProductSquare
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneHom

/-!
# Products of morphisms of planes

Along two products of planes which are Deligne–Kelly products on every box, two morphisms of
planes have a product. Its rows and its columns are products of morphisms of collages with the
same functors and the same comparisons; the laws between the two directions hold because they
hold on pairs.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneProductHom`: a product of two morphisms of planes.

## Main results

* `BraidedDualizability.BrTensModel.exists_planeHom`: products of morphisms of planes exist.
-/

noncomputable section

open Canon CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]
  {A B C A' B' C' : Plane k P Q}

/-- A morphism `H` of planes is a product of `F` and `G` along two products of planes: a product
on every row whose comparisons also commute with composition and units along `Q`. -/
structure PlaneProductHom (Φ : PlaneProduct A B C) (Φ' : PlaneProduct A' B' C')
    (F : PlaneHom A A') (G : PlaneHom B B') (H : PlaneHom C C') where
  /-- The comparisons on a row. -/
  row : ∀ p q g, CollageProductHom (Φ.row p q g) (Φ'.row p q g) (F.row p q g) (G.row p q g)
    (H.row p q g)
  /-- They commute with composition along `Q`. -/
  iso_vcomp : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    (X : A.Cell i j h p q g) (Y : B.Cell i j h p q g) (X' : A.Cell i j h q r g')
    (Y' : B.Cell i j h q r g'),
    (Φ'.vinterchange g g' h _ _ _ _).hom ≫
        Φ'.map (g.trans g') h (F.vμ g g' h X X').hom (G.vμ g g' h Y Y').hom ≫
          ((row p r (g.trans g')).iso h _ _).hom =
      (C'.vprod g g').map h ((row p q g).iso h X Y).hom ((row q r g').iso h X' Y').hom ≫
        (H.vμ g g' h _ _).hom ≫
          (H.box (g.trans g') h).map (Φ.vinterchange g g' h X Y X' Y').hom
  /-- They respect units along `Q`. -/
  iso_vunit : ∀ (p : Q) {i j : P} (h : i ≤ j),
    (Φ'.vunitIso p h).hom ≫ Φ'.map le_rfl h (F.vε p h).hom (G.vε p h).hom ≫
        ((row p p le_rfl).iso h _ _).hom =
      (H.vε p h).hom ≫ (H.box le_rfl h).map (Φ.vunitIso p h).hom

/-- A product of morphisms of planes is one on every column. -/
def PlaneProductHom.col {Φ : PlaneProduct A B C} {Φ' : PlaneProduct A' B' C'}
    {F : PlaneHom A A'} {G : PlaneHom B B'} {H : PlaneHom C C'}
    (e : PlaneProductHom Φ Φ' F G H) (i j : P) (h : i ≤ j) :
    CollageProductHom (Φ.col i j h) (Φ'.col i j h) (F.col i j h) (G.col i j h) (H.col i j h) where
  iso {p q} g X Y := (e.row p q g).iso h X Y
  iso_naturality {p q} g _ _ f _ _ f' := (e.row p q g).iso_naturality h f f'
  iso_comp g g' X Y X' Y' := e.iso_vcomp g g' h X Y X' Y'
  iso_unit p := e.iso_vunit p h

/-- A natural comparison of the points of a product along `Q` with the right value on the factors
commutes with composition along `P`. -/
theorem pointIso_comp_of_pairs {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
    {Φ' : CollageProduct A' B' C'} {F : CollageHom A A'} {G : CollageHom B B'}
    {H : CollageHom C C'} (e : CollageProductHom Φ Φ' F G H) {a : CollagePoint A}
    {b : CollagePoint B} {c : CollagePoint C} {a' : CollagePoint A'} {b' : CollagePoint B'}
    {c' : CollagePoint C'}
    (v : ∀ {i j : P} (h : i ≤ j), c.cell i j h ≅ Φ.obj h (a.cell i j h) (b.cell i j h))
    (hv : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), (c.compIso h h').hom ≫ (v (h.trans h')).hom =
      C.mulHom h h' (v h).hom (v h').hom ≫ (Φ.interchange h h' _ _ _ _).hom ≫
        Φ.map (h.trans h') (a.compIso h h').hom (b.compIso h h').hom)
    (v' : ∀ {i j : P} (h : i ≤ j), c'.cell i j h ≅ Φ'.obj h (a'.cell i j h) (b'.cell i j h))
    (hv' : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), (c'.compIso h h').hom ≫ (v' (h.trans h')).hom =
      C'.mulHom h h' (v' h).hom (v' h').hom ≫ (Φ'.interchange h h' _ _ _ _).hom ≫
        Φ'.map (h.trans h') (a'.compIso h h').hom (b'.compIso h h').hom)
    (η : ∀ {i j : P} (h : i ≤ j), c'.cell i j h ≅ (H.app i j h).obj (c.cell i j h))
    (α : ∀ {i j : P} (h : i ≤ j), a'.cell i j h ≅ (F.app i j h).obj (a.cell i j h))
    (hα : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), (a'.compIso h h').hom ≫ (α (h.trans h')).hom =
      A'.mulHom h h' (α h).hom (α h').hom ≫ (F.μ h h' _ _).hom ≫
        (F.app i l (h.trans h')).map (a.compIso h h').hom)
    (β : ∀ {i j : P} (h : i ≤ j), b'.cell i j h ≅ (G.app i j h).obj (b.cell i j h))
    (hβ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), (b'.compIso h h').hom ≫ (β (h.trans h')).hom =
      B'.mulHom h h' (β h).hom (β h').hom ≫ (G.μ h h' _ _).hom ≫
        (G.app i l (h.trans h')).map (b.compIso h h').hom)
    (hη : ∀ {i j : P} (h : i ≤ j),
      (v' h).hom ≫ Φ'.map h (α h).hom (β h).hom ≫ (e.iso h _ _).hom =
        (η h).hom ≫ (H.app i j h).map (v h).hom)
    {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (c'.compIso h h').hom ≫ (η (h.trans h')).hom =
      C'.mulHom h h' (η h).hom (η h').hom ≫ (H.μ h h' _ _).hom ≫
        (H.app i l (h.trans h')).map (c.compIso h h').hom := by
  rw [← cancel_mono ((H.app i l (h.trans h')).map (v (h.trans h')).hom)]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [← hη, hv, reassoc_of% hv', Functor.map_comp, Functor.map_comp, ← H.μ_naturality_assoc,
    C'.mulHom_comp_assoc, ← hη, ← hη, ← C'.mulHom_comp_assoc, ← C'.mulHom_comp_assoc,
    ← reassoc_of% e.iso_comp, ← e.iso_naturality, Φ'.map_comp_assoc, hα, hβ,
    reassoc_of% Φ'.interchange_naturality]
  simp only [← CollageProduct.map_comp, Category.assoc]

variable {Φ : PlaneProduct A B C} {Φ' : PlaneProduct A' B' C'}
  (hD : ∀ p q g i j h, IsDeligneKellyProduct k ((Φ.row p q g).functor i j h))
  (hb : ∀ p q g i j h, IsBase k ((Φ.row p q g).pairs i j h))
  (hD' : ∀ p q g i j h, IsDeligneKellyProduct k ((Φ'.row p q g).functor i j h))
  (hb' : ∀ p q g i j h, IsBase k ((Φ'.row p q g).pairs i j h))
  (F : PlaneHom A A') (G : PlaneHom B B')

include hD hb hD' hb' in
/-- Two morphisms of planes have a product along Deligne–Kelly products. -/
theorem exists_planeHom : ∃ H : PlaneHom C C', Nonempty (PlaneProductHom Φ Φ' F G H) := by
  choose T hT c₀ hc₀ using fun p q g i j (h : i ≤ j) ↦
    CollageProductHom.exists_app (Φ := Φ.row p q g) (Φ'.row p q g) h (hD p q g i j h)
      ((F.row p q g).cocontinuous i j h) ((G.row p q g).cocontinuous i j h)
  have hc : ∀ p q g {i j : P} (h : i ≤ j) {X X' : A.Cell i j h p q g} (f : X ⟶ X')
      {Y Y' : B.Cell i j h p q g} (f' : Y ⟶ Y'),
      (Φ'.row p q g).map h ((F.box g h).map f) ((G.box g h).map f') ≫
          (c₀ p q g i j h X' Y').inv =
        (c₀ p q g i j h X Y).inv ≫ (T p q g i j h).map ((Φ.row p q g).map h f f') :=
    fun p q g {i j} h {X X'} f {Y Y'} f' ↦ by
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (hc₀ p q g i j h f f').symm
  let rH : ∀ p q g, CollageHom (C.row p q g) (C'.row p q g) := fun p q g ↦
    homWithApp (hD p q g) (hb p q g) (hD' p q g) (hb' p q g) (F.row p q g) (G.row p q g)
      (T p q g) (hT p q g) (fun {i j} h X Y ↦ (c₀ p q g i j h X Y).symm) (hc p q g)
  let cH : ∀ i j h, CollageHom (C.col i j h) (C'.col i j h) := fun i j h ↦
    homWithApp (Φ := Φ.col i j h) (Φ' := Φ'.col i j h) (fun p q g ↦ hD p q g i j h)
      (fun p q g ↦ hb p q g i j h) (fun p q g ↦ hD' p q g i j h) (fun p q g ↦ hb' p q g i j h)
      (F.col i j h) (G.col i j h) (fun p q g ↦ T p q g i j h) (fun p q g ↦ hT p q g i j h)
      (fun {p q} g X Y ↦ (c₀ p q g i j h X Y).symm)
      (fun {p q} g {_ _} f {_ _} f' ↦ hc p q g h f f')
  let rp : ∀ p q g, CollageProductHom (Φ.row p q g) (Φ'.row p q g) (F.row p q g) (G.row p q g)
      (rH p q g) := fun p q g ↦ productHomWithApp ..
  let cp : ∀ i j h, CollageProductHom (Φ.col i j h) (Φ'.col i j h) (F.col i j h) (G.col i j h)
      (cH i j h) := fun i j h ↦ productHomWithApp ..
  have cube : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r),
      ∃ e : CollageProductHom (C.vprod g g') (C'.vprod g g') (rH p q g) (rH q r g')
        (rH p r (g.trans g')), ∀ {i j : P} (h : i ≤ j) (X : C.Cell i j h p q g)
          (Y : C.Cell i j h q r g'), e.iso h X Y = (cH i j h).μ g g' X Y := fun g g' ↦
    exists_productHom_of_pairs (ProductSquare.ofPlaneProduct Φ g g')
      (ProductSquare.ofPlaneProduct Φ' g g') (hb _ _ g) (hb _ _ g') (rp _ _ g) (rp _ _ g')
      (rp _ _ (g.trans g')) (F.prodHom g g') (G.prodHom g g')
      (fun {i j} h X Y ↦ (cH i j h).μ g g' X Y)
      (fun {i j} h {X X'} f {Y Y'} f' ↦ (cH i j h).μ_naturality g g' f f')
      fun {i j} h X Y X' Y' ↦ ((cp i j h).iso_comp g g' X Y X' Y').symm
  let H : PlaneHom C C' :=
    { row := rH
      vμ := fun {p q r} g g' {i j} h X Y ↦ (cH i j h).μ g g' X Y
      vε := fun p {i j} h ↦ (cH i j h).ε p
      vequiv := fun p i j h ↦ (cH i j h).isEquivalence p
      vμ_naturality_left := fun {p q r} g g' {i j} h {_ _} f Y ↦
        (cH i j h).μ_naturality_left g g' f Y
      vμ_naturality_right := fun {p q r} g g' {i j} h X {_ _} f ↦
        (cH i j h).μ_naturality_right g g' X f
      vμ_comp := fun {p q r} g g' {i j l} h h' X Y X' Y' ↦ by
        obtain ⟨e, he⟩ := cube g g'
        rw [← he h X Y, ← he h' X' Y', ← he (h.trans h')]
        exact e.iso_comp h h' X Y X' Y'
      vμ_unit := fun {p q r} g g' i ↦ by
        obtain ⟨e, he⟩ := cube g g'
        rw [← he le_rfl]
        exact e.iso_unit i
      vε_comp := fun p {i j l} h h' ↦
        pointIso_comp_of_pairs (rp p p le_rfl) (fun h ↦ Φ.vunitIso p h)
          (fun h h' ↦ Φ.vunitIso_comp p h h') (fun h ↦ Φ'.vunitIso p h)
          (fun h h' ↦ Φ'.vunitIso_comp p h h') (fun {i j} h ↦ (cH i j h).ε p)
          (fun h ↦ F.vε p h) (fun h h' ↦ F.vε_comp p h h') (fun h ↦ G.vε p h)
          (fun h h' ↦ G.vε_comp p h h') (fun {i j} h ↦ (cp i j h).iso_unit p) h h'
      vε_unit := fun p i ↦ by
        rw [← cancel_mono (((rH p p le_rfl).app i i le_rfl).map (Φ.vunitIso p le_rfl).hom),
          Category.assoc, Category.assoc]
        refine (congrArg (_ ≫ ·) ((cp i i le_rfl).iso_unit p).symm).trans ?_
        rw [← Functor.map_comp, Φ.vunitIso_unit, Functor.map_comp]
        refine ((reassoc_of% (Φ'.vunitIso_unit p i)) _).trans ?_
        refine Eq.trans ?_ ((reassoc_of% ((rp p p le_rfl).iso_unit i)) _)
        refine congrArg (_ ≫ ·) ?_
        refine ((Φ'.row p p le_rfl).map_comp_assoc _ _ _ _ _ _).trans ?_
        refine (congrArg₂ (fun a b ↦ (Φ'.row p p le_rfl).map le_rfl a b ≫ _) (F.vε_unit p i)
          (G.vε_unit p i)).trans ?_
        refine Eq.trans ?_ (congrArg (_ ≫ ·) ((rp p p le_rfl).iso_naturality le_rfl _ _))
        exact ((Φ'.row p p le_rfl).map_comp_assoc _ _ _ _ _ _).symm
      vμ_assoc := fun {p q r s} g g' g'' {i j} h X Y Z ↦ (cH i j h).μ_assoc g g' g'' X Y Z
      vμ_lu := fun {p q} g {i j} h X ↦ (cH i j h).μ_lu g X
      vμ_ru := fun {p q} g {i j} h X ↦ (cH i j h).μ_ru g X }
  exact ⟨H, ⟨{
    row := rp
    iso_vcomp := fun {p q r} g g' {i j} h X Y X' Y' ↦ (cp i j h).iso_comp g g' X Y X' Y'
    iso_vunit := fun p {i j} h ↦ (cp i j h).iso_unit p }⟩⟩

end BraidedDualizability.BrTensModel

end
