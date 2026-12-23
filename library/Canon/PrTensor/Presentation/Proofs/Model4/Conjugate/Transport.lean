import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model.LevelHomTransport
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneIcon

/-!
# Transport of morphisms of planes and of products of morphisms along natural isomorphisms

When the functors of three morphisms of collages are replaced along natural isomorphisms, a
product of the morphisms becomes one of the transported morphisms.

## Main definitions

* `BraidedDualizability.BrTensModel.transportProduct`: the transported product.
* `BraidedDualizability.BrTensModel.PlaneHom.transport`: a morphism of planes with replaced
  functors.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C A' B' C' : Collage k P}
  {Φ : CollageProduct A B C} {Φ' : CollageProduct A' B' C'} {F : CollageHom A A'}
  {G : CollageHom B B'} {H : CollageHom C C'}

/-- A product of morphisms transported along isomorphisms of the functors of all three. -/
def transportProduct (ν : CollageProductHom Φ Φ' F G H)
    (F₁ : ∀ i j h, A.Cell i j h ⥤ A'.Cell i j h) (a : ∀ i j h, F.app i j h ≅ F₁ i j h)
    (G₁ : ∀ i j h, B.Cell i j h ⥤ B'.Cell i j h) (b : ∀ i j h, G.app i j h ≅ G₁ i j h)
    (H₁ : ∀ i j h, C.Cell i j h ⥤ C'.Cell i j h) (c : ∀ i j h, H.app i j h ≅ H₁ i j h) :
    CollageProductHom Φ Φ' (F.transport F₁ a) (G.transport G₁ b) (H.transport H₁ c) where
  iso {i j} h X Y :=
    Φ'.mapIso h ((a i j h).app X).symm ((b i j h).app Y).symm ≪≫ ν.iso h X Y ≪≫
      (c i j h).app _
  iso_naturality {i j} h {X X'} f {Y Y'} g := by
    change Φ'.map h ((F₁ i j h).map f) ((G₁ i j h).map g) ≫
        Φ'.map h ((a i j h).inv.app X') ((b i j h).inv.app Y') ≫
          (ν.iso h X' Y').hom ≫ (c i j h).hom.app _ =
      (Φ'.map h ((a i j h).inv.app X) ((b i j h).inv.app Y) ≫
        (ν.iso h X Y).hom ≫ (c i j h).hom.app _) ≫ (H₁ i j h).map (Φ.map h f g)
    simp only [Category.assoc]
    rw [CollageProduct.map_comp_assoc, (a i j h).inv.naturality f,
      (b i j h).inv.naturality g, ← CollageProduct.map_comp_assoc,
      reassoc_of% (ν.iso_naturality h f g), ← (c i j h).hom.naturality]
  iso_comp {i j l} h h' X Y X' Y' := by
    change (Φ'.interchange h h' _ _ _ _).hom ≫
        Φ'.map (h.trans h')
          (A'.mulHom h h' ((a i j h).inv.app X) ((a j l h').inv.app X') ≫
            (F.μ h h' X X').hom ≫ (a i l (h.trans h')).hom.app _)
          (B'.mulHom h h' ((b i j h).inv.app Y) ((b j l h').inv.app Y') ≫
            (G.μ h h' Y Y').hom ≫ (b i l (h.trans h')).hom.app _) ≫
          Φ'.map (h.trans h') ((a i l (h.trans h')).inv.app _)
              ((b i l (h.trans h')).inv.app _) ≫
            (ν.iso (h.trans h') _ _).hom ≫ (c i l (h.trans h')).hom.app _ =
      C'.mulHom h h'
          (Φ'.map h ((a i j h).inv.app X) ((b i j h).inv.app Y) ≫
            (ν.iso h X Y).hom ≫ (c i j h).hom.app _)
          (Φ'.map h' ((a j l h').inv.app X') ((b j l h').inv.app Y') ≫
            (ν.iso h' X' Y').hom ≫ (c j l h').hom.app _) ≫
        (C'.mulHom h h' ((c i j h).inv.app _) ((c j l h').inv.app _) ≫
          (H.μ h h' _ _).hom ≫ (c i l (h.trans h')).hom.app _) ≫
            (H₁ i l (h.trans h')).map (Φ.interchange h h' X Y X' Y').hom
    simp only [Category.assoc]
    rw [CollageProduct.map_comp_assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app, Category.comp_id, Category.comp_id,
      ← CollageProduct.map_comp_assoc, ← reassoc_of% (Φ'.interchange_naturality h h'
        ((a i j h).inv.app X) ((b i j h).inv.app Y) ((a j l h').inv.app X')
        ((b j l h').inv.app Y')),
      reassoc_of% (ν.iso_comp h h' X Y X' Y'), Collage.mulHom_comp_assoc,
      Collage.mulHom_comp_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rw [(c i l (h.trans h')).hom.naturality]
  iso_unit i := by
    change _ ≫ Φ'.map le_rfl ((F.ε i).hom ≫ (a i i le_rfl).hom.app _)
        ((G.ε i).hom ≫ (b i i le_rfl).hom.app _) ≫
        Φ'.map le_rfl ((a i i le_rfl).inv.app _) ((b i i le_rfl).inv.app _) ≫
          (ν.iso le_rfl _ _).hom ≫ (c i i le_rfl).hom.app _ =
      ((H.ε i).hom ≫ (c i i le_rfl).hom.app _) ≫
        (H₁ i i le_rfl).map (Φ.unitIso i).hom
    rw [CollageProduct.map_comp_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app,
      Iso.hom_inv_id_app, Category.comp_id, Category.comp_id, reassoc_of% (ν.iso_unit i),
      Category.assoc, (c i i le_rfl).hom.naturality]

namespace PlaneHom

variable {Q : Type} [Preorder Q] {X Y : Plane k P Q} (F : PlaneHom X Y)
  (G : ∀ p q (g : p ≤ q) i j (h : i ≤ j), X.Cell i j h p q g ⥤ Y.Cell i j h p q g)
  (e : ∀ p q g i j h, (F.row p q g).app i j h ≅ G p q g i j h)

/-- A morphism of planes transported along isomorphisms of its functors. -/
def transport : PlaneHom X Y where
  row p q g := (F.row p q g).transport (G p q g) (e p q g)
  vμ {p q r} g g' {i j} h a b :=
    (Y.vprod g g').mapIso h ((e p q g i j h).app a).symm ((e q r g' i j h).app b).symm ≪≫
      F.vμ g g' h a b ≪≫ (e p r (g.trans g') i j h).app _
  vε p {i j} h := F.vε p h ≪≫ (e p p le_rfl i j h).app _
  vequiv p i j h := ((F.col i j h).transport (fun p q g ↦ G p q g i j h)
    (fun p q g ↦ e p q g i j h)).isEquivalence p
  vμ_naturality_left {p q r} g g' {i j} h := ((F.col i j h).transport (fun p q g ↦ G p q g i j h)
    (fun p q g ↦ e p q g i j h)).μ_naturality_left g g'
  vμ_naturality_right {p q r} g g' {i j} h := ((F.col i j h).transport (fun p q g ↦ G p q g i j h)
    (fun p q g ↦ e p q g i j h)).μ_naturality_right g g'
  vμ_assoc {p q r s} g g' g'' {i j} h := ((F.col i j h).transport (fun p q g ↦ G p q g i j h)
    (fun p q g ↦ e p q g i j h)).μ_assoc g g' g''
  vμ_lu {p q} g {i j} h := ((F.col i j h).transport (fun p q g ↦ G p q g i j h)
    (fun p q g ↦ e p q g i j h)).μ_lu g
  vμ_ru {p q} g {i j} h := ((F.col i j h).transport (fun p q g ↦ G p q g i j h)
    (fun p q g ↦ e p q g i j h)).μ_ru g
  vμ_comp {p q r} g g' := (transportProduct (F.prodHom g g') (G p q g) (e p q g) (G q r g')
    (e q r g') (G p r (g.trans g')) (e p r (g.trans g'))).iso_comp
  vμ_unit {p q r} g g' := (transportProduct (F.prodHom g g') (G p q g) (e p q g) (G q r g')
    (e q r g') (G p r (g.trans g')) (e p r (g.trans g'))).iso_unit
  vε_comp p {i j l} h h' := by
    change _ ≫ (F.vε p (h.trans h')).hom ≫ (e p p le_rfl i l (h.trans h')).hom.app _ =
      (Y.row p p le_rfl).mulHom h h'
        ((F.vε p h).hom ≫ (e p p le_rfl i j h).hom.app _)
        ((F.vε p h').hom ≫ (e p p le_rfl j l h').hom.app _) ≫
      ((Y.row p p le_rfl).mulHom h h' ((e p p le_rfl i j h).inv.app _)
          ((e p p le_rfl j l h').inv.app _) ≫
        ((F.row p p le_rfl).μ h h' _ _).hom ≫ (e p p le_rfl i l (h.trans h')).hom.app _) ≫
          (G p p le_rfl i l (h.trans h')).map ((X.vpoint p).compIso h h').hom
    simp only [Category.assoc]
    rw [Collage.mulHom_comp_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app,
      Iso.hom_inv_id_app, Category.comp_id, Category.comp_id,
      reassoc_of% (F.vε_comp p h h'), (e p p le_rfl i l (h.trans h')).hom.naturality]
  vε_unit p i := by
    change _ ≫ (F.vε p le_rfl).hom ≫ (e p p le_rfl i i le_rfl).hom.app _ =
      (((F.row p p le_rfl).ε i).hom ≫ (e p p le_rfl i i le_rfl).hom.app _) ≫
        (G p p le_rfl i i le_rfl).map ((X.vpoint p).unitIso i).hom
    rw [reassoc_of% (F.vε_unit p i), Category.assoc,
      (e p p le_rfl i i le_rfl).hom.naturality]

/-- The icon from a morphism of planes to its transport. -/
def transportIcon : F ⟶ F.transport G e where
  app p q g := ((F.row p q g).transportIso (G p q g) (e p q g)).hom
  vμ_comm {p q r} g g' {i j} h a b := by
    change _ ≫ (e p r (g.trans g') i j h).hom.app _ =
      (Y.vprod g g').map h ((e p q g i j h).hom.app a) ((e q r g' i j h).hom.app b) ≫
        (Y.vprod g g').map h ((e p q g i j h).inv.app a) ((e q r g' i j h).inv.app b) ≫ _ ≫ _
    erw [CollageProduct.map_comp_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
      CollageProduct.map_id, Category.id_comp]
    rfl
  vε_comm p {i j} h := rfl

/-- A morphism of planes is isomorphic to its transports. -/
def transportIso : F ≅ F.transport G e :=
  isoMk (F.transportIcon G e) fun p q g ↦
    ((F.row p q g).transportIso (G p q g) (e p q g)).isIso_hom

omit G e in
/-- Morphisms of planes compared by an icon with identity components are equal. -/
theorem eq_of_icon {F' : PlaneHom X Y}
    (w : ∀ p q g i j h, (F.row p q g).app i j h = (F'.row p q g).app i j h) (η : F ⟶ F')
    (hη : ∀ p q g i j h, (η.app p q g).app i j h = eqToHom (w p q g i j h)) : F = F' := by
  have hh : F.row = F'.row := funext fun p ↦ funext fun q ↦ funext fun g ↦
    CollageHom.eq_of_icon (w p q g) (η.app p q g) (hη p q g)
  obtain ⟨Fh, Fν, Fo⟩ := F
  obtain ⟨Gh, Gν, Go⟩ := F'
  cases hh
  refine ext_of_comparisons rfl (fun {p q r} g g' {i j} h a b ↦ heq_of_eq (Iso.ext ?_))
    fun p {i j} h ↦ heq_of_eq (Iso.ext ?_)
  · have := η.vμ_comm g g' h a b
    simpa [hη, TensModel.bimap] using this
  · have := η.vε_comm p h
    simpa [hη] using this

end PlaneHom

end BraidedDualizability.BrTensModel

end
