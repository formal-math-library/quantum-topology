import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.Pairing

/-!
# Morphisms of pairings of centred collages

A morphism of pairings consists of morphisms of the two factors and of the target with a
comparison of products, under which the comparisons of the outer and of the middle categories
agree. An icon consists of icons of the three morphisms that commute with the comparisons of
products.

## Main definitions

* `BraidedDualizability.BrTensModel.CentredPairing.Hom`: morphisms of pairings, with identities,
  composites and icons.
-/

noncomputable section

open CategoryTheory MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]
  {A₁ A₂ A₃ : Type (u + 1)} [Category.{u} A₁] [MonoidalCategory A₁] [BraidedCategory A₁]
  [Preadditive A₁] [Linear k A₁] [Category.{u} A₂] [MonoidalCategory A₂] [BraidedCategory A₂]
  [Preadditive A₂] [Linear k A₂] [Category.{u} A₃] [MonoidalCategory A₃] [BraidedCategory A₃]
  [Preadditive A₃] [Linear k A₃]
  {X X' X'' : CentredCollage k Q A₁ A₂} {Y Y' Y'' : CentredCollage k Q A₂ A₃}
  {Z Z' Z'' : CentredCollage k Q A₁ A₃}

namespace CentredPairing

/-- A morphism of pairings. -/
structure Hom (T : CentredPairing X Y Z) (T' : CentredPairing X' Y' Z') where
  /-- The morphism of the first factors. -/
  fst : CentredCollage.Hom X X'
  /-- The morphism of the second factors. -/
  snd : CentredCollage.Hom Y Y'
  /-- The morphism of the targets. -/
  target : CentredCollage.Hom Z Z'
  /-- The comparison of products. -/
  prod : CollageProductHom T.prod T'.prod fst.hom snd.hom target.hom
  /-- The comparisons of `A₁` agree. -/
  left_comm : ∀ q (a : A₁),
    (target.left.iso q a).hom ≫ (target.hom.app q q le_rfl).map (T.left q a).hom =
      (T'.left q a).hom ≫ T'.prod.map le_rfl (fst.left.iso q a).hom (snd.hom.ε q).hom ≫
        (prod.iso le_rfl _ _).hom
  /-- The comparisons of `A₃` agree. -/
  right_comm : ∀ q (e : A₃),
    (target.right.iso q e).hom ≫ (target.hom.app q q le_rfl).map (T.right q e).hom =
      (T'.right q e).hom ≫ T'.prod.map le_rfl (fst.hom.ε q).hom (snd.right.iso q e).hom ≫
        (prod.iso le_rfl _ _).hom
  /-- The comparisons of `A₂` agree. -/
  middle_comm : ∀ q (b : A₂),
    T'.prod.map le_rfl (fst.right.iso q b).hom (snd.hom.ε q).hom ≫ (prod.iso le_rfl _ _).hom ≫
        (target.hom.app q q le_rfl).map (T.middle q b).hom =
      (T'.middle q b).hom ≫ T'.prod.map le_rfl (fst.hom.ε q).hom (snd.left.iso q b).hom ≫
        (prod.iso le_rfl _ _).hom

namespace Hom

variable {T : CentredPairing X Y Z} {T' : CentredPairing X' Y' Z'}
  {T'' : CentredPairing X'' Y'' Z''}

/-- The identity morphism of a pairing. -/
def id (T : CentredPairing X Y Z) : Hom T T where
  fst := CentredCollage.Hom.id X
  snd := CentredCollage.Hom.id Y
  target := CentredCollage.Hom.id Z
  prod :=
    { iso := fun _ _ _ ↦ Iso.refl _
      iso_naturality := fun _ _ _ _ _ _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      iso_comp := fun h h' X₁ Y₁ X₂ Y₂ ↦ by
        simp [CentredCollage.Hom.id, CollageHom.id, Collage.mulHom_id]
      iso_unit := fun i ↦ by simp [CentredCollage.Hom.id, CollageHom.id] }
  left_comm q a := by
    simp [CentredCollage.Hom.id, CollageHom.id, CentralSystem.Compat.id]
  right_comm q e := by
    simp [CentredCollage.Hom.id, CollageHom.id, CentralSystem.Compat.id]
  middle_comm q b := by
    simp [CentredCollage.Hom.id, CollageHom.id, CentralSystem.Compat.id]

/-- The composite of two morphisms of pairings, the first applied first. -/
def comp (F : Hom T T') (G : Hom T' T'') : Hom T T'' where
  fst := F.fst.comp G.fst
  snd := F.snd.comp G.snd
  target := F.target.comp G.target
  prod :=
    { iso := fun {i j} h U V ↦ G.prod.iso h ((F.fst.hom.app i j h).obj U)
          ((F.snd.hom.app i j h).obj V) ≪≫ (G.target.hom.app i j h).mapIso (F.prod.iso h U V)
      iso_naturality := fun {i j} h {U U'} f {V V'} g ↦ by
        change T''.prod.map h ((G.fst.hom.app i j h).map ((F.fst.hom.app i j h).map f))
              ((G.snd.hom.app i j h).map ((F.snd.hom.app i j h).map g)) ≫
            (G.prod.iso h _ _).hom ≫ (G.target.hom.app i j h).map (F.prod.iso h U' V').hom =
          ((G.prod.iso h _ _).hom ≫ (G.target.hom.app i j h).map (F.prod.iso h U V).hom) ≫
            (G.target.hom.app i j h).map ((F.target.hom.app i j h).map (T.prod.map h f g))
        rw [reassoc_of% (G.prod.iso_naturality h ((F.fst.hom.app i j h).map f)
          ((F.snd.hom.app i j h).map g)), ← Functor.map_comp, F.prod.iso_naturality,
          Functor.map_comp, Category.assoc]
      iso_comp := fun {i j l} h h' U V U' V' ↦ by
        change (T''.prod.interchange h h' ((G.fst.hom.app i j h).obj ((F.fst.hom.app i j h).obj U))
              ((G.snd.hom.app i j h).obj ((F.snd.hom.app i j h).obj V))
              ((G.fst.hom.app j l h').obj ((F.fst.hom.app j l h').obj U'))
              ((G.snd.hom.app j l h').obj ((F.snd.hom.app j l h').obj V'))).hom ≫
            T''.prod.map (h.trans h')
              ((G.fst.hom.μ h h' _ _).hom ≫
                (G.fst.hom.app i l (h.trans h')).map (F.fst.hom.μ h h' U U').hom)
              ((G.snd.hom.μ h h' _ _).hom ≫
                (G.snd.hom.app i l (h.trans h')).map (F.snd.hom.μ h h' V V').hom) ≫
            (G.prod.iso (h.trans h') _ _).hom ≫
              (G.target.hom.app i l (h.trans h')).map (F.prod.iso (h.trans h') _ _).hom =
          Z''.collage.mulHom h h'
              ((G.prod.iso h _ _).hom ≫ (G.target.hom.app i j h).map (F.prod.iso h U V).hom)
              ((G.prod.iso h' _ _).hom ≫ (G.target.hom.app j l h').map (F.prod.iso h' U' V').hom) ≫
            ((G.target.hom.μ h h' _ _).hom ≫
              (G.target.hom.app i l (h.trans h')).map (F.target.hom.μ h h' _ _).hom) ≫
            (G.target.hom.app i l (h.trans h')).map ((F.target.hom.app i l (h.trans h')).map _)
        rw [← T''.prod.map_comp_assoc, reassoc_of% (G.prod.iso_naturality (h.trans h')
            (F.fst.hom.μ h h' U U').hom (F.snd.hom.μ h h' V V').hom),
          reassoc_of% (G.prod.iso_comp h h' _ _ _ _), ← Functor.map_comp, ← Functor.map_comp,
          F.prod.iso_comp, ← Collage.mulHom_comp_assoc]
        simp only [Category.assoc, Functor.map_comp]
        rw [G.target.hom.μ_naturality_assoc]
      iso_unit := fun i ↦ by
        change _ ≫ T''.prod.map le_rfl
              ((G.fst.hom.ε i).hom ≫ (G.fst.hom.app i i le_rfl).map (F.fst.hom.ε i).hom)
              ((G.snd.hom.ε i).hom ≫ (G.snd.hom.app i i le_rfl).map (F.snd.hom.ε i).hom) ≫
            (G.prod.iso le_rfl _ _).hom ≫
              (G.target.hom.app i i le_rfl).map (F.prod.iso le_rfl _ _).hom =
          ((G.target.hom.ε i).hom ≫ (G.target.hom.app i i le_rfl).map (F.target.hom.ε i).hom) ≫
            (G.target.hom.app i i le_rfl).map ((F.target.hom.app i i le_rfl).map _)
        rw [← T''.prod.map_comp_assoc, reassoc_of% (G.prod.iso_naturality le_rfl
            (F.fst.hom.ε i).hom (F.snd.hom.ε i).hom),
          reassoc_of% (G.prod.iso_unit i), ← Functor.map_comp, ← Functor.map_comp,
          F.prod.iso_unit]
        simp only [Category.assoc, Functor.map_comp] }
  left_comm q a := by
    change ((G.target.left.iso q a).hom ≫
          (G.target.hom.app q q le_rfl).map (F.target.left.iso q a).hom) ≫
        (G.target.hom.app q q le_rfl).map ((F.target.hom.app q q le_rfl).map (T.left q a).hom) =
      _ ≫ T''.prod.map le_rfl
          ((G.fst.left.iso q a).hom ≫ (G.fst.hom.app q q le_rfl).map (F.fst.left.iso q a).hom)
          ((G.snd.hom.ε q).hom ≫ (G.snd.hom.app q q le_rfl).map (F.snd.hom.ε q).hom) ≫
        (G.prod.iso le_rfl _ _).hom ≫
          (G.target.hom.app q q le_rfl).map (F.prod.iso le_rfl _ _).hom
    rw [Category.assoc, ← Functor.map_comp, F.left_comm, Functor.map_comp, Functor.map_comp,
      reassoc_of% (G.left_comm q a), ← T''.prod.map_comp_assoc,
      reassoc_of% (G.prod.iso_naturality le_rfl (F.fst.left.iso q a).hom (F.snd.hom.ε q).hom)]
  right_comm q e := by
    change ((G.target.right.iso q e).hom ≫
          (G.target.hom.app q q le_rfl).map (F.target.right.iso q e).hom) ≫
        (G.target.hom.app q q le_rfl).map ((F.target.hom.app q q le_rfl).map (T.right q e).hom) =
      _ ≫ T''.prod.map le_rfl
          ((G.fst.hom.ε q).hom ≫ (G.fst.hom.app q q le_rfl).map (F.fst.hom.ε q).hom)
          ((G.snd.right.iso q e).hom ≫ (G.snd.hom.app q q le_rfl).map (F.snd.right.iso q e).hom) ≫
        (G.prod.iso le_rfl _ _).hom ≫
          (G.target.hom.app q q le_rfl).map (F.prod.iso le_rfl _ _).hom
    rw [Category.assoc, ← Functor.map_comp, F.right_comm, Functor.map_comp, Functor.map_comp,
      reassoc_of% (G.right_comm q e), ← T''.prod.map_comp_assoc,
      reassoc_of% (G.prod.iso_naturality le_rfl (F.fst.hom.ε q).hom (F.snd.right.iso q e).hom)]
  middle_comm q b := by
    change T''.prod.map le_rfl
          ((G.fst.right.iso q b).hom ≫ (G.fst.hom.app q q le_rfl).map (F.fst.right.iso q b).hom)
          ((G.snd.hom.ε q).hom ≫ (G.snd.hom.app q q le_rfl).map (F.snd.hom.ε q).hom) ≫
        ((G.prod.iso le_rfl _ _).hom ≫
            (G.target.hom.app q q le_rfl).map (F.prod.iso le_rfl _ _).hom) ≫
          (G.target.hom.app q q le_rfl).map ((F.target.hom.app q q le_rfl).map (T.middle q b).hom) =
      _ ≫ T''.prod.map le_rfl
          ((G.fst.hom.ε q).hom ≫ (G.fst.hom.app q q le_rfl).map (F.fst.hom.ε q).hom)
          ((G.snd.left.iso q b).hom ≫ (G.snd.hom.app q q le_rfl).map (F.snd.left.iso q b).hom) ≫
        (G.prod.iso le_rfl _ _).hom ≫
          (G.target.hom.app q q le_rfl).map (F.prod.iso le_rfl _ _).hom
    rw [← T''.prod.map_comp_assoc, ← T''.prod.map_comp_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% (G.prod.iso_naturality le_rfl (F.fst.right.iso q b).hom
        (F.snd.hom.ε q).hom), ← Functor.map_comp, ← Functor.map_comp, F.middle_comm,
      reassoc_of% (G.prod.iso_naturality le_rfl (F.fst.hom.ε q).hom (F.snd.left.iso q b).hom),
      ← reassoc_of% (G.middle_comm q b)]
    simp only [Functor.map_comp]

/-- An icon between morphisms of pairings. -/
@[ext]
structure Icon (F G : Hom T T') where
  /-- The icon of the first factors. -/
  fst : F.fst ⟶ G.fst
  /-- The icon of the second factors. -/
  snd : F.snd ⟶ G.snd
  /-- The icon of the targets. -/
  target : F.target ⟶ G.target
  /-- The icons commute with the comparisons of products. -/
  comm : ∀ {i j : Q} (h : i ≤ j) (U : X.collage.Cell i j h) (V : Y.collage.Cell i j h),
    T'.prod.map h ((fst.icon.app i j h).app U) ((snd.icon.app i j h).app V) ≫
        (G.prod.iso h U V).hom =
      (F.prod.iso h U V).hom ≫ (target.icon.app i j h).app (T.prod.obj h U V)

/-- The identity icon of morphisms of centred pairings. -/
def Icon.id (F : Hom T T') : Icon F F :=
  { fst := 𝟙 F.fst
    snd := 𝟙 F.snd
    target := 𝟙 F.target
    comm := fun {i j} h U V ↦ by
      change T'.prod.map h (𝟙 _) (𝟙 _) ≫ _ = _ ≫ 𝟙 _
      rw [T'.prod.map_id, Category.id_comp, Category.comp_id] }

/-- The composite of two icons of morphisms of centred pairings. -/
def Icon.comp {F G H : Hom T T'} (η : Icon F G) (θ : Icon G H) : Icon F H :=
  { fst := η.fst ≫ θ.fst
    snd := η.snd ≫ θ.snd
    target := η.target ≫ θ.target
    comm := fun {i j} h U V ↦ by
      change T'.prod.map h ((η.fst.icon.app i j h).app U ≫ (θ.fst.icon.app i j h).app U)
          ((η.snd.icon.app i j h).app V ≫ (θ.snd.icon.app i j h).app V) ≫ _ =
        _ ≫ (η.target.icon.app i j h).app _ ≫ (θ.target.icon.app i j h).app _
      rw [← T'.prod.map_comp_assoc, θ.comm, reassoc_of% (η.comm h U V)] }

instance : Category (Hom T T') where
  Hom := Icon
  id := Icon.id
  comp := Icon.comp
  id_comp _ := Icon.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Icon.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Icon.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Icons of morphisms of pairings are equal if their icons of collages are. -/
theorem hom_ext {F G : Hom T T'} {η θ : F ⟶ G} (h₁ : η.fst.icon = θ.fst.icon)
    (h₂ : η.snd.icon = θ.snd.icon) (h₃ : η.target.icon = θ.target.icon) : η = θ :=
  Icon.ext (CentredCollage.Hom.hom_ext h₁) (CentredCollage.Hom.hom_ext h₂)
    (CentredCollage.Hom.hom_ext h₃)

end Hom

end CentredPairing

end BraidedDualizability.BrTensModel

end
