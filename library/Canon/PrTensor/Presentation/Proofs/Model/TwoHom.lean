import Canon.PrTensor.Presentation.Proofs.Model.CollageProductHom
import Canon.PrTensor.Presentation.Proofs.Model.TwoColour
import Canon.PrTensor.Presentation.Proofs.Model.UnitHom

/-!
# Products of morphisms on the colours of two points

Morphisms of the two factors and of the target, compared along the products, define a morphism at
every subset of two points; the comparisons are coherent, and compatible icons extend likewise.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel.UnitVect

open Canon

open Copower

universe u

variable {k : Type u} [Field k]

namespace Copower

variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  {C₁ : Type (u + 1)} [Category.{u} C₁] [Preadditive C₁] [Linear k C₁]
  [IsLocallyPresentable.{u} C₁]
  {D₁ : Type (u + 1)} [Category.{u} D₁] [Preadditive D₁] [Linear k D₁]
  [IsLocallyPresentable.{u} D₁]
  {E₁ : Type (u + 1)} [Category.{u} E₁] [Preadditive E₁] [Linear k E₁]
  (F : C ⥤ D ⥤ E) (hl : ∀ X, IsCocontinuousLinear k (F.obj X))
  (hr : ∀ Y, IsCocontinuousLinear k (F.flip.obj Y))
  (F₁ : C₁ ⥤ D₁ ⥤ E₁) (hl₁ : ∀ X, IsCocontinuousLinear k (F₁.obj X))
  (hr₁ : ∀ Y, IsCocontinuousLinear k (F₁.flip.obj Y))
  (c : Copower k C) (d : Copower k D) (e : Copower k E)
  (c₁ : Copower k C₁) (d₁ : Copower k D₁) (e₁ : Copower k E₁)
  {S : C ⥤ C₁} (hS : IsCocontinuousLinear k S) {S' : D ⥤ D₁} (hS' : IsCocontinuousLinear k S')
  {T : E ⥤ E₁} (hT : IsCocontinuousLinear k T)
  (θ : ∀ X Y, (F₁.obj (S.obj X)).obj (S'.obj Y) ≅ T.obj ((F.obj X).obj Y))
  (hθ : ∀ {X X'} (f : X ⟶ X') {Y Y'} (g : Y ⟶ Y'),
    bimap F₁ (S.map f) (S'.map g) ≫ (θ X' Y').hom = (θ X Y).hom ≫ T.map (bimap F f g))

include hl₁ hθ in
omit [Preadditive D] [Linear k D] in
/-- The exchanges out of the first variable commute with functors compatible with the
bifunctors. -/
theorem pushLeft_map (V : (code k).Obj) (X : C) (Y : D) :
    bimap F₁ (mapIso S hS c c₁ V X).hom (𝟙 (S'.obj Y)) ≫ (θ (c.obj V X) Y).hom ≫
        T.map (pushLeft F hr c e V X Y).hom =
      (pushLeft F₁ hr₁ c₁ e₁ V (S.obj X) (S'.obj Y)).hom ≫
        bimap e₁.act (𝟙 V) (θ X Y).hom ≫ (mapIso T hT e e₁ V ((F.obj X).obj Y)).hom :=
  hom_ext_fst F₁ hl₁ hr₁ (c₁.isSpanning V (S.obj X)) fun v ↦ by
    rw [bimap_comp_assoc, ι_mapIso_hom, Category.comp_id, ← S'.map_id Y,
      reassoc_of% (hθ (c.ι V X v) (𝟙 Y)), ← T.map_comp, ι_pushLeft, S'.map_id]
    simp

include hθ in
omit [Preadditive C] [Linear k C] [Preadditive C₁] [Linear k C₁]
  [IsLocallyPresentable.{u} C₁] [IsLocallyPresentable.{u} D₁] in
/-- The exchanges into the second variable commute with functors compatible with the
bifunctors. -/
theorem pushRight_map (V : (code k).Obj) (X : C) (Y : D) :
    bimap e₁.act (𝟙 V) (θ X Y).hom ≫ (mapIso T hT e e₁ V ((F.obj X).obj Y)).hom ≫
        T.map (pushRight F hl d e V X Y).hom =
      (pushRight F₁ hl₁ d₁ e₁ V (S.obj X) (S'.obj Y)).hom ≫
        bimap F₁ (𝟙 (S.obj X)) (mapIso S' hS' d d₁ V Y).hom ≫ (θ X (d.obj V Y)).hom :=
  e₁.hom_ext fun v ↦ by
    rw [ι_bimap_assoc, Category.comp_id, ι_mapIso_hom_assoc, ← T.map_comp, ι_pushRight,
      ι_pushRight_assoc, bimap_comp_assoc, ι_mapIso_hom, Category.comp_id, ← S.map_id, hθ]

include hθ in
/-- The exchanges from the first to the second variable commute with functors compatible with the
bifunctors. -/
theorem pushMiddle_map (V : (code k).Obj) (X : C) (Y : D) :
    bimap F₁ (mapIso S hS c c₁ V X).hom (𝟙 (S'.obj Y)) ≫ (θ (c.obj V X) Y).hom ≫
        T.map (pushMiddle F hl hr c d e V X Y).hom =
      (pushMiddle F₁ hl₁ hr₁ c₁ d₁ e₁ V (S.obj X) (S'.obj Y)).hom ≫
        bimap F₁ (𝟙 (S.obj X)) (mapIso S' hS' d d₁ V Y).hom ≫ (θ X (d.obj V Y)).hom :=
  hom_ext_fst F₁ hl₁ hr₁ (c₁.isSpanning V (S.obj X)) fun v ↦ by
    rw [bimap_comp_assoc, ι_mapIso_hom, Category.comp_id, ← S'.map_id Y,
      reassoc_of% (hθ (c.ι V X v) (𝟙 Y)), ← T.map_comp, ι_pushMiddle, Category.id_comp,
      S'.map_id, ι_pushMiddle_assoc, Category.id_comp, bimap_comp_assoc, ι_mapIso_hom,
      Category.comp_id, ← S.map_id, hθ]

end Copower

variable {P : Type} [Preorder P] {A B C A' B' C' : Collage k P} {Φ : CollageProduct A B C}
  {Ψ : CollageProduct A' B' C'} (F : CollageHom A A') (G : CollageHom B B') (H : CollageHom C C')

/-- The morphisms of the collages of the colours that are not empty. -/
abbrev partHom : ∀ p, CollageHom (partCollage A B C p) (partCollage A' B' C' p)
  | .fst => F
  | .snd => G
  | .both => H

/-- The morphisms of the base collages of the colours. -/
abbrev baseHom : ∀ c, CollageHom (baseCollage A B C c) (baseCollage A' B' C' c)
  | none => CollageHom.id (trivialCollage k P)
  | some p => partHom F G H p

/-- The morphism of the collages of a colour of two points. -/
abbrev twoHom (c : Option TwoPart) : CollageHom (twoCollage A B C c) (twoCollage A' B' C' c) :=
  colourHom (baseHom F G H c) c.isSome

variable {F G H} (e : CollageProductHom Φ Ψ F G H) {t u v tu uv w' : Option TwoPart}

/-- The comparison of the products of splittings. -/
def twoν : ∀ {t u w' : Option TwoPart} (p : TwoSplit t u w') {i j : P} (h : i ≤ j)
    (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h),
    (twoProd Ψ p).obj h (((twoHom F G H t).app i j h).obj X)
        (((twoHom F G H u).app i j h).obj Y) ≅
      ((twoHom F G H w').app i j h).obj ((twoProd Φ p).obj h X Y)
  | _, _, _, .left c, _, _, h, X, Y => colourν (baseHom F G H c) (.left c.isSome) h X Y
  | _, _, _, .right p, _, _, h, X, Y => colourν (partHom F G H p) .right h X Y
  | _, _, _, .pair, _, _, h, X, Y => e.iso h X Y
  | _, _, _, .swap, _, _, h, X, Y => e.iso h Y X

variable (F G H) in
/-- The comparison of the units of the empty colour. -/
def twoOneIso : ∀ {c : Option TwoPart} (hc : c = none) {i j : P} (h : i ≤ j),
    (twoOne A' B' C' hc).cell i j h ≅
      ((twoHom F G H c).app i j h).obj ((twoOne A B C hc).cell i j h)
  | none, _, _, _, _ => Iso.refl _

/-- The comparison of products is natural. -/
theorem twoν_naturality (p : TwoSplit t u w') {i j : P} (h : i ≤ j)
    {X X' : (twoCollage A B C t).Cell i j h} (f : X ⟶ X')
    {Y Y' : (twoCollage A B C u).Cell i j h} (g : Y ⟶ Y') :
    (twoProd Ψ p).map h (((twoHom F G H t).app i j h).map f)
        (((twoHom F G H u).app i j h).map g) ≫ (twoν e p h X' Y').hom =
      (twoν e p h X Y).hom ≫
        ((twoHom F G H w').app i j h).map ((twoProd Φ p).map h f g) := by
  cases p
  · exact colourν_naturality (baseHom F G H u) (.left u.isSome) h f g
  · next q => exact colourν_naturality (partHom F G H q) .right h f g
  · exact e.iso_naturality h f g
  · exact ((congrArg (· ≫ _) (bimap_flip _ _ _)).trans (e.iso_naturality h g f)).trans
      (congrArg (fun q ↦ (e.iso h Y X).hom ≫ (H.app i j h).map q)
        (bimap_flip (Φ.functor i j h) g f).symm)

/-- The comparison of products commutes with composition. -/
theorem twoν_comp (p : TwoSplit t u w') {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h)
    (X' : (twoCollage A B C t).Cell j l h') (Y' : (twoCollage A B C u).Cell j l h') :
    ((twoProd Ψ p).interchange h h' _ _ _ _).hom ≫
        (twoProd Ψ p).map (h.trans h') ((twoHom F G H t).μ h h' X X').hom
          ((twoHom F G H u).μ h h' Y Y').hom ≫ (twoν e p (h.trans h') _ _).hom =
      (twoCollage A' B' C' w').mulHom h h' (twoν e p h X Y).hom (twoν e p h' X' Y').hom ≫
        ((twoHom F G H w').μ h h' _ _).hom ≫
          ((twoHom F G H w').app i l (h.trans h')).map
            ((twoProd Φ p).interchange h h' X Y X' Y').hom := by
  cases p
  · exact colourν_comp (baseHom F G H u) (.left u.isSome) h h' X Y X' Y'
  · next q => exact colourν_comp (partHom F G H q) .right h h' X Y X' Y'
  · exact e.iso_comp h h' X Y X' Y'
  · exact (congrArg (fun q ↦ _ ≫ q ≫ _) (bimap_flip _ _ _)).trans (e.iso_comp h h' Y X Y' X')

/-- The comparison of products respects units. -/
theorem twoν_unit (p : TwoSplit t u w') (i : P) :
    ((twoProd Ψ p).unitIso i).hom ≫
        (twoProd Ψ p).map le_rfl ((twoHom F G H t).ε i).hom ((twoHom F G H u).ε i).hom ≫
          (twoν e p le_rfl _ _).hom =
      ((twoHom F G H w').ε i).hom ≫
        ((twoHom F G H w').app i i le_rfl).map ((twoProd Φ p).unitIso i).hom := by
  cases p
  · exact colourν_unit (baseHom F G H u) (.left u.isSome) i
  · next q => exact colourν_unit (partHom F G H q) .right i
  · exact e.iso_unit i
  · exact (congrArg (fun q ↦ _ ≫ q ≫ _) (bimap_flip _ _ _)).trans (e.iso_unit i)

/-- The comparison of units commutes with composition. -/
theorem twoOneIso_comp {c : Option TwoPart} (hc : c = none) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) :
    ((twoOne A' B' C' hc).compIso h h').hom ≫ (twoOneIso F G H hc (h.trans h')).hom =
      (twoCollage A' B' C' c).mulHom h h' (twoOneIso F G H hc h).hom
          (twoOneIso F G H hc h').hom ≫
        ((twoHom F G H c).μ h h' _ _).hom ≫
          ((twoHom F G H c).app i l (h.trans h')).map ((twoOne A B C hc).compIso h h').hom := by
  subst hc
  exact colourOneIso_comp (CollageHom.id (trivialCollage k P)) rfl h h'

/-- The comparison of units respects units. -/
theorem twoOneIso_unit {c : Option TwoPart} (hc : c = none) (i : P) :
    ((twoOne A' B' C' hc).unitIso i).hom ≫ (twoOneIso F G H hc le_rfl).hom =
      ((twoHom F G H c).ε i).hom ≫
        ((twoHom F G H c).app i i le_rfl).map ((twoOne A B C hc).unitIso i).hom := by
  subst hc
  exact colourOneIso_unit (CollageHom.id (trivialCollage k P)) rfl i

/-- The comparisons respect associativity. -/
theorem twoν_α (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w')
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w') {i j : P} (h : i ≤ j)
    (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h)
    (Z : (twoCollage A B C v).Cell i j h) :
    (twoProd Ψ p₂).map h (twoν e p₁ h X Y).hom (𝟙 _) ≫ (twoν e p₂ h _ Z).hom ≫
        ((twoHom F G H w').app i j h).map (twoα Φ p₁ p₂ p₃ p₄ h X Y Z).hom =
      (twoα Ψ p₁ p₂ p₃ p₄ h _ _ _).hom ≫
        (twoProd Ψ p₄).map h (𝟙 _) (twoν e p₃ h Y Z).hom ≫ (twoν e p₄ h X _).hom := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · exact colourν_α (baseHom F G H v) (.left false) (.left v.isSome) (.left v.isSome)
        (.left v.isSome) h X Y Z
  · next q => exact colourν_α (partHom F G H q) (.left true) .right .right (.left true) h X Y Z
  · exact pushLeft_map (Φ.functor i j h) (Φ.cocontinuous_right i j h) (Ψ.functor i j h)
      (Ψ.cocontinuous_left i j h) (Ψ.cocontinuous_right i j h) _ _ _ _ _ _ (e.iso h)
      (e.iso_naturality h) X Y Z
  · exact pushLeft_map (Φ.flip.functor i j h) (Φ.flip.cocontinuous_right i j h)
      (Ψ.flip.functor i j h) (Ψ.flip.cocontinuous_left i j h)
      (Ψ.flip.cocontinuous_right i j h) _ _ _ _ _ _ (fun b a ↦ e.iso h a b)
      (fun f _ _ g ↦ twoν_naturality e .swap h f g) X Y Z
  · next q => exact colourν_α (partHom F G H q) .right .right (.left false) .right h X Y Z
  · exact pushMiddle_map (Φ.functor i j h) (Φ.cocontinuous_left i j h)
      (Φ.cocontinuous_right i j h) (Ψ.functor i j h) (Ψ.cocontinuous_left i j h)
      (Ψ.cocontinuous_right i j h) _ _ _ _ _ _ _ _ (e.iso h) (e.iso_naturality h) Y X Z
  · exact pushMiddle_map (Φ.flip.functor i j h) (Φ.flip.cocontinuous_left i j h)
      (Φ.flip.cocontinuous_right i j h) (Ψ.flip.functor i j h)
      (Ψ.flip.cocontinuous_left i j h) (Ψ.flip.cocontinuous_right i j h) _ _ _ _ _ _ _ _
      (fun b a ↦ e.iso h a b) (fun f _ _ g ↦ twoν_naturality e .swap h f g) Y X Z
  · have e₁ := pushRight_map (Φ.functor i j h) (Φ.cocontinuous_left i j h)
      (Ψ.functor i j h)
      (Ψ.cocontinuous_left i j h) (rightCp A B C .snd i j h) (rightCp A B C .both i j h)
      (rightCp A' B' C' .snd i j h) (rightCp A' B' C' .both i j h) (G.cocontinuous i j h)
      (H.cocontinuous i j h) (e.iso h) (e.iso_naturality h) Z X Y
    rw [← bimap_flip (rightCp A' B' C' .both i j h).act] at e₁
    exact e₁
  · have e₁ := pushRight_map (Φ.flip.functor i j h) (Φ.flip.cocontinuous_left i j h)
      (Ψ.flip.functor i j h) (Ψ.flip.cocontinuous_left i j h) (rightCp A B C .fst i j h)
      (rightCp A B C .both i j h) (rightCp A' B' C' .fst i j h) (rightCp A' B' C' .both i j h)
      (F.cocontinuous i j h) (H.cocontinuous i j h) (fun b a ↦ e.iso h a b)
      (fun f _ _ g ↦ twoν_naturality e .swap h f g) Z X Y
    rw [← bimap_flip (rightCp A' B' C' .both i j h).act] at e₁
    exact e₁

/-- The comparisons respect symmetry. -/
theorem twoν_σ (p₁ : TwoSplit t u w') (p₂ : TwoSplit u t w') {i j : P} (h : i ≤ j)
    (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h) :
    (twoν e p₁ h X Y).hom ≫ ((twoHom F G H w').app i j h).map (twoσ Φ p₁ p₂ h X Y).hom =
      (twoσ Ψ p₁ p₂ h _ _).hom ≫ (twoν e p₂ h Y X).hom := by
  cases p₁ <;> cases p₂
  · exact colourν_σ (baseHom F G H none) (.left false) (.left false) h X Y
  · next q => exact colourν_σ (partHom F G H q) (.left true) .right h X Y
  · next q => exact colourν_σ (partHom F G H q) .right (.left true) h X Y
  · exact (congrArg (_ ≫ ·) ((H.app i j h).map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (congrArg (_ ≫ ·) ((H.app i j h).map_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparisons respect the unit isomorphisms. -/
theorem twoν_υ (ht : t = none) (p : TwoSplit t u u) {i j : P} (h : i ≤ j)
    (X : (twoCollage A B C u).Cell i j h) :
    (twoProd Ψ p).map h (twoOneIso F G H ht h).hom (𝟙 _) ≫ (twoν e p h _ X).hom ≫
        ((twoHom F G H u).app i j h).map (twoυ Φ ht p h X).hom =
      (twoυ Ψ ht p h _).hom := by
  cases p
  exact colourν_υ (baseHom F G H u) rfl (.left u.isSome) h X

section Icon

variable {F' : CollageHom A A'} {G' : CollageHom B B'} {H' : CollageHom C C'}
  (η : F ⟶ F') (η' : G ⟶ G') (ζ : H ⟶ H')

/-- The icons of the parts. -/
abbrev partIcon : ∀ p, partHom F G H p ⟶ partHom F' G' H' p
  | .fst => η
  | .snd => η'
  | .both => ζ

/-- The icons of the base collages. -/
abbrev baseIcon : ∀ c, baseHom F G H c ⟶ baseHom F' G' H' c
  | none => 𝟙 (CollageHom.id (trivialCollage k P))
  | some p => partIcon η η' ζ p

/-- The icon of a colour of two points. -/
abbrev twoIcon (c : Option TwoPart) : twoHom F G H c ⟶ twoHom F' G' H' c :=
  colourIcon (baseIcon η η' ζ c) c.isSome

variable {η η' ζ}

/-- Compatible icons commute with the comparisons of products. -/
theorem twoIcon_ν (e' : CollageProductHom Φ Ψ F' G' H')
    (he : ∀ {i j : P} (h : i ≤ j) (X : A.Cell i j h) (Y : B.Cell i j h),
      (e.iso h X Y).hom ≫ (ζ.app i j h).app (Φ.obj h X Y) =
        Ψ.map h ((η.app i j h).app X) ((η'.app i j h).app Y) ≫ (e'.iso h X Y).hom)
    (p : TwoSplit t u w') {i j : P} (h : i ≤ j) (X : (twoCollage A B C t).Cell i j h)
    (Y : (twoCollage A B C u).Cell i j h) :
    (twoν e p h X Y).hom ≫ ((twoIcon η η' ζ w').app i j h).app ((twoProd Φ p).obj h X Y) =
      (twoProd Ψ p).map h (((twoIcon η η' ζ t).app i j h).app X)
          (((twoIcon η η' ζ u).app i j h).app Y) ≫ (twoν e' p h X Y).hom := by
  cases p
  · exact colourIcon_ν (baseIcon η η' ζ u) (.left u.isSome) h X Y
  · next q => exact colourIcon_ν (partIcon η η' ζ q) .right h X Y
  · exact he h X Y
  · exact (he h Y X).trans (congrArg (· ≫ _) (bimap_flip _ _ _).symm)

/-- Icons commute with the comparisons of units. -/
theorem twoIcon_one {c : Option TwoPart} (hc : c = none) {i j : P} (h : i ≤ j) :
    (twoOneIso F G H hc h).hom ≫
        ((twoIcon η η' ζ c).app i j h).app ((twoOne A B C hc).cell i j h) =
      (twoOneIso F' G' H' hc h).hom := by
  subst hc
  exact Category.id_comp _

end Icon

end BraidedDualizability.TensModel.UnitVect

end
