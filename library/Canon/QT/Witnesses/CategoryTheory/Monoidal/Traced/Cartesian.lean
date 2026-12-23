import Canon.CategoryTheory.Monoidal.Traced.Cartesian
import Canon.CategoryTheory.Monoidal.Traced.Cartesian.Sanity
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Data.Fintype.Sum

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Traced.Cartesian

open _root_.CategoryTheory Limits

universe u

/-- An object of `Rel`: a bundled type. -/
structure RelObj : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u

/-- A morphism of `Rel`: a relation between the carriers. -/
structure RelHom (X Y : RelObj.{u}) : Type u where
  /-- The relation. -/
  rel : X.carrier → Y.carrier → Prop

theorem RelHom.ext' {X Y : RelObj.{u}} {f g : RelHom X Y}
    (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g := by
  cases f; cases g
  congr
  funext x y
  exact propext (h x y)

instance : Category.{u} RelObj.{u} where
  Hom := RelHom
  id X := ⟨fun x y => x = y⟩
  comp f g := ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z⟩
  id_comp f := RelHom.ext' fun x y => by
    constructor
    · rintro ⟨_, rfl, h⟩; exact h
    · intro h; exact ⟨x, rfl, h⟩
  comp_id f := RelHom.ext' fun x y => by
    constructor
    · rintro ⟨_, h, rfl⟩; exact h
    · intro h; exact ⟨y, h, rfl⟩
  assoc f g h := RelHom.ext' fun x w => by
    constructor
    · rintro ⟨z, ⟨y, hf, hg⟩, hh⟩; exact ⟨y, hf, z, hg, hh⟩
    · rintro ⟨y, hf, z, hg, hh⟩; exact ⟨z, ⟨y, hf, hg⟩, hh⟩

namespace RelObj

variable {W X Y Z : RelObj.{u}}

/-- Extensionality for morphisms of `Rel`. -/
@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g :=
  RelHom.ext' h

theorem rel_congr {f g : X ⟶ Y} (h : f = g) (x : X.carrier) (y : Y.carrier) :
    f.rel x y ↔ g.rel x y := by rw [h]

@[simp] theorem rel_id (x y : X.carrier) : (𝟙 X : X ⟶ X).rel x y ↔ x = y := Iff.rfl

@[simp] theorem rel_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) (z : Z.carrier) :
    (f ≫ g).rel x z ↔ ∃ y, f.rel x y ∧ g.rel y z := Iff.rfl

/-- The graph of a function, as a morphism of `Rel`. -/
def ofFun (f : X.carrier → Y.carrier) : X ⟶ Y := ⟨fun x y => f x = y⟩

@[simp] theorem rel_ofFun (f : X.carrier → Y.carrier) (x : X.carrier) (y : Y.carrier) :
    (ofFun f).rel x y ↔ f x = y := Iff.rfl

/-- The empty relation is a zero morphism. -/
instance : HasZeroMorphisms RelObj.{u} where
  zero X Y := ⟨⟨fun _ _ => False⟩⟩
  comp_zero f Z := hom_ext fun x z => by
    constructor
    · rintro ⟨y, _, h⟩; exact h
    · intro h; exact False.elim h
  zero_comp := fun X {Y Z} f => hom_ext fun x z => by
    constructor
    · rintro ⟨y, h, _⟩; exact h
    · intro h; exact False.elim h

@[simp] theorem rel_zero (x : X.carrier) (y : Y.carrier) : (0 : X ⟶ Y).rel x y ↔ False :=
  Iff.rfl

/-- The disjoint union of two objects (reducible, so that `(sumObj X Y).carrier` unifies with
`X.carrier ⊕ Y.carrier` in `simp`). -/
abbrev sumObj (X Y : RelObj.{u}) : RelObj.{u} := ⟨X.carrier ⊕ Y.carrier⟩

/-- The left injection. -/
def sinl (X Y : RelObj.{u}) : X ⟶ sumObj X Y := ofFun Sum.inl

/-- The right injection. -/
def sinr (X Y : RelObj.{u}) : Y ⟶ sumObj X Y := ofFun Sum.inr

/-- The left projection (the converse of `sinl`). -/
def sfst (X Y : RelObj.{u}) : sumObj X Y ⟶ X := ⟨fun s x => s = Sum.inl x⟩

/-- The right projection (the converse of `sinr`). -/
def ssnd (X Y : RelObj.{u}) : sumObj X Y ⟶ Y := ⟨fun s y => s = Sum.inr y⟩

/-- Copairing. -/
def sdesc (f : X ⟶ W) (g : Y ⟶ W) : sumObj X Y ⟶ W :=
  ⟨fun s w => Sum.elim (fun x => f.rel x w) (fun y => g.rel y w) s⟩

/-- Pairing. -/
def slift (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ sumObj X Y :=
  ⟨fun w s => Sum.elim (fun x => f.rel w x) (fun y => g.rel w y) s⟩

@[simp] theorem rel_sinl (x : X.carrier) (s : X.carrier ⊕ Y.carrier) :
    (sinl X Y).rel x s ↔ Sum.inl x = s := Iff.rfl

@[simp] theorem rel_sinr (y : Y.carrier) (s : X.carrier ⊕ Y.carrier) :
    (sinr X Y).rel y s ↔ Sum.inr y = s := Iff.rfl

@[simp] theorem rel_sfst (s : X.carrier ⊕ Y.carrier) (x : X.carrier) :
    (sfst X Y).rel s x ↔ s = Sum.inl x := Iff.rfl

@[simp] theorem rel_ssnd (s : X.carrier ⊕ Y.carrier) (y : Y.carrier) :
    (ssnd X Y).rel s y ↔ s = Sum.inr y := Iff.rfl

@[simp] theorem rel_sdesc_inl (f : X ⟶ W) (g : Y ⟶ W) (x : X.carrier) (w : W.carrier) :
    (sdesc f g).rel (Sum.inl x) w ↔ f.rel x w := Iff.rfl

@[simp] theorem rel_sdesc_inr (f : X ⟶ W) (g : Y ⟶ W) (y : Y.carrier) (w : W.carrier) :
    (sdesc f g).rel (Sum.inr y) w ↔ g.rel y w := Iff.rfl

@[simp] theorem rel_slift_inl (f : W ⟶ X) (g : W ⟶ Y) (w : W.carrier) (x : X.carrier) :
    (slift f g).rel w (Sum.inl x) ↔ f.rel w x := Iff.rfl

@[simp] theorem rel_slift_inr (f : W ⟶ X) (g : W ⟶ Y) (w : W.carrier) (y : Y.carrier) :
    (slift f g).rel w (Sum.inr y) ↔ g.rel w y := Iff.rfl

@[simp] theorem sinl_sdesc (f : X ⟶ W) (g : Y ⟶ W) : sinl X Y ≫ sdesc f g = f :=
  hom_ext fun x w => by simp

@[simp] theorem sinr_sdesc (f : X ⟶ W) (g : Y ⟶ W) : sinr X Y ≫ sdesc f g = g :=
  hom_ext fun y w => by simp

@[simp] theorem slift_sfst (f : W ⟶ X) (g : W ⟶ Y) : slift f g ≫ sfst X Y = f :=
  hom_ext fun w x => by simp

@[simp] theorem slift_ssnd (f : W ⟶ X) (g : W ⟶ Y) : slift f g ≫ ssnd X Y = g :=
  hom_ext fun w y => by simp

theorem sdesc_ext {f g : sumObj X Y ⟶ W} (h₁ : sinl X Y ≫ f = sinl X Y ≫ g)
    (h₂ : sinr X Y ≫ f = sinr X Y ≫ g) : f = g := by
  ext s w
  cases s with
  | inl x => simpa using rel_congr h₁ x w
  | inr y => simpa using rel_congr h₂ y w

theorem slift_ext {f g : W ⟶ sumObj X Y} (h₁ : f ≫ sfst X Y = g ≫ sfst X Y)
    (h₂ : f ≫ ssnd X Y = g ≫ ssnd X Y) : f = g := by
  ext w s
  cases s with
  | inl x => simpa using rel_congr h₁ w x
  | inr y => simpa using rel_congr h₂ w y

/-- The disjoint union as a binary bicone. -/
def binaryBicone (X Y : RelObj.{u}) : BinaryBicone X Y where
  pt := sumObj X Y
  fst := sfst X Y
  snd := ssnd X Y
  inl := sinl X Y
  inr := sinr X Y
  inl_fst := hom_ext fun x x' => by simp
  inl_snd := hom_ext fun x y => by simp
  inr_fst := hom_ext fun y x => by simp
  inr_snd := hom_ext fun y y' => by simp

/-- The disjoint union is a biproduct. -/
def isBilimit (X Y : RelObj.{u}) : (binaryBicone X Y).IsBilimit where
  isLimit := BinaryFan.IsLimit.mk _ (fun f g => slift f g)
    (fun f g => slift_sfst f g) (fun f g => slift_ssnd f g)
    (fun f g m h₁ h₂ => by
      apply slift_ext
      · rw [slift_sfst]; exact h₁
      · rw [slift_ssnd]; exact h₂)
  isColimit := BinaryCofan.IsColimit.mk _ (fun f g => sdesc f g)
    (fun f g => sinl_sdesc f g) (fun f g => sinr_sdesc f g)
    (fun f g m h₁ h₂ => by
      apply sdesc_ext
      · rw [sinl_sdesc]; exact h₁
      · rw [sinr_sdesc]; exact h₂)

/-- The empty type. -/
def zeroObj : RelObj.{u} := ⟨PEmpty⟩

theorem isZero_zeroObj : IsZero zeroObj.{u} :=
  ⟨fun _ => ⟨⟨⟨⟨fun x _ => PEmpty.elim x⟩⟩, fun _ => hom_ext fun x _ => PEmpty.elim x⟩⟩,
    fun _ => ⟨⟨⟨⟨fun _ x => PEmpty.elim x⟩⟩, fun _ => hom_ext fun _ x => PEmpty.elim x⟩⟩⟩

instance relDagger : DaggerCategory RelObj.{u} where
  dagger f := ⟨fun y x => f.rel x y⟩
  dagger_id X := hom_ext fun x y => show y = x ↔ x = y from eq_comm
  dagger_comp f g := hom_ext fun z x => by
    constructor
    · rintro ⟨y, hf, hg⟩; exact ⟨y, hg, hf⟩
    · rintro ⟨y, hg, hf⟩; exact ⟨y, hf, hg⟩
  dagger_dagger f := hom_ext fun x y => Iff.rfl

@[simp] theorem rel_dagger (f : X ⟶ Y) (y : Y.carrier) (x : X.carrier) :
    (f†).rel y x ↔ f.rel x y := Iff.rfl

/-- `Rel` with the disjoint-union biproducts and the converse dagger is a dagger biproduct
category: `π₁† = ι₁` and `π₂† = ι₂` because `s = inl a ↔ inl a = s`.
See more: Selinger, A survey of graphical languages for monoidal categories, §7.6, unnumbered
definition (p. 56), with the biproducts of `Rel` of Example 5.21 (p. 40).
Catalogue: qt-def-dagger-biproduct-category. -/
def relDaggerBiproducts : DaggerBiproducts RelObj.{u} where
  zero := zeroObj
  isZero_zero := isZero_zeroObj
  biprod X Y := ⟨binaryBicone X Y, isBilimit X Y⟩
  dagger_fst _ _ := hom_ext fun x s => show s = Sum.inl x ↔ Sum.inl x = s from eq_comm
  dagger_snd _ _ := hom_ext fun y s => show s = Sum.inr y ↔ Sum.inr y = s from eq_comm

/-- The converse of the injection is the projection, `ι₁† = π₁`, on the chosen
biproducts of `relDaggerBiproducts` (Selinger's remark opening §7.6). -/
theorem relDaggerBiproducts_dagger_inl (X Y : RelObj.{u}) :
    ((relDaggerBiproducts.biprod X Y).bicone.inl)† = (relDaggerBiproducts.biprod X Y).bicone.fst :=
  hom_ext fun s x => show Sum.inl x = s ↔ s = Sum.inl x from eq_comm

/-- The two-element set as an object of `Rel`. -/
abbrev boolObj : RelObj.{0} := ⟨Bool⟩

/-- Test (non-degeneracy): the chosen biproduct of `Bool` with itself is the disjoint union
`Bool ⊕ Bool`, a four-element set — not isomorphic to `Bool` in `Rel`, so the model is not a
one-object category and `X ⊕ X ≠ X`. -/
theorem relDaggerBiproducts_biprod_bool :
    (DaggerBiproducts.biprod relDaggerBiproducts boolObj boolObj).bicone.pt = ⟨Bool ⊕ Bool⟩ ∧
      Fintype.card (Bool ⊕ Bool) = 4 :=
  ⟨rfl, by simp [Fintype.card_sum]⟩

/-- The zero object of the model is the empty type, so `Rel`'s zero object is not its
biproduct `Bool ⊕ Bool`. -/
theorem relDaggerBiproducts_zero :
    (relDaggerBiproducts : DaggerBiproducts RelObj.{0}).zero = ⟨PEmpty⟩ := rfl

end RelObj

end QT.Witnesses.CategoryTheory.Monoidal.Traced.Cartesian
