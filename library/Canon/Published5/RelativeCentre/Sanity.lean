import Canon.Lemmas.Bimod.HalfBraidingShift
import Canon.PrTensor.Centered
import Canon.Published5.RelativeCentre
import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.Sums.Basic

/-!
# Tests for the relative centre of a bimodule category

* For the regular bimodule category the relative centre is the centralizer of the image of the
  functor in the Drinfeld centre (`regularEquiv`). It contains the unit object (`exists_unit`), over
  the unit object it is the whole Drinfeld centre (`drinfeldEquiv`), and over the two copies of a
  braided category it is the Müger centre (`mugerEquiv`).
* For types with the cartesian product the half-braiding is the exchange of the factors, so that
  other isomorphisms allow no nonempty set (`types_braiding`, `types_central`). For types with a
  degree in a group it is an action of the group (`graded_mul`).
* For a set with commuting actions of a monoid the relative centre has the points on which the
  actions agree (`discrete_iff`).
* The centred bimodules of the Morita theory of braided tensor categories have a relative centre
  (`centeredEquiv`).
-/

namespace Published5.RelativeCentreSanity

open CategoryTheory MonoidalCategory TensorCat

universe v u

section Regular

variable {B : Type*} [Category B] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half-braidings of the objects `T b`, as isomorphisms on the regular bimodule category. -/
abbrev regular (T : B ⥤ Center C) (b : B) (m : C) : (T.obj b).1 ⊗ m ≅ m ⊗ (T.obj b).1 :=
  (T.obj b).2.β m

/-- An object `z` of the Drinfeld centre centralizes the objects `T b` exactly when the inverse of
its half-braiding with `T b` is the half-braiding of `T b` with `z`. -/
theorem centralizer_iff (T : B ⥤ Center C) (z : Center C) :
    centralizer (fun w => ∃ b, T.obj b = w) z ↔
      ∀ b, (z.2.β (T.obj b).1).symm = regular T b z.1 := by
  have h (b : B) : Centralize z (T.obj b) ↔ (z.2.β (T.obj b).1).symm = regular T b z.1 := by
    rw [Centralize, Center.ext_iff, Iso.ext_iff]
    change (z.2.β _).hom ≫ ((T.obj b).2.β _).hom = 𝟙 _ ↔ (z.2.β _).inv = _
    rw [Iso.hom_comp_eq_id, eq_comm]
  simp [centralizer, h]

/-- For the regular bimodule category the relative centre consists of the objects of the Drinfeld
centre whose half-braiding on the objects `T b` is the inverse of that of `T b`. The isomorphisms
`c ⊗ m ≅ m ⊗ c` are the inverses of the half-braiding of the object `m` of the Drinfeld centre. -/
def regularEquiv (T : B ⥤ Center C) : RelativeCentre (M := C) T (regular T) ≃
    (centralizer fun w => ∃ b, T.obj b = w).FullSubcategory where
  toFun x := ⟨⟨x.obj,
    { β := fun c => (x.braiding c).symm
      monoidal := fun c d => by
        have h : x.braiding (c ⊗ d) = α_ c d x.obj ≪≫ whiskerLeftIso c (x.braiding d) ≪≫
            (α_ c x.obj d).symm ≪≫ whiskerRightIso (x.braiding c) d ≪≫ α_ x.obj c d :=
          Iso.ext (x.tensor c d)
        rw [h]
        simp
      naturality := fun {c d} f => by
        have h : f ▷ x.obj ≫ (x.braiding d).hom = (x.braiding c).hom ≫ x.obj ◁ f :=
          x.naturality f
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← reassoc_of% h]
        simp }⟩, (centralizer_iff T _).2 fun b => x.central b⟩
  invFun z :=
    { obj := z.1.1
      braiding := fun c => (z.1.2.β c).symm
      naturality := fun f => z.1.2.naturality_inv f
      tensor := fun c d => z.1.2.monoidal_inv c d
      central := fun b => (centralizer_iff T _).1 z.2 b }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The unit object lies in the centre relative to any functor. -/
theorem exists_unit (T : B ⥤ Center C) :
    ∃ x : RelativeCentre (M := C) T (regular T), x.obj = 𝟙_ C :=
  ⟨(regularEquiv T).symm ⟨𝟙_ (Center C), fun w _ => by simp [Centralize]⟩, rfl⟩

/-- The centre relative to the unit object is the whole Drinfeld centre. -/
noncomputable def drinfeldEquiv : RelativeCentre (M := C)
    ((Functor.const (Discrete PUnit)).obj (𝟙_ (Center C))) (regular _) ≃ Center C where
  toFun x := (regularEquiv _ x).obj
  invFun z := (regularEquiv _).symm ⟨z, by rintro w ⟨_, rfl⟩; simp [Centralize]⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Regular

section Muger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable (C) in
/-- The two functors from a braided category to its Drinfeld centre, given by the braiding and by
its reverse. -/
def twoSided : C ⊕ C ⥤ Center C :=
  (Center.ofBraided C).sum' (@Center.ofBraided C _ _ (reverseBraiding C))

/-- The centre of a braided category relative to the two copies of the category is its Müger
centre. -/
def mugerEquiv : RelativeCentre (M := C) (twoSided C) (regular (twoSided C)) ≃
    (mugerCenter C).FullSubcategory where
  toFun x := ⟨x.obj, fun c _ => by
    have h : β_ c x.obj = (β_ x.obj c).symm :=
      (x.central (.inl c)).symm.trans (x.central (.inr c))
    rw [Centralize, h]
    exact Iso.hom_inv_id _⟩
  invFun x :=
    { obj := x.1
      braiding := fun c => β_ c x.1
      naturality := fun f => BraidedCategory.braiding_naturality_left f x.1
      tensor := fun c d => BraidedCategory.braiding_tensor_left_hom c d x.1
      central := by
        rintro (c | c)
        · rfl
        · have h : (β_ x.1 c).hom ≫ (β_ c x.1).hom = 𝟙 _ := x.2 c trivial
          ext
          exact (Iso.hom_comp_eq_id _).1 h }
  left_inv := by
    rintro ⟨x, γ, _, _, hγ⟩
    obtain rfl : γ = fun c => β_ c x := funext fun c => hγ (.inl c)
    rfl
  right_inv _ := rfl

end Muger

section Types

variable {B : Type} [SmallCategory B] {T : B ⥤ Center Type}
  {τ : (b : B) → (m : Type) → ((T.obj b).1 ⊗ m ≅ m ⊗ (T.obj b).1)}

/-- In the category of types every half-braiding is the exchange of the two factors. -/
theorem types_braiding (x : RelativeCentre (M := Type) T τ) (c : Type) (a : c) (m : x.obj) :
    (x.braiding c).hom (a, m) = (m, a) := by
  have h1 : (↾fun _ : PUnit => a) ▷ x.obj ≫ (x.braiding c).hom =
      (x.braiding (𝟙_ Type)).hom ≫ x.obj ◁ (↾fun _ => a) := x.naturality _
  have h2 : (x.braiding (𝟙_ Type)).hom = (λ_ x.obj).hom ≫ (ρ_ x.obj).inv := x.braiding_unit
  rw [h2] at h1
  exact congr($h1 (PUnit.unit, m))

/-- In the category of types the relative centre has an object on a set only if the given
isomorphisms for this set are the exchange of the two factors. -/
theorem types_central (x : RelativeCentre (M := Type) T τ) (b : B) (a : (T.obj b).1) (m : x.obj) :
    (τ b x.obj).hom (a, m) = (m, a) := by
  rw [← x.central]
  exact types_braiding x _ a m

end Types

section Graded

variable {B : Type} [SmallCategory B] {G : Type} [Group G] {T : B ⥤ Center (Discrete G × Type)}
  {τ : (b : B) → (m : Discrete G × Type) → ((T.obj b).1 ⊗ m ≅ m ⊗ (T.obj b).1)}

/-- For types with a degree in a group the half-braiding of an object is an action of the group. -/
theorem graded_mul (x : RelativeCentre (M := Discrete G × Type) T τ) (g h : G) (m : x.obj.2) :
    ((x.braiding (⟨g * h⟩, PUnit)).hom.2 (PUnit.unit, m)).1 =
      ((x.braiding (⟨g⟩, PUnit)).hom.2
        (PUnit.unit, ((x.braiding (⟨h⟩, PUnit)).hom.2 (PUnit.unit, m)).1)).1 := by
  let p : ((⟨g * h⟩, PUnit) : Discrete G × Type) ⟶ (⟨g⟩, PUnit) ⊗ (⟨h⟩, PUnit) :=
    (𝟙 _, ↾fun _ => (PUnit.unit, PUnit.unit))
  have h1 := congrArg Prod.snd (x.naturality p)
  rw [x.tensor] at h1
  exact (congrArg Prod.fst congr($h1 (PUnit.unit, m))).symm

end Graded

section Discrete

open scoped MonoidalLeftAction MonoidalRightAction

variable {G X : Type u} [Monoid G] [MulAction G X] [MulAction Gᵐᵒᵖ X]

/-- A monoid acts on a set with a left action, both taken as discrete categories. -/
local instance discreteLeft : MonoidalLeftAction (Discrete G) (Discrete X) where
  actionObj g x := ⟨g.as • x.as⟩
  actionHomLeft f x := eqToHom (by rw [Discrete.eq_of_hom f])
  actionHomRight g _ _ f := eqToHom (by rw [Discrete.eq_of_hom f])
  actionAssocIso g h x := Discrete.eqToIso (mul_smul g.as h.as x.as)
  actionUnitIso x := Discrete.eqToIso (one_smul G x.as)

/-- A monoid acts on a set with a right action, both taken as discrete categories. -/
local instance discreteRight : MonoidalRightAction (Discrete G) (Discrete X) where
  actionObj x g := ⟨MulOpposite.op g.as • x.as⟩
  actionHomRight x _ _ f := eqToHom (by rw [Discrete.eq_of_hom f])
  actionHomLeft f g := eqToHom (by rw [Discrete.eq_of_hom f])
  actionAssocIso x g h := Discrete.eqToIso (mul_smul (MulOpposite.op h.as) (.op g.as) x.as)
  actionUnitIso x := Discrete.eqToIso (one_smul Gᵐᵒᵖ x.as)

variable [SMulCommClass G Gᵐᵒᵖ X]

/-- A set with commuting actions of a monoid from both sides is a bimodule category. -/
local instance discreteBimodule : BimoduleCategory (Discrete G) (Discrete G) (Discrete X) where
  middleAssocIso g x h := Discrete.eqToIso (smul_comm g.as (MulOpposite.op h.as) x.as).symm
  middleAssocIso_hom_naturality _ _ _ := Subsingleton.elim _ _
  pentagon_left _ _ _ _ := Subsingleton.elim _ _
  pentagon_right _ _ _ _ := Subsingleton.elim _ _
  triangle_left _ _ := Subsingleton.elim _ _
  triangle_right _ _ := Subsingleton.elim _ _

/-- In the discrete bimodule category of a set with commuting left and right actions of a monoid,
the points underlying objects of a relative centre are those on which the two actions agree. -/
theorem discrete_iff {B : Type*} [Category B] {T : B ⥤ Center (Discrete G)}
    {τ : (b : B) → (m : Discrete X) → ((T.obj b).1 ⊙ₗ m ≅ m ⊙ᵣ (T.obj b).1)} (p : X) :
    (∃ x : RelativeCentre T τ, x.obj.as = p) ↔
      ∀ g : G, g • p = MulOpposite.op g • p := by
  constructor
  · rintro ⟨x, rfl⟩ g
    exact Discrete.eq_of_hom (x.braiding ⟨g⟩).hom
  · intro h
    exact ⟨{
      obj := ⟨p⟩
      braiding := fun c => Discrete.eqToIso (h c.as)
      naturality := fun _ => Subsingleton.elim _ _
      tensor := fun _ _ => Subsingleton.elim _ _
      central := fun _ => Subsingleton.elim _ _ }, rfl⟩

end Discrete

section Centered

variable {k : Type u} [Field k] {A A' : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A A')

/-- The centred structure of a centred bimodule category over a central algebra is a family of
isomorphisms as needed for the relative centre. For the central algebra itself the relative centre
consists of the objects of its Drinfeld centre that centralize the image of the central functor. -/
def centeredEquiv : RelativeCentre C.functor (PrTensor.CenteredBimod.regular C).centering ≃
    (centralizer fun w => ∃ p, C.functor.obj p = w).FullSubcategory :=
  regularEquiv C.functor

end Centered

end Published5.RelativeCentreSanity
