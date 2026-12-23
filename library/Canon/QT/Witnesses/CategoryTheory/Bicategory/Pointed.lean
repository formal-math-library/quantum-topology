import Canon.CategoryTheory.Bicategory.Pointed
import Canon.CategoryTheory.Bicategory.Pointed.Sanity
import Mathlib.Data.ZMod.Basic

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace QT.Witnesses.CategoryTheory.Bicategory.Pointed

open _root_.CategoryTheory _root_.CategoryTheory.Bicategory
open _root_.CategoryTheory.PointedPseudofunctor
open scoped Pseudofunctor.StrongTrans

/-- The two objects. -/
inductive TwoObj : Type where
  /-- The first object, the basepoint. -/
  | zero : TwoObj
  /-- The second object. -/
  | one : TwoObj

/-- `TwoObj` really has two objects. -/
theorem twoObj_zero_ne_one : TwoObj.zero ≠ TwoObj.one := nofun

/-- The 1-cells of every hom-category: `ℤ/4` under addition. -/
def Cell1 : Type := ZMod 4

instance : AddCommGroup Cell1 := inferInstanceAs (AddCommGroup (ZMod 4))
instance : DecidableEq Cell1 := inferInstanceAs (DecidableEq (ZMod 4))
instance : Fintype Cell1 := inferInstanceAs (Fintype (ZMod 4))

/-- The 2-cells `f ⟶ g`: elements of `ZMod 5`, zero unless `f = g`. -/
@[ext]
structure Cell2 (f g : Cell1) : Type where
  /-- The scalar. -/
  val : ZMod 5
  eq_zero : f ≠ g → val = 0

/-- The character `χ : ℤ/4 → (ZMod 5)ˣ`, `χ(g) = 2 ^ g`. -/
def chi (g : Cell1) : ZMod 5 := 2 ^ (show ZMod 4 from g).val

theorem chi_mul_chi_neg : ∀ g : Cell1, chi g * chi (-g) = 1 := by decide

theorem chi_neg_mul_chi : ∀ g : Cell1, chi (-g) * chi g = 1 := by decide

/-- The 2-cells under multiplication. -/
instance : Category Cell1 where
  Hom := Cell2
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {f g h} x y := ⟨x.val * y.val, fun hfh => by
    by_cases hfg : f = g
    · subst hfg; rw [y.eq_zero hfh, mul_zero]
    · rw [x.eq_zero hfg, zero_mul]⟩
  id_comp x := Cell2.ext (one_mul x.val)
  comp_id x := Cell2.ext (mul_one x.val)
  assoc x y z := Cell2.ext (mul_assoc x.val y.val z.val)

/-- The structural 2-cell `1` between equal 1-cells. -/
def oneIso {f g : Cell1} (h : f = g) : f ≅ g where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext (mul_one 1)
  inv_hom_id := Cell2.ext (mul_one 1)

/-- An invertible scalar `u` (inverse `v`) as a 2-isomorphism between equal 1-cells. -/
def scalarIso {f g : Cell1} (h : f = g) (u v : ZMod 5) (huv : u * v = 1) (hvu : v * u = 1) :
    f ≅ g where
  hom := ⟨u, fun h' => absurd h h'⟩
  inv := ⟨v, fun h' => absurd h.symm h'⟩
  hom_inv_id := Cell2.ext huv
  inv_hom_id := Cell2.ext hvu

/-- Left whiskering: the identity on scalars. -/
def whiskerL (f : Cell1) {g h : Cell1} (η : g ⟶ h) : (f + g ⟶ f + h) :=
  Cell2.mk (Cell2.val η) (fun hne => Cell2.eq_zero η fun e => hne (congrArg (f + ·) e))

/-- Right whiskering: the identity on scalars. -/
def whiskerR {f g : Cell1} (η : f ⟶ g) (h : Cell1) : (f + h ⟶ g + h) :=
  Cell2.mk (Cell2.val η) (fun hne => Cell2.eq_zero η fun e => hne (congrArg (· + h) e))

theorem eq_one_mul_mul_one' (x : ZMod 5) : x = 1 * (x * 1) := by rw [one_mul, mul_one]

/-- The two-object `Vec_{ℤ/4}`: every hom-category is `Cell1` with 2-cells `Cell2`, all
constraints `1`. -/
instance : Bicategory TwoObj where
  Hom _ _ := Cell1
  id _ := (0 : Cell1)
  comp f g := (f + g : Cell1)
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := oneIso (add_assoc f g h)
  leftUnitor f := oneIso (zero_add f)
  rightUnitor f := oneIso (add_zero f)
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  comp_whiskerLeft _ _ _ _ η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whiskerRight_comp η _ _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_assoc _ _ _ η _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  whisker_exchange η θ := Cell2.ext (mul_comm (Cell2.val θ) (Cell2.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Model: the two-object `Vec_{ℤ/4}` pointed at `zero` (Schommer-Pries, Dualizability,
Remark 2.9; thesis p. 249). -/
instance pointedTwoObj : _root_.CategoryTheory.Bicategory.Pointed TwoObj := ⟨TwoObj.zero⟩

/-- The basepoint is `zero`. -/
theorem pt_twoObj : (_root_.CategoryTheory.Bicategory.Pointed.pt : TwoObj) = TwoObj.zero := rfl

/-- The pointed bicategory is not locally discrete — a 2-cell on `𝟙 zero` other than
the identity (the scalar `2`). -/
theorem exists_two_cell_ne_id : ∃ η : 𝟙 TwoObj.zero ⟶ 𝟙 TwoObj.zero, η ≠ 𝟙 (𝟙 TwoObj.zero) :=
  ⟨⟨2, fun h => absurd rfl h⟩, fun h => absurd (congrArg Cell2.val h) (by decide)⟩

/-- The same bicategory, to be pointed at `one`. -/
def TwoObjOne : Type := TwoObj

instance : Bicategory TwoObjOne := inferInstanceAs (Bicategory TwoObj)

/-- Model: the two-object `Vec_{ℤ/4}` pointed at `one`. -/
instance pointedTwoObjOne : _root_.CategoryTheory.Bicategory.Pointed TwoObjOne :=
  ⟨(TwoObj.one : TwoObj)⟩

/-- The swap on objects. -/
def swapObj : TwoObj → TwoObjOne
  | .zero => (TwoObj.one : TwoObj)
  | .one => (TwoObj.zero : TwoObj)

theorem one_eq_five : (1 : ZMod 5) = 1 * (1 * (1 * (1 * 1))) := by decide

theorem one_eq_three : (1 : ZMod 5) = 1 * (1 * 1) := by decide

theorem add_zero_eq_zero_add (f : Cell1) : f + 0 = 0 + f := (add_zero f).trans (zero_add f).symm

/-- Model: the object swap `zero ↔ one`, the identity on 1-cells and 2-cells — a pointed
homomorphism `F(p_A) = p_B` between two different pointed bicategories (thesis p. 250). -/
def swap : PointedPseudofunctor TwoObj TwoObjOne where
  obj := swapObj
  map f := f
  map₂ x := x
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ η := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  map₂_whisker_right η _ := Cell2.ext (eq_one_mul_mul_one' (Cell2.val η))
  map₂_associator _ _ _ := Cell2.ext one_eq_five
  map₂_left_unitor _ := Cell2.ext one_eq_three
  map₂_right_unitor _ := Cell2.ext one_eq_three
  map_pt := rfl

/-- The swap moves the basepoint `zero` to `one` and is not the identity on objects. -/
theorem swap_obj_zero : swap.obj TwoObj.zero = (TwoObj.one : TwoObj) := rfl

/-- A 2-cell between equal 1-cells commutes with every scalar family; between distinct 1-cells
it is zero, so both sides vanish. -/
theorem val_mul_comm {f g : Cell1} (η : Cell2 f g) (c : Cell1 → ZMod 5) :
    η.val * c g = c f * η.val := by
  by_cases h : f = g
  · subst h; exact mul_comm _ _
  · rw [η.eq_zero h, zero_mul, mul_zero]

/-- Pointed transformations `swap → swap` with identity components and invertible scalar
structure 2-cells `c p q f : swap f ∘ I ⇒ I ∘ swap f` (inverses `d p q f`); the hypotheses are
the transformation axioms on the scalars. -/
def scalarTrans (c d : TwoObj → TwoObj → Cell1 → ZMod 5)
    (hcd : ∀ p q f, c p q f * d p q f = 1) (hdc : ∀ p q f, d p q f * c p q f = 1)
    (hid : ∀ p, c p p 0 * 1 = 1 * (1 * 1))
    (hcomp : ∀ p q r f g, c p r (f + g) * 1 = 1 * (1 * (c q r g * (1 * (c p q f * 1))))) :
    PointedTrans swap swap where
  app p := 𝟙 (swap.obj p)
  naturality := fun {p q} f =>
    scalarIso (add_zero_eq_zero_add f) (c p q f) (d p q f) (hcd p q f) (hdc p q f)
  naturality_naturality := fun {p q f g} η => Cell2.ext (val_mul_comm η (c p q))
  naturality_id p := Cell2.ext (hid p)
  naturality_comp := fun {p q r} f g => Cell2.ext (hcomp p q r f g)
  app_pt := (eqToHom_refl _ _).symm

/-- Model: the pointed transformation `swap → swap` with identity components and structure
2-cells the character `χ(f) = 2^f` (thesis p. 251: `σ_{p_A} = I_{p_B}`). -/
def chiTrans : PointedTrans swap swap :=
  scalarTrans (fun _ _ f => chi f) (fun _ _ f => chi (-f))
    (fun _ _ f => chi_mul_chi_neg f) (fun _ _ f => chi_neg_mul_chi f)
    (fun _ => by decide) (fun _ _ _ => by decide)

/-- The scalars `u = (1, 2)` on the objects. -/
def u : TwoObj → ZMod 5
  | .zero => 1
  | .one => 2

/-- The inverses `u⁻¹ = (1, 3)`. -/
def uInv : TwoObj → ZMod 5
  | .zero => 1
  | .one => 3

/-- The pointed transformation `swap → swap` with structure 2-cells `χ(f) · u(q) · u(p)⁻¹`
on `f : p ⟶ q` (the coboundary twist of `chiTrans`). -/
def twistTrans : PointedTrans swap swap :=
  scalarTrans (fun p q f => chi f * u q * uInv p) (fun p q f => chi (-f) * uInv q * u p)
    (fun p q => by cases p <;> cases q <;> decide)
    (fun p q => by cases p <;> cases q <;> decide)
    (fun p => by cases p <;> decide)
    (fun p q r => by cases p <;> cases q <;> cases r <;> decide)

/-- The 1-cell `1 : zero ⟶ one`. -/
def oneTwo : TwoObj.zero ⟶ TwoObj.one := (1 : ZMod 4)

/-- The component of `chiTrans` at the basepoint is the identity 1-cell. -/
theorem chiTrans_app_zero : chiTrans.app TwoObj.zero = 𝟙 (swap.obj TwoObj.zero) := rfl

/-- The structure 2-cell of `chiTrans` on `1 : zero ⟶ one` is the scalar `2`. -/
theorem val_chiTrans_naturality : Cell2.val (chiTrans.naturality oneTwo).hom = 2 := by decide

/-- `chiTrans` is not the identity transformation (whose structure 2-cells are `1`). -/
theorem chiTrans_ne_id : chiTrans ≠ PointedTrans.id swap := fun h =>
  absurd (congrArg (fun σ : PointedTrans swap swap => Cell2.val (σ.naturality oneTwo).hom) h)
    (by decide)

/-- `twistTrans ≠ chiTrans` (structure 2-cells `4` and `2` on `1 : zero ⟶ one`). -/
theorem twistTrans_ne_chiTrans : twistTrans ≠ chiTrans := fun h =>
  absurd (congrArg (fun σ : PointedTrans swap swap => Cell2.val (σ.naturality oneTwo).hom) h)
    (by decide)

theorem twist_nat (p q : TwoObj) : ∀ f : Cell1, u q * chi f = chi f * u q * uInv p * u p := by
  cases p <;> cases q <;> decide

/-- Model: the pointed modification `twistTrans → chiTrans` with components `u(zero) = 1`
(the identity 2-cell of `I_{p_B}`, thesis p. 252) and `u(one) = 2`. -/
def twistMod : PointedModification twistTrans chiTrans where
  app p := ⟨u p, fun h => absurd rfl h⟩
  naturality := fun {p q} f => Cell2.ext (twist_nat p q f)
  app_pt := Cell2.ext rfl

/-- The component of `twistMod` at `one` is the scalar `2`. -/
theorem val_twistMod_app_one : Cell2.val (twistMod.app TwoObj.one) = 2 := rfl

/-- `twistMod` is not an identity modification — its component at `one` is not an
identity 2-cell. -/
theorem twistMod_app_one_ne_id : twistMod.app TwoObj.one ≠ 𝟙 _ := fun h =>
  absurd (congrArg Cell2.val h) (by decide)

section Thin

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [_root_.CategoryTheory.Bicategory.Pointed A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [_root_.CategoryTheory.Bicategory.Pointed B]
  [∀ (a b : B) (f g : a ⟶ b), Subsingleton (f ⟶ g)]

/-- With unique 2-cells in `B`, pointed modifications with the same endpoints are equal. -/
theorem thin_ext {F G : PointedPseudofunctor A B} {σ θ : PointedTrans F G}
    (Γ Δ : PointedModification σ θ) : Γ = Δ :=
  pointedModification_ext fun _ => Subsingleton.elim _ _

omit [_root_.CategoryTheory.Bicategory.Pointed A] [_root_.CategoryTheory.Bicategory.Pointed B] in
/-- With unique 2-cells in `B`, modifications with the same endpoints are equal. -/
theorem thin_modification_ext {F G : Pseudofunctor A B} {τ τ' : Pseudofunctor.StrongTrans F G}
    (Γ Δ : Pseudofunctor.StrongTrans.Modification τ τ') : Γ = Δ :=
  Pseudofunctor.StrongTrans.Modification.ext (funext fun _ => Subsingleton.elim _ _)

/-- With unique 2-cells in `B`, every modification between pointed transformations is pointed. -/
def mkMod {F G : PointedPseudofunctor A B} {σ θ : PointedTrans F G}
    (Γ : Pseudofunctor.StrongTrans.Modification σ.toStrongTrans θ.toStrongTrans) :
    PointedModification σ θ where
  toModification := Γ
  app_pt := Subsingleton.elim _ _

/-- The hom-category of `Bicat∗(A, B)`: pointed modifications under vertical composition. -/
instance thinHomCategory (F G : PointedPseudofunctor A B) : Category (PointedTrans F G) where
  Hom σ θ := PointedModification σ θ
  id σ := PointedModification.id σ
  comp Γ Δ := Γ.vcomp Δ
  id_comp _ := thin_ext _ _
  comp_id _ := thin_ext _ _
  assoc _ _ _ := thin_ext _ _

/-- An isomorphism of `Bicat(A, B)` between pointed transformations, as an isomorphism of the
hom-category of `Bicat∗(A, B)`. -/
def thinIso {F G : PointedPseudofunctor A B} {σ θ : PointedTrans F G}
    (e : Iso (C := F.toPseudofunctor ⟶ G.toPseudofunctor) σ.toStrongTrans θ.toStrongTrans) :
    σ ≅ θ where
  hom := mkMod e.hom.as
  inv := mkMod e.inv.as
  hom_inv_id := thin_ext _ _
  inv_hom_id := thin_ext _ _

variable (A B) in
/-- The bicategory `Bicat∗(A, B)` of the source (thesis p. 253) when the 2-cells of `B` are
unique: pointed homomorphisms, pointed transformations under pointed composition, pointed
modifications under vertical and pointed horizontal composition, with the transported associator
and unitors; every 2-cell equation holds because the 2-cells are unique. -/
@[instance_reducible]
noncomputable def thinBicategory : Bicategory (PointedPseudofunctor A B) where
  Hom F G := PointedTrans F G
  id F := PointedTrans.id F
  comp σ θ := σ.pointedComp θ
  homCategory F G := thinHomCategory F G
  whiskerLeft σ _ _ Δ := (PointedModification.id σ).pointedHComp Δ
  whiskerRight Γ θ := Γ.pointedHComp (PointedModification.id θ)
  associator σ θ κ := thinIso (σ.pointedAssociator θ κ)
  leftUnitor σ := thinIso σ.pointedLeftUnitor
  rightUnitor σ := thinIso σ.pointedRightUnitor
  whiskerLeft_id _ _ := thin_ext _ _
  whiskerLeft_comp _ _ _ _ _ _ := thin_ext _ _
  id_whiskerLeft _ := thin_ext _ _
  comp_whiskerLeft _ _ _ _ _ := thin_ext _ _
  id_whiskerRight _ _ := thin_ext _ _
  comp_whiskerRight _ _ _ := thin_ext _ _
  whiskerRight_id _ := thin_ext _ _
  whiskerRight_comp _ _ _ := thin_ext _ _
  whisker_assoc _ _ _ _ _ := thin_ext _ _
  whisker_exchange _ _ := thin_ext _ _
  pentagon _ _ _ _ := thin_ext _ _
  triangle _ _ := thin_ext _ _

variable (A B) in
/-- `Bicat∗(A, B)` as a `PointedBicat` when the 2-cells of `B` are unique: the identifications
of 1-cells with pointed transformations and of 2-cells with pointed modifications are the
identity; composition, identities, horizontal composition, associator and unitors are the
module's by definition. -/
noncomputable def thinPointedBicat : PointedBicat A B where
  str := thinBicategory A B
  homEquiv _ _ := Equiv.refl _
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl
  hom₂Equiv _ _ := Equiv.refl _
  hom₂Equiv_comp _ _ := rfl
  hom₂Equiv_hcomp _ _ := heq_of_eq (thin_ext _ _)
  hom₂Equiv_associator _ _ _ := heq_of_eq (thin_modification_ext _ _)
  hom₂Equiv_leftUnitor _ := heq_of_eq (thin_modification_ext _ _)
  hom₂Equiv_rightUnitor _ := heq_of_eq (thin_modification_ext _ _)

end Thin

/-- The two points of the 0-sphere. -/
inductive Sphere0 : Type where
  /-- The basepoint. -/
  | pt : Sphere0
  /-- The other point. -/
  | a : Sphere0

/-- The pointed 0-sphere: the locally discrete bicategory on the discrete two-object category
(two objects, identity cells only), pointed at `pt`. -/
abbrev Sph0 : Type := LocallyDiscrete (Discrete Sphere0)

/-- Model: the pointed 0-sphere. -/
instance pointedSph0 : _root_.CategoryTheory.Bicategory.Pointed Sph0 := ⟨⟨⟨Sphere0.pt⟩⟩⟩

/-- The two-object thin category with every hom-set `ℤ/4` under addition. -/
inductive ThinTwo : Type where
  /-- The first object, the basepoint. -/
  | x : ThinTwo
  /-- The second object. -/
  | y : ThinTwo

instance : Category ThinTwo where
  Hom _ _ := ZMod 4
  id _ := 0
  comp f g := f + g
  id_comp f := zero_add f
  comp_id f := add_zero f
  assoc f g h := add_assoc f g h

/-- The locally discrete bicategory on `ThinTwo` (two objects, 1-cells `ℤ/4`, unique 2-cells),
pointed at `x`. -/
abbrev ThinB : Type := LocallyDiscrete ThinTwo

/-- Model: `ThinB` pointed at `x`. -/
instance pointedThinB : _root_.CategoryTheory.Bicategory.Pointed ThinB := ⟨⟨ThinTwo.x⟩⟩

/-- The 1-cell `1 : x ⟶ x` of `ThinB`. -/
def xLoop : (⟨ThinTwo.x⟩ : ThinB) ⟶ ⟨ThinTwo.x⟩ := ⟨(1 : ZMod 4)⟩

/-- Components `pt ↦ 𝟙`, `a ↦ xLoop`. -/
def loopApp : Sph0 → ((⟨ThinTwo.x⟩ : ThinB) ⟶ ⟨ThinTwo.x⟩)
  | ⟨⟨.pt⟩⟩ => 𝟙 _
  | ⟨⟨.a⟩⟩ => xLoop

/-- Model: a non-identity pointed transformation of the constant pointed homomorphism
`Sph0 → ThinB` at `x`: `σ_pt = I_x`, `σ_a = 1 : x ⟶ x`. -/
def loopTrans : PointedTrans (const Sph0 ThinB) (const Sph0 ThinB) where
  app a := loopApp a
  naturality := fun {a b} f => eqToIso (by
    obtain ⟨⟨s⟩⟩ := a
    obtain ⟨⟨t⟩⟩ := b
    obtain rfl : s = t := Discrete.eq_of_hom f.as
    exact Discrete.ext ((Category.id_comp _).trans (Category.comp_id _).symm))
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _
  app_pt := (eqToHom_refl _ _).symm

/-- `loopTrans` is not the identity transformation (its component at `a` is `1 ≠ 0`). -/
theorem loopTrans_ne_id : loopTrans ≠ PointedTrans.id (const Sph0 ThinB) := fun h =>
  absurd (congrArg (fun σ : PointedTrans (const Sph0 ThinB) (const Sph0 ThinB) =>
    Discrete.as (σ.app ⟨⟨Sphere0.a⟩⟩)) h) (by show ¬ ((1 : ZMod 4) = 0); decide)

/-- Model: `Bicat∗(S⁰, ThinB)`, the pointed bicategory of pointed homomorphisms from the pointed
0-sphere to `ThinB` (thesis p. 253); its 1-cells `F → F` at the constant `F` are the 1-cells
`x ⟶ x` of `ThinB`, so it has non-identity 1-cells (`loopTrans`). -/
noncomputable def sphereThinBicat : PointedBicat Sph0 ThinB := thinPointedBicat Sph0 ThinB

/-- Model: `Bicat∗(TwoObj, ThinB)` for the two-object `Vec_{ℤ/4}` source. -/
noncomputable def vecThinBicat : PointedBicat TwoObj ThinB := thinPointedBicat TwoObj ThinB

/-- `Bicat∗(S⁰, ThinB)` has a non-identity 1-morphism, the one corresponding to
`loopTrans` under the module's identification of 1-cells with pointed transformations. -/
theorem sphereThinBicat_exists_ne_id :
    letI := sphereThinBicat.str
    ∃ σ : const Sph0 ThinB ⟶ const Sph0 ThinB, σ ≠ 𝟙 (const Sph0 ThinB) := by
  refine ⟨(sphereThinBicat.homEquiv _ _).symm loopTrans, fun h => loopTrans_ne_id ?_⟩
  rw [← sphereThinBicat.homEquiv_id, ← h, Equiv.apply_symm_apply]

end QT.Witnesses.CategoryTheory.Bicategory.Pointed
