import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.Lemmas.TensorCat.Pointed
import Canon.Lemmas.TensorCat.PointedLinear
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.Center.HalfBraidingOfFamily
import Canon.Lemmas.Center.Induction
import Canon.Lemmas.DrinfeldCenter.Dual
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Tests for the Drinfeld centre

* The centre is Mathlib's centre; its objects are the pairs of an object and a half-braiding,
  its morphisms are the morphisms that commute with the half-braidings.
* The half-braiding at the unit object and at a tensor product, the tensor product, the unit and
  the braiding of the centre.
* In a braided category every object has the half-braiding given by the braiding.
* The linear structure of the centre: zero, sums, negatives and scalar multiples of morphisms
  lie over those of the underlying morphisms; it is the only structure for which the forgetful
  functor is additive and linear; the morphisms of the centre form the subspace of the
  morphisms that commute with the half-braidings; the tensor product of the centre is
  bilinear; sums and multiples of scalars in the centre of a pointed category, where the
  endomorphisms of an object of the centre are the scalars; letting the scalars act through a
  ring endomorphism that moves a scalar, such as complex conjugation, is another linear
  structure on a centre.
* Inherited structures: the structure of the centre is inherited from the category, it is the
  only inherited pair of an additive and a linear structure, being inherited means that the
  forgetful functor is additive and linear, and the conjugate-linear structure over the complex
  numbers is not inherited.
* The pointed category of an abelian group: every element with a character is an object of the
  centre, the half-braidings of an object of the centre are always a character, and objects
  with different characters are not isomorphic.
* Müger's Lemmas 3.5 to 3.7: the unit of the centre has scalar endomorphisms when the unit
  of the category has; direct sums and split idempotents of underlying objects give direct sums
  and split idempotents in the centre, with the summed, respectively conjugated, half-braiding.
* Over a family of objects of which every object is a finite direct sum, a half-braiding is
  determined by its components at the members of the family; if the family is semisimple, these
  components can be prescribed so that morphisms into tensor products of two members are natural
  (Müger's Lemma 3.3); if it is finite with duals, the forgetful functor has adjoints on both
  sides, the left one of which takes every object to the sum of its conjugates by the family.
* The discrete monoidal category of a monoid: the objects of the centre lie over central
  elements, so there is none over a transposition of the symmetric group on three letters.
-/

namespace TensorCat

namespace DrinfeldCenterSanity

open CategoryTheory MonoidalCategory DrinfeldCenter

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The Drinfeld centre is the centre of Mathlib. -/
theorem drinfeldCenter_eq_center : DrinfeldCenter C = Center C :=
  rfl

/-- The forgetful functor sends an object of the centre, a pair in Mathlib's centre, to its
first component. -/
theorem forget_obj_eq_fst (X : DrinfeldCenter C) :
    (forget C).obj X = (show Center C from X).1 :=
  rfl

/-- The half-braiding of an object of the centre is the half-braiding carried by the second
component of the pair in Mathlib's centre. -/
theorem halfBraiding_eq_snd_β (X : DrinfeldCenter C) (U : C) :
    halfBraiding X U = (show Center C from X).2.β U :=
  rfl

/-- Every object of the centre is the pair of its underlying object and a half-braiding on it,
whose components are the half-braidings of the object. -/
theorem exists_eq_mk (X : DrinfeldCenter C) :
    ∃ b : HalfBraiding ((forget C).obj X),
      X = mk ((forget C).obj X) b ∧ ∀ U : C, b.β U = halfBraiding X U :=
  ⟨(show Center C from X).2, rfl, fun _ => rfl⟩

/-- The object of the centre made from an object and a half-braiding has that object as
underlying object and that half-braiding. -/
theorem forget_obj_mk_and_halfBraiding_mk (X : C) (b : HalfBraiding X) (U : C) :
    (forget C).obj (mk X b) = X ∧ halfBraiding (mk X b) U = b.β U :=
  ⟨rfl, rfl⟩

/-- A morphism of `C` between the underlying objects of two objects of the centre underlies a
morphism of the centre exactly when it commutes with the half-braidings. -/
theorem exists_map_eq_iff {X Y : DrinfeldCenter C} (f : (forget C).obj X ⟶ (forget C).obj Y) :
    (∃ g : X ⟶ Y, (forget C).map g = f) ↔
      ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ f :=
  ⟨by rintro ⟨g, rfl⟩ U; exact halfBraiding_comm g U, fun h => ⟨homMk f h, rfl⟩⟩

/-- A morphism of the centre is determined by its underlying morphism. -/
theorem forget_map_injective (X Y : DrinfeldCenter C) :
    Function.Injective fun g : X ⟶ Y => (forget C).map g :=
  fun _ _ h => hom_ext h

/-- The half-braiding is natural in the object it is taken at. -/
theorem whiskerLeft_comp_halfBraiding (X : DrinfeldCenter C) {U U' : C} (f : U ⟶ U') :
    (forget C).obj X ◁ f ≫ (halfBraiding X U').hom =
      (halfBraiding X U).hom ≫ f ▷ (forget C).obj X :=
  halfBraiding_naturality X f

/-- The half-braiding at the unit object is the composite of the unit constraints. -/
theorem halfBraiding_tensorUnit_hom (X : DrinfeldCenter C) :
    (halfBraiding X (𝟙_ C)).hom = (ρ_ ((forget C).obj X)).hom ≫ (λ_ ((forget C).obj X)).inv :=
  HalfBraiding.β_tensorUnit_hom_eq (show Center C from X).2

/-- The half-braiding at a tensor product moves the object first across the left factor and
then across the right factor. -/
theorem halfBraiding_tensor_hom (X : DrinfeldCenter C) (U U' : C) :
    (halfBraiding X (U ⊗ U')).hom =
      (α_ _ _ _).inv ≫ (halfBraiding X U).hom ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ (halfBraiding X U').hom ≫ (α_ _ _ _).inv :=
  halfBraiding_tensor X U U'

/-- The tensor product of the centre: the tensor product of the underlying objects, with the
half-braiding that moves the right factor across first and then the left factor. -/
theorem forget_obj_tensor_and_halfBraiding (X Y : DrinfeldCenter C) (U : C) :
    (forget C).obj (X ⊗ Y) = (forget C).obj X ⊗ (forget C).obj Y ∧
      (halfBraiding (X ⊗ Y) U).hom =
        (α_ _ _ _).hom ≫ (forget C).obj X ◁ (halfBraiding Y U).hom ≫ (α_ _ _ _).inv ≫
          (halfBraiding X U).hom ▷ (forget C).obj Y ≫ (α_ _ _ _).hom :=
  ⟨rfl, rfl⟩

/-- The unit of the centre: the unit object of `C` with the unit constraints as
half-braiding. -/
theorem forget_obj_unit_and_halfBraiding (U : C) :
    (forget C).obj (𝟙_ (DrinfeldCenter C)) = 𝟙_ C ∧
      (halfBraiding (𝟙_ (DrinfeldCenter C)) U).hom = (λ_ U).hom ≫ (ρ_ U).inv :=
  ⟨rfl, rfl⟩

/-- The braiding of the centre is the half-braiding of the first object at the underlying
object of the second. -/
theorem forget_map_braiding (X Y : DrinfeldCenter C) :
    (forget C).map (β_ X Y).hom = (halfBraiding X ((forget C).obj Y)).hom :=
  rfl

/-- The forgetful functor sends the tensor product of two morphisms of the centre to the
tensor product of the underlying morphisms. -/
theorem forget_map_tensorHom_eq {X X' Y Y' : DrinfeldCenter C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (forget C).map (f ⊗ₘ g) = (forget C).map f ⊗ₘ (forget C).map g :=
  rfl

/-- The monoidal structure of the forgetful functor is strict: its comparison morphisms for
the unit and for a tensor product are identities. -/
theorem forget_ε_and_μ (X Y : DrinfeldCenter C) :
    Functor.LaxMonoidal.ε (forget C) = 𝟙 (𝟙_ C) ∧
      Functor.LaxMonoidal.μ (forget C) X Y = 𝟙 ((forget C).obj X ⊗ (forget C).obj Y) :=
  ⟨rfl, rfl⟩

/-- In a braided category every object lies under an object of the centre whose half-braiding
is the braiding. -/
theorem halfBraiding_ofBraided [BraidedCategory C] (X U : C) :
    (forget C).obj (show DrinfeldCenter C from (Center.ofBraided C).obj X) = X ∧
      halfBraiding (show DrinfeldCenter C from (Center.ofBraided C).obj X) U = β_ X U :=
  ⟨rfl, rfl⟩

end General

section Linear

/-- The zero morphism of the centre lies over the zero morphism of `C`. -/
theorem forget_map_zero (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] (X Y : DrinfeldCenter C) :
    (forget C).map (0 : X ⟶ Y) = 0 :=
  DrinfeldCenter.forget_map_zero X Y

/-- The sum of two morphisms of the centre lies over the sum of the underlying morphisms. -/
theorem forget_map_add (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {X Y : DrinfeldCenter C} (f g : X ⟶ Y) :
    (forget C).map (f + g) = (forget C).map f + (forget C).map g :=
  DrinfeldCenter.forget_map_add f g

/-- The negative of a morphism of the centre lies over the negative of the underlying morphism,
and a difference over the difference. -/
theorem forget_map_neg_and_sub (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] {X Y : DrinfeldCenter C} (f g : X ⟶ Y) :
    (forget C).map (-f) = -(forget C).map f ∧
      (forget C).map (f - g) = (forget C).map f - (forget C).map g :=
  ⟨(forget C).map_neg, (forget C).map_sub⟩

/-- A scalar multiple of a morphism of the centre lies over the scalar multiple of the
underlying morphism. -/
theorem forget_map_smul (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] {X Y : DrinfeldCenter C} (r : k) (f : X ⟶ Y) :
    (forget C).map (r • f) = r • (forget C).map f :=
  DrinfeldCenter.forget_map_smul k r f

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- The additive structure of the centre is the only preadditive structure on the centre for
which the forgetful functor is additive. -/
theorem instPreadditive_eq_iff (P : Preadditive (DrinfeldCenter C)) :
    instPreadditive = P ↔
      @Functor.Additive (DrinfeldCenter C) C _ _ P _ (forget C) := by
  constructor
  · rintro rfl
    exact (inferInstance : (forget C).Additive)
  · intro h
    exact existsUnique_preadditive.unique (y₁ := instPreadditive) (y₂ := P) inferInstance h

/-- The `k`-linear structure of the centre is the only `k`-linear structure on the centre for
which the forgetful functor is `k`-linear. -/
theorem instLinear_eq_iff (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
    (L : Linear k (DrinfeldCenter C)) :
    instLinear k = L ↔
      @Functor.Linear k _ (DrinfeldCenter C) C _ _ _ _ L _ (forget C) := by
  constructor
  · rintro rfl
    exact (inferInstance : (forget C).Linear k)
  · intro h
    exact (existsUnique_linear k).unique (y₁ := instLinear k) (y₂ := L) inferInstance h

/-- The morphisms of the centre from `X` to `Y` are, through the forgetful functor, the linear
subspace of the morphisms of `C` between the underlying objects that commute with the
half-braidings. -/
theorem range_mapLinearMap_forget (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]
    (X Y : DrinfeldCenter C) :
    ((LinearMap.range ((forget C).mapLinearMap k (X := X) (Y := Y)) :
        Submodule k ((forget C).obj X ⟶ (forget C).obj Y)) : Set _) =
      {f | ∀ U : C, f ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ f} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact halfBraiding_comm g
  · intro h
    exact ⟨homMk f h, rfl⟩

/-- The tensor product of the centre is additive and linear in each variable. -/
theorem whiskerLeft_add_and_smul_whiskerRight (k : Type w) [Semiring k] [Linear k C]
    [MonoidalLinear k C] (X : DrinfeldCenter C) {Y Z : DrinfeldCenter C} (f g : Y ⟶ Z)
    (r : k) :
    X ◁ (f + g) = X ◁ f + X ◁ g ∧ (f + g) ▷ X = f ▷ X + g ▷ X ∧
      X ◁ (r • f) = r • (X ◁ f) ∧ (r • f) ▷ X = r • (f ▷ X) :=
  ⟨MonoidalPreadditive.whiskerLeft_add .., MonoidalPreadditive.add_whiskerRight ..,
    MonoidalLinear.whiskerLeft_smul .., MonoidalLinear.smul_whiskerRight ..⟩

/-- With the additive structure `instPreadditive` and the `k`-linear structure
`instLinear k`, the tensor product of the centre is additive and `k`-linear in each
variable: the centre is a `k`-linear monoidal category, as Müger's Lemma 3.5 asserts. -/
theorem monoidalPreadditive_and_monoidalLinear_instLinear (k : Type w) [Semiring k]
    [Linear k C] [MonoidalLinear k C] :
    ∃ h : @MonoidalPreadditive (DrinfeldCenter C) _ instPreadditive _,
      @MonoidalLinear k _ (DrinfeldCenter C) _ instPreadditive (instLinear k) _ h :=
  ⟨monoidalPreadditiveB, monoidalLinear k⟩

end Linear

section PointedCategory

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category of an abelian group, every element `g` with a character `χ` is an
object of the centre: the object of degree `g` whose half-braiding at an object of degree `u`
is the scalar `χ u`. -/
theorem exists_forget_obj_eq_and_scalar_halfBraiding (g : G) (χ : G → Rˣ)
    (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    ∃ X : DrinfeldCenter (Pointed b), (forget (Pointed b)).obj X = ⟨g⟩ ∧
      ∀ u : Pointed b, Pointed.scalar (halfBraiding X u).hom = χ u.deg :=
  ⟨mk ⟨g⟩
    { β := fun u => Pointed.isoOfUnit (χ u.deg) (add_comm _ _)
      monoidal := fun u u' => Pointed.hom_ext (by simp [hχ])
      naturality := fun {u u'} f => Pointed.hom_ext (by
        by_cases h : u.deg = u'.deg
        · simp only [Pointed.scalar_comp, Pointed.scalar_whiskerLeft,
            Pointed.scalar_whiskerRight, Pointed.scalar_isoOfUnit_hom]
          rw [h, mul_comm]
        · simp [Pointed.scalar_eq_zero f h]) },
    rfl, fun _ => rfl⟩

/-- The half-braidings of an object of the centre of the pointed category are multiplicative:
the scalar at a tensor product is the product of the scalars at the factors. -/
theorem scalar_halfBraiding_tensor (X : DrinfeldCenter (Pointed b)) (u v : Pointed b) :
    Pointed.scalar (halfBraiding X (u ⊗ v)).hom =
      Pointed.scalar (halfBraiding X u).hom * Pointed.scalar (halfBraiding X v).hom := by
  rw [halfBraiding_tensor]
  simp

/-- The half-braiding of an object of the centre of the pointed category at the unit object is
the scalar one. -/
theorem scalar_halfBraiding_unit (X : DrinfeldCenter (Pointed b)) :
    Pointed.scalar (halfBraiding X (𝟙_ (Pointed b))).hom = 1 := by
  rw [halfBraiding_tensorUnit_hom, Pointed.scalar_comp, Pointed.scalar_rightUnitor_hom,
    Pointed.scalar_leftUnitor_inv, mul_one]

/-- In the pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` with values in `ℤ/7`, the
object of degree `1` with the braiding as half-braiding has at itself the half-braiding of
scalar `2`, which is `2 ^ (1 * 1)` and not its inverse `4`. -/
theorem scalar_halfBraiding_ofBraided_one :
    Pointed.scalar (halfBraiding (show DrinfeldCenter (Pointed Pointed.bicharThree) from
      (Center.ofBraided (Pointed Pointed.bicharThree)).obj ⟨1⟩) ⟨1⟩).hom = 2 := by
  change ((Pointed.bicharThree.toFun 1 1 : (ZMod 7)ˣ) : ZMod 7) = 2
  decide

/-- A morphism of the centre of the pointed category between two objects whose half-braidings
differ at some object is zero, when the ring of scalars has no zero divisors. -/
theorem scalar_forget_map_eq_zero [NoZeroDivisors R] {X Y : DrinfeldCenter (Pointed b)}
    (f : X ⟶ Y) (u : Pointed b)
    (h : Pointed.scalar (halfBraiding X u).hom ≠ Pointed.scalar (halfBraiding Y u).hom) :
    Pointed.scalar ((forget (Pointed b)).map f) = 0 := by
  have e := congrArg Pointed.scalar (halfBraiding_comm f u)
  simp only [Pointed.scalar_comp, Pointed.scalar_whiskerRight, Pointed.scalar_whiskerLeft] at e
  have e' : Pointed.scalar ((forget (Pointed b)).map f) *
      (Pointed.scalar (halfBraiding Y u).hom - Pointed.scalar (halfBraiding X u).hom) = 0 := by
    rw [mul_sub, e, mul_comm, sub_self]
  rcases mul_eq_zero.1 e' with h0 | h0
  · exact h0
  · exact absurd (sub_eq_zero.1 h0).symm h

/-- Isomorphic objects of the centre of the pointed category have the same half-braidings,
when the ring of scalars is a domain: the character is an invariant of the object. -/
theorem scalar_halfBraiding_eq_of_iso [IsDomain R] {X Y : DrinfeldCenter (Pointed b)}
    (e : X ≅ Y) (u : Pointed b) :
    Pointed.scalar (halfBraiding X u).hom = Pointed.scalar (halfBraiding Y u).hom := by
  by_contra h
  have h0 := scalar_forget_map_eq_zero e.hom u h
  have h1 := congrArg (fun g => Pointed.scalar ((forget (Pointed b)).map g)) e.hom_inv_id
  simp only [Functor.map_comp, Pointed.scalar_comp, h0, zero_mul, CategoryTheory.Functor.map_id,
    Pointed.scalar_id] at h1
  exact zero_ne_one h1

/-- In the centre of the pointed category, where a morphism is a scalar, the scalar of a sum of
two morphisms is the sum of their scalars, and the scalar of a multiple of a morphism is the
multiple of its scalar. -/
theorem scalar_forget_map_add_and_smul {X Y : DrinfeldCenter (Pointed b)} (f g : X ⟶ Y)
    (r : R) :
    Pointed.scalar ((forget (Pointed b)).map (f + g)) =
        Pointed.scalar ((forget (Pointed b)).map f) +
          Pointed.scalar ((forget (Pointed b)).map g) ∧
      Pointed.scalar ((forget (Pointed b)).map (r • f)) =
        r * Pointed.scalar ((forget (Pointed b)).map f) :=
  ⟨rfl, rfl⟩

/-- In the centre of the pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` with values
in `ℤ/7`, three times the identity of the unit object plus the identity is the scalar `4`. -/
theorem scalar_three_smul_id_add_id :
    Pointed.scalar ((forget (Pointed Pointed.bicharThree)).map
      ((3 : ZMod 7) • 𝟙 (𝟙_ (DrinfeldCenter (Pointed Pointed.bicharThree))) +
        𝟙 (𝟙_ (DrinfeldCenter (Pointed Pointed.bicharThree))))) = 4 := by
  change (3 : ZMod 7) • (1 : ZMod 7) + 1 = 4
  decide

/-- The endomorphisms of an object of the centre of the pointed category are the scalars: for
every element `g` and character `χ` there is an object of the centre of degree `g` with the
half-braidings of scalar `χ u` whose endomorphisms correspond to the scalars by a linear
bijection, the scalar of the underlying morphism. -/
theorem exists_linearEquiv_end (g : G) (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) :
    ∃ (X : DrinfeldCenter (Pointed b)) (e : (X ⟶ X) ≃ₗ[R] R),
      (forget (Pointed b)).obj X = ⟨g⟩ ∧
        (∀ u : Pointed b, Pointed.scalar (halfBraiding X u).hom = χ u.deg) ∧
        ∀ f : X ⟶ X, e f = Pointed.scalar ((forget (Pointed b)).map f) :=
  ⟨show DrinfeldCenter (Pointed b) from Pointed.centerObj g χ hχ,
    { toFun := fun f => Pointed.scalar ((forget (Pointed b)).map f)
      invFun := fun a => homMk (Pointed.ofScalar a rfl)
        fun U => Pointed.hom_ext (by simp [mul_comm])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => hom_ext (Pointed.hom_ext rfl)
      right_inv := fun _ => rfl },
    rfl, fun _ => rfl, fun _ => rfl⟩

end PointedCategory

section Twisted

/-- The linear structure of a linear category in which the scalars act through a ring
endomorphism `σ`: the multiple of a morphism by a scalar `r` is its multiple by `σ r`. -/
abbrev twistedLinear {k : Type w} [Semiring k] (σ : k →+* k) (D : Type u) [Category.{v} D]
    [Preadditive D] [Linear k D] : Linear k D where
  homModule X Y := Module.compHom (X ⟶ Y) σ
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (σ r) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (σ r) g

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- Not every linear structure of the centre is its linear structure.  On the centre of the
pointed category, letting the scalars act through a ring endomorphism `σ` is a linear
structure over the same additive structure, and it is not the linear structure of the centre
as soon as `σ` moves a scalar `r`: the multiple of the identity of the unit by `r` is then the
scalar `σ r`, not `r`. -/
theorem twistedLinear_ne_instLinear (σ : R →+* R) (r : R) (h : σ r ≠ r) :
    twistedLinear σ (DrinfeldCenter (Pointed b)) ≠ instLinear R := by
  intro e
  have h1 := congrArg (fun L : Linear R (DrinfeldCenter (Pointed b)) =>
    Pointed.scalar ((forget (Pointed b)).map
      ((L.homModule _ _).toSMul.smul r (𝟙 (𝟙_ (DrinfeldCenter (Pointed b))))))) e
  have h2 : σ r * 1 = r * 1 := h1
  exact h (by simpa using h2)

/-- The conjugate-linear structure is not the linear structure of the centre: over the complex
numbers, the structure of the centre of a pointed category in which a scalar acts as its
complex conjugate is not the linear structure of the centre. -/
theorem twistedLinear_starRingEnd_ne_instLinear {G : Type u} [AddCommGroup G]
    (b : Bicharacter G ℂ) :
    twistedLinear (starRingEnd ℂ) (DrinfeldCenter (Pointed b)) ≠
      instLinear ℂ :=
  twistedLinear_ne_instLinear (starRingEnd ℂ) Complex.I fun h => by
    have h' := congrArg Complex.im h
    norm_num at h'

end Twisted

section Inherited

/-- The additive structure and the linear structure of the centre are inherited from `C`. -/
theorem isInherited_drinfeldCenter (k : Type w) [Semiring k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] : IsInherited k C :=
  isInherited k C

/-- An additive structure on the centre with a linear structure over it is inherited from `C`
exactly when it is the additive structure of the centre with the linear structure of the
centre: there is one inherited pair, and only one. -/
theorem isInherited_iff_eq (k : Type w) [Semiring k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (P : Preadditive (DrinfeldCenter C))
    (L : @Linear k _ (DrinfeldCenter C) _ P) :
    @IsInherited k _ C _ _ _ _ P L ↔ P = instPreadditive ∧ HEq L (instLinear (C := C) k) := by
  constructor
  · intro h
    obtain rfl := h.preadditive_eq
    exact ⟨rfl, heq_of_eq h.linear_eq⟩
  · rintro ⟨rfl, h⟩
    obtain rfl := eq_of_heq h
    exact @isInherited k _ C _ _ _ _ _ _

/-- An additive and a linear structure on the centre are inherited from `C` exactly when the
forgetful functor is additive and linear for them. -/
theorem isInherited_iff_additive_and_linear (k : Type w) [Semiring k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)] :
    IsInherited k C ↔ ∃ _ : (forget C).Additive, (forget C).Linear k := by
  constructor
  · intro h
    exact ⟨⟨fun {_ _ f g} => h.1 f g⟩, ⟨fun f r => h.2 r f⟩⟩
  · rintro ⟨hA, hL⟩
    exact ⟨fun _ _ => hA.map_add, fun r f => hL.map_smul f r⟩

/-- For inherited structures the zero morphism of the centre lies over the zero morphism of
`C`, and the negative of a morphism over the negative of the underlying morphism. -/
theorem forget_map_zero_and_neg_of_isInherited (k : Type w) [Semiring k] (C : Type u)
    [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)] (h : IsInherited k C)
    {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    (forget C).map (0 : X ⟶ Y) = 0 ∧ (forget C).map (-f) = -(forget C).map f := by
  have h0 : (forget C).map (0 : X ⟶ Y) = 0 := by
    have e := h.1 (0 : X ⟶ Y) 0
    rw [add_zero] at e
    exact left_eq_add.1 e
  refine ⟨h0, eq_neg_of_add_eq_zero_left ?_⟩
  rw [← h.1, neg_add_cancel, h0]

/-- In the centre of a pointed category, where a morphism is a scalar, inherited structures
add and multiply the scalars: the scalar of `r • f + g` is `r` times the scalar of `f` plus
the scalar of `g`. -/
theorem scalar_forget_map_smul_add_of_isInherited {G : Type u} {R : Type v} [AddCommGroup G]
    [CommRing R] {b : Bicharacter G R} [Preadditive (DrinfeldCenter (Pointed b))]
    [Linear R (DrinfeldCenter (Pointed b))] (h : IsInherited R (Pointed b))
    {X Y : DrinfeldCenter (Pointed b)} (r : R) (f g : X ⟶ Y) :
    Pointed.scalar ((forget (Pointed b)).map (r • f + g)) =
      r * Pointed.scalar ((forget (Pointed b)).map f) +
        Pointed.scalar ((forget (Pointed b)).map g) := by
  rw [h.1, h.2]
  rfl

/-- The conjugate-linear structure is not inherited: over the complex numbers, the additive
structure of the centre of a pointed category with the linear structure in which a scalar acts
as its complex conjugate is not inherited from the pointed category. -/
theorem not_isInherited_twistedLinear {G : Type u} [AddCommGroup G] (b : Bicharacter G ℂ) :
    ¬ @IsInherited ℂ _ (Pointed b) _ _ _ _ instPreadditive
      (twistedLinear (starRingEnd ℂ) (DrinfeldCenter (Pointed b))) := by
  intro h
  have h1 := congrArg Pointed.scalar
    (@h.2 (𝟙_ (DrinfeldCenter (Pointed b))) (𝟙_ (DrinfeldCenter (Pointed b))) Complex.I (𝟙 _))
  have h2 : (starRingEnd ℂ) Complex.I * 1 = Complex.I * 1 := h1
  have h3 := congrArg Complex.im h2
  norm_num at h3

end Inherited

section Elementary

/-- If every endomorphism of the unit object of `C` is a scalar, so is every endomorphism of
the unit object of the centre: the centre has a simple unit with `C` (Müger, Lemma 3.5). -/
theorem exists_smul_id_unit (k : Type w) [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] (h : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ r : k, f = r • 𝟙 (𝟙_ C))
    (f : 𝟙_ (DrinfeldCenter C) ⟶ 𝟙_ (DrinfeldCenter C)) :
    ∃ r : k, f = r • 𝟙 (𝟙_ (DrinfeldCenter C)) := by
  obtain ⟨r, hr⟩ := h ((forget C).map f)
  exact ⟨r, hom_ext hr⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- `Z` is the direct sum of `A` and `B`, with inclusions `v` and `w` and projections `v'` and
`w'`. -/
def IsDirectSum {D : Type*} [Category* D] [Preadditive D] {A B Z : D} (v : A ⟶ Z) (w : B ⟶ Z)
    (v' : Z ⟶ A) (w' : Z ⟶ B) : Prop :=
  v ≫ v' = 𝟙 A ∧ w ≫ w' = 𝟙 B ∧ v ≫ w' = 0 ∧ w ≫ v' = 0 ∧ v' ≫ v + w' ≫ w = 𝟙 Z

open Limits in
/-- Two objects of the centre whose underlying objects have a direct sum have a direct sum in
the centre, lying over it, with the sum of the two half-braidings as half-braiding (Müger,
Lemma 3.6). -/
theorem exists_directSum (Y₀ Y₁ : DrinfeldCenter C) {Z : C}
    (v : (forget C).obj Y₀ ⟶ Z) (w : (forget C).obj Y₁ ⟶ Z)
    (v' : Z ⟶ (forget C).obj Y₀) (w' : Z ⟶ (forget C).obj Y₁) (h : IsDirectSum v w v' w') :
    ∃ (b : HalfBraiding Z) (i : Y₀ ⟶ mk Z b) (j : Y₁ ⟶ mk Z b) (p : mk Z b ⟶ Y₀)
      (q : mk Z b ⟶ Y₁),
      (∀ U : C, (b.β U).hom = v' ▷ U ≫ (halfBraiding Y₀ U).hom ≫ U ◁ v +
        w' ▷ U ≫ (halfBraiding Y₁ U).hom ≫ U ◁ w) ∧
      (forget C).map i = v ∧ (forget C).map j = w ∧ (forget C).map p = v' ∧
      (forget C).map q = w' ∧ IsDirectSum i j p q := by
  obtain ⟨hv, hw, hvw, hwv, htot⟩ := h
  let F : Bool → DrinfeldCenter C := fun t => bif t then Y₀ else Y₁
  let b : Bicone fun t => (forget C).obj (F t) :=
    { pt := Z
      π := fun t => match t with
        | true => v'
        | false => w'
      ι := fun t => match t with
        | true => v
        | false => w
      ι_π := fun s t => by
        cases s <;> cases t <;> simp [F, hv, hw, hvw, hwv] }
  have hb : ∑ t, b.π t ≫ b.ι t = 𝟙 b.pt := by
    rw [Fintype.sum_bool]; exact htot
  refine ⟨CenterBiproduct.halfBraidingPt F b hb, CenterBiproduct.ι F b hb true,
    CenterBiproduct.ι F b hb false, CenterBiproduct.π F b hb true,
    CenterBiproduct.π F b hb false, fun U => ?_, rfl, rfl, rfl, rfl, hom_ext hv, hom_ext hw,
    hom_ext hvw, hom_ext hwv, hom_ext htot⟩
  change CenterBiproduct.braidingHom F b U = _
  rw [CenterBiproduct.braidingHom, Fintype.sum_bool]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- An idempotent of the centre that splits in `C` splits in the centre, the half-braiding of
the retract being the half-braiding conjugated by the splitting (Müger, Lemma 3.7). -/
theorem exists_splitting (Y : DrinfeldCenter C) (e : Y ⟶ Y) {U : C}
    (v : U ⟶ (forget C).obj Y) (w : (forget C).obj Y ⟶ U) (hvw : v ≫ w = 𝟙 U)
    (hwv : w ≫ v = (forget C).map e) :
    ∃ (b : HalfBraiding U) (i : mk U b ⟶ Y) (p : Y ⟶ mk U b),
      (∀ X : C, (b.β X).hom = v ▷ X ≫ (halfBraiding Y X).hom ≫ X ◁ w) ∧
      i ≫ p = 𝟙 _ ∧ p ≫ i = e := by
  have hcomm : ∀ X : C, (w ≫ v) ▷ X ≫ (halfBraiding Y X).hom =
      (halfBraiding Y X).hom ≫ X ◁ (w ≫ v) := by
    intro X
    rw [hwv]
    exact halfBraiding_comm e X
  exact ⟨CenterRetract.halfBraidingPt Y v w hvw hcomm, CenterRetract.incl Y v w hvw hcomm,
    CenterRetract.proj Y v w hvw hcomm, fun _ => rfl,
    CenterRetract.incl_proj Y v w hvw hcomm, hom_ext hwv⟩

end Elementary

section Semisimple

open CategoryTheory.Semisimple CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-- If every object is a finite direct sum of members of a family, two objects of the centre over
the same object have the same half-braiding as soon as the half-braidings agree at the members
of the family (the uniqueness half of Müger's Lemma 3.3). -/
theorem halfBraiding_eq_of_forall_member {I : Type w} {S : I → C}
    (hS : ∀ U : C, Nonempty (Decomposition S U)) (X : C) (b b' : HalfBraiding X)
    (h : ∀ i, halfBraiding (mk X b) (S i) = halfBraiding (mk X b') (S i)) (U : C) :
    halfBraiding (mk X b) U = halfBraiding (mk X b') U := by
  obtain ⟨D⟩ := hS U
  refine Iso.ext ?_
  change (b.β U).hom = (b'.β U).hom
  have key : ∀ c : HalfBraiding X, (c.β U).hom =
      ∑ j, X ◁ D.π j ≫ (c.β (S (D.idx j))).hom ≫ D.ι j ▷ X := by
    intro c
    rw [show (c.β U).hom = X ◁ 𝟙 U ≫ (c.β U).hom by simp, ← D.total,
      whiskerLeft_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, c.naturality]
  rw [key b, key b']
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : b.β (S (D.idx j)) = b'.β (S (D.idx j)) := h (D.idx j)
  rw [hj]

/-- Müger's Lemma 3.3: over a semisimple family `S`, isomorphisms `X ⊗ S i ≅ S i ⊗ X` are the
half-braidings at the `S i` of exactly one object of the centre over `X`, provided that all
morphisms `S l ⟶ S i ⊗ S j` are natural for them. -/
theorem existsUnique_halfBraiding_eq {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {I : Type w} {S : I → C} (hS : CenterInduction.IsSplitSemisimple k S) {X : C}
    (e : ∀ i, X ⊗ S i ≅ S i ⊗ X)
    (he : ∀ i j l (t : S l ⟶ S i ⊗ S j), X ◁ t ≫ (α_ _ _ _).inv ≫ (e i).hom ▷ S j ≫
      (α_ _ _ _).hom ≫ S i ◁ (e j).hom ≫ (α_ _ _ _).inv = (e l).hom ≫ t ▷ X) :
    ∃! b : HalfBraiding X, ∀ i, halfBraiding (mk X b) (S i) = e i :=
  CenterInduction.existsUnique_halfBraiding hS e he

/-- Morphisms to the right member `Q` of a dual pair are pairings with the left member `P`. -/
theorem bijective_whiskerRight_evaluation {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (P Q T : D) [ExactPairing P Q] : Function.Bijective fun f : T ⟶ Q => f ▷ P ≫ ε_ P Q := by
  convert ((Iso.homToEquiv (λ_ Q).symm).trans
    (tensorRightHomEquiv T P Q (𝟙_ D)).symm).bijective using 2 with f
  simp [tensorRightHomEquiv, ← unitors_equal]

/-- Morphisms to the left member `P` of a dual pair are pairings with the right member `Q`. -/
theorem bijective_whiskerLeft_evaluation {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (P Q T : D) [ExactPairing P Q] : Function.Bijective fun f : T ⟶ P => Q ◁ f ≫ ε_ P Q := by
  convert ((Iso.homToEquiv (ρ_ P).symm).trans
    (tensorLeftHomEquiv T P Q (𝟙_ D)).symm).bijective using 2 with f
  simp [tensorLeftHomEquiv, unitors_equal]

variable [RigidCategory C] {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
  {I : Type} [Fintype I] {S : I → C}

/-- Induction to the centre: over a finite semisimple family `S` with duals `S'` in a rigid linear
monoidal category, every object `V` gives an object `Z` of the centre over `⨁ i, S' i ⊗ V ⊗ S i`
with a universal morphism from `V` to the object under `Z`. -/
theorem exists_induced (hS : CenterInduction.IsSplitSemisimple k S) (S' : I → C)
    [∀ i, ExactPairing (S i) (S' i)] (V : C) [HasBiproduct fun i => S' i ⊗ V ⊗ S i] :
    ∃ (Z : DrinfeldCenter C) (u : V ⟶ (forget C).obj Z),
      Nonempty ((forget C).obj Z ≅ ⨁ fun i => S' i ⊗ V ⊗ S i) ∧
        ∀ (Y : DrinfeldCenter C) (g : V ⟶ (forget C).obj Y),
          ∃! f : Z ⟶ Y, u ≫ (forget C).map f = g :=
  ⟨CenterInduction.induction S' V hS, CenterInduction.inductionUnit S' V hS, ⟨Iso.refl _⟩,
    fun Y g => (CenterInduction.inductionHomEquiv S' hS
      (show Center C from Y)).bijective.existsUnique g⟩

/-- The forgetful functor has a right adjoint too (Müger's equation (8.1)): every object `V` gives
an object `Z` of the centre with a universal morphism from the object under `Z` to `V`. -/
theorem exists_coinduced (hS : CenterInduction.IsSplitSemisimple k S) (S' : I → C)
    [∀ i, ExactPairing (S i) (S' i)] (V : C) [HasBiproduct fun i => S' i ⊗ (ᘁV) ⊗ S i] :
    ∃ (Z : DrinfeldCenter C) (e : (forget C).obj Z ⟶ V),
      ∀ (Y : DrinfeldCenter C) (g : (forget C).obj Y ⟶ V),
        ∃! f : Y ⟶ Z, (forget C).map f ≫ e = g := by
  obtain ⟨A, u, -, hu⟩ := exists_induced hS S' (ᘁV)
  obtain ⟨e, he⟩ := (bijective_whiskerRight_evaluation (ᘁV) V ((forget C).obj Aᘁ)).2
    (((forget C).obj Aᘁ) ◁ u ≫ (forget C).map (ε_ A Aᘁ))
  refine ⟨Aᘁ, e, fun Y => Function.Bijective.existsUnique ?_⟩
  let b (p : Y ⊗ A ⟶ 𝟙_ (DrinfeldCenter C)) : ((forget C).obj Y ⊗ (ᘁV) ⟶ 𝟙_ C) :=
    (forget C).obj Y ◁ u ≫ (forget C).map p
  have hb : Function.Bijective b := by
    refine (Function.Bijective.of_comp_iff b (bijective_whiskerLeft_evaluation (ᘁY) Y A)).1 ?_
    have h : (b ∘ fun f : A ⟶ ᘁY => Y ◁ f ≫ ε_ (ᘁY) Y) =
        (fun f : (ᘁV) ⟶ ᘁ((forget C).obj Y) =>
          (forget C).obj Y ◁ f ≫ ε_ (ᘁ((forget C).obj Y)) ((forget C).obj Y)) ∘
            fun f : A ⟶ ᘁY => u ≫ (forget C).map f := by
      funext f
      exact (whiskerLeft_comp_assoc _ _ _ _).symm
    rw [h]
    exact (bijective_whiskerLeft_evaluation _ _ _).comp
      ((Function.bijective_iff_existsUnique _).2 (hu (ᘁY)))
  refine (Function.Bijective.of_comp_iff'
    (bijective_whiskerRight_evaluation (ᘁV) V ((forget C).obj Y)) _).1 ?_
  have h : ((fun f : (forget C).obj Y ⟶ V => f ▷ (ᘁV) ≫ ε_ (ᘁV) V) ∘
      fun f : Y ⟶ Aᘁ => (forget C).map f ≫ e) = b ∘ fun f : Y ⟶ Aᘁ => f ▷ A ≫ ε_ A Aᘁ := by
    funext f
    exact (comp_whiskerRight_assoc _ _ _ _).trans
      ((congrArg ((forget C).map f ▷ (ᘁV) ≫ ·) he).trans (whisker_exchange_assoc _ _ _).symm)
  rw [h]
  exact hb.comp (bijective_whiskerRight_evaluation A Aᘁ Y)

end Semisimple

section DiscreteMonoid

/-- In the discrete monoidal category of a monoid, the element under an object of the centre
commutes with every element. -/
theorem discrete_forget_obj_as_mul_comm {M : Type u} [Monoid M]
    (X : DrinfeldCenter (Discrete M)) (m : M) :
    ((forget (Discrete M)).obj X).as * m = m * ((forget (Discrete M)).obj X).as :=
  Discrete.eq_of_hom (halfBraiding X (Discrete.mk m)).hom

/-- There is no object of the centre over the transposition of `0` and `1` in the discrete
monoidal category of the symmetric group on three letters. -/
theorem not_exists_forget_obj_as_eq_swap :
    ¬ ∃ X : DrinfeldCenter (Discrete (Equiv.Perm (Fin 3))),
      ((forget (Discrete (Equiv.Perm (Fin 3)))).obj X).as = Equiv.swap 0 1 := by
  rintro ⟨X, hX⟩
  have h := discrete_forget_obj_as_mul_comm X (Equiv.swap 1 2)
  rw [hX] at h
  exact absurd h (by decide)

end DiscreteMonoid

end DrinfeldCenterSanity

end TensorCat
