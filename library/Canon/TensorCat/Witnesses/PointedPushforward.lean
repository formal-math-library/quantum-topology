import Canon.Lemmas.TensorCat.Pointed
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Functors between pointed categories induced by homomorphisms of groups

A homomorphism `φ : G →+ H` of abelian groups induces a faithful monoidal functor
`TensorCat.Pointed.pushforward φ b b'` between the pointed categories of bicharacters `b` on
`G` and `b'` on `H`: the object of degree `x` goes to the object of degree `φ x`, scalars of
morphisms are kept and the structure morphisms have scalar `1`.  It is braided when
`b' (φ x) (φ y) = b x y`.  Two instances are recorded:

* `TensorCat.Pointed.neg b`, the functor `x ↦ -x` of the pointed category of any bicharacter
  (on objects it is the duality);
* the inclusion of `ℤ/3` into `ℤ/6` by `x ↦ 2 x`, which carries the bicharacter
  `2 ^ (x y)` with values in `(ℤ/7)ˣ` to the bicharacter `5 ^ (x y)`.
-/

universe v u

namespace TensorCat

namespace Pointed

open CategoryTheory MonoidalCategory

section Pushforward

variable {G H : Type u} {R : Type v} [AddCommGroup G] [AddCommGroup H] [CommRing R]
  (φ : G →+ H) (b : Bicharacter G R) (b' : Bicharacter H R)

/-- The functor between the pointed categories of bicharacters on two groups induced by a
homomorphism `φ` of the groups: it sends the object of degree `x` to the object of degree
`φ x` and keeps the scalar of morphisms. -/
def pushforward : Pointed b ⥤ Pointed b' where
  obj x := ⟨φ x.deg⟩
  map {x y} f := ⟨scalar f, fun h => scalar_eq_zero f fun h' => h (congrArg φ h')⟩

@[simp] theorem deg_pushforward_obj (x : Pointed b) :
    ((pushforward φ b b').obj x).deg = φ x.deg := rfl

@[simp] theorem scalar_pushforward_map {x y : Pointed b} (f : x ⟶ y) :
    scalar ((pushforward φ b b').map f) = scalar f := rfl

instance pushforward_faithful : (pushforward φ b b').Faithful where
  map_injective {_ _} _ _ h := hom_ext (by
    have h' := congrArg scalar h
    exact h')

/-- The functor induced by a homomorphism of groups is monoidal: its structure morphisms
have scalar `1`. -/
@[instance_reducible]
def pushforwardMonoidal : (pushforward φ b b').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfUnit 1 (map_zero φ).symm
      μIso := fun x y => isoOfUnit 1 (map_add φ x.deg y.deg).symm
      μIso_hom_natural_left := fun f _ => hom_ext (by
        change scalar f * ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * scalar f
        simp)
      μIso_hom_natural_right := fun _ f => hom_ext (by
        change scalar f * ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * scalar f
        simp)
      associativity := fun _ _ _ => hom_ext (by
        change ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R)) =
          ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        rfl)
      left_unitality := fun _ => hom_ext (by
        change ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        simp)
      right_unitality := fun _ => hom_ext (by
        change ((1 : Rˣ) : R) = ((1 : Rˣ) : R) * (((1 : Rˣ) : R) * ((1 : Rˣ) : R))
        simp) }

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The functor induced by a homomorphism `φ` of groups is braided when `φ` carries the first
bicharacter to the second: `b' (φ x) (φ y) = b x y`. -/
@[instance_reducible]
def pushforwardBraided (h : ∀ x y : G, b'.toFun (φ x) (φ y) = b.toFun x y) :
    (pushforward φ b b').Braided :=
  letI := pushforwardMonoidal φ b b'
  { braided := fun x y => hom_ext (by
      change ((1 : Rˣ) : R) * ((b.toFun x.deg y.deg : Rˣ) : R) =
        ((b'.toFun (φ x.deg) (φ y.deg) : Rˣ) : R) * ((1 : Rˣ) : R)
      rw [h]
      simp) }

end Pushforward

section Neg

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] (b : Bicharacter G R)

/-- A bicharacter is unchanged when both arguments are negated. -/
theorem toFun_neg_neg (x y : G) : b.toFun (-x) (-y) = b.toFun x y := by
  have h1 : b.toFun (-x) (-y) * b.toFun x (-y) = 1 := by
    rw [← b.map_add_left, neg_add_cancel, Bicharacter.zero_left]
  have h2 : b.toFun x y * b.toFun x (-y) = 1 := by
    rw [← b.map_add_right, add_neg_cancel, Bicharacter.zero_right]
  exact mul_right_cancel (h1.trans h2.symm)

/-- The functor `x ↦ -x` of the pointed category of a bicharacter: it sends every object to
its dual and keeps scalars. -/
def neg : Pointed b ⥤ Pointed b :=
  pushforward (-AddMonoidHom.id G) b b

@[simp] theorem deg_neg_obj (x : Pointed b) : ((neg b).obj x).deg = -x.deg := rfl

@[simp] theorem scalar_neg_map {x y : Pointed b} (f : x ⟶ y) :
    scalar ((neg b).map f) = scalar f := rfl

instance neg_faithful : (neg b).Faithful :=
  pushforward_faithful _ b b

/-- The functor `x ↦ -x` is braided, for every bicharacter. -/
instance negBraided : (neg b).Braided :=
  pushforwardBraided (-AddMonoidHom.id G) b b fun x y => toFun_neg_neg b x y

end Neg

section Six

/-- The unit `5` of `ℤ/7`, a primitive sixth root of unity. -/
def sixthRootSeven : (ZMod 7)ˣ :=
  ⟨5, 3, by decide, by decide⟩

/-- The bicharacter `b(x, y) = 5 ^ (x y)` on `ℤ/6` with values in `(ℤ/7)ˣ`. -/
def bicharSix : Bicharacter (ZMod 6) (ZMod 7) where
  toFun x y := sixthRootSeven ^ (x.val * y.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The twist of the quadratic form of `bicharSix`: `θ_x = b(x, x)`. -/
def twistSix : 𝟭 (Pointed bicharSix) ≅ 𝟭 (Pointed bicharSix) :=
  autOfUnits fun x => bicharSix.toFun x x

/-- The inclusion `x ↦ 2 x` of `ℤ/3` into `ℤ/6`. -/
def doubleThree : ZMod 3 →+ ZMod 6 :=
  AddMonoidHom.mk' (fun x => 2 * (x.val : ZMod 6)) (by decide)

/-- The inclusion of `ℤ/3` into `ℤ/6` carries `bicharThree` to `bicharSix`:
`5 ^ (2 x · 2 y) = 2 ^ (x y)` in `ℤ/7`. -/
theorem bicharSix_doubleThree (x y : ZMod 3) :
    bicharSix.toFun (doubleThree x) (doubleThree y) = bicharThree.toFun x y := by
  revert x y
  decide

/-- The inclusion of the pointed category of `bicharThree` into that of `bicharSix`. -/
def inclThreeSix : Pointed bicharThree ⥤ Pointed bicharSix :=
  pushforward doubleThree bicharThree bicharSix

instance inclThreeSix_faithful : inclThreeSix.Faithful :=
  pushforward_faithful _ _ _

/-- The inclusion of the pointed category of `bicharThree` into that of `bicharSix` is
braided. -/
instance inclThreeSixBraided : inclThreeSix.Braided :=
  pushforwardBraided doubleThree bicharThree bicharSix bicharSix_doubleThree

end Six

end Pointed

end TensorCat
