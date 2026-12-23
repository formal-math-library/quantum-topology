/-
The sign bicharacters of super vector spaces and of the three-fermion category.
-/
import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.Tactic.Ring

/-!
# Sign bicharacters

A bicharacter of an abelian group `G` with values in the units of `k` is a homomorphism
`G →* G →* kˣ`.  It is the braiding of a pointed braided category with trivial associator, the
simple objects of which form the group `G`.  This file has three bicharacters with the values
`1` and `-1`.

## Main definitions

* `Published3.superSign k`: the Koszul sign on `ℤ/2`, the braiding of super vector spaces.
* `Published3.doubleSuperSign k`: the bicharacter on `ℤ/2 × ℤ/2` of the Deligne product of two
  copies of the category of super vector spaces.
* `Published3.threeFermionSign k`: the bicharacter on `ℤ/2 × ℤ/2` of the three-fermion category.
-/

universe u v

namespace Published3

variable (k : Type u) [CommRing k]

/-- The bicharacter `(x, y) ↦ (-1) ^ B(x, y)` of a form `B` with values in `ℤ/2` that is additive
in both variables. -/
def signBicharacter {A : Type v} [AddCommGroup A] (B : A → A → ZMod 2)
    (hl : ∀ x y z, B (x + y) z = B x z + B y z) (hr : ∀ x y z, B x (y + z) = B x y + B x z) :
    Multiplicative A →* Multiplicative A →* kˣ :=
  MonoidHom.mk'
    (fun x => MonoidHom.mk'
      (fun y => Units.map (Int.castRingHom k) ((-1 : ℤˣ) ^ B x.toAdd y.toAdd))
      fun y z => by rw [toAdd_mul, hr, uzpow_add, map_mul])
    fun x y => MonoidHom.ext fun z => by
      change Units.map _ ((-1 : ℤˣ) ^ B (x * y).toAdd z.toAdd) = Units.map _ _ * Units.map _ _
      rw [toAdd_mul, hl, uzpow_add, map_mul]

/-- The **Koszul sign**: the bicharacter `(x, y) ↦ (-1) ^ (x y)` of the group `ℤ/2`.  Its value is
`-1` if `x` and `y` are odd, and `1` otherwise.  It is the braiding of the category of super vector
spaces, in which the exchange of two odd vectors gives a sign.

See more: dgno-braided-fusion-i p.19
See more: reutter-semisimple-4-dimensional p.19
Convention: the group is written multiplicatively; `k` may be any commutative ring, and over a ring in which `2 = 0` all values are `1`. -/
def superSign : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* kˣ :=
  signBicharacter k (fun x y => x * y) add_mul mul_add

/-- The exchange of two super vector spaces is symmetric. -/
theorem superSign_mul_superSign (x y : Multiplicative (ZMod 2)) :
    superSign k x y * superSign k y x = 1 := by
  change Units.map _ ((-1 : ℤˣ) ^ (x.toAdd * y.toAdd)) *
    Units.map _ ((-1 : ℤˣ) ^ (y.toAdd * x.toAdd)) = 1
  rw [mul_comm y.toAdd, ← map_mul, Int.units_mul_self, map_one]

/-- The bicharacter `(x, y) ↦ (-1) ^ (x₁ y₁ + x₂ y₂)` of the group `ℤ/2 × ℤ/2`, the product of the
Koszul signs of the two factors.  It is the braiding of the Deligne product of two copies of the
category of super vector spaces.

See more: jones-morrison-nikshych-rowell-g-crossed p.9
See more: fsv-bicategories-boundary-conditions p.25
Convention: the group is written multiplicatively; `k` may be any commutative ring. -/
def doubleSuperSign :
    Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) →* kˣ :=
  signBicharacter k (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun x y z => by rw [Prod.fst_add, Prod.snd_add]; ring)
    fun x y z => by rw [Prod.fst_add, Prod.snd_add]; ring

/-- The bicharacter `(x, y) ↦ (-1) ^ (x₁ y₁ + x₂ y₂ + x₁ y₂)` of the group `ℤ/2 × ℤ/2`.  It is the
braiding of the three-fermion category `SO(8)₁`: its value at `(x, x)` is `-1` for the three
elements `x` different from `(0, 0)`, the three fermions `ψ₁ = (1, 0)`, `ψ₂ = (0, 1)` and
`ψ₃ = (1, 1)`.

See more: bbcw-symmetry-fractionalization-defects p.148
Convention: the group is written multiplicatively; `k` may be any commutative ring. -/
def threeFermionSign :
    Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) →* kˣ :=
  signBicharacter k (fun x y => x.1 * y.1 + x.2 * y.2 + x.1 * y.2)
    (fun x y z => by rw [Prod.fst_add, Prod.snd_add]; ring)
    fun x y z => by rw [Prod.fst_add, Prod.snd_add]; ring

end Published3
