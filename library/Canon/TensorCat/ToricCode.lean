/-
The toric code and the three-fermion category: the two modular categories of vector spaces
graded by the Klein four-group, with trivial associativity constraint, in which one,
respectively each, of the three non-trivial lines is a fermion.
-/
import Canon.TensorCat.VecG
import Canon.TensorCat.VecG.Braided
import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The toric code and the three-fermion category

Two modular categories whose simple objects `1`, `e`, `m`, `ε` are invertible and form the
group `ℤ/2 × ℤ/2`.  Both are categories of finite dimensional complex vector spaces graded by
`ℤ/2 × ℤ/2`, with the tensor product of graded vector spaces and the associativity constraint
of the trivial 3-cocycle; the braiding exchanges two homogeneous vectors up to a sign
`c (g, h)`, a bicharacter of the degrees, and the twist multiplies a homogeneous vector of
degree `g` by `c (g, g)`.

* For the toric code `c ((a, b), (a', b')) = (-1)^(a b')`: the twists of `1`, `e`, `m`, `ε`
  are `1`, `1`, `1`, `-1`.
* For the three-fermion category `c ((a, b), (a', b')) = (-1)^(a a' + b b' + a b')`: the
  twists are `1`, `-1`, `-1`, `-1`.

Each of the two is the whole category: the tuple of the type of graded vector spaces, its
category, linear and monoidal structures, its braiding and its twist.

* `TensorCat.ToricCode`: the toric code, with type of objects `ToricCode.1` and twist
  `ToricCode.twist`.
* `TensorCat.ThreeFermion`: the three-fermion category, with type of objects
  `ThreeFermion.1` and twist `ThreeFermion.twist`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The sign `(-1)^(a b')` of two elements `(a, b)` and `(a', b')` of `ℤ/2 × ℤ/2`. -/
def ToricCode.sign (x y : ZMod 2 × ZMod 2) : ℤˣ :=
  (-1) ^ (x.1 * y.2).val

theorem ToricCode.sign_add_left :
    ∀ x y z : ZMod 2 × ZMod 2, sign (x + y) z = sign x z * sign y z := by
  decide

theorem ToricCode.sign_add_right :
    ∀ x y z : ZMod 2 × ZMod 2, sign x (y + z) = sign x y * sign x z := by
  decide

/-- The abelian 3-cocycle `(1, c)` on the group `ℤ/2 × ℤ/2` with values in the non-zero
complex numbers: the 3-cocycle is trivial and `c ((a, b), (a', b')) = (-1)^(a b')`, a
bicharacter. -/
def ToricCode.cocycle :
    groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ :=
  ⟨(1, fun x y => Units.map (Int.castRingHom ℂ : ℤ →* ℂ)
      (ToricCode.sign (Multiplicative.toAdd x) (Multiplicative.toAdd y))),
    (groupCohomology.isAbelianMulCocycle₃_one_left_iff _).2
      ⟨fun a b d => by
        change Units.map _ (sign (Multiplicative.toAdd a + Multiplicative.toAdd b) _) = _
        rw [sign_add_left, map_mul],
      fun a b d => by
        change Units.map _ (sign _ (Multiplicative.toAdd b + Multiplicative.toAdd d)) = _
        rw [sign_add_right, map_mul]⟩⟩

/-- The toric code modular category, with all its structure.  The first component is the
type of objects: the finite dimensional complex vector spaces graded by the group
`ℤ/2 × ℤ/2`.  The further components are the category structure; the additive and the
`ℂ`-linear structure on morphisms; the monoidal structure, the tensor product of graded
vector spaces with the associativity constraint of the trivial 3-cocycle; the braided
structure, whose braiding exchanges two homogeneous vectors of degrees `(a, b)` and
`(a', b')` up to the sign `(-1)^(a b')`; and the twist, which multiplies a homogeneous vector
of degree `(a, b)` by `(-1)^(a b)`.  Its simple objects are the four lines `1`, `e`, `m`, `ε`
of degrees `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`, with twists `1`, `1`, `1`, `-1`.

Convention: the category is the whole tuple; its type of objects is written `ToricCode.1`, its twist is the last component; a model with the fusion rules, F-matrices, braidings and twists of the source for `e = (0, 1)`, `m = (1, 0)`; the realisation as the quantum double of `ℤ/2` is a theorem.

See more: rowell-stong-wang-classification-mtc p.39 -/
def ToricCode :
    (C : Type 1) × (_ : Category.{0} C) × (_ : Preadditive C) × (_ : Linear ℂ C) ×
      (_ : MonoidalCategory C) × (_ : BraidedCategory C) × (𝟭 C ≅ 𝟭 C) :=
  ⟨VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle ToricCode.cocycle), inferInstance,
    inferInstance, inferInstance, inferInstance, VecG.braidedCategory ToricCode.cocycle,
    VecG.twist ToricCode.cocycle⟩

namespace ToricCode

instance : Category ToricCode.1 := ToricCode.2.1

instance : Preadditive ToricCode.1 := ToricCode.2.2.1

instance : Linear ℂ ToricCode.1 := ToricCode.2.2.2.1

instance : MonoidalCategory ToricCode.1 := ToricCode.2.2.2.2.1

instance : BraidedCategory ToricCode.1 := ToricCode.2.2.2.2.2.1

/-- The twist of the toric code: the last component of the tuple. -/
def twist : 𝟭 ToricCode.1 ≅ 𝟭 ToricCode.1 := ToricCode.2.2.2.2.2.2

end ToricCode

/-- The sign `(-1)^(a a' + b b' + a b')` of two elements `(a, b)` and `(a', b')` of
`ℤ/2 × ℤ/2`. -/
def ThreeFermion.sign (x y : ZMod 2 × ZMod 2) : ℤˣ :=
  (-1) ^ (x.1 * y.1 + x.2 * y.2 + x.1 * y.2).val

theorem ThreeFermion.sign_add_left :
    ∀ x y z : ZMod 2 × ZMod 2, sign (x + y) z = sign x z * sign y z := by
  decide

theorem ThreeFermion.sign_add_right :
    ∀ x y z : ZMod 2 × ZMod 2, sign x (y + z) = sign x y * sign x z := by
  decide

/-- The abelian 3-cocycle `(1, c)` on the group `ℤ/2 × ℤ/2` with values in the non-zero
complex numbers: the 3-cocycle is trivial and `c ((a, b), (a', b')) = (-1)^(a a' + b b' + a b')`,
a bicharacter. -/
def ThreeFermion.cocycle :
    groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ :=
  ⟨(1, fun x y => Units.map (Int.castRingHom ℂ : ℤ →* ℂ)
      (ThreeFermion.sign (Multiplicative.toAdd x) (Multiplicative.toAdd y))),
    (groupCohomology.isAbelianMulCocycle₃_one_left_iff _).2
      ⟨fun a b d => by
        change Units.map _ (sign (Multiplicative.toAdd a + Multiplicative.toAdd b) _) = _
        rw [sign_add_left, map_mul],
      fun a b d => by
        change Units.map _ (sign _ (Multiplicative.toAdd b + Multiplicative.toAdd d)) = _
        rw [sign_add_right, map_mul]⟩⟩

/-- The three-fermion category, the modular category `(D₄, 1)`, with all its structure.  The
first component is the type of objects: the finite dimensional complex vector spaces graded
by the group `ℤ/2 × ℤ/2`.  The further components are the category structure; the additive
and the `ℂ`-linear structure on morphisms; the monoidal structure, the tensor product of
graded vector spaces with the associativity constraint of the trivial 3-cocycle; the braided
structure, whose braiding exchanges two homogeneous vectors of degrees `(a, b)` and
`(a', b')` up to the sign `(-1)^(a a' + b b' + a b')`; and the twist, which multiplies a
homogeneous vector of degree `(a, b)` by `(-1)^(a a + b b + a b)`.  Its simple objects are the
four lines `1`, `e`, `m`, `ε` of degrees `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)`, with twists
`1`, `-1`, `-1`, `-1`: the braiding of each of `e`, `m`, `ε` with itself is `-1`, so that
these three are fermions.

Convention: the category is the whole tuple; its type of objects is written `ThreeFermion.1`, its twist is the last component; a model with the fusion rules, F-matrices, braidings and twists of the source for `e = (1, 0)`, `m = (0, 1)`; dimensions, S-matrix and central charge are theorems.

See more: rowell-stong-wang-classification-mtc p.39 -/
def ThreeFermion :
    (C : Type 1) × (_ : Category.{0} C) × (_ : Preadditive C) × (_ : Linear ℂ C) ×
      (_ : MonoidalCategory C) × (_ : BraidedCategory C) × (𝟭 C ≅ 𝟭 C) :=
  ⟨VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle), inferInstance,
    inferInstance, inferInstance, inferInstance, VecG.braidedCategory ThreeFermion.cocycle,
    VecG.twist ThreeFermion.cocycle⟩

namespace ThreeFermion

instance : Category ThreeFermion.1 := ThreeFermion.2.1

instance : Preadditive ThreeFermion.1 := ThreeFermion.2.2.1

instance : Linear ℂ ThreeFermion.1 := ThreeFermion.2.2.2.1

instance : MonoidalCategory ThreeFermion.1 := ThreeFermion.2.2.2.2.1

instance : BraidedCategory ThreeFermion.1 := ThreeFermion.2.2.2.2.2.1

/-- The twist of the three-fermion category: the last component of the tuple. -/
def twist : 𝟭 ThreeFermion.1 ≅ 𝟭 ThreeFermion.1 := ThreeFermion.2.2.2.2.2.2

end ThreeFermion

end TensorCat

end
