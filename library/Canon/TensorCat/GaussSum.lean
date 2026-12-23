import Canon.TensorCat.Modular
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gauss sums and the central charge of a pre-modular category

For a pre-modular category `C` with ribbon structure `θ`, the Gauss sums are
`τ^±(C) = ∑ θ_X^{±1} dim(X)^2`, the sum running over the isomorphism classes of simple
objects.  Over the complex numbers, and more generally for a base field with a homomorphism
`φ` into them, the multiplicative central charge is `ξ(C) = τ^+(C) / √(dim C)` with
`dim C = ∑ dim(X)^2`; over the complex numbers the additive central charge is the class `c` in
`ℚ/8ℤ` with `ξ(C) = exp(2πi c/8)`.

## Main definitions

* `TensorCat.gaussSum k θ ε`: the Gauss sum `τ^ε`, for a sign `ε : ℤˣ`.
* `TensorCat.IsPositiveTwist φ θ`: pre-modular with every simple object of positive real
  dimension under the embedding `φ`.
* `TensorCat.centralCharge φ θ`: the multiplicative central charge for the embedding `φ`, a
  complex number.
* `TensorCat.additiveCentralCharge θ`: the additive central charge, in `AddCircle (8 : ℚ)`.

Twists, dimensions and classes of simple objects are those of `Canon.TensorCat.Modular`: the
scalars `twistScalar k θ X` and `ribbonScalarDim k θ X`, and `SimpleClass C` with its chosen
representatives `a.out`.  A pair `(C, θ)` is pre-modular when `IsPremodular k θ` holds.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section GaussSum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The sum `∑ θ_X^ε · dim(X)^2` over the isomorphism classes of simple objects, for an
automorphism `θ` of the identity functor and a sign `ε = ±1`: the twist and the dimension of a
class are read as scalars on its chosen representative, and the sum is that of the non-zero
terms when these are finitely many (`0` otherwise). -/
noncomputable def gaussSumAux (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) : k :=
  ∑ᶠ a : SimpleClass C, twistScalar k θ a.out ^ (ε : ℤ) * ribbonScalarDim k θ a.out ^ 2

open Classical in
/-- The Gauss sum `τ^ε(C) = ∑ θ_X^ε · dim(X)^2` of a pre-modular category `C` with ribbon
structure `θ`, for a sign `ε = ±1`.  The sum runs over the isomorphism classes of simple
objects; the twist `θ_X` and the dimension `dim(X)` are read as scalars on the chosen
representative of a class.  So `gaussSum k θ 1` is `τ^+` and `gaussSum k θ (-1)` is `τ^-`.

Convention: the value is `0` when `C` with `θ` is not pre-modular. In a pre-modular category the sum is finite; for `ε = -1` the inverse of a twist scalar `0`, the default of `twistScalar`, is `0`, which does not occur over an algebraically closed field: there no twist scalar of a simple object is `0`.

See more: egno-tensor-categories p.246
See more: dgno-braided-fusion-i p.65 -/
noncomputable def gaussSum (θ : 𝟭 C ≅ 𝟭 C) (ε : ℤˣ) : k :=
  if IsPremodular k θ then gaussSumAux k θ ε else 0

end GaussSum

section CentralCharge

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The ribbon structure `θ` of a pre-modular category over a field `k` is positive for an
embedding `φ` of `k` into `ℂ` when `φ` maps the dimension of every simple object with respect to
`θ` to a positive real number: for each isomorphism class of simple objects, the image under
`φ` of the dimension of its chosen representative is a positive real number.  The dimensions
of a ribbon structure are those of the spherical structure that it defines, and positivity of
the twist is positivity of that structure.

Convention: the spherical structure of the source is given here by the ribbon structure `θ` of a pre-modular category, whose dimensions are those of `ribbonScalarDim`; the source's embedding, of the real cyclotomic numbers of `k` into `ℝ`, is the restriction of `φ`.

See more: dgno-braided-fusion-i p.11 -/
def IsPositiveTwist (φ : k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsPremodular k θ ∧
    ∀ a : SimpleClass C, ∃ r : ℝ, 0 < r ∧ φ (ribbonScalarDim k θ a.out) = (r : ℂ)

open Classical in
/-- The multiplicative central charge `ξ(C) = τ^+(C) / √(dim C)` of a pre-modular category `C`:
over `ℂ` it is `centralCharge (RingHom.id ℂ) θ`, the Gauss sum `τ^+(C) = gaussSum ℂ θ 1`
divided by the positive square root of `dim C = premodularDim ℂ θ`, the sum of the squares of
the dimensions of the simple objects, one for each isomorphism class, with respect to the
ribbon structure `θ`.  For an algebraically closed field `k` of characteristic zero it depends
on an embedding `φ` of `k` into `ℂ`, of which only the restriction to the cyclotomic numbers
matters.

Convention: defaults outside the source's domain (pre-modular, `k` algebraically closed): `0` when not pre-modular or `Re φ (dim C) ≤ 0`; over other fields the same formula, a twist that is no scalar read as `0`. Inside it the twists are non-zero scalars and `φ (dim C) > 0`, so the root is the positive one.

See more: lan-kong-wen-modular-extensions p.22 -/
noncomputable def centralCharge (φ : k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) : ℂ :=
  if IsPremodular k θ then
    φ (gaussSum k θ 1) / (Real.sqrt (φ (premodularDim k θ)).re : ℝ)
  else 0

end CentralCharge

section AdditiveCentralCharge

/-- The inclusion of `ℚ/8ℤ` into `ℝ/8ℤ`. -/
noncomputable def ratCircleToReal : AddCircle (8 : ℚ) →+ AddCircle (8 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    rw [AddSubgroup.zmultiples_le]
    simp only [AddSubgroup.mem_comap, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      Rat.coe_castHom, Rat.cast_ofNat]
    exact AddSubgroup.mem_zmultiples _)

/-- The complex number `exp(2πi c/8)` of a class `c` in `ℚ/8ℤ`. -/
noncomputable def chargePhase (c : AddCircle (8 : ℚ)) : ℂ :=
  ((ratCircleToReal c).toCircle : ℂ)

open Classical in
/-- The class `c` in `ℚ/8ℤ` with `exp(2πi c/8) = ξ`.  There is at most one; when there is none
(that is, when `ξ` is not a root of unity) the value is `0`. -/
noncomputable def chargeOfPhase (ξ : ℂ) : AddCircle (8 : ℚ) :=
  if h : ∃ c, chargePhase c = ξ then h.choose else 0

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

open Classical in
/-- The additive central charge `c(C)` in `ℚ/8ℤ` of a pre-modular category `C` over `ℂ` with
ribbon structure `θ`: the class `c` with `ξ(C) = exp(2πi c/8)`, where `ξ(C)` is the
multiplicative central charge for the identity embedding of `ℂ`.  Such a class is unique when
it exists, and it exists exactly when `ξ(C)` is a root of unity; the sources prove that it is
one for a modular category.

Convention: the value is `0` when `C` with `θ` is not pre-modular and when `ξ(C)` is not a root of unity; `ℚ/8ℤ` is `AddCircle (8 : ℚ)`.

See more: dgno-braided-fusion-i p.66
See more: lan-kong-wen-modular-extensions p.22 -/
noncomputable def additiveCentralCharge (θ : 𝟭 C ≅ 𝟭 C) : AddCircle (8 : ℚ) :=
  if IsPremodular ℂ θ then chargeOfPhase (centralCharge (RingHom.id ℂ) θ) else 0

end AdditiveCentralCharge

end TensorCat
