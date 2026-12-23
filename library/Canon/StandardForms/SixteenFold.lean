import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.Functor
import Canon.TensorCat.IsingBraided
import Canon.TensorCat.Modular
import Canon.TensorCat.SimpleGroup
import Canon.TensorCat.VecG
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Data.Complex.Basic

/-!
# The categories of the sixteen-fold way

The minimal modular extensions of super vector spaces fall into two series of eight.

* `StandardForms.SixteenFold.IsIsingCategory C ζ`: the braided category `C` is the Ising
  category `I_ζ`, whose braiding on `σ ⊗ σ ≅ 𝟙 ⊕ ψ` is `ζ` on the first summand and `ζ⁻³` on
  the second.
* `StandardForms.SixteenFold.IsPointedCategory κ θ ψ`: the category `C` with twist `θ` is the
  pointed modular category `C(G_κ, q_κ)`, the object `ψ` being the one of `u ∈ G_κ`.

* `StandardForms.SixteenFold.IsToricCode C`: the braided category `C` is braided equivalent to
  the Drinfeld centre `Z(Vec_{ℤ/2})`, the toric code.

Each describes a category up to braided equivalence, as the sources do.
-/

universe v u

namespace StandardForms.SixteenFold

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat groupCohomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

variable (C) in
/-- The braided `ℂ`-linear monoidal category `C` is the Ising category `I_ζ`: it is an Ising
braided category and has a simple object `ψ` other than the unit and a simple object `σ` with
`σ ⊗ σ ≅ 𝟙 ⊕ ψ` such that, through this isomorphism, the braiding of `σ` with itself is
`ζ • 𝟙` on the summand `𝟙` and `ζ⁻³ • 𝟙` on the summand `ψ`.  The unit, `ψ` and `σ` are then
all the simple objects.

Convention: `I_ζ` is given up to braided equivalence by this property; it is stated for every complex `ζ`; the sources name it for `ζ⁸ = -1`.

See more: lan-kong-wen-modular-extensions p.21
See more: dgno-braided-fusion-i p.85 -/
def IsIsingCategory (ζ : ℂ) : Prop :=
  ∃ _ : IsFusion ℂ C, IsIsingBraided ℂ C ∧
    ∃ ψ σ : C, Simple ψ ∧ Simple σ ∧ IsEmpty (ψ ≅ 𝟙_ C) ∧
      ∃ b : BinaryBicone (𝟙_ C) ψ, Nonempty b.IsBilimit ∧
        ∃ e : σ ⊗ σ ≅ b.pt, e.inv ≫ (β_ σ σ).hom ≫ e.hom =
          ζ • (b.fst ≫ b.inl) + ζ ^ (-3 : ℤ) • (b.snd ≫ b.inr)

variable (C) in
/-- The braided `ℂ`-linear monoidal category `C` is the toric code in its form of a quantum
double of `ℤ/2`: it is braided equivalent to the Drinfeld centre `Z(Vec_{ℤ/2})` of the category
of finite-dimensional `ℤ/2`-graded vector spaces with trivial associator.

See more: rowell-stong-wang-classification-mtc p.39 -/
def IsToricCode : Prop :=
  IsBraidedEquivalent ℂ C
    (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))

variable [RightRigidCategory C]

open Classical in
/-- The category `C` with twist `θ` is the pointed modular category `C(G_κ, q_κ)`, with `ψ`
the simple object of `u`: it is modular, its classes of simple objects form a group of four
elements `1, u, v, u * v` with `u² = 1`, and with `v² = u` if `κ⁴ = -1` and `v² = 1` otherwise,
the object `ψ` is in the class of `u`, every simple object has dimension `1`, and the twists of
`1, u, v, u * v` are `1, -1, κ, κ`.

Convention: `C(G_κ, q_κ)` is given up to braided equivalence by this property; the group is written multiplicatively; it is stated for every complex `κ`; the source names it for `κ⁸ = 1`, where `n(κ)` is `1` for `κ⁴ = -1` and `0` for `κ⁴ = 1`.

See more: lan-kong-wen-modular-extensions p.21
See more: lan-kong-wen-modular-extensions p.22 -/
def IsPointedCategory (κ : ℂ) (θ : 𝟭 C ≅ 𝟭 C) (ψ : C) : Prop :=
  IsModular ℂ θ ∧ ∃ (G : Type) (_ : CommGroup G) (x : G → C) (u w : G),
    IsGroupOfSimples x ∧ Nat.card G = 4 ∧ (∀ g, g = 1 ∨ g = u ∨ g = w ∨ g = u * w) ∧
    u ^ 2 = 1 ∧ w ^ 2 = (if κ ^ 4 = -1 then u else 1) ∧ Nonempty (x u ≅ ψ) ∧
    (∀ g, ribbonScalarDim ℂ θ (x g) = 1) ∧
    twistScalar ℂ θ (x 1) = 1 ∧ twistScalar ℂ θ (x u) = -1 ∧
    twistScalar ℂ θ (x w) = κ ∧ twistScalar ℂ θ (x (u * w)) = κ

end StandardForms.SixteenFold
