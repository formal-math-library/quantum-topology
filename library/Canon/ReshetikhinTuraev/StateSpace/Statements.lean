import Canon.ReshetikhinTuraev.StateSpace
import Canon.TensorCat.Modular
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The dimensions of the state spaces of the Reshetikhin–Turaev theory

The Verlinde formula for the dimension of the vector space that the Reshetikhin–Turaev theory
of a modular category assigns to a closed oriented surface of genus `g`: in the ground field,
this dimension is `∑ (D / dim V) ^ (2 g - 2)`, the sum over the classes of simple objects.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- **The Verlinde formula for the dimensions of the state spaces** (Bartlett, formula (5.35)).
Let `C` be a modular category over an algebraically closed field `k`, with twist `θ`, and let
`D` be a square root in `k` of the sum of the squares of the dimensions of the simple objects,
one for each isomorphism class. Then the dimension `d(a)` of every simple object is not zero,
the entries of the normalised matrix `D⁻¹ s` in the row of the unit object are the `d(a) / D`,
and for every `g` the state space of genus `g` is finite dimensional, of dimension
`∑ (D / d(a)) ^ (2 g - 2) = ∑ ((D⁻¹ s)(𝟙, a)) ^ (2 - 2 g)` in `k`, the sums running over the
classes `a` of simple objects.

Convention: the ground field is algebraically closed, of any characteristic; the classes of simple objects are indexed by `TensorCat.SimpleClass C` and dimensions and `s` are read on the representatives `a.out`; the surface enters through its genus `g` alone, and the state space does not depend on `D`.

Catalogue: qt-thm-newst-117
First proved or stated (we believe): Verlinde (1988), Fusion rules and modular transformations in 2D conformal field theory; Turaev (1994), Quantum Invariants of Knots and 3-Manifolds. -/
theorem natCast_finrank_stateSpace {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] [HasFiniteBiproducts C] [IsFusion k C] [Fintype (SimpleClass C)]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsModular k θ) (D : k) (hD : D ^ 2 = premodularDim k θ) (g : ℕ) :
    (∀ a : SimpleClass C, ribbonScalarDim k θ a.out ≠ 0) ∧
      (∀ a : SimpleClass C,
        (D⁻¹ • sMatrix k θ) (SimpleClass.unit k C) a = ribbonScalarDim k θ a.out / D) ∧
      Module.Finite k (stateSpace k C g) ∧
      (Module.finrank k (stateSpace k C g) : k) =
        ∑ a : SimpleClass C, (D / ribbonScalarDim k θ a.out) ^ (2 * (g : ℤ) - 2) ∧
      (Module.finrank k (stateSpace k C g) : k) =
        ∑ a : SimpleClass C, ((D⁻¹ • sMatrix k θ) (SimpleClass.unit k C) a) ^ (2 - 2 * (g : ℤ)) :=
  sorry

end ReshetikhinTuraev
