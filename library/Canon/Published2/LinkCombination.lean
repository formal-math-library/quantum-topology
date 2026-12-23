/-
Invariants of framed links coloured by linear combinations of objects.
-/
import Canon.ReshetikhinTuraev.Invariant

/-!
# Framed links coloured by linear combinations

The invariant `J_L(X_1, …, X_m)` of a framed link whose components are coloured by objects of a
ribbon category extends multilinearly to components coloured by formal linear combinations of
objects.  An example is the Kirby colour `∑_a (dim X_a) X_a`, the sum over the classes of simple
objects.  If these classes have degrees, it is the sum of its parts of the various degrees, and a
link with a degree on each component is coloured by these parts.

## Main definitions

* `Published2.LinkCombination.IsValue`: the values of a framed link coloured by linear
  combinations.
* `Published2.LinkCombination.refinedKirbyColour`: the coefficients of the part of the Kirby colour
  of a given degree.
-/

universe w v u

namespace Published2.LinkCombination

open CategoryTheory MonoidalCategory Limits ReshetikhinTuraev
open scoped Manifold

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The scalar `F` is a value `J_L(x_1, …, x_m)` of the framed link `L` in the 3-sphere whose
components are coloured by linear combinations of objects: the `i`-th colour is the formal sum
`x_i = ∑_j (c i j) V_j` of objects of the ribbon category `C` with twist `θ`.

The Reshetikhin–Turaev invariant `J_L(V_1, …, V_m)` of links coloured by objects is extended
multilinearly to such colours, so `F` is the sum of
`(∏_i c i (λ i)) * J_L(V_(λ 1), …, V_(λ m))` over all the maps `λ` from the components to the
finite family `V`.  The coefficients are arbitrary; those of the Kirby colour are the dimensions of
the simple objects.  The link is read as the closure of a braid word `w` with its blackboard
framing, on which `e` names the components.

See more: barenz-barrett-dichromatic-state-sum p.15
See more: barenz-barrett-dichromatic-state-sum p.13
See more: habiro-le-unified-simple-lie p.92
See more: habiro-unified-wrt p.20
See more: habiro-unified-wrt p.5
See more: bbc-spin-modular-categories p.15
Convention: a relation, false unless `θ` is a ribbon structure; that all words that present `L` give the same sum is the theorem of Reshetikhin and Turaev. A positive crossing is the braiding. A trace that is not a scalar counts as `0`, which does not happen when `End 𝟙 = k`. -/
def IsValue (θ : 𝟭 C ≅ 𝟭 C) {J : Type*} [Fintype J] (V : J → C) [HasBiproduct V] {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (c : Fin m → J → k) (F : k) : Prop :=
  TensorCat.IsRibbon θ ∧
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w),
      Braid.IsFramedClosure w L e ∧
        F = ∑ col : Component w → J, (∏ i, c i (col (e i))) *
          TensorCat.endScalar k (braidClosureValue.colouredTrace θ V w col)

open Classical in
/-- The coefficients of the refined Kirby colour `ω_g = ∑_{deg X = g} (dim X) X`, the part of degree
`g` of the Kirby colour of a premodular category whose classes of simple objects have the degrees
`deg`: a class has its dimension as coefficient if its degree is `g`, and `0` if not.

See more: bbc-spin-modular-categories p.17
Convention: a formal linear combination is given by its coefficients; the degree is any function on the classes of simple objects. -/
noncomputable def refinedKirbyColour {G : Type*} (θ : 𝟭 C ≅ 𝟭 C)
    (deg : TensorCat.SimpleClass C → G) (g : G) (a : TensorCat.SimpleClass C) : k :=
  if deg a = g then TensorCat.ribbonScalarDim k θ a.out else 0

end Published2.LinkCombination
