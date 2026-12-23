/-
The Reshetikhin–Turaev value of a ribbon graph with components coloured by formal linear
combinations.
-/
import Canon.RibbonDiagram.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Ribbon graphs coloured by formal linear combinations

The invariants of 3-manifolds given by surgery colour the components of a link not by one object of
a ribbon category, but by a formal linear combination of objects, such as a Kirby colour.  The value
of a ribbon graph is extended to such colours by linearity in each of them.

## Main definition

* `Published2.ColourExpansion.evalSum θ D c`: the value of the ribbon graph `D` with its open
  colours replaced by the formal linear combinations `c`.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.ColourExpansion

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]

/-- The value of a ribbon graph whose `n` open colours are **formal linear combinations of
objects**. The graph is given for every choice of the open colours, `D V` being the graph with the
colours `V 0`, …, `V (n - 1)`, and the open colour `i` is the combination `c i = ∑_V c_i(V) V`.  The
Reshetikhin–Turaev functor `F` is extended by linearity in each colour: `F(D(c)) = ∑_V c_0(V_0) ⋯
c_{n-1}(V_{n-1}) F(D(V_0, …, V_{n-1}))`.

See more: costantino-geer-patureau-surgery-non-semisimple p.24
See more: costantino-geer-patureau-surgery-non-semisimple p.9
Convention: the open colours are meant to be those of closed components or of edges between coupons, so that the ends of the graph do not depend on them. -/
def evalSum (θ : 𝟭 C ≅ 𝟭 C) {n : ℕ} {X Y : FreeMonoidalCategory (C × Bool)}
    (D : (Fin n → C) → RibbonDiagramB C X Y) (c : Fin n → C →₀ k) :
    RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y :=
  ∑ V ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (V i)) • RibbonDiagramB.eval θ (D V)

end Published2.ColourExpansion

end
