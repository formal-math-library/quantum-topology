import Canon.Topology.Homotopy.Cofibration.Based
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u v w

namespace ContinuousMap

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- `f` is *homotopic to `g` along the loop class `α`* on the subset `A`: there is a homotopy
`H : f ≃ g` and a loop `a` at `y` with `[a] = α` such that `H (t, x) = a t` for every time `t`
and every `x ∈ A`. With `A = {x₀}` the basepoint of `X` traces the loop `a` during the homotopy.
Original citation: May, Ponto, More Concise Algebraic Topology, §1.4.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3; Miller, Lectures on
Algebraic Topology, Proposition 46.4.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
def HomotopicAlong {y : Y} (α : FundamentalGroup.Concat Y y) (A : Set X) (f g : C(X, Y)) :
    Prop :=
  ∃ (H : f.Homotopy g) (a : Path y y),
    FundamentalGroup.Concat.mk a = α ∧ ∀ (t : unitInterval) (x : X), x ∈ A → H (t, x) = a t

/-- The left action of `π₁(Y, y₀)` on the set `[X, Y]` of based homotopy classes of based maps,
given by its graph: `SMulRel α f g` says `α · [f] = [g]`, i.e. `g` is homotopic to `f` by a free
homotopy along which the basepoint of `X` traces `α` (the lift of May–Ponto's `f ∪ α⁻¹` over
the mapping cylinder of `* → X`). Orbits are free homotopy classes.
The homotopy runs from `g`, the result, to `f`: for a loop `a` of class `α` it is May–Ponto's
`[a][g] = [f]`, so the loop acts as the print's inverse, `α · [f] = [a]⁻¹[f]`. Along the group
isomorphism `α ↦ (unop α)⁻¹` from `FundamentalGroup.Concat` to Mathlib's `FundamentalGroup`
(May's product of loop classes `[q][p] = [q · p]`, first `p`, then `q`)
it is the printed left action.
DIFFERS FROM THE PRINT: as explained above, a loop acts by the inverse of the printed action.
Catalogue: ht-def-action-of-pi-1-y-on-x-y. -/
def BasedMap.SMulRel {x₀ : X} {y₀ : Y} (α : FundamentalGroup.Concat Y y₀)
    (f g : BasedMap x₀ y₀) : Prop :=
  HomotopicAlong α {x₀} g.1 f.1

end ContinuousMap

namespace HomotopyGroup

variable {N : Type w} {Y : Type v} [TopologicalSpace Y] {y : Y}

/-- The action of `π₁(Y, y)` on `πₙ(Y, y)` (`n = card N`), Definition 1.4.1 for `X = Sⁿ`, given
by its graph: `SMulRel α c d` says `α · c = d`, i.e. `c` and `d` have representatives
`γ, δ : (Iⁿ, ∂Iⁿ) → (Y, y)` and there is a homotopy `δ ≃ γ` that is constant on `∂Iⁿ` at each
time, the boundary tracing `α`. For `n = 1` it is conjugation, `α · β = α β α⁻¹`.
The homotopy runs from `δ` (the result `d`) to `γ`: for a loop `a` of class `α` it is May–Ponto's
`[a][d] = [c]`, so the loop acts as the print's inverse, `α · c = [a]⁻¹c`; along
`α ↦ (unop α)⁻¹` it is the printed action of Mathlib's `FundamentalGroup`.
DIFFERS FROM THE PRINT: as explained above, a loop acts by the inverse of the printed action.
Catalogue: ht-def-action-of-the-fundamental-group-on-the-higher-homotopy-group. -/
def SMulRel (α : FundamentalGroup.Concat Y y) (c d : HomotopyGroup N Y y) : Prop :=
  ∃ γ δ : GenLoop N Y y, (⟦γ⟧ : HomotopyGroup N Y y) = c ∧ (⟦δ⟧ : HomotopyGroup N Y y) = d ∧
    ContinuousMap.HomotopicAlong α (Cube.boundary N) δ.1 γ.1

end HomotopyGroup
