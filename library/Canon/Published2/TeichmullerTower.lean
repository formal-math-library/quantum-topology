/-
The levels of the Teichmüller tower.
-/
import Canon.Surface.Basic

/-!
# The Teichmüller tower

The Teichmüller tower consists of the moduli of all stable curves with marked points, linked by
gluing.  The moduli of curves of genus `g` with `n` marked points have dimension `3g - 3 + n`, the
level of the type `(g, n)`.  Grothendieck's principle says that the surfaces of level one carry the
generators of the whole tower and those of level two the relations.

## Main definitions

* `Published2.TeichmullerTower.HasLevelLE S k`: the surface `S` is stable of level at most `k`.
-/

namespace Published2.TeichmullerTower

/-- The surface `S` stands in the Teichmüller tower at a level of at most `k`: for some `g` and `n`
with `2g - 2 + n > 0` and `3g - 3 + n ≤ k` it is a surface of genus `g` with `n` punctures.

For `k = 1` these are the surfaces that carry the moves between markings, for `k = 2` those that
carry the relations between the moves.

See more: bakalov-kirillov-lego-teichmuller-game p.3 -/
def HasLevelLE (S : Type*) [TopologicalSpace S] (k : ℕ) : Prop :=
  ∃ g n : ℕ, 2 < 2 * g + n ∧ 3 * g + n ≤ k + 3 ∧ Surface.IsOfType S g 0 n

end Published2.TeichmullerTower
