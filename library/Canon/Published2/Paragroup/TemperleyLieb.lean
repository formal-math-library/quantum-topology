import Canon.Published2.Paragroup.FourGraphs
import Mathlib.Analysis.Complex.Circle

/-!
# The Temperley–Lieb connection of a graph

A bipartite graph with a Perron–Frobenius eigenvector carries a connection on the square all of
whose sides are this graph. Its value on a cell is that of a crossing in the Kauffman bracket, in
the representation of the Temperley–Lieb algebras on the paths of the graph. For the Dynkin diagrams
it is the connection from which their subfactors are built.

## Main definitions

* `Published2.Paragroup.constantSquare G μ hμ`: the four graphs all of which are `G`.
* `Published2.Paragroup.temperleyLiebConnection G μ hμ ε`: the Temperley–Lieb connection.
-/

namespace Published2.Paragroup

variable {V : Type} (G : BipartiteMultigraph V) (μ : V → ℝ) (hμ : ∀ v, 0 < μ v)

/-- The four graphs around a square all of which are the bipartite graph `G`, with the weights `μ`.
So `V₀` and `V₃` are the vertices of `G` on one side, and `V₁` and `V₂` those on the other side.

See more: standard textbooks -/
def constantSquare : FourGraphs V V where
  upper := G
  lower := { G with
    side := fun v => !G.side v
    side_ne := fun v w h => by simpa using G.side_ne v w h }
  Edge v w := Fin (G.adj v w)
  side_eq v w e := Bool.eq_not.2 (G.side_ne v w e.pos.ne')
  upperWeight := μ
  lowerWeight := μ
  upperWeight_pos := hμ
  lowerWeight_pos := hμ

open Classical in
/-- The **Temperley–Lieb connection** of the bipartite graph `G` with weights `μ` and parameter `ε`,
a complex number of modulus one. A cell with upper left corner `a`, upper right corner `b`, lower
left corner `c` and lower right corner `d` has the value

`ε · δ + ε⁻¹ · √(μ b μ c / (μ a μ d)) · δ'`,

where `δ` is `1` if the two ways around the cell from `a` to `d` are the same path, and `0`
otherwise, and `δ'` is `1` if each of them goes along one edge and back along the same edge, so that
`a = d`, and `0` otherwise. On a graph without multiple edges `δ` says that `b = c`, and `δ'` that
`a = d`.

If `μ` is a Perron–Frobenius eigenvector of eigenvalue `β`, the connection is biunitary exactly for
`ε² + ε⁻² = -β`. For a Dynkin diagram with Coxeter number `N` one takes `ε = i exp (π i / 2 N)`.

See more: standard textbooks -/
noncomputable def temperleyLiebConnection (ε : Circle) : (constantSquare G μ hμ).Connection :=
  fun a b c d upper left right lower =>
    (if (⟨a, c, left⟩ : G.Dart) = ⟨a, b, upper⟩ ∧ (⟨c, d, lower⟩ : G.Dart) = ⟨b, d, right⟩
      then (ε : ℂ) else 0) +
    if (⟨c, d, lower⟩ : G.Dart) = (⟨a, c, left⟩ : G.Dart).rev ∧
        (⟨b, d, right⟩ : G.Dart) = (⟨a, b, upper⟩ : G.Dart).rev
      then (ε : ℂ)⁻¹ * (√(μ b * μ c / (μ a * μ d)) : ℝ) else 0

end Published2.Paragroup
