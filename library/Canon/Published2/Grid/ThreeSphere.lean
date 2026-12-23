/-
The circles of a grid diagram in the three-sphere.
-/
import Canon.Published2.Grid.Torus
import Canon.Published3.Topology.CliffordTorus

/-!
# The circles of a grid diagram in the three-sphere

The torus of a grid diagram is the Heegaard torus of a genus one Heegaard diagram of the
three-sphere: the horizontal circles bound discs on one side of it, the vertical circles on the
other.  Here the three-sphere is the unit sphere of `ℝ⁴` and the torus is the Clifford torus.

## Main definitions

* `Published2.ToroidalGrid.alphaCircle`, `Published2.ToroidalGrid.betaCircle`: the two families of
  circles in the three-sphere.
-/

namespace Published2.ToroidalGrid

/-- The `j`-th circle `α` of the Heegaard diagram of the three-sphere given by a grid of grid number
`n`: the horizontal circle `j` of the grid on the Clifford torus.  It bounds a disc in the solid
torus `x₀² + x₁² ≤ x₂² + x₃²`.

See more: manolescu-ozsvath-sarkar-combinatorial p.14
See more: manolescu-ozsvath-sarkar-combinatorial p.6
Convention: the three-sphere is the unit sphere of ℝ⁴ and its Heegaard torus the Clifford torus, which the pages leave open. -/
noncomputable def alphaCircle (n : ℕ) (j : Fin n) (u : Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Published3.cliffordTorusMap (horizontal n j u)

/-- The `i`-th circle `β` of the Heegaard diagram of the three-sphere given by a grid of grid number
`n`: the vertical circle `i` of the grid on the Clifford torus.  It bounds a disc in the solid torus
`x₂² + x₃² ≤ x₀² + x₁²`.

See more: manolescu-ozsvath-sarkar-combinatorial p.14
See more: manolescu-ozsvath-sarkar-combinatorial p.6
Convention: the three-sphere is the unit sphere of ℝ⁴ and its Heegaard torus the Clifford torus, which the pages leave open. -/
noncomputable def betaCircle (n : ℕ) (i : Fin n) (v : Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Published3.cliffordTorusMap (vertical n i v)

end Published2.ToroidalGrid
