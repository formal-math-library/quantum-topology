/-
The Alexander gradings of the non-torsion classes of the minus grid homology.
-/
import Canon.Grid.MinusHomology
import Mathlib.Data.ZMod.Basic

/-!
# Alexander gradings of non-torsion classes

The minus grid homology of a grid diagram of a knot, with coefficients in the field with two
elements, is a bigraded module over a polynomial ring in one variable `U`.  The `τ`-invariant is
minus the largest Alexander grading of a homogeneous element that is not `U`-torsion.

## Main definition

* `Published3.Grid.nonTorsionDegrees G`: the set of the Alexander gradings of these elements.
-/

namespace Published3.Grid

/-- The **Alexander gradings of the non-torsion classes** of a grid diagram `G` of a knot: the
integers `a` such that the minus grid homology of `G` over the field with two elements has a
homogeneous element of Alexander grading `a` that no power of `U` kills, where `U` acts as the
variable of any `O`.  The invariant `τ(G)` is minus the largest of them.

Original citation: Ozsváth, Stipsicz, Szabó, Grid Homology for Knots and Links.
See more: Kubota, Quasi-isomorphism of grid chain complexes for a connected sum of knots,
arXiv:2312.02610, Definition 1.3
Convention: for a diagram of a link a class counts when its Alexander gradings for all components are the integer `a` and no power of the variable of any column kills it. -/
def nonTorsionDegrees {n : ℕ} (G : _root_.Grid.Diagram n) : Set ℤ :=
  {a | ∃ (d : ℤ) (ξ : G.minusHomology (ZMod 2) fun _ => 1),
    (ξ ∈ G.minusHomologyPiece (ZMod 2) (fun _ => 1) d fun _ => (a : ℚ)) ∧
      ∀ (i : Fin n) (m : ℕ), (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ m • ξ ≠ 0}

end Published3.Grid
