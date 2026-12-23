/-
Spaces of the homotopy type of a CW complex.
-/
import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# Spaces of the homotopy type of a CW complex

Whitehead's theorem and the finiteness arguments about mapping spaces ask of a space only that
some CW complex be homotopy equivalent to it.  The space itself need have no cells and need not
be Hausdorff: a contractible space qualifies, whatever its local behaviour.

## Main definitions

* `Topology.HasCWHomotopyType X`: some CW space is homotopy equivalent to `X`.
-/

open scoped ContinuousMap

namespace Topology

universe v

/-- The space `X` **has the homotopy type of a CW complex** if it is homotopy equivalent to a
CW space `K`.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.23.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5, before Proposition 5
Convention: `K` lives in the universe of `X`; its cells, its dimension and the number of its components are unrestricted, and `K` is Hausdorff, as every CW complex of the sources is. -/
def HasCWHomotopyType (X : Type v) [TopologicalSpace X] : Prop :=
  ∃ (K : Type v) (_ : TopologicalSpace K) (_ : CWSpace K), Nonempty (X ≃ₕ K)

end Topology
