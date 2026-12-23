import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Homotopy.Contractible
import Canon.Skein.MultiCurve.DehnThurston
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.RepresentationTheory.FiniteGroup.RepresentationType
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

namespace Skein

/-- The index set `E = {g - 1, g + 1, …, 3g - 3} = {g - 1 + 2j | j = 0, 1, …, g - 1}` of
Gilmer–Masbaum's genus-`g` expansions of Verlinde numbers in powers of `p`; empty for `g = 0`.
See more: gilmer-masbaum-skein-surface-times-circle, §6, unnumbered.
Catalogue: qt-not-index-set-e. -/
def verlindeExponents (g : ℕ) : Finset ℕ :=
  (Finset.range g).image fun j => g - 1 + 2 * j

end Skein
