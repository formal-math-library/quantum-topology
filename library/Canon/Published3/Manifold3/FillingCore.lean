/-
The core circles of the solid tori of a Dehn filling.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Topology.ThreeManifold.TuraevViro.Growth
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The core of a Dehn filling

A Dehn filling attaches a solid torus `S¹ × D²` to a boundary torus of a 3-manifold. The circle
`S¹ × {0}` in the middle of the solid torus is its core. This file takes its class in the first
homology of the filled manifold.

## Main definitions

* `Published3.fillingCore b i`: the core of the `i`-th solid torus.
* `Published3.fillingCoreClass b i`: its class in the first homology of the filling.
-/

open AlgebraicTopology

noncomputable section

namespace Published3

variable {S ι : Type*} [TopologicalSpace S] (b : ι → C(Circle × Circle, S))

/-- The **core** `S¹ × {0}` of the solid torus `S¹ × D²` that the Dehn filling of `S` along the
parametrised tori `b` attaches to the `i`-th torus, as a parametrised circle in the filled space.

See more: purcell-hyperbolic-knot-theory p.119 ; turaev-surgery-formula-torsions-sw p.19 -/
def fillingCore (i : ι) : C(Circle, DehnFilling b) where
  toFun z := DehnFilling.ofSolidTorus b i (z, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
  continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp
    (continuous_sigmaMk.comp (by fun_prop)))

/-- The class in the first homology `H₁(M; ℤ)` of the core of the `i`-th solid torus of a Dehn
filling `M`, run once in the direction of the first factor of `S¹ × D²`.

See more: turaev-surgery-formula-torsions-sw p.19
Convention: the parametrisation of the torus gives the core its direction, which in the source belongs to the solid torus; the filling is `DehnFilling`, of any space along any number of tori. -/
def fillingCoreClass (i : ι) :
    (singularChainComplexB ℤ (DehnFilling b)).homology 1 :=
  cycleClass ℤ (singularChainComplexB ℤ (DehnFilling b)) 1
    (singularChainComplexB.ofSimplex ℤ 1
      ⟨fun x => fillingCore b i (Circle.exp (2 * Real.pi * stdSimplexHomeomorphUnitInterval x)),
        by fun_prop⟩)

end Published3
