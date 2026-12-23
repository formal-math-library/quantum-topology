import Canon.Topology.Knot.Polynomial.Homfly
import Canon.Topology.Knot.FiniteType.Singular
import Canon.Topology.Knot.FiniteType.JacobiDiagram
import Canon.Skein.FiniteType.Basic
import Canon.Skein.Hecke.Basic
import Canon.Skein.Module.Basic
import Canon.Algebra.Lie.Metrized.Casimir
import Canon.RepresentationTheory.QuantumGroup.YangBaxter
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.DirectSum.Module


noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def LinkPattern.ofCircles (n : ℕ) : LinkPattern 𝓜 M where
  circles := Fin n
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim
