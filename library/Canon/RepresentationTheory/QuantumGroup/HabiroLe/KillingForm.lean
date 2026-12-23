import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RMatrix
import Mathlib.RingTheory.AdicCompletion.Completeness

noncomputable section
open PowerSeries TensorProduct

local notation "𝔰" k => Ideal.span {SqrtPowerSeries.sqrtH k}

namespace SqrtHExtension
variable (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module (PowerSeries k) V]

/-- The inclusion `V → V ⊗̂ k[[√h]]`, `v ↦ 1 ⊗ v`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §4.3, unnumbered.
Catalogue: qt-def-topological-dilatation-triple. -/
def incl (v : V) : SqrtHExtension k V :=
  AdicCompletion.of (𝔰 k) _ ((1 : SqrtPowerSeries k) ⊗ₜ[PowerSeries k] v)

/-- The completed span over `k[[√h]]` of the elements `s(i) e(i)` of `V ⊗̂ k[[√h]]`: the elements
whose image in the completion lies in the image of the completion of the span.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §4.3, unnumbered.
Catalogue: qt-def-topological-dilatation-triple. -/
def sqrtRescaled {I : Type*} (e : I → V) (s : I → SqrtPowerSeries k) :
    Submodule (SqrtPowerSeries k) (SqrtHExtension k V) :=
  ((LinearMap.range (AdicCompletion.map (𝔰 k) (Submodule.span (SqrtPowerSeries k)
      (Set.range fun i => s i • incl k (e i))).subtype)).restrictScalars (SqrtPowerSeries k)).comap
    (AdicCompletion.of (𝔰 k) _)

end SqrtHExtension

/-- The data of a topological dilatation triple: a topological basis `e(i)` of `V`, nonzero
0-convergent `a(i) ∈ k[[h]]`, and square roots `√a(i) ∈ k[[√h]]` (over `ℂ` they exist; `V(√a)`
does not depend on their signs).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §4.3, unnumbered.
Catalogue: qt-def-topological-dilatation-triple. -/
structure TopologicalDilatationTriple (k : Type*) [Field k] (V : Type*) [AddCommGroup V]
    [Module (PowerSeries k) V] (I : Type*) where
  /-- The topological basis `e(i)` of `V`. -/
  basis : I → V
  isTopologicalBasis : Module.IsTopologicalBasis (k := k) basis
  /-- The dilatation factors `a(i)`. -/
  dil : I → PowerSeries k
  dil_ne_zero : ∀ i, dil i ≠ 0
  dil_zeroConvergent : PowerSeries.IsZeroConvergent k dil
  /-- The square roots `√a(i)`. -/
  sqrtDil : I → SqrtPowerSeries k
  sqrtDil_sq : ∀ i, sqrtDil i ^ 2 = algebraMap (PowerSeries k) (SqrtPowerSeries k) (dil i)

namespace TopologicalDilatationTriple
variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module (PowerSeries k) V] {I : Type*}
  (D : TopologicalDilatationTriple k V I)

/-- `V(√a)`: the topologically free `k[[√h]]`-submodule of `V ⊗̂ k[[√h]]` with topological basis
`√a(i) e(i)`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §4.3, unnumbered.
Catalogue: qt-def-topological-dilatation-triple. -/
def sqrtDilatation : Submodule (SqrtPowerSeries k) (SqrtHExtension k V) :=
  SqrtHExtension.sqrtRescaled k D.basis D.sqrtDil

/-- `V(a) ⊂ V`: the h-adic closure of the `k[[h]]`-span of `a(i) e(i)`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §4.3, unnumbered.
Catalogue: qt-def-topological-dilatation-triple. -/
def dilatation : Set V := Submodule.rescaledClosure D.basis D.dil

end TopologicalDilatationTriple
