/-
The local slice of the gauge action on Seiberg-Witten configurations.
-/
import Canon.SeibergWitten.NondegenerateSign

/-!
# The local slice of the gauge action

The gauge group of a three-manifold acts on the configurations `(ψ, A)` of Seiberg-Witten theory.
The variations of a configuration that are orthogonal to its gauge orbit form the local slice. At a
reducible configuration, where `ψ = 0`, these are the pairs of any spinor and a co-closed one-form:
the slice of the Coulomb gauge.

## Main definitions

* `Published3.SeibergWitten.localSlice he u ψ`: the local slice at the configurations with spinor
  `ψ`.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace Published3.SeibergWitten

open _root_.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The **local slice** `S_(ψ,A)` of the gauge action at the configuration `(ψ, A)`: the space of
the variations `(φ, i b)` of class `L²_1`, with `φ` a spinor and `b` a real one-form, that lie in
the kernel of the formal adjoint `G^*_(ψ,A)` of the infinitesimal gauge action, that is,
`2 d^*(i b) = i Im ⟨φ, ψ⟩` almost everywhere.  It does not depend on the gauge field `A`.

See more: bohn-intro-sw-3-manifolds p.35
Convention: frame model, `e` orthonormal, spin-c structure of the nowhere zero field `u`; the variations form the space `L²_1` of pairs of a spinor and a one-form, which is `SeibergWitten.Configuration he`. -/
def localSlice (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (ψ : M → ℍ[ℝ]) : Submodule ℝ (Configuration he) :=
  LinearMap.ker ((germOperator (frameVolume e) fun x => gaugeAdjointBlock he u x (ψ x)).comp
    (frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ)) he).subtype)

end Published3.SeibergWitten
