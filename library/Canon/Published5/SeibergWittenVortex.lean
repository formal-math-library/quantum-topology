/-
The Seiberg-Witten configuration of a vortex, in dimension three.
-/
import Canon.SeibergWitten.Dirac

/-!
# Vortices as Seiberg-Witten configurations

On the product of a line and a Riemann surface Clifford multiplication by the direction of the line
splits the spinors into `E ⊕ E ⊗ K⁻¹`, and the determinant line bundle is `L = 2 E - K`.  A
solution of the Seiberg-Witten equations with the second component zero is a vortex: a pair `(B, α)`
of a connection on `E` and a section of `E` which is holomorphic for it.  This file writes down the
spinor and the connection on `L` of a pair `(B, α)`, in the frame model of
`Canon/SeibergWitten/Dirac.lean`, for any three-manifold with a frame.

The first field `e 0` of the frame is the direction of the line and gives the spin-c structure.  The
frame trivialises `E`, the complex line spanned by the quaternion `1`, and `K⁻¹`, the bundle of the
planes orthogonal to `e 0`.

## Main definitions

* `Published5.vortexSpinor α`: the spinor `(α, 0)`.
* `Published5.vortexGauge he b`: the connection on `L` of the connection `d + i b` on `E`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace Published5

/-- The spinor `ψ = (α, 0)` of a pair `(B, α)` of a connection and a section of the line bundle `E`,
for the splitting `W = E ⊕ E ⊗ K⁻¹` of the spinors by the direction `e 0`: Clifford multiplication
by `e 0` is `-i` on `E`.

See more: mark-torsion-tqft-sw p.9 ; mark-torsion-tqft-sw p.10
Convention: spinors are quaternions as in the frame model; `E` is trivialised by the frame, and its section `α` stands for the quaternion `Re α - i Im α`. -/
def vortexSpinor {M : Type*} (α : M → ℂ) (x : M) : ℍ[ℝ] :=
  SeibergWitten.spinorSMul (Pi.single 0 1) (α x) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The connection on the determinant line bundle `L = 2 E - K` which belongs to the connection
`B = d + i b` on `E`: its components at `x` along the frame `e`.  The bundle `K⁻¹` of the planes
orthogonal to `e 0` has the connection `d + i g (∇ e 1, e 2)` in the frame.

See more: mark-torsion-tqft-sw p.9 ; mark-torsion-tqft-sw p.10
Convention: a connection on `L` stands for the one on its square root in the source; the metric is the one for which the frame is orthonormal; the value is the real one-form `a` for which the connection is `A₀ + i a`, with `A₀` the trivial connection of the frame. -/
def vortexGauge (he : IsLocalFrameOn I E ∞ e univ) (b : M → Fin 3 → ℝ) (x : M) (i : Fin 3) : ℝ :=
  frameLeviCivitaCoeff he i 1 2 x + 2 * b x i

end Published5
