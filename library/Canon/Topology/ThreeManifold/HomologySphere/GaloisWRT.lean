import Canon.Topology.ThreeManifold.HomologySphere.UnifiedInvariant
import Canon.Topology.ThreeManifold.HomologySphere.OhtsukiSeries
import Canon.NumberTheory.HabiroRing.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.RingTheory.RamificationInertia.Ramification


noncomputable section

open Set PowerSeries
open scoped Manifold

namespace UnifiedLieWRTInvariant

variable {τ : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible} → CommGroup.torsion ℂˣ → Option ℂ}

def extendedWRT (J : UnifiedLieWRTInvariant τ) (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})
    (ξ : CommGroup.torsion ℂˣ) : ℂ :=
  (HabiroRing.evalRootOfUnity ξ (J.toFun L) : ℂ)

end UnifiedLieWRTInvariant

namespace CartanMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coprimeDetRootsOfUnity (A : Matrix ι ι ℤ) : Set (CommGroup.torsion ℂˣ) :=
  {ξ | (orderOf (ξ : ℂˣ)).Coprime A.det.natAbs}

end CartanMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
  {A : Matrix ι ι ℤ} {N : ℕ}
