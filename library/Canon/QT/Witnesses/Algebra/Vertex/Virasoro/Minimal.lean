import Canon.Algebra.Vertex.Virasoro.Minimal
import Mathlib.Algebra.Lie.UniversalEnveloping

open VirasoroAlgebra

noncomputable section

namespace QT.Witnesses.Algebra.Vertex.Virasoro.Minimal

/-- The universal enveloping algebra `U(Vir)`. -/
abbrev U : Type := UniversalEnvelopingAlgebra ℂ VirasoroAlgebra

/-- The left ideal `U(Vir)·{L_n (n ≥ -1), C - 1/2}`. -/
def vacuumIdeal : Submodule U U :=
  Submodule.span U (Set.range (fun n : ℕ => UniversalEnvelopingAlgebra.ι ℂ (L ((n : ℤ) - 1))) ∪
    {UniversalEnvelopingAlgebra.ι ℂ C - algebraMap ℂ U (1 / 2)})

/-- The vacuum Verma module `M(1/2, 0)`. -/
abbrev IsingVacuum : Type := U ⧸ vacuumIdeal

end QT.Witnesses.Algebra.Vertex.Virasoro.Minimal
