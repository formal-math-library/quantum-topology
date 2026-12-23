import Canon.Topology.ThreeManifold.TuraevViro.Coloring
import Canon.Topology.Triangulation.Ideal
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits


noncomputable section

open QuantumGroup Real TuraevViro
open scoped Manifold

universe u

namespace TuraevViro

def eta (r : ℕ) (q : ℂˣ) : ℂ := ((q : ℂ) - ↑q⁻¹) / (Complex.I * Real.sqrt (2 * r))

def so3Eta (r : ℕ) (q : ℂˣ) : ℂ := ((q : ℂ) - ↑q⁻¹) / (Complex.I * Real.sqrt r)

def rootEta (r : ℕ) : ℝ := 2 * Real.sin (2 * π / r) / Real.sqrt r

end TuraevViro

namespace TetrahedralGluing

variable {τ : Type u} (g : TetrahedralGluing τ)

def Face : Type u := Quot fun x y : τ × Fin 4 => g.partner x = y

end TetrahedralGluing
