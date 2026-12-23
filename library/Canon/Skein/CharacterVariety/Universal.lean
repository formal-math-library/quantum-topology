import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Skein.Algebra.Surface
import Canon.Skein.CharacterVariety.Trace
import Canon.Skein.Curves

/-!
# The universal `SL₂(ℂ)`-character ring

The universal `SL₂`-representation algebra `Skein.SL2RepAlgebra G` of a group, its subring
`Skein.sl2CharacterRing G` of invariants of conjugation, and, for the group of a closed surface,
the trace function of a loop and of the product of two loops at a crossing, used by the Goldman
bracket.
-/

noncomputable section

open Classical Set unitInterval
open scoped ContDiff
open scoped MatrixGroups Manifold

namespace Canon.Skein

def loopPath {X : Type} [TopologicalSpace X] (γ : C(Circle, X)) : Path (γ 1) (γ 1) where
  toFun t := γ (Circle.exp (2 * Real.pi * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

end Canon.Skein

namespace Skein

variable (G : Type*) [Group G]

abbrev SL2RepAlgebra : Type _ := SLRepRing ℂ 2 G

abbrev sl2CharacterRing : Subalgebra ℂ (SLRepRing ℂ 2 G) := characterRing ℂ 2 G

local notation "τ" => traceFunction ℂ 2 (SurfaceGroup _)
local notation "𝚺" g:max => Canon.Skein.FiniteTypeSurface.Carrier ⟨g, ∅⟩

def goldmanTrace {g : ℕ} {x₀ : 𝚺 g} (φ : FundamentalGroup (𝚺 g) x₀ ≃* SurfaceGroup g)
    {y : 𝚺 g} (ξ : Path y y) : ReducedCharacterRing ℂ 2 (SurfaceGroup g) :=
  if h : Joined x₀ y then
    τ (φ (FundamentalGroup.fromPath ⟦(h.somePath.trans ξ).trans h.somePath.symm⟧))
  else 0

def goldmanCrossingTrace {g : ℕ} {x₀ : 𝚺 g} (φ : FundamentalGroup (𝚺 g) x₀ ≃* SurfaceGroup g)
    (α β : C(Circle, 𝚺 g)) (s t : Circle) : ReducedCharacterRing ℂ 2 (SurfaceGroup g) :=
  if h : α s = β t then
    goldmanTrace φ ((Canon.Skein.loopPath (α.comp (ContinuousMap.mulLeft s))).trans
      ((Canon.Skein.loopPath (β.comp (ContinuousMap.mulLeft t))).cast
        (by simpa using h) (by simpa using h)))
  else 0

end Skein
