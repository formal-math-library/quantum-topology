/-
Skein relations of Kauffman type: the cube in which they take place, and the relations themselves.
-/
import Canon.Skein.FramedLinks
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Topology.Connected.PathConnected

/-!
# Kauffman's relations and their model cube

The three links in a Kauffman skein relation agree outside a ball.  Our model of that ball is
`[-1, 1]³`, oriented by the standard basis.  We define this cube and two maps from it to itself,
then the three ribbons which the links cut out in it, and finally the framing relation, as an
element of the free module on the classes of framed links.  The skein relation itself is found
among `Kauffman.skeinRelations`, which also require the ribbons to run through the cube as two
bands.
-/

namespace Canon.Skein

open Set Topology
open unitInterval LaurentPolynomial

/-- The cube `[-1, 1]³`. -/
abbrev StandardBall : Type := TrackInterval × (TrackInterval × TrackInterval)

namespace StandardBall

/-- The orientation of `ℝ × ℝ × ℝ` for which the coordinate basis, in the order of the factors,
is positive. -/
noncomputable def orientation :
    Orientation ℝ (ℝ × (ℝ × ℝ)) (Fin 3) :=
  LinearEquiv.refl ℝ ℝ
    |>.prodCongr (LinearEquiv.finTwoArrow ℝ ℝ).symm
    |>.trans (Fin.consLinearEquiv ℝ fun _ : Fin 3 ↦ ℝ)
    |> Module.Basis.ofEquivFun
    |>.orientation

end StandardBall

/-! ### The centre and two maps of the cube -/

/-- The interval `[-1, 1]` contains the half of each of its points. -/
theorem half_mem_trackInterval (t : TrackInterval) :
    (t : ℝ) / 2 ∈ TrackInterval := by
  obtain ⟨lo, hi⟩ : (t : ℝ) ∈ TrackInterval := t.2
  exact ⟨by linarith, by linarith⟩

/-- The interval `[-1, 1]` is symmetric about `0`. -/
theorem neg_mem_trackInterval (t : TrackInterval) :
    -(t : ℝ) ∈ TrackInterval := by
  obtain ⟨lo, hi⟩ : (t : ℝ) ∈ TrackInterval := t.2
  exact ⟨by linarith, by linarith⟩

/-- The origin, as a point of the cube. -/
noncomputable def ballCenter : StandardBall := (⟨0, by constructor <;> norm_num⟩,
  ⟨0, by constructor <;> norm_num⟩, ⟨0, by constructor <;> norm_num⟩)

/-- The homothety of ratio `1 / 2` about the centre. -/
noncomputable def halfBall : ContinuousMap StandardBall StandardBall :=
  { toFun := fun p ↦
      (⟨_, half_mem_trackInterval p.1⟩, ⟨_, half_mem_trackInterval p.2.1⟩,
        ⟨_, half_mem_trackInterval p.2.2⟩)
    continuous_toFun := by fun_prop }

/-- The reflection in the plane of the last two coordinates. -/
noncomputable def reflectBall : ContinuousMap StandardBall StandardBall :=
  { toFun := fun p ↦ (⟨_, neg_mem_trackInterval p.1⟩, p.2.1, p.2.2)
    continuous_toFun := by fun_prop }

/-! ### The three pictures -/

namespace Kauffman

/-- Two ribbons of half-width `1 / 8` over the lines `y = x / 2` and `y = -x / 2`; the first is
raised and the second lowered by a tent of height `1 / 2`, so that the first crosses over the
second. -/
def crossingRibbon : Set StandardBall := {p |
  (|(p.2.1 : ℝ) - p.1 / 2| ≤ 1 / 8 ∧ (p.2.2 : ℝ) = (1 - |(p.1 : ℝ)|) / 2) ∨
    (|(p.2.1 : ℝ) + p.1 / 2| ≤ 1 / 8 ∧ (p.2.2 : ℝ) = -((1 - |(p.1 : ℝ)|) / 2))}

/-- The smoothing with weight `A`: in the plane `z = 0`, two caps, one joining the ends on the
side `x = -1` and one those on the side `x = 1`. -/
def aSmoothingRibbon : Set StandardBall := {p |
  (p.2.2 : ℝ) = 0 ∧ 3 / 8 ≤ |(p.1 : ℝ)| ∧ |(p.2.1 : ℝ)| ≤ 5 / 8 ∧
    ¬(5 / 8 < |(p.1 : ℝ)| ∧ |(p.2.1 : ℝ)| < 3 / 8)}

/-- The smoothing with weight `A⁻¹`: in the plane `z = 0`, two straight bands along the first
axis, at `y = 1 / 2` and `y = -1 / 2`. -/
def bSmoothingRibbon : Set StandardBall := {p |
  (p.2.2 : ℝ) = 0 ∧ (|(p.2.1 : ℝ) - 1 / 2| ≤ 1 / 8 ∨ |(p.2.1 : ℝ) + 1 / 2| ≤ 1 / 8)}

end Kauffman

/-! ### The framing relation -/

variable {M : Type*} [TopologicalSpace M]
variable {bdry : Set M}

/-- The class of a framed link. -/
def FramedLink.toClass (K : FramedLink M bdry) : FramedLinkClass M bdry := Quot.mk _ K

namespace Kauffman

variable {S : Type*} [Ring S]
variable (a : Sˣ)

/-- The element `L' + (A² + A⁻²) L` for a framed link `L'` which is `L` with an unknot added. -/
noncomputable def framingRelation
    (K K' : FramedLink M bdry)
    (_hK : K.IsUnionUnknot K') : FramedLinkClass M bdry →₀ S :=
  .single K'.toClass 1 +
    ((a : S) ^ 2 + (↑a⁻¹ : S) ^ 2) • .single K.toClass 1

end Kauffman

/-- The quotient of a module over `ℂ[T;T⁻¹]` in which `T` acts as the complex number `ζ`. -/
abbrev specialisation
    (W : Type*) [AddCommGroup W] [Module ℂ[T;T⁻¹] W]
    (z : ℂˣ) : Type _ :=
  W ⧸ Submodule.span ℂ[T;T⁻¹]
    (range fun w : W ↦ (T 1 - C (z : ℂ)) • w)

end Canon.Skein
