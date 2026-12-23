import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph
import Canon.Topology.PiecewiseLinear.PolytopeDecomposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Setoid.Basic

/-!
# Labelings of cell decompositions and state spaces of faces

A labeling of a cell decomposition gives an object of a monoidal category to every 1-cell. The
state space of a labelled 2-cell is the multiplicity space of the labels along its boundary.

## Main definitions

* `Topology.CellDecomposition.Labeling`: labelings, with `Labeling.setoid` their equivalence,
  `Labeling.label` the label of an oriented edge and `Labeling.IsSimple` the simple labelings.
* `Topology.CellDecomposition.IsBoundaryWord`: the boundary words of an oriented 2-cell.
* `TuraevViro.faceStateSpace`: the state space of a labelled oriented 2-cell.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Real

universe v u₁ u

namespace Topology.CellDecomposition

variable {M : Type u} [TopologicalSpace M] (S : CellDecomposition M)
  (C : Type u₁) [Category.{v} C] [MonoidalCategory C]

/-- A *labeling* of the cell decomposition `S` by objects of `C`: an object `l e` for each 1-cell
`e`, the label of `e` with the orientation of its chart (the opposite orientation: `label`).
See more: kirillov-balsam-turaev-viro-extended-tqft, Definition 4.1.
Catalogue: qt-def-labeling-coloring-of-edges-by-objects-of-a-fusion-category. -/
abbrev Labeling : Type (max u u₁) := @CWComplex.cell M _ univ S 1 → C

/-- *Equivalence* of labelings: `l₁ ≈ l₂` when `l₁ e ≅ l₂ e` for every edge `e` (then also for the
opposite orientations, `ᘁ` preserving isomorphism). The relation is read on
1-cells in their chart orientation; in a left rigid category it is the same as isomorphism of
`Labeling.label` on every oriented edge `(e, b)`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Definition 4.1 (third sentence).
Catalogue: qt-def-equivalence-of-labelings. -/
def Labeling.setoid : Setoid (S.Labeling C) := @piSetoid _ _ fun _ => isIsomorphicSetoid C

variable {S C}

/-- The label of the oriented edge `(e, b)`: `l e` for the chart orientation (`b = true`), the
dual `ᘁ(l e)` for the opposite one, so that `l(ē) = l(e)*`. The printed equality holds
definitionally from the chart orientation, and through the pivotal `p : X ≅ ᘁᘁX` from the reverse
(`ᘁ(ᘁ(l e))` is identified with `l e` up to `p`, not by equality); the oriented edges are the pairs
`cell × Bool`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Definition 4.1.
Catalogue: qt-def-labeling-coloring-of-edges-by-objects-of-a-fusion-category. -/
def Labeling.label [LeftRigidCategory C] (l : S.Labeling C)
    (e : @CWComplex.cell M _ univ S 1 × Bool) : C :=
  SphericalGraph.signedObj (l e.1) e.2

/-- A labeling is *simple* if every edge is labelled by a simple object of `C`. Where the
left dual of a simple object is simple, this is simplicity of `Labeling.label` on every oriented
edge.
See more: kirillov-balsam-turaev-viro-extended-tqft, Definition 4.1 (second sentence).
Catalogue: qt-def-simple-labeling. -/
def Labeling.IsSimple [Preadditive C] (l : S.Labeling C) : Prop := ∀ e, Simple (l e)

variable (S)

/-- `w` is a *boundary word* of the 2-cell `c` with orientation `ε`: the loop `γ` running along the
boundary of the square, counterclockwise for `ε = 1`, is cut at angles `θ₀ < ⋯ < θₙ = θ₀ + 2π`,
each `[θⱼ, θⱼ₊₁]` into a closed gap `[θⱼ, θⱼ']` sent to one vertex and an open arc `(θⱼ', θⱼ₊₁)`
traversing the open edge `eⱼ` of `w` once (monotonically, pauses allowed), along its chart
orientation iff `bⱼ`; `w = []` when the whole boundary goes to one vertex. The word depends only on
the cyclic sequence of edges met, not on how the chart parametrises the boundary, and is fixed
only up to the choice of starting edge; `bⱼ = true` means the traversal agrees with the chart of
the 1-cell `eⱼ`. Wider than the page: `S` is any cell decomposition, not a combinatorial
manifold.
See more: kirillov-balsam-turaev-viro-extended-tqft, eq. (4.1).
Catalogue: qt-con-state-space-of-a-face-turaev-viro-model. -/
def IsBoundaryWord (c : @CWComplex.cell M _ univ S 2) (ε : ℤˣ)
    (w : List (@CWComplex.cell M _ univ S 1 × Bool)) : Prop :=
  let γ : ℝ → M := fun θ => @CWComplex.map M _ univ S 2 c
    (‖![cos ((ε : ℤ) * θ), sin ((ε : ℤ) * θ)]‖⁻¹ • ![cos ((ε : ℤ) * θ), sin ((ε : ℤ) * θ)])
  (w = [] ∧ ∃ v, ∀ θ, γ θ = @CWComplex.map M _ univ S 0 v 0) ∨
  ∃ θ : Fin (w.length + 1) → ℝ, ∃ θ' : Fin w.length → ℝ, θ (Fin.last _) = θ 0 + 2 * π ∧
    ∀ j : Fin w.length, θ j.castSucc ≤ θ' j ∧ θ' j < θ j.succ ∧
      (∃ v, ∀ t ∈ Icc (θ j.castSucc) (θ' j), γ t = @CWComplex.map M _ univ S 0 v 0) ∧
      ∃ g : ℝ → ℝ, MonotoneOn g (Ioo (θ' j) (θ j.succ)) ∧ g '' Ioo (θ' j) (θ j.succ) = Ioo (-1) 1 ∧
        ∀ t ∈ Ioo (θ' j) (θ j.succ),
          γ t = @CWComplex.map M _ univ S 1 (w.get j).1 fun _ => if (w.get j).2 then g t else -g t

end Topology.CellDecomposition

namespace TuraevViro

open Topology CellDecomposition

variable {M : Type u} [TopologicalSpace M] {S : CellDecomposition M}
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The *state space* `H(c, l) = ⟨l(e₁), …, l(eₙ)⟩` of the 2-cell `c` with orientation `ε` and
boundary word `w = e₁ ⋯ eₙ` (`ε = 1` read counterclockwise in the chart); another starting edge
gives the space of a rotated word.
This definition takes no `p`. Wider than the page: `S` is any cell decomposition and `C` any left
rigid monoidal category, with no spherical fusion or combinatorial manifold hypothesis.
See more: kirillov-balsam-turaev-viro-extended-tqft, eq. (4.1).
Catalogue: qt-con-state-space-of-a-face-turaev-viro-model. -/
abbrev faceStateSpace (l : S.Labeling C) {c : @CWComplex.cell M _ univ S 2} {ε : ℤˣ}
    (w : {w // S.IsBoundaryWord c ε w}) : Type v :=
  MultiplicitySpace (w.1.map l.label)

end TuraevViro
