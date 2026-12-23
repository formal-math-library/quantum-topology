/-
Roseman moves on diagrams of surface-knots.
-/
import Canon.SurfaceKnot.Projection
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Roseman moves

A Roseman move changes the diagram of a surface-knot near one point of `ℝ³` by one of seven local
pictures.  It is described as an ambient isotopy in which the projection is generic at all times
but one, and at that time fails to be generic over one point only, near which the moving
projection is a local model after smooth changes of coordinates.

## Main definitions

* `SurfaceKnot.RosemanMoveType`: the seven moves.
* `SurfaceKnot.RosemanMoveType.model`: the local models.
* `SurfaceKnot.IsRosemanMove`: one move, in either direction.
-/

open scoped Manifold ContDiff Topology
open Filter

noncomputable section

namespace SurfaceKnot

/-- The seven Roseman moves, without crossing and orientation data.

See more: cjkls-quandle-cohomology-state p.10
Convention: the names describe the figures of the moves; each stands for the move in both directions with every choice of heights and orientations. -/
inductive RosemanMoveType
  /-- A pair of branch points appears with a double curve between them, as a bubble. -/
  | branchBubble
  /-- A pair of branch points appears or cancels in a saddle of double curves. -/
  | branchSaddle
  /-- A closed double curve appears where one sheet is pushed through another. -/
  | doubleBubble
  /-- Two double curves meet in a saddle. -/
  | doubleSaddle
  /-- A pair of triple points appears where a double curve is pushed through a sheet. -/
  | triplePair
  /-- A branch point passes through a sheet. -/
  | branchThroughSheet
  /-- Four sheets pass through a quadruple point. -/
  | tetrahedral

/-- The number of sheets that take part in a move. -/
def RosemanMoveType.numSheets : RosemanMoveType → ℕ
  | .branchBubble | .branchSaddle => 1
  | .doubleBubble | .doubleSaddle | .branchThroughSheet => 2
  | .triplePair => 3
  | _ => 4

/-- The local model of a move: at the time `t`, the `i`-th sheet is the image of the plane under
`(u, v) ↦ model i t (u, v)`; the move takes place at `t = 0` over the origin.  For the branch
bubble and saddle the sheet is `(u, v², v(v² ± u² + t))`; for the double bubble and saddle the
sheets are `z = 0` and `z = u² ± v² + t`; for the triple pair `z = 0`, `y = 0` and
`y + z = x² + t`; for a branch point through a sheet the umbrella `(u, v², uv)` and the plane
`x + y = t`; for the tetrahedral move the coordinate planes and `x + y + z = t`. -/
def RosemanMoveType.model : (T : RosemanMoveType) → Fin T.numSheets → ℝ →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)
  | .branchBubble => fun _ t p => !₂[p 0, p 1 ^ 2, p 1 * (p 1 ^ 2 + p 0 ^ 2 + t)]
  | .branchSaddle => fun _ t p => !₂[p 0, p 1 ^ 2, p 1 * (p 1 ^ 2 - p 0 ^ 2 + t)]
  | .doubleBubble => ![fun _ p => !₂[p 0, p 1, 0],
      fun t p => !₂[p 0, p 1, p 0 ^ 2 + p 1 ^ 2 + t]]
  | .doubleSaddle => ![fun _ p => !₂[p 0, p 1, 0],
      fun t p => !₂[p 0, p 1, p 0 ^ 2 - p 1 ^ 2 + t]]
  | .triplePair => ![fun _ p => !₂[p 0, p 1, 0], fun _ p => !₂[p 0, 0, p 1],
      fun t p => !₂[p 0, p 1, p 0 ^ 2 + t - p 1]]
  | .branchThroughSheet => ![fun _ p => !₂[p 0, p 1 ^ 2, p 0 * p 1],
      fun t p => !₂[p 0, t - p 0, p 1]]
  | .tetrahedral => ![fun _ p => !₂[p 0, p 1, 0], fun _ p => !₂[p 0, 0, p 1],
      fun _ p => !₂[0, p 0, p 1], fun t p => !₂[p 0, p 1, t - p 0 - p 1]]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]

/-- The surface-knot moved by a diffeomorphism of `ℝ⁴`, with the same oriented surface. -/
def moved (K : SurfaceKnot M)
    (h : EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) : SurfaceKnot M where
  orientation := K.orientation
  toFun := h ∘ K.toFun
  contMDiff := h.contMDiff.comp K.contMDiff
  injective := h.injective.comp K.injective
  mfderiv_injective a := by
    rw [mfderiv_comp a (h.contMDiff.mdifferentiableAt (by simp))
      (K.contMDiff.mdifferentiableAt (by simp))]
    exact ((h.mfderivToContinuousLinearEquiv (by simp) (K.toFun a)).injective).comp
      (K.mfderiv_injective a)

/-- The moving surface-knots `K s` have an event of type `T` at the time `1/2` over the point `x`:
the points over `x` are one for each sheet of the model, and near these, near that time, the
projection becomes the model after smooth changes of the time, of the coordinates on each sheet
and of the coordinates of `ℝ³`, all regular at the event. -/
def HasEvent (K : ℝ → SurfaceKnot M) (T : RosemanMoveType) (x : EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ∃ (a : Fin T.numSheets → M) (τ : ℝ → ℝ)
    (φ : Fin T.numSheets → ℝ × EuclideanSpace ℝ (Fin 2) → M)
    (Φ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a ∧ (∀ b, (K (1 / 2)).shadow b = x ↔ ∃ i, a i = b) ∧
    τ (1 / 2) = 0 ∧ ContDiffAt ℝ ∞ τ (1 / 2) ∧ deriv τ (1 / 2) ≠ 0 ∧
    Φ (1 / 2, 0) = x ∧ ContDiffAt ℝ ∞ Φ (1 / 2, 0) ∧
    Function.Bijective (fderiv ℝ (fun q => Φ (1 / 2, q)) 0) ∧
    ∀ i, φ i (1 / 2, 0) = a i ∧
      ContMDiffAt (𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (𝓡 2) ∞ (φ i) (1 / 2, 0) ∧
      Function.Bijective (mfderiv (𝓡 2) (𝓡 2) (fun p => φ i (1 / 2, p)) 0) ∧
      ∀ᶠ sp in 𝓝 ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))),
        (K sp.1).shadow (φ i sp) = Φ (sp.1, T.model i (τ sp.1) sp.2)

/-- The diagram of `K'` is obtained from that of `K` by one Roseman move of type `T`, in either
direction: an ambient isotopy carries `K` onto `K'` with orientations, the projection is generic
at every time of `[0, 1]` other than `1/2`, in particular at both ends, so that `K` and `K'` both
have broken surface diagrams, and at `1/2` it is generic except over one point, where
the move happens.

See more: cjkls-quandle-cohomology-state p.10
See more: kamada-knot-invariants-derived p.9
Convention: a move is given with an isotopy in `ℝ⁴` that realises it, so isotopies of the diagram may precede and follow it; the local pictures are the models up to smooth changes of coordinates, with any heights and orientations. -/
def IsRosemanMove (T : RosemanMoveType) (K : SurfaceKnot M) (K' : SurfaceKnot N) : Prop :=
  ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4),
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => ψ p.1 p.2) ∧
    ψ 0 = Diffeomorph.refl (𝓡 4) _ ∞ ∧
    (∃ g : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N,
      K.orientation.Preserves K'.orientation g ∧ ψ 1 ∘ K.toFun = K'.toFun ∘ g) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ 1 / 2 → (K.moved (ψ s)).HasGenericProjection) ∧
    ∃ x, HasEvent (fun s => K.moved (ψ s)) T x ∧
      ∀ y, y ≠ x → (K.moved (ψ (1 / 2))).IsGenericOver y

end SurfaceKnot
