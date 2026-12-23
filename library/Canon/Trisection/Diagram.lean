/-
Trisection diagrams, the crossings of their curves and their trisection data.
-/
import Canon.Manifold3.HeegaardDiagram
import Canon.Manifold.OrientedManifold
import Canon.Surface.Basic
import Canon.Trisection.Code
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Determinant

/-!
# Trisection diagrams

A trisection diagram consists of an oriented closed surface of genus `g` and three systems of
`g` curves, the `α`-, `β`- and `κ`-curves, numbered `0`, `1`, `2`, such that each of the three
cyclically consecutive pairs is a Heegaard diagram of a connected sum of copies of
`S¹ × S²`.  The boundary of `Trisection.model k`, a copy of the boundary connected sum of `k`
copies of `S¹ × D³` in `ℝ⁴`, is the model of the connected sum of `k` copies of `S¹ × S²`.

## Main definitions

* `Trisection.model k`: the 4-dimensional handlebody with `k` one-handles.
* `Trisection.IsCrossing o a b s t ε`: two curves cross with sign `ε`.
* `Trisection.OrientedDiagram`: a trisection diagram, with its oriented surface.
* `Trisection.Diagram`: a trisection diagram in general position.
* `Trisection.IsCode T D`: `D` is a trisection datum of the diagram `T`.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection

/-- The model of the boundary connected sum of `k` copies of `S¹ × D³`, a compact domain of
`ℝ⁴` with smooth boundary: the points `(x, y, z, w)` with
`z² + w² ≤ (1 - x² - y²) ∏_{i < k} ((x - cᵢ)² + y² - r²)`, where `cᵢ = -1 + (2 i + 1) / k` and
`r = 1 / (3 k)`.  It is a thickening by round discs of the unit disc with `k` round holes; for
`k = 0` it is the unit 4-ball.  Its boundary is a connected sum of `k` copies of `S¹ × S²`, and
the 3-sphere for `k = 0`.

See more: ccc-4-manifold-invariants p.30
Convention: one domain with smooth boundary is fixed as the model, as `Manifold3.smoothHandlebody` is in dimension three. -/
def model (k : ℕ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {q | q 2 ^ 2 + q 3 ^ 2 ≤ (1 - q 0 ^ 2 - q 1 ^ 2) *
    ∏ i : Fin k, ((q 0 - (-1 + (2 * (i : ℝ) + 1) / k)) ^ 2 + q 1 ^ 2 - (1 / (3 * (k : ℝ))) ^ 2)}

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The velocity at the angle `s` of a closed curve on a surface, run counterclockwise. -/
def velocity (a : Circle → S) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ) (𝓡 2) (fun θ : ℝ => a (Circle.exp θ)) s (1 : ℝ)

/-- The closed curves `a` and `b` on the oriented surface `S` **cross with sign `ε`** at the
angles `s` and `t`: they are at the same point there, and the velocity of `a` followed by that
of `b` is a positive frame of the surface when `ε = 1` and a negative one when `ε = -1`.  So
the crossing is transverse.

See more: ccc-4-manifold-invariants p.32
Convention: the sign compares the product of the orientations of the two curves, `a` first, with that of the surface; the caller gives as `a` the curve of the colour that comes first in the cyclic order `α ≺ β ≺ κ ≺ α`. -/
def IsCrossing [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (a b : Circle → S)
    (s t : ℝ) (ε : ℤˣ) : Prop :=
  a (Circle.exp s) = b (Circle.exp t) ∧
    ∀ e : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (EuclideanSpace ℝ (Fin 2)),
      e.orientation = o.toFun (a (Circle.exp s)) →
        0 < ((ε : ℤ) : ℝ) * e.det fun i =>
          ![velocity a s, velocity b t] (finCongr finrank_euclideanSpace_fin i)

end Curves

/-- An **oriented trisection diagram** `(Σ, α, β, κ)`: a closed oriented surface `Σ` of genus `g`
with three systems of `g` curves, the `α`-, `β`- and `κ`-curves, numbered `0`, `1`, `2`, such that:

* every curve is smoothly embedded and has a connected complement;
* the curves of one system are pairwise disjoint;
* for each `c`, the systems `c` and `c + 1` form a Heegaard diagram of the connected sum of `k c`
  copies of `S¹ × S²`: some homeomorphism of `Σ` onto the Heegaard surface of a splitting of genus
  `g` of the boundary of `Trisection.model (k c)` carries them to such a diagram.

Curves of two systems may touch or coincide; `Diagram` excludes this.

See more: ccc-4-manifold-invariants p.27
See more: ccc-4-manifold-invariants p.31 ; ccc-4-manifold-invariants p.28
See more: standard notion (Meier–Schirmer–Zupan 2016, Classification of trisections and the generalized Property R conjecture, §2: `(g; k₁, k₂, k₃)`-trisection diagrams)
Convention: p.27 asks one `k` for all pairs, a restriction dropped here: there is one `k c` per pair, the `(g; k₁, k₂, k₃)` form of Meier–Schirmer–Zupan, and constant `k` is p.27's case; curves are parametrised and numbered; universe 0. -/
structure OrientedDiagram where
  /-- The surface with its orientation. -/
  surface : Manifold.OrientedManifold.{0} (𝓡 2)
  /-- The genus of the surface, which is the number of curves of each system. -/
  genus : ℕ
  /-- The surface is closed, of this genus. -/
  isOfType : Surface.IsOfType surface.carrier genus 0 0
  /-- The numbers of copies of `S¹ × S²` of the three pairs. -/
  k : Fin 3 → ℕ
  /-- The three systems of curves. -/
  curve : Fin 3 → Fin genus → Circle → surface.carrier
  /-- Every curve is a smoothly embedded circle. -/
  isSmoothEmbedding : ∀ c i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (curve c i)
  /-- No curve separates the surface. -/
  nonseparating : ∀ c i, IsConnected (range (curve c i))ᶜ
  /-- The curves of one system are disjoint. -/
  disjoint : ∀ c, Pairwise fun i j => Disjoint (range (curve c i)) (range (curve c j))
  /-- Each pair of consecutive systems is a Heegaard diagram of a connected sum of copies of
  `S¹ × S²`. -/
  isTrisectionDiagram : ∀ c, ∃ (j : surface.carrier → frontier (model (k c)))
      (H₁ H₂ : Set (frontier (model (k c)))),
    Topology.IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
      Manifold3.IsHeegaardDiagram genus H₁ H₂ (fun i => j ∘ curve c i)
        (fun i => j ∘ curve (c + 1) i)

/-- A **trisection diagram** in general position: an oriented trisection diagram whose different
curves meet in transverse double points only.  So curves of two systems cross transversally at each
common point, and no point lies on curves of all three systems.

See more: ccc-4-manifold-invariants p.28
See more: ccc-4-manifold-invariants p.27 ; ccc-4-manifold-invariants p.32
See more: ccc-4-manifold-invariants p.31 ; ccc-4-manifold-invariants p.56
See more: standard notion (Meier–Schirmer–Zupan 2016, Classification of trisections and the generalized Property R conjecture, §2: `(g; k₁, k₂, k₃)`-trisection diagrams)
Convention: general position (p.28b), unsaid on p.27, is what this notion adds to `OrientedDiagram`; p.29 and p.32 have it in every diagram: at a common point the tangent lines of two curves span the tangent plane; every diagram is isotopic to one that has it; as in `OrientedDiagram` there is one `k c` per pair, where p.27 has one `k`, the curves are parametrised, maps `Circle → Σ`, and numbered, where the source has sets of curves, and the surface lies in universe 0. -/
structure Diagram extends OrientedDiagram where
  /-- Curves of two systems are transverse at each common point. -/
  transverse : ∀ c c', c ≠ c' → ∀ i j s t, curve c i (Circle.exp s) = curve c' j (Circle.exp t) →
    LinearIndependent ℝ ![velocity (curve c i) s, velocity (curve c' j) t]
  /-- No point lies on curves of all three systems. -/
  noTriple : ∀ i j l, Disjoint (range (curve 0 i) ∩ range (curve 1 j)) (range (curve 2 l))

/-- The lists `La`, `Lb` with the angles `pa`, `pb` and the signs `ε` record the crossings of
the curves of `a` with those of `b`, the crossing `x` appearing as `ιa x` and `ιb x`. -/
def IsPairCode {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) {g n : ℕ} {X Y : Type*}
    (a b : Fin g → Circle → S) (La : Fin g → List X) (Lb : Fin g → List Y) (ιa : Fin n → X)
    (ιb : Fin n → Y) (pa : X → ℝ) (pb : Y → ℝ) (ε : Fin n → ℤˣ) : Prop :=
  (∀ i j x, ιa x ∈ La i → ιb x ∈ Lb j →
    IsCrossing o (a i) (b j) (pa (ιa x)) (pb (ιb x)) (ε x)) ∧
  ∀ i j, ∀ s ∈ Ico 0 (2 * π), ∀ t ∈ Ico 0 (2 * π), a i (Circle.exp s) = b j (Circle.exp t) →
    ∃ x, ιa x ∈ La i ∧ ιb x ∈ Lb j ∧ pa (ιa x) = s ∧ pb (ιb x) = t

/-- The datum `D` is the **trisection datum of the diagram `T`**, for the orientations and base
points that the parametrisations of its curves give: every crossing of `D` stands for a
crossing of curves of `T` with its sign, every crossing of `T` is one of them, and each list
gives the crossings on its curve by increasing angle in `[0, 2π)`, that is, in the order in
which the curve meets them from its base point.

See more: ccc-4-manifold-invariants p.56
See more: ccc-4-manifold-invariants p.31
Convention: a crossing at the base point comes first; the pairs of colours are taken in the order `(α, β)`, `(β, κ)`, `(κ, α)`. -/
def IsCode (T : Diagram) (D : Code T.genus) : Prop :=
  ∃ (pA : Fin D.numAB ⊕ Fin D.numCA → ℝ) (pB : Fin D.numAB ⊕ Fin D.numBC → ℝ)
      (pC : Fin D.numBC ⊕ Fin D.numCA → ℝ),
    (∀ x, pA x ∈ Ico 0 (2 * π)) ∧ (∀ x, pB x ∈ Ico 0 (2 * π)) ∧ (∀ x, pC x ∈ Ico 0 (2 * π)) ∧
    (∀ i, (D.curveA i).Pairwise fun x y => pA x < pA y) ∧
    (∀ i, (D.curveB i).Pairwise fun x y => pB x < pB y) ∧
    (∀ i, (D.curveC i).Pairwise fun x y => pC x < pC y) ∧
    IsPairCode T.surface.orientation (T.curve 0) (T.curve 1) D.curveA D.curveB Sum.inl Sum.inl
      pA pB D.signAB ∧
    IsPairCode T.surface.orientation (T.curve 1) (T.curve 2) D.curveB D.curveC Sum.inr Sum.inl
      pB pC D.signBC ∧
    IsPairCode T.surface.orientation (T.curve 2) (T.curve 0) D.curveC D.curveA Sum.inr Sum.inr
      pC pA D.signCA

end Trisection
