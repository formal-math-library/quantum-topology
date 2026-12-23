/-
Framed surface pieces in a smooth 4-manifold.
-/
import Canon.Surface.CompactOriented
import Canon.Surface.CrossOnce
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Framed pieces, their attachment and their plumbings

The building blocks of gropes and towers are compact oriented surfaces with one boundary circle
thickened in a smooth 4-manifold: a disc, or a surface with a symplectic system of curves.  A
piece is attached to the curve of another one with the untwisted framing, and discs may be
plumbed to themselves and to one another.

## Main definitions

* `TopologicalFour.FramedPiece M`: a thickened surface with one boundary circle in `M`.
* `TopologicalFour.FramedPiece.IsAttachedAlong C P k`: the piece `C` is attached to the curve `k`
  of the piece `P`.
* `TopologicalFour.Plumbing t`: the plumbings of a family of tubes of surfaces.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace TopologicalFour

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- A **framed piece** in the 4-manifold `M`: a compact connected oriented surface of some genus
`g` with one boundary circle, a tube of it in `M`, that is a smooth immersion of the surface times
the plane, and `2 g` curves in the interior of the surface, the two curves of a pair crossing
once, transversally, and any other two being disjoint.  The block of the piece is the image of the surface times
the closed unit disc and its core the image of the surface times the origin; the tube is the
framing of the core.

See more: cot-knot-concordance-whitney p.54
Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 4.3; Cha, Powell, Casson towers and slice links, arXiv:1411.1621
Convention: a piece is the immersed block with its tube over the whole plane and a parametrised boundary circle; the curves are parametrised, and their pattern of intersections makes them a symplectic basis of the first homology. -/
@[nolint unusedArguments]
structure FramedPiece [IsManifold (𝓡∂ 4) ∞ M] where
  /-- The surface. -/
  carrier : Type
  /-- The topology of the surface. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The charts of the surface. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  /-- The surface is smooth. -/
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The genus of the surface. -/
  genus : ℕ
  /-- The surface is compact, connected and oriented, with one boundary circle. -/
  surface : Surface.CompactOriented carrier genus 1
  /-- The boundary circle. -/
  bound : Circle → carrier
  /-- The boundary circle is smooth. -/
  contMDiff_bound : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ bound
  /-- The boundary circle is embedded. -/
  injective_bound : Function.Injective bound
  /-- The boundary circle is regular. -/
  injective_mfderiv_bound : ∀ θ, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) bound θ)
  /-- The boundary circle is all of the boundary. -/
  range_bound : range bound = (𝓡∂ 2).boundary carrier
  /-- The tube. -/
  tube : carrier × EuclideanSpace ℝ (Fin 2) → M
  /-- The tube is smooth. -/
  contMDiff_tube : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ tube
  /-- The tube is an immersion. -/
  injective_mfderiv_tube : ∀ p,
    Function.Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) tube p)
  /-- The curves, in pairs. -/
  curve : Fin genus × Bool → Circle → carrier
  /-- The curves are smooth. -/
  contMDiff_curve : ∀ k, ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (curve k)
  /-- The curves are simple. -/
  injective_curve : ∀ k, Function.Injective (curve k)
  /-- The curves are regular. -/
  injective_mfderiv_curve : ∀ k θ, Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) (curve k) θ)
  /-- The curves lie in the interior. -/
  curve_mem_interior : ∀ k θ, curve k θ ∈ (𝓡∂ 2).interior carrier
  /-- The two curves of a pair cross once. -/
  crossOnce_curve : ∀ i, Surface.CrossOnce (range (curve (i, false))) (range (curve (i, true)))
  /-- The two curves of a pair have independent velocities where they cross. -/
  transverse_curve : ∀ i θ θ', curve (i, false) θ = curve (i, true) θ' →
    ∀ u v, (mfderiv (𝓡 1) (𝓡∂ 2) (curve (i, false)) θ u : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 1) (𝓡∂ 2) (curve (i, true)) θ' v → u = 0
  /-- Curves of two pairs are disjoint. -/
  disjoint_curve : ∀ k l, k.1 ≠ l.1 → Disjoint (range (curve k)) (range (curve l))

namespace FramedPiece

variable {M} [IsManifold (𝓡∂ 4) ∞ M] (P : FramedPiece M)

instance : TopologicalSpace P.carrier := P.topologicalSpace

instance : ChartedSpace (EuclideanHalfSpace 2) P.carrier := P.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ P.carrier := P.isManifold

/-- The core of a piece: the surface in `M`. -/
def core (s : P.carrier) : M := P.tube (s, 0)

/-- The surface times the closed unit disc. -/
def blockDomain : Set (P.carrier × EuclideanSpace ℝ (Fin 2)) := univ ×ˢ closedBall 0 1

/-- The block of a piece: the image of the surface times the closed unit disc. -/
def block : Set M := P.tube '' P.blockDomain

/-- The attaching region of a piece: the image of the boundary circle times the closed unit
disc. -/
def attachingRegion : Set M := P.tube '' ((𝓡∂ 2).boundary P.carrier ×ˢ closedBall 0 1)

/-- The two directions in which the attaching regions leave a block: `1` at the first curve of a
pair and `-1` at the second. -/
def side (k : Fin P.genus × Bool) : ℝ := if k.2 then -1 else 1

/-- The piece `C` is **attached** to the curve `k` of the piece `P` with the untwisted framing:
for an annular neighbourhood `c` of the curve in the surface of `P` and a collar `e` of the boundary
circle of `C`, the point of fibre coordinates `(w₀, w₁)` over the collar point `(θ, ρ)` of `C` is the
point with displacement `w₀` in the surface and polar coordinates: radius `1 + ρ`, angle `w₁` about
`+e` or `-e`, in the fibre of `P`.  So `C` leaves the block of `P` straight outwards, with the
normal of the curve in the surface as first normal direction, and the blocks meet only there.

See more: cot-knot-concordance-whitney p.54
Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209, Section 4.3, (1); Cha, Powell, Casson towers and slice links, arXiv:1411.1621
Convention: the attaching circle is pushed to the boundary of the block in the direction `e = (1, 0)` at the first curve of a pair and `-e` at the second, so the two are disjoint. -/
structure IsAttachedAlong (C P : FramedPiece M) (k : Fin P.genus × Bool) : Prop where
  /-- The attaching circle is the pushed curve with the untwisted framing. -/
  exists_annulus : ∃ (c : Circle × ℝ → P.carrier) (e : Circle × ℝ → C.carrier) (ε : ℝ),
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
    (∀ p, Function.Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) c p)) ∧
    (∀ p, c p ∈ (𝓡∂ 2).interior P.carrier) ∧ (∀ θ, c (θ, 0) = P.curve k θ) ∧
    0 < ε ∧ ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ e (univ ×ˢ Ico 0 ε) ∧
    (∀ θ, e (θ, 0) = C.bound θ) ∧
    ∀ θ, ∀ ρ ∈ Ico 0 ε, ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      C.tube (e (θ, ρ), w) =
        P.tube (c (θ, w 0), (P.side k * (1 + ρ)) • !₂[Real.cos (w 1), Real.sin (w 1)])
  /-- The blocks meet only in the attaching region. -/
  block_inter : C.block ∩ P.block = C.attachingRegion

end FramedPiece

variable {M}

/-- The **plumbings** of a family of tubes of surfaces in `M`: finitely many pairs of closed
discs in the surfaces, with all discs disjoint, such that over each pair the tubes agree after
exchanging base and fibre, and such that two points of the surfaces times the closed unit disc
have the same image only if they are equal or correspond under one of these exchanges.  So each
block is embedded apart from plumbings, and the double points of the cores are the centres of the
plumbed squares.  The tubes of a family of framed pieces are such a family.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Powell, Ray, Teichner, The 4-dimensional disc embedding theorem and dual spheres,
arXiv:2006.05209; Cha, Powell, Casson towers and slice links, arXiv:1411.1621
See more: standard textbooks
Convention: the discs are images of the closed unit disc under open smooth embeddings of the plane of either orientation, which gives plumbings of both signs; the surfaces may be closed or have boundary. -/
structure Plumbing {ι : Type*} {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
    [∀ i, ChartedSpace (EuclideanHalfSpace 2) (S i)]
    (tube : ∀ i, S i × EuclideanSpace ℝ (Fin 2) → M) where
  /-- The number of plumbings. -/
  count : ℕ
  /-- The surfaces that take part in a plumbing, with their order. -/
  sheet : Fin count → Bool → ι
  /-- The plumbed discs. -/
  chart : ∀ k b, EuclideanSpace ℝ (Fin 2) → S (sheet k b)
  /-- The plumbed discs are open in the surfaces. -/
  isOpenEmbedding_chart : ∀ k b, Topology.IsOpenEmbedding (chart k b)
  /-- The plumbed discs are smooth. -/
  contMDiff_chart : ∀ k b, ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (chart k b)
  /-- The plumbed discs are regular. -/
  injective_mfderiv_chart : ∀ k b a, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (chart k b) a)
  /-- The plumbed discs are pairwise disjoint. -/
  disjoint_chart : Pairwise fun p q : Fin count × Bool =>
    Disjoint ((fun a => (⟨sheet p.1 p.2, chart p.1 p.2 a⟩ : Σ i, S i)) '' closedBall 0 1)
      ((fun a => (⟨sheet q.1 q.2, chart q.1 q.2 a⟩ : Σ i, S i)) '' closedBall 0 1)
  /-- Over a pair of discs base and fibre are exchanged. -/
  tube_eq : ∀ k, ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∀ b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      tube (sheet k false) (chart k false a, b) = tube (sheet k true) (chart k true b, a)
  /-- There are no other coincidences. -/
  eq_or_plumbed : ∀ x y : Σ i, S i × EuclideanSpace ℝ (Fin 2),
    x.2.2 ∈ closedBall 0 1 → y.2.2 ∈ closedBall 0 1 →
    tube x.1 x.2 = tube y.1 y.2 → x = y ∨ ∃ k b,
      ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ a' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          x = ⟨sheet k b, chart k b a, a'⟩ ∧ y = ⟨sheet k (!b), chart k (!b) a', a⟩

end TopologicalFour
