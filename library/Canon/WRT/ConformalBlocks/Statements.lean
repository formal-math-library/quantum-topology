/-
Conformal blocks bases of the Witten–Reshetikhin–Turaev spaces.
-/
import Canon.WRT.BHMVSpace
import Canon.WRT.Colouring
import Canon.Skein.CurveClass
import Canon.Manifold3.TrivalentGraph
import Canon.Manifold3.EssentialDisc
import Canon.Manifold3.Heegaard
import Canon.Surface.ClosedOriented
import Canon.Surface.PantsDecomposition
import Canon.Topology.DeformationRetract
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Conformal blocks bases

The space that the Witten–Reshetikhin–Turaev theory attaches to a closed surface of genus `g` has,
for every pants decomposition of the surface whose curves bound discs in a handlebody, a basis of
simultaneous eigenvectors of the operators of the curves.  The basis is indexed by the colourings
of a trivalent graph in the handlebody dual to the discs.
-/

open scoped Manifold ContDiff

namespace WRT

/-- **Conformal blocks bases** (Korinman, Section 5.1).  Let `A` be a complex root of unity of
odd order `N ≥ 3` and let `g ≥ 1`.

*Setting.*  The surface `F` is a closed oriented surface of genus `g`, by the structure `S`, and
it is the Heegaard surface of a Heegaard splitting `s` of genus `g` of the 3-sphere.  The
handlebody is the first handlebody of `s`, the complement of `s.upper`, and a point `p` of `F` is
the point `s.bicollar (p, 0)` of its boundary.  The space of the surface is `BHMVSpace s ℂ A`; a
framed link `L` in the interior `s.lower` of the handlebody represents the vector
`BHMVSpace.ofLink s ℂ A L`, and a skein `x` of the thickened surface acts on the space by
`skeinOperator s ℂ A x`.

*Data.*  The curves `γ e` form a pants decomposition of `F`; they are smooth, in the sense that
the vertical band over each of them is a framed link of the thickened surface, and
`Skein.curveClass S.orientation ℂ A (γ e)` is the class of `γ e` in the skein algebra.  The image
of `γ e` in the Heegaard surface bounds the disc `D e`, properly embedded in the handlebody.  The
sets `edge e` are the edges of a trivalent graph in the handlebody, with vertices `vert v` and
incidences `ends`, onto which the handlebody deformation retracts; the edge `edge e` meets the
disc `D e` in exactly one point and meets no other disc.

*Claim.*  The space of the surface has a basis `b σ` indexed by the colourings `σ` of the graph
at the level `N`, a graph without ends at banded points, such that the vector of the zero
colouring is the vector of the empty link, and such that the curve `γ e` acts on `b σ` as the
scalar `-A ^ (2 n + 2) - A ^ (-(2 n + 2))`, `n = σ e`.  Moreover the decomposition has `3 g - 3`
curves when `g ≥ 2` and one curve when `g = 1`, and the scalars of two distinct colours, even
numbers at most `N - 3`, are distinct.

Catalogue: qt-thm-conformal-blocks-basis
Convention: the handlebody is the closed first handlebody of a Heegaard splitting of the unit sphere of ℝ⁴ along F, with its collar; the curves are smooth: their vertical bands are framed links; the graph carries no band.
First proved or stated (we believe): Blanchet–Habegger–Masbaum–Vogel (1995), Topological quantum field theories derived from the Kauffman bracket. -/
theorem exists_conformalBlocksBasis
    {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [T2Space F]
    (g : ℕ) (hg : 1 ≤ g) (S : Surface.ClosedOriented F g)
    (s : HeegaardSplitting S.orientation g)
    (A : ℂˣ) (N : ℕ) (hA : IsPrimitiveRoot (A : ℂ) N) (hN : Odd N) (hN₃ : 3 ≤ N)
    {E V : Type*} (γ : E → Set F) (hγ : Function.Injective γ)
    (hP : Surface.IsPantsDecomposition (Set.range γ))
    (hγL : ∀ e, ∃ L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = γ e ×ˢ Set.Icc (-1) 1)
    (D : E → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hD : ∀ e, Manifold3.IsProperDisc
      (X := ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' D e))
    (hDH : ∀ e, D e ⊆ (s.upper : Set _)ᶜ)
    (hDγ : ∀ e, D e ∩ ((s.lower : Set _) ∪ s.upper)ᶜ = (fun p => s.bicollar (p, 0)) '' γ e)
    (ends : V → Fin 3 → E) (vert : V → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (edge : E → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hΓ : Manifold3.IsTrivalentGraph ends vert edge)
    (hΓH : ∀ e, edge e ⊆ (s.upper : Set _)ᶜ)
    (hret : Topology.IsDeformationRetract
      (X := ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _))
      (Subtype.val ⁻¹' ⋃ e, edge e))
    (hmeet : ∀ e e', e ≠ e' → Disjoint (edge e) (D e'))
    (hone : ∀ e, ∃! x, x ∈ edge e ∩ D e) :
    (∃ b : Module.Basis (colourings N ends Empty.elim Empty.elim) ℂ (BHMVSpace s ℂ A),
      (∀ σ : colourings N ends Empty.elim Empty.elim, (∀ e, σ.1 e = 0) →
        b σ = BHMVSpace.ofLink s ℂ A ∅) ∧
      ∀ (e : E) (σ : colourings N ends Empty.elim Empty.elim),
        skeinOperator s ℂ A (Skein.curveClass S.orientation ℂ A (γ e)) (b σ) =
          (-(A : ℂ) ^ (2 * σ.1 e + 2) - ((A : ℂ) ^ (2 * σ.1 e + 2))⁻¹) • b σ) ∧
    Nat.card E = (if g = 1 then 1 else 3 * g - 3) ∧
    ∀ m n : ℕ, Even m → Even n → m + 3 ≤ N → n + 3 ≤ N →
      -(A : ℂ) ^ (2 * m + 2) - ((A : ℂ) ^ (2 * m + 2))⁻¹ =
        -(A : ℂ) ^ (2 * n + 2) - ((A : ℂ) ^ (2 * n + 2))⁻¹ → m = n :=
  sorry

end WRT
