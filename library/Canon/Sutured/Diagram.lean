/-
Balanced diagrams of sutured manifolds, their periodic domains and admissibility.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Sutured.Spinc
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Balanced diagrams

A balanced diagram of a sutured manifold `(M, γ)` is placed in `M`: its surface `Σ` is the middle
level of a gradient-like field that runs from `R₋` to `R₊`, is vertical on the annuli and has
critical points of index one below `Σ` and of index two above, and no others.  The lower circles
are cut out on `Σ` by the ascending discs of the first, the upper ones by the descending discs of
the second.  By Morse theory `M` is then `Σ × [-1, 1]` with two-handles attached along
`αᵢ × {-1}` and `βⱼ × {1}`, and conversely; so this says that the diagram defines `(M, γ)`, with
the identification as part of the data.

## Main definitions

* `Sutured.BalancedDiagram γ`: a balanced diagram of `(M, γ)` with a complex structure on its
  surface.
* `Sutured.BalancedDiagram.IsAdmissible D`: the diagram is admissible.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- In a smooth chart around the interior point `p`, with coordinates `xᵢ` centred at `p`, the
field `w` is `(ε₀ x₀, ε₁ x₁, ε₂ x₂)`, where `εᵢ = -1` for `i < k` and `εᵢ = 1` for the others: it
has a standard zero of index `k` at `p`. -/
def HasStandardZero (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (p : M) (k : ℕ) : Prop :=
  p ∈ (𝓡∂ 3).interior M ∧ ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, p ∈ e.source ∧
    ∀ q ∈ e.source,
      (show EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun r => (e r).1) q (w q)) =
        WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * ((e q).1 i - (e p).1 i)

/-- A zero of index one of the field `w` at negative height. -/
def IsLowerSaddle (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (p : M) : Prop :=
  HasStandardZero w p 1 ∧ f p < 0

/-- A zero of index two of the field `w` at positive height. -/
def IsUpperSaddle (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (p : M) : Prop :=
  HasStandardZero w p 2 ∧ 0 < f p

/-- The function `f` increases along the field `w` outside its zeros and the set `A`. -/
def IncreasesAlong (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (A : Set M) : Prop :=
  ∀ q ∉ A, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q))

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The gradient-like field `w`, with height `f`, runs through `(M, γ)` from `R₋` to `R₊` with
zeros `a i` of index one below the level zero and `b j` of index two above it, and no others.
The height is `-1` on `R₋` and `1` on `R₊`, increases along `w` away from the zeros and the edges
of the annuli, and vanishes on the sutures; `w` enters along `R₋`, leaves along `R₊` and is
vertical on the annuli. -/
def IsGradientLike (γ : SuturedManifold o) {d : ℕ} (w : ∀ q : M, TangentSpace (𝓡∂ 3) q)
    (f : M → ℝ) (a b : Fin d → M) : Prop :=
  ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
    (Function.Injective a ∧ Function.Injective b ∧ Disjoint (range a) (range b)) ∧
    (∀ q, w q = 0 ↔ q ∈ range a ∪ range b) ∧
    (∀ i, IsLowerSaddle w f (a i)) ∧
    (∀ j, IsUpperSaddle w f (b j)) ∧
    ((∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧ (∀ q ∈ γ.rMinus, f q = -1) ∧ (∀ q ∈ γ.rPlus, f q = 1) ∧
      ∀ i z, f (γ.suture i z) = 0) ∧
    IncreasesAlong w f {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} ∧
    ∀ q, γ.IsBoundaryVector q (w q)

/-- A *balanced diagram* `(Σ, α, β)` of the sutured manifold `(M, γ)`, with a complex structure on
the interior of `Σ` and with the identification that makes it define `(M, γ)`.  Circles `αᵢ` and
`βⱼ` in general position on a surface `Σ` are those of a balanced diagram exactly if there are as
many `αᵢ` as `βⱼ`, every component of `Σ` without one family meets `∂Σ`, and `(M, γ)` is `Σ × I`
with two-handles attached along `αᵢ × {0}` and `βⱼ × {1}`:
`Sutured.exists_balancedDiagram_iff_twoHandles`.

The Riemann surface `Surface` is the interior of `Σ`, embedded by `inclusion` as the zero level
in the interior of `M` of the height of a gradient-like field that runs from `R₋` to `R₊`, vertical
on the annuli, with `size` zeros of index one below the level and as many of index two above it;
so `Σ` is the closure of the image, bounded by the sutures, with the field as positive normal.  The
`i`-th lower circle is made of the points whose backward trajectory tends to the `i`-th zero of
index one, the `j`-th upper circle of those whose forward trajectory tends to the `j`-th zero of
index two.  The two families cross transversally.

See more: juhasz-holomorphic-discs-sutured p.4 ; juhasz-holomorphic-discs-sutured p.5
Convention: "defines (M, γ)" is given by a Morse height and gradient-like field on M (as in Prop. 2.13), the same as a diffeomorphism with Σ × I plus 2-handles; Σ is empty when M is; the circles are in general position and Σ has a complex structure. -/
structure BalancedDiagram (γ : SuturedManifold o) where
  /-- The number `d` of circles of each kind. -/
  size : ℕ
  /-- The interior of the surface, as a Riemann surface. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace ℂ Surface]
  [riemannSurface : RiemannSurface Surface]
  /-- The inclusion of the surface in the manifold. -/
  inclusion : Surface → M
  /-- The lower circles. -/
  lower : Fin size → Circle → Surface
  /-- The upper circles. -/
  upper : Fin size → Circle → Surface
  /-- The gradient-like field. -/
  field : ∀ q : M, TangentSpace (𝓡∂ 3) q
  /-- The height. -/
  height : M → ℝ
  /-- The zeros of index one. -/
  lowerZero : Fin size → M
  /-- The zeros of index two. -/
  upperZero : Fin size → M
  /-- There are no toral components. -/
  tori_eq_empty : γ.tori = ∅
  /-- The field runs from `R₋` to `R₊` with these zeros and no others. -/
  isGradientLike : IsGradientLike γ field height lowerZero upperZero
  /-- The inclusion is a topological embedding. -/
  isEmbedding : IsEmbedding inclusion
  /-- The inclusion is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ inclusion
  /-- The differential of the inclusion is injective. -/
  injective_mfderiv : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion z)
  /-- The surface is the zero level of the height in the interior. -/
  range_inclusion : range inclusion = {q | q ∈ (𝓡∂ 3).interior M ∧ height q = 0}
  /-- The field followed by a positive basis of the surface is a positive basis of `M`. -/
  positive : ∀ z, IsPositiveFrame o (inclusion z)
    ![field (inclusion z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) inclusion z Complex.I]
  /-- The lower circles are smoothly embedded. -/
  lower_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lower i)
  /-- The upper circles are smoothly embedded. -/
  upper_isSmoothEmbedding : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upper j)
  /-- The lower circles are where the ascending discs of the zeros of index one meet the surface. -/
  range_lower : ∀ i, inclusion '' range (lower i) = {q | q ∈ range inclusion ∧ ∃ c : ℝ → M,
    IsMIntegralCurveOn c field (Iic 0) ∧ c 0 = q ∧ Tendsto c atBot (𝓝 (lowerZero i))}
  /-- The upper circles are where the descending discs of the zeros of index two meet the
  surface. -/
  range_upper : ∀ j, inclusion '' range (upper j) = {q | q ∈ range inclusion ∧ ∃ c : ℝ → M,
    IsMIntegralCurveOn c field (Ici 0) ∧ c 0 = q ∧ Tendsto c atTop (𝓝 (upperZero j))}
  /-- The lower and upper circles cross transversally. -/
  transverse : ∀ i j s t, lower i s = upper j t →
    ((starRingEnd ℂ) (HeegaardFloer.velocity (lower i) s) *
      HeegaardFloer.velocity (upper j) t).im ≠ 0
  /-- Every component of the surface without the lower circles reaches the boundary of `Σ`. -/
  lower_reaches : ∀ p ∉ Manifold3.circleSet lower,
    (closure (inclusion '' connectedComponentIn (Manifold3.circleSet lower)ᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty
  /-- Every component of the surface without the upper circles reaches the boundary of `Σ`. -/
  upper_reaches : ∀ p ∉ Manifold3.circleSet upper,
    (closure (inclusion '' connectedComponentIn (Manifold3.circleSet upper)ᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty

namespace BalancedDiagram

variable {γ : SuturedManifold o} (D : BalancedDiagram γ)

instance : TopologicalSpace D.Surface := D.topology

instance : ChartedSpace ℂ D.Surface := D.chartedSpace

instance : RiemannSurface D.Surface := D.riemannSurface

/-- The points of the regions of the diagram that reach the boundary of the surface. -/
def outerRegions : Set D.Surface :=
  {p | p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∧
    (closure (D.inclusion ''
      connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ p) ∩
        (𝓡∂ 3).boundary M).Nonempty}

/-- The diagram is *admissible*: a periodic domain, of multiplicity zero in the regions that
reach the boundary of the surface, is zero unless it has both positive and negative
multiplicities.  Periodic domains are the integer combinations of regions that are bounded by whole
circles: `Sutured.BalancedDiagram.isAdmissible_iff_boundary`.

See more: juhasz-holomorphic-discs-sutured p.12 ; juhasz-holomorphic-discs-sutured p.11
Convention: periodic domains are integer multiplicities on the regions whose boundary along the circles has no corners, which is the same as a sum of whole circles. -/
def IsAdmissible : Prop :=
  Manifold3.IsAdmissibleDiagram (Set.univ : Set D.Surface) D.lower D.upper D.outerRegions

end BalancedDiagram

end Sutured
