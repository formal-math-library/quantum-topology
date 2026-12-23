/-
A threaded framed link together with a framed link that is not threaded.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Knot.KnotIsotopy
import Canon.Skein.Threading
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Defs

/-!
# A threaded link with spectators

For two disjoint framed links `L` and `L'` and a polynomial `p`, the element `p(L) ∪ L'` of the
Kauffman bracket skein module threads `p` along every component of `L` and keeps `L'` as it is.
These elements are compared when `L'` is moved through `L` by an isotopy, which is how
transparency of a polynomial is expressed; the sign of the comparison is governed by the number
modulo 2 of the points where the moving knot meets `L`.

## Main definitions

* `Skein.AreDisjointFramedLinks I b c`: the bands `b` and `c` sweep out two disjoint framed links.
* `Skein.IsFramedLinkIsotopy I G`: `G t`, `1 ≤ t ≤ 2`, is an isotopy of framed links.
* `Skein.isotopyIntersectionSet F b`: where the core of a moving knot meets a framed link.
* `Skein.IsTransverseIntersectionParity I F b d`: the moving knot is transverse to the link and
  `d` is the number of these points modulo 2.

* `Skein.threadUnion o A p b c`: the element `p(L) ∪ L'`, for the links `L` and `L'` swept out by
  the bands `b` and `c`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : Type*} [CommRing R]

variable (I) in
/-- The maps `b` and `c` parametrise two framed links that are disjoint: each of them is a family
of bands as in `Skein.IsBandFamily`, and no point lies on a band of both.  The bands of the first
link are then a tubular neighbourhood of it, thin enough to miss the second, as threading needs:
two families of bands with disjoint cores meet this condition once they are made thin enough, and
neither the width nor the parametrisation of the bands matters for `Skein.threadUnion`.

See more: le-roots-of-unity p.5
Convention: a framed link is given by parametrised bands, so disjointness is that of the bands, which for disjoint cores holds after thinning; thinning or reparametrising the bands changes no `Skein.threadUnion`; either link may be empty. -/
def AreDisjointFramedLinks [IsManifold I ∞ M] [T2Space M] {m n : ℕ} (b : Fin m → ℝ × ℝ → M)
    (c : Fin n → ℝ × ℝ → M) : Prop :=
  IsBandFamily I b ∧ IsBandFamily I c ∧ Disjoint (bandSet b) (bandSet c)

variable (I) in
/-- The family `G` is an isotopy of framed links over the times from `1` to `2`, going from the
link of `G 1` to the link of `G 2`: the point `G t j (x, r)` of the `j`-th band at the time `t`
depends smoothly on `(t, x, r)`, at every time `t` with `1 ≤ t ≤ 2` the bands `G t` parametrise a
framed link, and the cores of each component form an isotopy of knots in the sense of
`Knot.IsKnotIsotopy`, so that `x ↦ G t j (x, 0)` is an embedded circle.  The last clause follows
from the first two.  A framed knot is the case of one band; an isotopy of knots alone does not
suffice, as it can join two framed knots with different classes in the skein module.

See more: le-roots-of-unity p.7
See more: le-roots-of-unity p.1
See more: le-roots-of-unity p.6
Convention: H connects framed knots in Definition 2, carrying framings, else Corollary 2.7 fails as we read it: a stage is an embedded band with core Hₜ; links of several components move likewise, as in the skein module's isotopy classes; the circle is `ℝ / ℤ`, ends at times 1, 2, and H extends smoothly to all times. -/
def IsFramedLinkIsotopy [IsManifold I ∞ M] [T2Space M] {n : ℕ} (G : ℝ → Fin n → ℝ × ℝ → M) :
    Prop :=
  (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 j q.2) ∧
    (∀ t ∈ Set.Icc (1 : ℝ) 2, IsBandFamily I (G t)) ∧
    ∀ j, ∃ K₁ K₂, Knot.IsKnotIsotopy I K₁ K₂ fun x t => G t j (x / (2 * Real.pi), 0)

/-- The inverse image of a framed link under an isotopy of a knot: the set of the points `(x, t)`
of the annulus `(ℝ / ℤ) × [1, 2]`, with `x` taken in `[0, 1)`, at which the core `F t (x, 0)` of
the moving band lies on the core of one of the bands `b i`.

See more: le-roots-of-unity p.7
Convention: knots and links enter through the core curves of their bands; one representative `x` with `0 ≤ x < 1` for each point of the circle. -/
def isotopyIntersectionSet {m : ℕ} (F : ℝ → ℝ × ℝ → M) (b : Fin m → ℝ × ℝ → M) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (1 : ℝ) 2 ∧
    ∃ i y, F p.2 (p.1, 0) = b i (y, 0)}

variable (I) in
/-- `d` is the mod 2 intersection number `I₂(H, L)` of an isotopy `H` of a knot, with bands
`F t`, transverse to a framed link `L`, with bands `b`: the core `(x, t) ↦ F t (x, 0)` is
transverse to every core of `L` over the times from `1` to `2`, it sends finitely many points of
the annulus into `L`, and `d` is their number modulo 2.

See more: le-roots-of-unity p.7
Convention: the special setting of general position, H transversal to L, as in Corollary 2.7, where I₂(H, L) is by definition #H⁻¹(L) mod 2; given as a relation; the general number is `Knot.IsMod2IntersectionNumber`, proved equal to it for one knot; knots and links enter through their cores. -/
def IsTransverseIntersectionParity [IsManifold I ∞ M] {m : ℕ} (F : ℝ → ℝ × ℝ → M)
    (b : Fin m → ℝ × ℝ → M) (d : ZMod 2) : Prop :=
  (∀ i, Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => F p.2 (p.1, 0))
      (fun y : ℝ => b i (y, 0)) (Set.univ ×ˢ Set.Icc 1 2)) ∧
    (isotopyIntersectionSet F b).Finite ∧ ((isotopyIntersectionSet F b).ncard : ZMod 2) = d

/-- The union `p(K) ∪ K₁` that stands on each side of the equation defining `μ`-transparency
(Definition 2), a threaded framed knot together with a second framed knot that is not threaded,
with links in place of the two knots as on the left of (11), `K ∪ T_N(L)`.  The bands `b i`
parametrise the threaded link `L` and the bands `c j` the link `L'` beside it, the two families
together being a family of bands as in `Skein.IsBandFamily`, so that the parallel copies of `L`
stay away from `L'`.  With `a k` the coefficient of `X ^ k` in `p`, the element `p(L) ∪ L'` is the
sum over the tuples `(k₁, …, kₘ)` of `a k₁ ⋯ a kₘ` times the class of the framed link formed by
`kᵢ` parallel copies of the `i`-th component of `L`, together with `L'`.  For one band in each
family this is `p(K) ∪ K₁`; for no band in the second it is `Skein.thread`, the element `p(L)`.

See more: le-roots-of-unity p.7
See more: le-roots-of-unity p.5
Convention: the auxiliary element `p(L) ∪ L'` on each side of Definition 2's equation (not `p(L)`, not transparency itself), links for knots as in (11); bands parametrise the links, those of `L` being the thin tube; any commutative ring, unit `A`, oriented smooth manifold; cable's default off band families. -/
def threadUnion [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M) (A : Rˣ) {m n : ℕ}
    (p : R[X]) (b : Fin m → ℝ × ℝ → M) (c : Fin n → ℝ × ℝ → M) : SkeinModule o R A :=
  ∑ k ∈ Fintype.piFinset fun _ : Fin m => p.support,
    (∏ i, p.coeff (k i)) •
      SkeinModule.mk o R A (cable I (Fin.append b c) (Fin.append k fun _ => 1))

end Skein
