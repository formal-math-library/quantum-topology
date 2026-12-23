/-
The invariants of Reshetikhin and Turaev of a closed oriented 3-manifold with a framed link in it.
-/
import Canon.WRT.Invariant
import Canon.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The quantum invariants of a 3-manifold with a framed link

Let `A` be a root of unity of order `2p`.  A closed oriented 3-manifold `M` obtained by surgery on
a framed link `L` in the 3-sphere, together with a framed link `L'` in `M`, has the invariant

`⟨M, L'⟩ = η ^ (1 + n(L)) κ ^ (-σ(L)) ⟨ω, …, ω, L'⟩`,

where the last factor is the Kauffman bracket of the link `L ∪ L'` in the 3-sphere with the
components of `L` coloured by the Kirby colour `ω` and the components of `L'` left as they are.
For `p = 2r` even this is the invariant `⟨M, L'⟩_r` of the `SU(2)` theory, and for `p = r` odd it
is the invariant `⟨M, L'⟩'_r` of the `SO(3)` theory.

Like the invariant of a 3-manifold the invariant of a pair is defined here as a relation: a
number is a value of `⟨M, L'⟩` when the formula gives it on some surgery presentation of the
pair.

## Main definitions

* `WRT.levelColours p`, `WRT.eta p A`, `WRT.kappa p A`: the colours of the Kirby colour and the
  constants `η`, `κ` of the theory at a root of unity of order `2p`.
* `WRT.pairDiagramValue p A D o f c`: the formula on a framed link diagram whose components are
  divided into surgery components and link components.
* `WRT.IsPairDiagram D o f c M oM Λ`: the diagram presents the manifold `M` with the link `Λ`.
* `WRT.IsPairValue p A M oM Λ z`: the number `z` is a value of the invariant of the pair
  `(M, Λ)`.
-/

open scoped Manifold ContDiff
open Metric Polynomial

noncomputable section

namespace WRT

/-- The colours that occur in the Kirby colour of the theory at a root of unity of order `2p`:
for even `p = 2r` all the colours `0, 1, …, r - 2`, and for odd `p` the even colours
`0, 2, …, p - 3`. -/
def levelColours (p : ℕ) : Finset ℕ :=
  if Even p then Finset.range (p / 2 - 1) else (Finset.range (p - 1)).filter Even

/-- The constant `η = (A² - A⁻²) / √(-p)` of the theory at a root of unity `A` of order `2p`,
where `√(-p) = i √p`.  For `p = 2r` this is `η_r`, and for `p = r` odd it is `η'_r`. -/
def eta (p : ℕ) (A : ℂˣ) : ℂ :=
  ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) / (Complex.I * (Real.sqrt p : ℂ))

/-- The constant `κ = η ⟨ω⟩_{U₊}` of the theory at a root of unity `A` of order `2p`: the
constant `η` times the Kauffman bracket of the unknot with framing `1` coloured by the Kirby
colour.  For `p = 2r` this is `κ_r`, and for `p = r` odd it is `κ'_r`. -/
def kappa (p : ℕ) (A : ℂˣ) : ℂ :=
  eta p A * colouredStabilizer A (levelColours p) 1

/-- The number `η ^ (1 + n) κ ^ (-σ) ⟨ω, …, ω, L'⟩` attached to a framed link diagram `(D, f)`
whose components are divided by `c` into surgery components (`c a = true`) and link components
(`c a = false`).  Here `n` is the number of surgery components, `σ` is the signature of the
linking matrix of the surgery components, whose diagonal entries are their framings, and the
last factor is the Kauffman bracket at `A` of the framed link drawn by `(D, f)` with every
surgery component coloured by the Kirby colour `ω = ∑ ⟨e_i⟩ e_i`, the sum over the colours
`WRT.levelColours p`, and every link component coloured by the core `z` of the solid torus.  A
component `a` is drawn by the diagram with its writhe as framing, so its colour is taken with
`f a - D.linking o a a` full twists, each of which multiplies the core `z` by `-A³`. -/
def pairDiagramValue (p : ℕ) (A : ℂˣ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (c : D.Component → Bool) : ℂ :=
  eta p A ^ (1 + Fintype.card {a // c a = true}) *
    kappa p A ^ (-(((framedLinkingMatrix D o f).submatrix (Subtype.val : {a // c a = true} → _)
      Subtype.val).map (Int.cast : ℤ → ℝ)).signature) *
    LinkPoly.multiBracketAt A D fun a =>
      if c a = true then twistedColor A (levelColours p) (f a - D.linking o a a)
      else C (((twistFactor A 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X

/-- The oriented code `(P, o)` with the integers `f` on its components is a diagram of the framed
link `L` in the 3-sphere in which the component `a` of the code draws the component `e a` of
`L`, the map `e` being a bijection from the components of the code to the labels of the
components of `L`.  This is the relation `Diagram.PD.IsFramedDiagramOfSphere` with the matching
`e` between the components of the code and the labels of the components of `L` made explicit. -/
def IsFramedDiagramVia {k : ℕ} (P : Diagram.PD) (o : P.Orientation) (f : P.Component → ℤ)
    (e : P.Component → Fin k)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) : Prop :=
  Function.Bijective e ∧
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (D : Diagram.PlaneDiagram k)
      (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      L.toLink.IsotopicB K.toSphere ∧ D.IsProjectionOf K ∧ P.IsMarking o D comp par ∧
        (∀ d, e (P.componentOf d) = comp d) ∧ ∀ s, f s = L.framing (e s)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The attaching maps `S¹ × D² → S³` of the 2-handles given by solid tori `t i : ℝ × ℂ → S³` in
the 3-sphere: the pair `(a, b)` goes to `t i (arg a, b)`, the point of the `i`-th solid torus with
circle coordinate `a` and disc coordinate `b`. -/
def attachingMaps {k : ℕ} (t : Fin k → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (i : Fin k) (q : Circle × closedBall (0 : ℂ) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  t i (Complex.arg (q.1 : ℂ), (q.2 : ℂ))

/-- The oriented manifold `(M, o)` is the result of surgery on the 3-sphere along the solid tori
`t i`, and the map `g` carries the part of the sphere outside the open solid tori into `M`.

The `i`-th solid torus is the image of `ℝ × D²` under `t i`, where `D²` is the closed unit disc
of `ℂ`.  The manifold `M` is homeomorphic to the boundary of the space `Kirby.Trace` obtained
from the 4-ball by attaching a 2-handle along each solid torus, by a homeomorphism `h`; the map
`g` sends a point `x` of the sphere outside the open solid tori to the point of `M` corresponding
to `x`; it is smooth outside the closed solid tori, and there it carries the orientation of the
sphere as the boundary of the 4-ball to the orientation `o`.  This is the relation
`Kirby.IsSurgery` with the solid tori and the map `g` made explicit. -/
def IsSurgeryOnTori {k : ℕ} (t : Fin k → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  ∃ h : M ≃ₜ Kirby.Trace.surgeredSphere (attachingMaps t),
    (∀ x, x ∉ ⋃ i, t i '' (Set.univ ×ˢ ball (0 : ℂ) 1) →
      (h (g x) : Kirby.Trace (attachingMaps t)) =
        Kirby.Trace.ball (attachingMaps t) ⟨x, sphere_subset_closedBall x.2⟩) ∧
    ContMDiffOn (𝓡 3) I ∞ g (⋃ i, t i '' (Set.univ ×ˢ closedBall (0 : ℂ) 1))ᶜ ∧
    ∀ x, x ∉ ⋃ i, t i '' (Set.univ ×ˢ closedBall (0 : ℂ) 1) →
      (Manifold.sphereOrientation 3).PreservesAt o g x

/-- The framed link diagram `(D, f)`, with the orientation `o` of the code and with its
components divided by `c` into surgery components and link components, presents the oriented
3-manifold `(M, oM)` together with the framed link `Λ` in it.

In detail: the diagram is a diagram of a framed link `L` in the 3-sphere with `k + l` components,
the first `k` of which are drawn by the surgery components of the diagram and the last `l` by its
link components.  There is a tube `T` of `L` whose parallels have linking numbers with their
components equal to the framings.  Surgery along the first `k` solid tori of the tube gives
`(M, oM)`, and the map `g` carries the part of the sphere outside these solid tori into `M`.  The
link `Λ` is the image under `g` of the bands of the last `l` components: the band of a component
is the annulus made of the points `T j (s, t)` with `t` real, `-1 ≤ t ≤ 1`, whose core is the
component and whose edge `t = 1` is the parallel given by the framing; their union is the set
`Skein.bandSet` of these strips. -/
def IsPairDiagram (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (c : D.Component → Bool) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) : Prop :=
  ∃ (k l : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + l))
    (T : Knot.Tube L.toLink) (e : D.Component → Fin (k + l))
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
    (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
    IsFramedDiagramVia D o f e L ∧ (∀ a, c a = true ↔ ∃ i : Fin k, e a = Fin.castAdd l i) ∧
    IsSurgeryOnTori (fun i : Fin k => T (Fin.castAdd l i)) M oM g ∧
    (Λ : Set M) = g '' Skein.bandSet fun (j : Fin l) (q : ℝ × ℝ) =>
      T (Fin.natAdd k j) (q.1, (q.2 : ℂ))

/-- The number `z` is a value of the invariant of Reshetikhin and Turaev of the pair `(M, Λ)`, an
oriented 3-manifold `(M, oM)` with a framed link `Λ` in it, at the unit `A` of the complex
numbers, which is meant to be a root of unity of order `2p`:

`⟨M, Λ⟩ = η ^ (1 + n(L)) κ ^ (-σ(L)) ⟨ω, …, ω, Λ⟩`

for a framed link `L` in the 3-sphere, with `n(L)` components and signature `σ(L)`, on which
surgery gives `M`.  The last factor is the Kauffman bracket at `A` of the link `L ∪ Λ` in the
3-sphere with every component of `L` coloured by the Kirby colour `ω` and every component of `Λ`
by the core `z` of the solid torus, `η = (A² - A⁻²) / √(-p)` and `κ = η ⟨ω⟩_{U₊}`.  For `p = 2r`
the Kirby colour is `ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i` and the value is `⟨M, Λ⟩_r`; for `p = r` odd
it is `ω'_r = ∑_{i=0}^{(r-3)/2} ⟨e_{2i}⟩ e_{2i}` and the value is `⟨M, Λ⟩'_r`.

The values are computed by `WRT.pairDiagramValue` on the framed link diagrams that present the
pair (`WRT.IsPairDiagram`).

See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: a relation (no surgery presentation, no value; independence is a theorem); even `p = 2r` and odd `p = r` are the source's two formulas, `√(-p) = i√p`; outside the source's domain: any unit `A`, also no root of unity of order `2p`; `η = 0` at `p = 0`; `0⁻¹ = 0` in `κ ^ (-σ)`; no colours for `p ≤ 2`. -/
def IsPairValue (p : ℕ) (A : ℂˣ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] (oM : Manifold.Orientation I M) (Λ : Skein.FramedLink I M) (z : ℂ) :
    Prop :=
  ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool),
    IsPairDiagram D o f c M oM Λ ∧ z = pairDiagramValue p A D o f c

end WRT
