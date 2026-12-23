/-
The normalised trace of a banded link in a closed oriented 3-manifold, in the theory of Witten,
Reshetikhin and Turaev.
-/
import Canon.WRT.Bracket
import Canon.Diagram.FramedDiagram
import Canon.Kirby.Surgery

/-!
# The normalised trace of a banded link

The theory of Witten, Reshetikhin and Turaev gives, at each level, a number `Z(M, K)` for a
banded link `K` in a closed oriented 3-manifold `M`, whose components may carry colours.  The
normalised trace of `K` is the quotient `Z(M, K) / Z(M, ∅)`.  In the skein theoretical approach
both numbers are computed on a surgery presentation: `M` is the result of surgery on a framed link
`L₀` in the 3-sphere, the banded link becomes a framed link `K'` in the complement of `L₀`, and
`Z(M, K)` is, up to a factor that depends on `L₀` only, the Kauffman bracket of `L₀ ∪ K'` with the
Kirby colour on the components of `L₀` and the given colours on those of `K'`.  The factor cancels
in the quotient.

A banded link in `M` is here a link with a tube: the band of a component is the annulus swept by
the radius from the component to its parallel.

That the number does not depend on the surgery presentation is a theorem; the definitions are
therefore relations, as for `WRT.IsValue`.  The level is `p = 2r`, and the variable `A` of the
Kauffman bracket is a root of the `2p`-th cyclotomic polynomial, as in the source, where the
numbers lie in the field `ℚ[A]/(φ_{2p}(A))`; otherwise there is no value.

## Main definitions

* `WRT.IsColouredLinkTrace A r o TK c t`: the number `t` is a value of the normalised trace of
  level `p = 2r` of the banded link `TK` in the oriented 3-manifold `(M, o)` with the colours `c`.
* `WRT.IsLinkTrace A r o TK t`: the same for the banded link without colours.
-/

open scoped Manifold ContDiff
open Metric Polynomial

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The tube of a sublink given by a tube of the link: the solid tori around the components picked
out by the injection `f` of index sets. -/
def sublink (T : Tube L) (f : Fin m ↪ Fin n) : Tube (L.sublink f) where
  toFun j := T (f j)
  contMDiff' j := T.contMDiff (f j)
  periodic' j := T.periodic (f j)
  mfderiv_injective' j := T.mfderiv_injective (f j)
  injective' _ _ _ _ _ _ h := ⟨f.injective (T.injective h).1, (T.injective h).2⟩
  core' j := T.core (f j)

end Knot.Tube

namespace WRT

/-- The oriented manifold `(M, o)` is obtained from the 3-sphere by surgery along the solid tori of
the tube `T` of a link, the map `g` identifying the complement of the solid tori with a part of
`M`: some homeomorphism `h` identifies `M` with the boundary of the 4-ball with a 2-handle attached
along each solid torus by the map `Kirby.attachingMap T`, and `g` sends a point of the sphere
outside the open tube to the point of `M` that `h` identifies with it; `g` is smooth outside the
closed tube and carries there the orientation of the sphere, as the boundary of the 4-ball, to
`o`.  These are the conditions on `h` and `g` in `Kirby.IsSurgery`. -/
def IsSurgeryAlong {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (T : Knot.Tube K) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  ∃ h : M ≃ₜ Kirby.Trace.surgeredSphere (Kirby.attachingMap T),
    (∀ x, x ∉ T.openTube →
      (h (g x) : Kirby.Trace (Kirby.attachingMap T)) =
        Kirby.Trace.ball (Kirby.attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩) ∧
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ g T.closedTubeᶜ ∧
    ∀ x, x ∉ T.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x

/-- The oriented code `(P, o)` is a diagram of the link `L` in the 3-sphere in which the component
`s` of the code draws the component of `L` with the label `lab s`: the labelling `lab` is a
bijection, the link is isotopic in the sphere, components keeping their labels and directions, to
the image under the inverse stereographic projection of a link in `ℝ³` whose vertical projection
has the code `(P, o)`, and the label of a component through a dart is that of the component of
the plane diagram on which the dart is placed.  These are the conditions of
`Diagram.PD.IsFramedDiagramOfSphere` on the code and on the matching, without the integers. -/
def IsMatchedDiagram {k : ℕ} (P : Diagram.PD) (o : P.Orientation)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (lab : P.Component → Fin k) :
    Prop :=
  Function.Bijective lab ∧
    ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (D : Diagram.PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      L.IsotopicB K.toSphere ∧ D.IsProjectionOf K ∧ P.IsMarking o D comp par ∧
        ∀ d, lab (P.componentOf d) = comp d

variable {R : Type*} [CommRing R]

/-- The colour `n` of a banded component with `m` full twists added, a polynomial in the core `z`
of the solid torus: `μ_{n-1}^m e_{n-1}`, where `e_i` is the `i`-th Chebyshev polynomial
`Polynomial.Chebyshev.S R i` and `μ_i` is the twist factor `WRT.twistFactor A i`.  The colour `1`
is the empty skein `e_0 = 1`, the colour `2` is the core `e_1 = z` itself, and the colour `0`
gives `e_{-1} = 0`. -/
noncomputable def bandColor (A : Rˣ) (n : ℕ) (m : ℤ) : R[X] :=
  C ((twistFactor A (n - 1) ^ m : Rˣ) : R) * Chebyshev.S R ((n : ℤ) - 1)

/-- The Kauffman bracket, at the unit `A`, of a diagram `D` of a framed link `L₀ ∪ K'` with
`n + k` components, in which the components of `L₀` carry the Kirby colour
`ω_r = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i` and the `j`-th component of `K'` carries the colour `c j`.  The
labelling `lab` says which component of the link a component of the diagram draws: the labels
smaller than `n` are those of `L₀`, and the label `n + j` is that of the `j`-th component of `K'`.
The integer `f i` is the framing of the component with the label `i`; a component `s` of the
diagram is drawn with the framing `D.linking o s s`, its writhe, and its colour is taken with
`f (lab s) - D.linking o s s` full twists, as in `WRT.colouredSum`. -/
noncomputable def traceBracket (A : Rˣ) (r : ℕ) (D : Diagram.PD) (o : D.Orientation) {n k : ℕ}
    (lab : D.Component → Fin (n + k)) (f : Fin (n + k) → ℤ) (c : Fin k → ℕ) : R :=
  LinkPoly.multiBracketAt A D fun s =>
    Fin.addCases (motive := fun _ => R[X])
      (fun _ => twistedColor A (Finset.range (r - 1)) (f (lab s) - D.linking o s s))
      (fun j => bandColor A (c j) (f (lab s) - D.linking o s s)) (lab s)

variable {F : Type*} [CommRing F] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {k : ℕ}
  {K : Knot.Link (𝓡 3) M k}

/-- The number `t` is a value of the normalised trace `tr_p(K, c) = Z_p(M, K, c) / Z_p(M, ∅)` of
level `p = 2r ≥ 4` of the banded link in the oriented 3-manifold `(M, o)` given by the tube `TK`
of a link `K`, its `j`-th component coloured by `c j`.  The variable `A` of the bracket is a root
in `F` of the `2p`-th cyclotomic polynomial, as in the source's field `K_p = ℚ[A]/(φ_{2p}(A))`.

It is computed on a surgery presentation: a framed link `L` in the 3-sphere with `n + k`
components and a tube `T` whose parallels have the framings as linking numbers; surgery along
the first `n` solid tori gives `(M, o)`, as in `Kirby.IsSurgery`, and its map `g` carries the
solid torus of `T` labelled `n + j` onto the `j`-th one of `TK`, parametrizations included.  For
a diagram `D` of `L` with a labelling `lab`,

`t = ⟨ω, …, ω, e_{c_1 - 1}, …, e_{c_k - 1}⟩_D / ⟨ω, …, ω, 1, …, 1⟩_D`,

two brackets `WRT.traceBracket`: the first `n` components carry the Kirby colour `ω_r`, the
others their colours, in the denominator the colour `1`.  The denominator is invertible, and
`t` times it is the numerator.

See more: marche-santharoubane-asymptotics p.5
See more: marche-santharoubane-asymptotics p.2
Convention: a relation, independence of the presentation being a theorem; no value unless r ≥ 2 (the source has p = 2r ≥ 6), A is a root of the 4r-th cyclotomic polynomial and the denominator is invertible; colours as in the source: 1 trivial, 2 usual, n the Chebyshev polynomial of index n - 1, so 0 gives 0. -/
def IsColouredLinkTrace (A : Fˣ) (r : ℕ) (o : Manifold.Orientation (𝓡 3) M) (TK : Knot.Tube K)
    (c : Fin k → ℕ) (t : F) : Prop :=
  2 ≤ r ∧ (cyclotomic (4 * r) F).IsRoot (A : F) ∧
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + k))
      (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (D : Diagram.PD)
      (oD : D.Orientation) (lab : D.Component → Fin (n + k)),
      (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        IsSurgeryAlong (T.sublink (Fin.castAddEmb k)) o g ∧
        (∀ (j : Fin k) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1,
          g (T (Fin.natAdd n j) (s, w)) = TK j (s, w)) ∧
        IsMatchedDiagram D oD L.toLink lab ∧
        IsUnit (traceBracket A r D oD lab L.framing fun _ => 1) ∧
        t * traceBracket A r D oD lab L.framing (fun _ => 1) =
          traceBracket A r D oD lab L.framing c

/-- The number `t` is a value of the normalised trace `tr_p(K) = Z_p(M, K) / Z_p(M, ∅)` of level
`p = 2r` of the banded link `K` in the oriented 3-manifold `(M, o)`, where `A` is the variable of
the Kauffman bracket: the trace `WRT.IsColouredLinkTrace` of the banded link, given by the tube
`TK` of a link in `M`, with the usual colour `2` on every component.  On a surgery presentation
of `(M, o)` it is the Kauffman bracket of the presentation with the Kirby colour on the surgery
link and the banded link itself, divided by the same bracket without the banded link.

See more: marche-santharoubane-asymptotics p.1
See more: marche-santharoubane-asymptotics p.2
Convention: a relation, independence of the presentation being a theorem; a banded link is a link with a tube, the band swept by the radius from a component to its parallel; no value unless r ≥ 2, A is a root of the 4r-th cyclotomic polynomial (the source's A_p, p = 2r) and the denominator is invertible. -/
def IsLinkTrace (A : Fˣ) (r : ℕ) (o : Manifold.Orientation (𝓡 3) M) (TK : Knot.Tube K)
    (t : F) : Prop :=
  IsColouredLinkTrace A r o TK (fun _ => 2) t

end WRT
