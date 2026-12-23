import Canon.HeegaardFloer.TwoHandleTriple

/-!
# The Heegaard quadruple of the surgery exact triangle

A framed knot in a three-manifold `Y` gives the manifolds `Y₀` of the surgery along the framing and
`Y₁` of the surgery along the framing with the meridian added. One surface and four families of
circles describe all three of them: with the circles `a` the other families `b`, `c` and `e` are
diagrams of `Y`, `Y₀` and `Y₁`.

## Main definitions

* `Published2.IsSurgeryQuadruple a b c e z n`: the families form such a quadruple for a framed link
  with `n` components.
-/

namespace Published2

open FloerAnalysis

/-- The pointed families of circles `a`, `b`, `c` and `e` on the Riemann surface `S` are the
**Heegaard quadruple** of the surgeries on a framed link with `n` components; for `n = 1` it is that
of the surgery exact triangle of a framed knot. The family `b` contains the meridians of the link,
`c` the framings and `e` the framings with the meridians added, while the other circles of the three
families are small translates of one another. So two consecutive families among `b`, `c`, `e`, `b`
are a Heegaard triple of `n` two-handles with `a`, and for suitable orientations the three circles
of a component cross one another with the sign `-1` in this cyclic order.

See more: ozsvath-szabo-branched-double-covers p.22 ; ozsvath-szabo-branched-double-covers p.6
Convention: `S` has its complex orientation as the boundary of the handlebody of `a`; the product of the three intersection numbers does not depend on the orientations of the circles. -/
def IsSurgeryQuadruple {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} (a b c e : Fin d → Circle → S) (z : S) (n : ℕ) : Prop :=
  IsTwoHandleTriple a b c z n ∧ IsTwoHandleTriple a c e z n ∧ IsTwoHandleTriple a e b z n ∧
    Manifold3.circleSet b ∩ Manifold3.circleSet c ∩ Manifold3.circleSet e = ∅ ∧
    ∃ L : Finset (Fin d), L.card = n ∧ ∀ i ∈ L, ∃ j k, algebraicIntersection (b i) (c j) *
      algebraicIntersection (c j) (e k) * algebraicIntersection (e k) (b i) = -1

end Published2
