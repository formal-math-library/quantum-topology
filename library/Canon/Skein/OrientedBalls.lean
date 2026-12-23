import Canon.Skein.TameBalls
import Canon.Topology.ManifoldGraph.Basic

namespace Canon.Skein

open Set Topology
open scoped Manifold ContDiff

/-- `ℝ³ = ℝ × ℝ × ℝ` has dimension `3`, as an instance: the dimension hypothesis of
`IsOrientedBallChart` for the model space `ℝ³` (and for every manifold modelled on it, e.g. an
open subset of `ℝ³`).
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
instance fact_finrank_R3 : Fact (Module.finrank ℝ (ℝ × ℝ × ℝ) = 3) :=
  ⟨by simp only [Module.finrank_prod, Module.finrank_self, Nat.reduceAdd]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- [Przytycki–Sikora §2, Definition 2.1] `β : B′ → M` is an oriented ball chart of the
oriented 3-manifold `(M, o)`. The chart `β` is the restriction to the standard
ball `B′ = [−1,1]³` of a map `T : ℝ³ → M` that, on an open set `U ⊇ B′`,
* is smooth (`C^∞`) and injective;
* has, at every `p ∈ U`, a derivative (read in the chart of `M` at `T p`) that is a linear
  isomorphism `e : ℝ³ ≃ E` carrying the orientation `StandardBall.orientation` of `B′` (P–S's
  ordered basis `v₁, v₂, v₃`) to the orientation `o.toFun (T p)` of `M` at `T p` (re-indexed
  along `finrank E = 3`).

So `T` is an orientation preserving diffeomorphism of `U` onto an open subset of `M` (of its
interior, by the inverse function theorem), and `β` (a homeomorphism onto its image, `M` being
Hausdorff) is its restriction to `B′`, the inverse of P–S's orientation preserving homeomorphism
`B → B′`.
Hausdorffness as a clause: a smooth 3-manifold need not be Hausdorff in Mathlib's `IsManifold`
(ℝ³ with a doubled origin is one), and P–S's ⸢3-manifold⸣ is; a binder `[T2Space M]` that the body
never reads leaves the predicate unchanged on every `M` where it is stated, so the condition is
carried as the clause `T2Space M`, which the predicate does read.
Clauses the source does not state, each with the convention that imposes it.
1. `T` extends `β` to an open `U ⊇ B′` and is `C^∞` on `U` (a smooth embedding, not only a
  homeomorphism). The
  orientation is the smooth carrier `ManifoldOrientation I M`, which is defined on derivatives
  of charts, so a chart can only be compared with it through a derivative. Orientation preservation is read off the Fréchet derivative of `extChartAt I (T p) ∘ T`. That
  derivative must be a linear isomorphism `e` at every `p ∈ U`, with `e` carrying
  `StandardBall.orientation` to `o`. Convention: route S, as in 1. The derivative is the only
  way a map meets `ManifoldOrientation`. Invertibility is what makes `T` a local
  diffeomorphism, the smooth reading of ⸢homeomorphism⸣.
4. `M` is a smooth (`C^∞`) manifold with corners modelled on `I` (`IsManifold I ∞ M`), not a
  topological 3-manifold. Convention: route S, as in 1. Corners (rather than no boundary) admit
  P–S's `M` with boundary, whose links lie in its interior. Generality NARROWER than the source.
5. `M` is second countable (binder `[SecondCountableTopology M]`). Convention: the standard
  definition of ⸢3-manifold⸣ (Hausdorff, second countable, locally Euclidean of dimension 3)
  that P–S use. It is not a narrowing.
6. `M` is Hausdorff, carried as the clause `T2Space M` of the predicate. Convention: the same
  definition of ⸢3-manifold⸣ as in 5. It is not a narrowing.
7. The cube. P–S's `B′` is the one ball of `ℝ³` in which Fig. 1 draws the fragments, not an
  arbitrary ball. It is encoded as the cube `StandardBall` with `StandardBall.orientation`
  (bu-def-skein-standard-ball, `Canon.Skein.TameBalls`).
That the skein module over smooth oriented charts agrees with P–S's is an INFORMAL CONSEQUENCE
(through the smoothing of topological 3-manifolds and of tame balls), not formalised.
Clause carried elsewhere: this predicate is the ball half of the sentence. The rest of it
is carried by `Kauffman.IsKauffmanSkeinRelated o β L L₀ Linf`
(`Canon.Skein.SkeinModule`): this predicate together with the three preimage clauses
`β ⁻¹' L.ribbon = Kauffman.crossingRibbon`, `β ⁻¹' L₀.ribbon = Kauffman.aSmoothingRibbon` and
`β ⁻¹' Linf.ribbon = Kauffman.bSmoothingRibbon` and with the fibre clause
`Kauffman.IsFibredTriple`, by which the pieces of the three ribbons in the ball are strands: they
are pieces of bands, run through lengthwise. The preimage clauses alone compare shapes, and a flap
pushed out of the side of a ribbon has the shape of a strand. The hypothesis of
`Kauffman.skeinRelation` (`Canon.Skein.TameBalls`, bu-def-skein-kauffman-relation) has the same
three preimage clauses, among its own, and in place of this predicate the clause `β ∈ pos` for a
parameter set `pos` of charts; with `pos = {β | IsOrientedBallChart I o β}` that clause is this
predicate.
Not claimed: smallness (informal in P–S); topological (non-smooth) balls.
See more: Przytycki–Sikora, On skein algebras and Sl2(C)-character varieties, §2, Definition 2.1.
See more: Przytycki–Sikora, §2, Definition 2.1.
Catalogue: bu-def-skein-oriented-ball-chart. -/
def IsOrientedBallChart [IsManifold I ∞ M] [SecondCountableTopology M]
    [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation I M) (β : C(StandardBall, M)) :
    Prop :=
  T2Space M ∧ ∃ (U : Set (ℝ × ℝ × ℝ)) (T : ℝ × ℝ × ℝ → M),
    IsOpen U ∧ (∀ q : StandardBall, ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) ∈ U) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ T U ∧ InjOn T U ∧
    (∀ p ∈ U, ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] E,
      (e : (ℝ × ℝ × ℝ) →L[ℝ] E) = fderiv ℝ (fun y ↦ extChartAt I (T p) (T y)) p ∧
      Orientation.map (Fin 3) e.toLinearEquiv StandardBall.orientation =
        Orientation.reindex ℝ E (finCongr (Fact.out : Module.finrank ℝ E = 3))
          (o.toFun (T p))) ∧
    ∀ q : StandardBall, β q = T ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ))

end Canon.Skein
