import Canon.Topology.Knot.Clasper.Subtree
import Canon.Topology.Knot.StringLink.Monoid.Core

noncomputable section

open Set unitInterval Manifold LinkPattern.Link
open scoped ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓜 : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {P : LinkPattern 𝓜 M}

namespace LinkPattern.Link

/-- A strand `f : [0,1] → α` is a positively oriented arc of one component of `α`: there is a
continuous strictly increasing `θ` with `f(t) = e^{iθ(t)}` on a circle, `θ` rising by less than
`2π` so that the arc does not close up, or with `f(t) = θ(t)` on an arc of `α`.
See more: habiro-claspers, Remark 5.13.
Catalogue: qt-def-pk-equivalence-oriented-pure-braid-variant-of-pk-equivalence. -/
def IsOrientedArc (f : I → P.Source) : Prop :=
  ∃ θ : I → ℝ, Continuous θ ∧ StrictMono θ ∧
    ((θ 1 < θ 0 + 2 * Real.pi ∧ ∃ c, ∀ t, f t = .inl ⟨c, Circle.exp (θ t)⟩) ∨
      ∃ a, ∀ t, ∃ h : θ t ∈ I, f t = .inr ⟨a, ⟨θ t, h⟩⟩)

/-- `γ` and `γ'` are related by the string link `β` through the embedding `i : Σ × [0,1] → M`:
`i⁻¹(γ) = 1ₙ` and `i⁻¹(γ') = β` as sets (non-oriented), and outside the image of `i` the links
agree as parametrised links: `γ(p) = γ'(p)` at every `p` that `γ` or `γ'` sends off the tube.
⸢As sets (non-oriented)⸣ applies only to the strands inside the tube.
See more: habiro-claspers, Definition 5.11.
Catalogue: qt-def-stanford-s-pk-equivalence-pure-braid-commutator-equivalence. -/
def IsTubeRelated {x : SurfaceMarking 𝓢 S n} (i : C(S × Icc (0 : ℝ) 1, M))
    (β : SurfaceMarking.StringLink x) (γ γ' : P.Link) : Prop :=
  Topology.IsEmbedding i ∧ i ⁻¹' range γ.toFun = range (SurfaceMarking.StringLink.trivial x).toFun ∧
    i ⁻¹' range γ'.toFun = range β.toFun ∧
    ∀ p, (γ.toFun p ∉ range i ∨ γ'.toFun p ∉ range i) → γ.toFun p = γ'.toFun p

/-- The oriented version: moreover `γ` runs positively along each strand `i((1ₙ)ⱼ)` and `γ'`
along each strand `i(βⱼ)`, the strings oriented from `Σ × 0` to `Σ × 1`.
See more: habiro-claspers, Remark 5.13.
Catalogue: qt-def-pk-equivalence-oriented-pure-braid-variant-of-pk-equivalence. -/
def IsOrientedTubeRelated {x : SurfaceMarking 𝓢 S n} (i : C(S × Icc (0 : ℝ) 1, M))
    (β : SurfaceMarking.StringLink x) (γ γ' : P.Link) : Prop :=
  IsTubeRelated i β γ γ' ∧ ∀ j : Fin n,
    (∃ f, IsOrientedArc f ∧ ∀ t, γ.toFun (f t) =
      i ((SurfaceMarking.StringLink.trivial x).toFun (.inr ⟨j, t⟩))) ∧
    ∃ f, IsOrientedArc f ∧ ∀ t, γ'.toFun (f t) = i (β.toFun (.inr ⟨j, t⟩))

end LinkPattern.Link
