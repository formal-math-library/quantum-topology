/-
Signs of framed links that change when a crossing is smoothed.
-/
import Canon.Published2.SpinSign
import Canon.Skein.Module

/-!
# Signs of framed links

Barrett's theorem compares the Kauffman bracket skein modules of an oriented 3-manifold with the
parameters `A` and `-A`: the class of a framed link `L` goes to `s(L)` times the class of `L`. The
sign `s(L)` comes from a spin structure of the manifold; it is the product of the signs
`(-1) ^ Spin(K)` of the components `K` of `L`. The rule respects the skein relations because
isotopic links have the same sign, the sign changes when a crossing is smoothed, and a further
trivial framed knot leaves it unchanged.

## Main definitions

* `Published2.SkeinSign.IsSignFunction`: the functions with these properties.
* `Published2.SkeinSign.IsBarrettSign`: the sign of framed links given by a spin structure.
-/

open scoped Manifold ContDiff
open Skein

namespace Published2.SkeinSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The function `s` with the values `1` and `-1` on the framed links of the oriented 3-manifold `M`
is a **sign function**, like the sign `(-1) ^ ∑ Spin(K)`, over the components `K` of a framed link,
in Barrett's theorem: isotopic framed links have the same sign, the two smoothings of a crossing
have the opposite of the sign of the link with the crossing, a further trivial framed knot does not
change the sign, and the sign of a disjoint union is the product of the signs, so that the sign of a
link is the product of the signs of its components.

By the first three conditions `[L] ↦ s(L) [L]` maps the Kauffman bracket skein module with parameter
`A` to the one with parameter `-A`.

See more: przytycki-sikora p.5 -/
structure IsSignFunction (o : Manifold.Orientation I M) (s : FramedLink I M → ℤˣ) : Prop where
  eq_of_isotopic (L L' : FramedLink I M) : L.IsotopicB L' → s L = s L'
  eq_neg_of_smoothing (L L₀ L₁ : FramedLink I M) :
    IsSkeinTriple o L L₀ L₁ → s L₀ = -s L ∧ s L₁ = -s L
  eq_of_trivialUnion (L L' : FramedLink I M) : IsTrivialUnion o L L' → s L' = s L
  eq_mul_of_union (L L' L'' : FramedLink I M) : Disjoint (L : Set M) (L' : Set M) →
    (L'' : Set M) = (L : Set M) ∪ (L' : Set M) → s L'' = s L * s L'

/-- The function `s` on the framed links of the connected oriented 3-manifold `M` is a **Barrett
sign**: it is the sign `(-1) ^ ∑ Spin(K)`, over the components `K` of a framed link, for some spin
structure of `M`. Whatever bands sweep out the framed link `L`, the value `s L` is the sign of `L`
for this spin structure (`Published2.IsSpinSign`).

See more: przytycki-sikora p.5
See more: bonahon-wong-representations-II p.17 -/
def IsBarrettSign [ConnectedSpace M] (o : Manifold.Orientation I M) (s : FramedLink I M → ℤˣ) :
    Prop :=
  ∃ (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀),
    ∀ (L : FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M),
      IsBandFamily I b → (L : Set M) = bandSet b → IsSpinSign σ b (s L)

end Published2.SkeinSign
