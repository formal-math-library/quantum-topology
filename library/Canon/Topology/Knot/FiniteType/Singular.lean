import Canon.Topology.Knot.StringLink.LowerCentral
import Canon.Skein.FiniteType.Basic
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
open Set unitInterval LaurentPolynomial
open scoped Manifold ContDiff
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [IsManifold 𝓜 ∞ M] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)]

namespace Clasper
variable {P : LinkPattern 𝓜 M} {o : ManifoldOrientation 𝓜 M} {γ : P.Link} {l : ℕ}

/-- A scheme `S = {S₁, …, S_l}` for `γ`: disjoint tame claspers, with, for each `S' ⊆ S`, the union
clasper `⋃ S'` and a surgery result `γ^{S'}`, where `γ^∅ = γ`. Narrower than Definition 6.5,
whose scheme is any set of `l` disjoint claspers for `γ`: here every `S_i` is asked tame, the
regime in which alone the source prints `γ^{S'}` and `[γ, S]`. `union` and `result` are chosen
data, not determined by the claspers: `union s` is one clasper with the parts of the `S_i`,
`i ∈ s`, and `result s` one link that its surgery yields. Not claimed: that disjoint tame claspers
carry a scheme (`Nonempty (Scheme o γ l)`); that two schemes with the same claspers have results
related by ambient isotopy rel `∂M`; an inhabitant with two claspers or more.
See more: habiro-claspers, Definition 6.5.
Catalogue: qt-def-scheme-for-a-link-and-the-alternating-sum-bracket-notation-s. -/
structure Scheme (o : ManifoldOrientation 𝓜 M) (γ : P.Link) (l : ℕ) where
  /-- The claspers `S_i`. -/
  clasper : Fin l → Clasper γ
  pairwise_disjoint : Pairwise fun i j => Disjoint (clasper i).surface (clasper j).surface
  isTame : ∀ i, (clasper i).IsTame o
  /-- The clasper `⋃_{i ∈ s} S_i`. -/
  union : Finset (Fin l) → Clasper γ
  union_kindSet : ∀ s c, (union s).kindSet c = ⋃ i ∈ s, (clasper i).kindSet c
  union_edgeSet : ∀ s, (union s).edgeSet = ⋃ i ∈ s, (clasper i).edgeSet
  union_outputSet : ∀ s, (union s).outputSet = ⋃ i ∈ s, (clasper i).outputSet
  /-- The result `γ^{S'}` of surgery on `S' = {S_i | i ∈ s}`. -/
  result : Finset (Fin l) → P.Link
  result_empty : result ∅ = γ
  surgeryYields : ∀ s, s.Nonempty → (union s).YieldsBySurgery o (result s)

/-- `[γ, S] = Σ_{S' ⊆ S} (-1)^{l - |S'|} [γ^{S'}]`.
See more: habiro-claspers, Definition 6.5.
Catalogue: qt-def-scheme-for-a-link-and-the-alternating-sum-bracket-notation-s. -/
def Scheme.bracket (S : Scheme o γ l) : P.LinkClass →₀ ℤ :=
  ∑ s : Finset (Fin l), Finsupp.single (S.result s).isotopyClass ((-1) ^ (l - s.card))
end Clasper

namespace LaurentPolynomial
/-- `f ↦ f(e^{ct})`, the ring map `ℤ[A^{±1}] → ℚ⟦t⟧`, `A^m ↦ e^{cmt}`: Mathlib's `eval₂` at the
unit `e^{ct}` (inverse `e^{-ct}`).
Auxiliary: the substitution alone, with a free scale `c`.
See more: chmutov-duzhin-kontsevich-integral, §6.3, unnumbered.
Catalogue: qt-not-modified-coefficients-j-n-of-the-jones-polynomial. -/
def expSubst (c : ℚ) : ℤ[T;T⁻¹] →+* PowerSeries ℚ :=
  eval₂ (Int.castRingHom _)
    ⟨PowerSeries.rescale c (PowerSeries.exp ℚ), PowerSeries.rescale (-c) (PowerSeries.exp ℚ),
      by rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero_apply,
        PowerSeries.constantCoeff_exp, map_one],
      by rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero_apply,
        PowerSeries.constantCoeff_exp, map_one]⟩

end LaurentPolynomial
