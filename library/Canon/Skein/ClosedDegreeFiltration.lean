/-
The degree filtration of the skein algebra of a closed surface, by total intersection number
with loops that determine the simple diagrams.
-/
import Canon.Skein.CurveClass
import Canon.Surface.Intersection
import Canon.Surface.Multicurve
import Canon.Surface.PantsDecomposition

/-!
# The degree filtration of the skein algebra of a closed surface

On a closed surface `F` of genus `g ≥ 2`, Frohman, Kania-Bartoszynska and Lê fix a pants
decomposition `P_1, …, P_{3g-3}` and `6g - 6` further loops `P_{3g-2}, …, P_{9g-9}`, so that a
simple diagram `α` is determined by its geometric intersection numbers with the `9g - 9` loops.
The total of these numbers is the degree of `α`, and the classes of the simple diagrams of
degree at most `k` span a subspace `F_k` of the skein algebra `K_ζ(F)`.  The subspaces `F_k`
form the degree filtration of the skein algebra.

## Main definitions

* `Skein.DeterminesDiagrams P`: the list `P` of loops begins with a pants decomposition, and the
  intersection numbers with its members determine the simple diagrams.
* `Skein.closedDegreeFiltration o ζ P k`: the subspace `F_k` of the skein algebra at `ζ`, for
  such a list `P`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- A list `P_1, …, P_m` of loops of a surface `F` *determines the simple diagrams* of `F` if its
first members are the distinct loops of a pants decomposition of `F`, and two simple diagrams of
`F` which have the same geometric intersection number with `P_i`, for every `i`, are isotopic. -/
def DeterminesDiagrams {F : Type*} [TopologicalSpace F] {m : ℕ} (P : Fin m → Set F) : Prop :=
  (∀ i, Surface.IsSimpleClosedCurve (P i)) ∧
  (∃ (n : ℕ) (h : n ≤ m), Function.Injective (P ∘ Fin.castLE h) ∧
    Surface.IsPantsDecomposition (Set.range (P ∘ Fin.castLE h))) ∧
  ∀ α β : Set F, Surface.IsMulticurve α → Surface.IsMulticurve β →
    (∀ i, Surface.geometricIntersection α (P i) = Surface.geometricIntersection β (P i)) →
    Surface.IsotopicB α β

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The term `F_k` of the *degree filtration* of the Kauffman bracket skein algebra of a closed
oriented surface `F` at the non-zero complex number `ζ`, for a list `P_1, …, P_m` of loops which
begins with a pants decomposition of `F` and determines the simple diagrams of `F`
(`Skein.DeterminesDiagrams`).  The degree of a simple diagram `α` (`Surface.IsMulticurve`) is the
sum `I(α, P_1) + … + I(α, P_m)` of its geometric intersection numbers with the loops
(`Surface.geometricIntersection`).  The value is the complex linear subspace of the skein algebra
spanned by the classes `Skein.curveClass o ℂ ζ α`, framed vertically, of the simple diagrams `α`
of degree at most `k`.  The empty diagram has degree `0`, so the unit of the skein algebra lies
in every term.

See more: fkl-dimension-trace p.29
See more: fkl-dimension-trace p.29
Convention: `F` is a closed surface of any genus and `P` has any length; the source has genus `g ≥ 2` and `9g - 9` loops. The degree `h(ν(α))` of the source is the sum of the intersection numbers, so its dual graph and Dehn–Thurston coordinates `ν` are not needed. Degrees lie in `ℕ∞`. -/
def closedDegreeFiltration [T2Space F] (o : Manifold.Orientation I F) (ζ : ℂˣ) {m : ℕ}
    (P : {P : Fin m → Set F // DeterminesDiagrams P}) (k : ℕ) :
    Submodule ℂ (SkeinAlgebra o ℂ ζ) :=
  Submodule.span ℂ (curveClass o ℂ ζ ''
    {α | Surface.IsMulticurve α ∧ ∑ i, Surface.geometricIntersection α (P.1 i) ≤ k})

end Skein
