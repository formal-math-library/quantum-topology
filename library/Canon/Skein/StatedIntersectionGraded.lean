/-
The graded algebra associated with the filtration of the stated skein algebra of a surface by
intersection numbers with finitely many arcs and loops.
-/
import Canon.Skein.StatedAlgebra
import Canon.Skein.SimpleTangleDiagram
import Canon.Surface.Intersection
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The graded algebra of the stated skein algebra associated with arcs and loops

Let `𝒜` be a finite set of ideal arcs and simple closed curves of a surface `S` with boundary.
A stated tangle that stands vertically over a simple tangle diagram `α` of `S` has a geometric
intersection index `I(a, α)` with each member `a` of `𝒜`, and the classes of those for which
these indices add up to at most `n` span a submodule `F_n` of the stated skein algebra of `S`.
The submodules `F_n` grow with `n`; according to the source they form a filtration of the
algebra that is compatible with its product.  The associated graded algebra is then the direct
sum of `F_0` and of the quotients `F_n / F_{n-1}`, with the product induced by that of the
stated skein algebra (Costantino and Lê).

## Main definitions

* `Skein.statedIntersectionFiltration o R r 𝒜 n`: the submodule `F_n`.
* `Skein.statedIntersectionGraded o R r 𝒜`: the associated graded algebra, an object of the
  category of `R`-algebras together with its homogeneous pieces.
* `Skein.statedIntersectionClass o R r 𝒜 n`: the class in degree `n` of an element of `F_n`.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace DirectSum

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  (F : ℕ → Submodule R A) [SetLike.GradedMonoid F]

/-- The *ideal of lower terms* of the direct sum `⨁ n, F n` of a family of submodules `F n` of
an algebra `A` with `1 ∈ F 0` and `F n * F m ⊆ F (n + m)`, the direct sum being multiplied
through `A` with degrees adding: the elements `z` whose component of degree `0` is zero and
whose component of degree `n + 1` lies in `F n`, for every `n`.  It is a left ideal, and a
two-sided ideal (`DirectSum.lowerTermIdeal.isTwoSided`).  When the `F n` grow with `n`, the
quotient of the direct sum by this ideal is the direct sum of `F 0` and of the quotients
`F (n + 1) / F n`, the graded algebra associated with the filtration `F`. -/
def lowerTermIdeal : Ideal (⨁ n, F n) where
  carrier := {z | (z 0 : A) = 0 ∧ ∀ n, (z (n + 1) : A) ∈ F n}
  add_mem' {z w} hz hw := by
    refine ⟨?_, fun n => ?_⟩
    · simp [hz.1, hw.1]
    · simpa using add_mem (hz.2 n) (hw.2 n)
  zero_mem' := ⟨by simp, fun n => by simp⟩
  smul_mem' c z hz := by
    refine ⟨?_, fun n => ?_⟩
    · rw [smul_eq_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
      simp [hz.1]
    · rw [smul_eq_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]
      refine Submodule.sum_mem _ fun ij hij => ?_
      obtain ⟨i, j⟩ := ij
      rw [Finset.mem_antidiagonal] at hij
      rcases j with _ | j
      · simp [hz.1]
      · have h := SetLike.GradedMonoid.toGradedMul.mul_mem (c i).2 (hz.2 j)
        convert h using 2
        simp only at hij
        omega

/-- The ideal of lower terms is a two-sided ideal. -/
instance lowerTermIdeal.isTwoSided : (lowerTermIdeal F).IsTwoSided where
  mul_mem_of_left {z} c hz := by
    refine ⟨?_, fun n => ?_⟩
    · rw [DirectSum.coe_mul_apply_eq_sum_antidiagonal]
      simp [hz.1]
    · rw [DirectSum.coe_mul_apply_eq_sum_antidiagonal]
      refine Submodule.sum_mem _ fun ij hij => ?_
      obtain ⟨i, j⟩ := ij
      rw [Finset.mem_antidiagonal] at hij
      rcases i with _ | i
      · simp [hz.1]
      · have h := SetLike.GradedMonoid.toGradedMul.mul_mem (hz.2 i) (c j).2
        convert h using 2
        simp only at hij
        omega

end DirectSum

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) (𝒜 : Finset (Set S))

/-- The term `F_n` of the filtration of the stated skein algebra of the oriented surface `S`
associated with a finite set `𝒜` of subsets of `S`, in the source ideal arcs and simple closed
curves: the `R`-submodule spanned by the classes of the stated tangles `T` that stand vertically
over a simple tangle diagram `α` of `S` (`Skein.IsSimpleTangleDiagram`), the projection of the
bands of `T`, for which the sum over the members `a` of `𝒜` of the geometric intersection
indices `I(a, α)` (`Surface.geometricIntersection`) is at most `n`.  Standing vertically means
that over every point of `S` the points of the bands form an interval of the vertical line; the
heights of the ends over a boundary edge may come in any order, and the states are arbitrary. -/
def statedIntersectionFiltration (n : ℕ) : Submodule R (StatedSkein o R r) :=
  Submodule.span R {x | ∃ T : StatedSurfaceTangle I S,
    IsSimpleTangleDiagram I (Prod.fst '' T.1.1) ∧
    (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) ∧
    ∑ a ∈ 𝒜, Surface.geometricIntersection a (Prod.fst '' T.1.1) ≤ n ∧
    x = StatedSkein.mk o R r T}

open Classical in
/-- The term of degree `n` of the filtration from which the graded algebra is formed: the term
`F_n` (`Skein.statedIntersectionFiltration`) when the terms form an algebra filtration, in that
the unit lies in `F_0` and `F_n F_m ⊆ F_{n+m}` for all `n` and `m`, and the whole algebra
otherwise. -/
def statedIntersectionTerm (n : ℕ) : Submodule R (StatedSkein o R r) :=
  if (1 : StatedSkein o R r) ∈ statedIntersectionFiltration o R r 𝒜 0 ∧
      ∀ k m, statedIntersectionFiltration o R r 𝒜 k * statedIntersectionFiltration o R r 𝒜 m ≤
        statedIntersectionFiltration o R r 𝒜 (k + m) then
    statedIntersectionFiltration o R r 𝒜 n
  else ⊤

/-- The terms from which the graded algebra is formed contain the unit in degree `0`, and the
product of elements of the terms of degrees `n` and `m` lies in the term of degree `n + m`. -/
instance statedIntersectionTerm.gradedMonoid :
    SetLike.GradedMonoid (statedIntersectionTerm o R r 𝒜) where
  one_mem := by
    unfold statedIntersectionTerm
    split_ifs with h
    · exact h.1
    · exact Submodule.mem_top
  mul_mem n m x y hx hy := by
    unfold statedIntersectionTerm at hx hy ⊢
    split_ifs with h
    · rw [if_pos h] at hx hy
      exact h.2 n m (Submodule.mul_mem_mul hx hy)
    · exact Submodule.mem_top

/-- The ideal of the direct sum of the terms by which the graded algebra is the quotient
(`DirectSum.lowerTermIdeal`): the elements whose component of degree `0` is zero and whose
component of degree `n + 1` lies in the term of degree `n`, for every `n`. -/
abbrev statedIntersectionLowerTerms : Ideal (⨁ n, statedIntersectionTerm o R r 𝒜 n) :=
  DirectSum.lowerTermIdeal (statedIntersectionTerm o R r 𝒜)

/-- The class in degree `n` of an element of the term of degree `n`, in the quotient of the direct
sum of the terms by the ideal of lower terms: a linear map from the term to the quotient, the
algebra of `Skein.statedIntersectionGraded`. -/
def statedIntersectionClass (n : ℕ) :
    statedIntersectionTerm o R r 𝒜 n →ₗ[R]
      (⨁ n, statedIntersectionTerm o R r 𝒜 n) ⧸ statedIntersectionLowerTerms o R r 𝒜 :=
  (Ideal.Quotient.mkₐ R (statedIntersectionLowerTerms o R r 𝒜)).toLinearMap ∘ₗ
    DirectSum.lof R ℕ (fun n => statedIntersectionTerm o R r 𝒜 n) n

/-- The *graded algebra associated with the filtration* `F_n` of the stated skein algebra of the
oriented surface `S` over `R`, for a finite set `𝒜` of subsets of `S`, in the source ideal arcs
and simple closed curves: an algebra over `R` together with its homogeneous pieces.  When the
terms `F_n` (`Skein.statedIntersectionFiltration`) form an algebra filtration, as the source
states, the algebra is the direct sum over `n` of the `F_n`, with the product that multiplies an
element of `F_n` and an element of `F_m` in the stated skein algebra and places the result in
degree `n + m`, divided by the two-sided ideal of the elements whose component of degree `0`
vanishes and whose component of degree `n + 1` lies in `F_n`; the piece of degree `n` is the
submodule of the classes of the elements of `F_n` placed in degree `n`.  So the piece of degree
`0` is `F_0`, the piece of degree `n ≥ 1` is the quotient `F_n / F_{n-1}`, the algebra is the
direct sum of its pieces, and the class of `x` in `F_n` times the class of `y` in `F_m` is the
class of `x y` in `F_{n+m}`.  Otherwise every `F_n` is replaced by the whole stated skein
algebra in this construction (`Skein.statedIntersectionTerm`).  The algebra is given as an
object of the category of `R`-algebras.

See more: costantino-le-stated-skein p.15
See more: costantino-le-stated-skein p.16
See more: costantino-le-stated-skein p.16
Convention: a pair, the algebra and its pieces `Gr_n`: the direct sum of the `F_n` modulo the elements whose component of degree `n` lies in `F_{n-1}` (is 0 for `n = 0`); if `1 ∈ F_0` or `F_n F_m ⊆ F_{n+m}` fails, which the source excludes, every `F_n` becomes the whole algebra; `R`, `r`, `S`, `𝒜` arbitrary. -/
abbrev statedIntersectionGraded : Σ B : AlgCat R, ℕ → Submodule R B :=
  ⟨AlgCat.of R
      ((⨁ n, statedIntersectionTerm o R r 𝒜 n) ⧸ statedIntersectionLowerTerms o R r 𝒜),
    fun n => LinearMap.range (statedIntersectionClass o R r 𝒜 n)⟩

end Skein
