/-
Tests for the pants-degree filtration, its associated graded algebra and the leading term.
-/
import Canon.Skein.PantsLeadingTerm
import Canon.Skein.IntersectionFiltration.Sanity
import Canon.Surface.PantsDecomposition.Sanity
import Canon.Lemmas.Skein.PantsGraded
import Canon.Lemmas.Skein.PantsGradedBasis
import Canon.Lemmas.Skein.PantsGradedClosed
import Canon.Lemmas.Skein.ClosedDegreeFiltration
import Canon.Lemmas.Skein.IntersectionFiltration
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusMeridianFiltration
import Canon.Skein.TorusMulticurve.Sanity
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Surface.GenusTwoMiddleSection
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TorusMeridianPants

/-!
# Tests for `Skein.pantsDegreeFiltration`

The tests read the parts `Skein.pantsDegree`, `Skein.PantsGraded`, `Skein.pantsGradedProj` and
`Skein.pantsLt` of `Skein.pantsDegreeFiltration` against their source; the later sections state
them on the components of `Skein.pantsDegreeFiltration` itself.

* The graded algebra: the product of the classes of `x ∈ F_k` and `y ∈ F_l` is the class of
  `x y` in degree `k + l`; the class in degree `n + 1` of an element of `F_n` is zero; the unit
  is the class of the unit in degree `0`; nothing is divided out in degree `0`.
* The leading term: it is the class in the least degree; `lt(0) = 0`, `lt(1) = 1`, scalars are
  their own leading terms; `lt` is injective on `F_0`; `lt(x) lt(y) = lt(x y)` when the degrees
  add up, and `lt(x) lt(y) = 0` when the degree of `x y` drops.
* Filtrations of the algebra: when the terms `F_n` are the pieces of a filtration of the skein
  algebra (`AlgebraFiltration`: `F_k F_l ⊆ F_{k+l}` and the terms exhaust), the Rees algebra is
  the one of that filtration, with the same ideal of relations, and the graded algebra is the
  direct sum of the images of the terms, the piece of degree `n + 1` being `F_{n+1} / F_n`.
* The source's setting, `F_k F_l ⊆ F_{k+l}` with terms which exhaust the algebra: the leading
  term of a skein other than zero is not zero; two skeins of degree `n + 1` have the same
  leading term exactly when they differ by an element of `F_n`; the graded algebra is spanned
  by the leading terms, and leading terms of different degrees are independent.
* The torus with its meridian alone: the class of the meridian has its leading term in degree
  `0`; when `A + A⁻¹ = 1` and `2 ≠ 0` the class of the longitude has its leading term in degree
  `1`, this leading term is not zero, for instance over the complex numbers at a primitive
  sixth root of unity, adding the unit does not change it, and `lt` is not additive; the
  product of the classes of the meridian and of the longitude in the graded algebra is `A`
  times the class of the curve of slope `(1, 1)` plus `A⁻¹` times the class of the curve of
  slope `(1, -1)`, in degree `1`, and it is the leading term of the product of the two skeins.
* The torus with its meridian in full: `F_n` is the span of the classes of the links labelled
  `(p, q)` with `|q| ≤ n`, so `F_k F_l ⊆ F_{k+l}` and the terms exhaust the algebra; the link
  labelled `(p, q)` has the degree `|q|`, and the leading terms of these links are a basis of `B`.
* Every closed surface with a pants decomposition, of any genus: the terms exhaust the skein
  algebra and `F_k F_l ⊆ F_{k+l}`, so `B` is the direct sum of the quotients `F_n / F_{n-1}` and
  the leading term of a skein other than zero is not zero; the degree of a simple diagram `α` is
  `∑ n_i(α)`, and the leading terms of the simple diagrams are a basis of `B`.
* A surface of the source's kind: on the standard closed surface of genus two with its pants
  decomposition by the three seams, the class of the section by the plane `x = 0` has degree at
  most `2`, and the class of the section by the plane `y = 0` between the holes has degree `2`.
-/

noncomputable section

namespace Skein

namespace PantsLeadingTermSanity

open scoped Manifold ContDiff

open Set Surface Polynomial

open IntersectionFiltrationSanity

/-! ### The graded algebra and the leading term -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) (𝒜 : Finset (Set F))

/-- **The product of the graded algebra**, the source's (4.13): the product of the classes of
`x ∈ F_k` and `y ∈ F_l` is the class of `x y` in degree `k + l`. -/
theorem pantsGradedProj_mul_eq {k l : ℕ} (x : intersectionFiltration o R A 𝒜 k)
    (y : intersectionFiltration o R A 𝒜 l)
    (h : (x : SkeinAlgebra o R A) * y ∈ intersectionFiltration o R A 𝒜 (k + l)) :
    pantsGradedProj o R A 𝒜 k x * pantsGradedProj o R A 𝒜 l y =
      pantsGradedProj o R A 𝒜 (k + l) ⟨(x : SkeinAlgebra o R A) * y, h⟩ :=
  pantsGradedProj_mul o R A 𝒜 x y h

/-- **The pieces are the quotients `F_{n+1} / F_n`**, first half: the class in degree `n + 1`
of an element of `F_n` is zero. -/
theorem pantsGradedProj_succ_eq_zero_of_mem {n : ℕ} {x : SkeinAlgebra o R A}
    (hx : x ∈ intersectionFiltration o R A 𝒜 n) :
    pantsGradedProj o R A 𝒜 (n + 1)
      ⟨x, intersectionFiltration_le_succ o R A 𝒜 n hx⟩ = 0 :=
  pantsGradedProj_succ_of_mem o R A 𝒜 hx _

/-- The unit of the graded algebra is the class of the unit of the skein algebra in degree
`0`. -/
theorem pantsGradedProj_zero_one_eq_one :
    pantsGradedProj o R A 𝒜 0 ⟨1, one_mem_intersectionFiltration o R A 𝒜 0⟩ = 1 :=
  pantsGradedProj_zero_one o R A 𝒜 _

/-- **The piece of degree `0` is `F_0`**: the class map from `F_0` to the graded algebra is
injective. -/
theorem pantsGradedProj_zero_inj : Function.Injective (pantsGradedProj o R A 𝒜 0) :=
  pantsGradedProj_zero_injective o R A 𝒜

/-- **The leading term is the class in the least degree.**  If `n` is the least index with
`x ∈ F_n`, the leading term of `x` is the class of `x` in degree `n`. -/
theorem pantsLt_eq_pantsGradedProj_of_isLeast {x : SkeinAlgebra o R A} {n : ℕ}
    (h : IsLeast {m | x ∈ intersectionFiltration o R A 𝒜 m} n) :
    pantsLt o R A 𝒜 x = pantsGradedProj o R A 𝒜 n ⟨x, h.1⟩ :=
  pantsLt_eq_of_isLeast h

/-- **The piece of degree `0` is `F_0`.**  Two skeins of the term `F_0` with the same leading
term are equal. -/
theorem eq_of_pantsLt_eq_of_mem_zero {x y : SkeinAlgebra o R A}
    (hx : x ∈ intersectionFiltration o R A 𝒜 0) (hy : y ∈ intersectionFiltration o R A 𝒜 0)
    (h : pantsLt o R A 𝒜 x = pantsLt o R A 𝒜 y) : x = y := by
  have hx' : IsLeast {m | x ∈ intersectionFiltration o R A 𝒜 m} 0 :=
    ⟨hx, fun _ _ => Nat.zero_le _⟩
  have hy' : IsLeast {m | y ∈ intersectionFiltration o R A 𝒜 m} 0 :=
    ⟨hy, fun _ _ => Nat.zero_le _⟩
  rw [pantsLt_eq_of_isLeast hx', pantsLt_eq_of_isLeast hy'] at h
  exact congrArg Subtype.val (pantsGradedProj_zero_injective o R A 𝒜 h)

/-- A skein which lies in no term of the filtration has the leading term `0`, the stated
default. -/
theorem pantsLt_eq_zero_of_forall_notMem {x : SkeinAlgebra o R A}
    (h : ∀ n, x ∉ intersectionFiltration o R A 𝒜 n) : pantsLt o R A 𝒜 x = 0 :=
  pantsLt_of_forall_notMem h

/-- `lt(0) = 0`. -/
theorem pantsLt_zero_eq_zero : pantsLt o R A 𝒜 0 = 0 :=
  pantsLt_zero o R A 𝒜

/-- A scalar is its own leading term, in degree `0`. -/
theorem pantsLt_algebraMap (r : R) :
    pantsLt o R A 𝒜 (algebraMap R (SkeinAlgebra o R A) r) =
      algebraMap R (PantsGraded o R A 𝒜) r := by
  have h : IsLeast {m | algebraMap R (SkeinAlgebra o R A) r ∈
      intersectionFiltration o R A 𝒜 m} 0 :=
    ⟨algebraMap_mem_intersectionFiltration o R A 𝒜 0 r, fun _ _ => Nat.zero_le _⟩
  have he : (⟨algebraMap R (SkeinAlgebra o R A) r, h.1⟩ : intersectionFiltration o R A 𝒜 0) =
      r • ⟨1, one_mem_intersectionFiltration o R A 𝒜 0⟩ :=
    Subtype.ext (Algebra.algebraMap_eq_smul_one r)
  rw [pantsLt_eq_of_isLeast h, he, map_smul,
    pantsGradedProj_zero_one o R A 𝒜 (one_mem_intersectionFiltration o R A 𝒜 0),
    Algebra.algebraMap_eq_smul_one]

/-- `lt(1) = 1`. -/
theorem pantsLt_one_eq_one : pantsLt o R A 𝒜 1 = 1 := by
  have h := pantsLt_algebraMap o R A 𝒜 1
  rwa [map_one, map_one] at h

/-- **The source's (4.15), first case.**  If `x`, `y` and `x y` have the degrees `k`, `l` and
`k + l`, then `lt(x) lt(y) = lt(x y)`. -/
theorem pantsLt_mul_of_isLeast {x y : SkeinAlgebra o R A} {k l : ℕ}
    (hx : IsLeast {m | x ∈ intersectionFiltration o R A 𝒜 m} k)
    (hy : IsLeast {m | y ∈ intersectionFiltration o R A 𝒜 m} l)
    (hxy : IsLeast {m | x * y ∈ intersectionFiltration o R A 𝒜 m} (k + l)) :
    pantsLt o R A 𝒜 x * pantsLt o R A 𝒜 y =
      pantsLt o R A 𝒜 (x * y) := by
  rw [pantsLt_eq_of_isLeast hx, pantsLt_eq_of_isLeast hy,
    pantsLt_eq_of_isLeast hxy]
  exact pantsGradedProj_mul o R A 𝒜 ⟨x, hx.1⟩ ⟨y, hy.1⟩ hxy.1

/-- **The source's (4.15), second case.**  If `x` and `y` have the degrees `k` and `l` and
`x y` lies in a term `F_n` with `n < k + l`, then `lt(x) lt(y) = 0`. -/
theorem pantsLt_mul_eq_zero_of_lt {x y : SkeinAlgebra o R A} {k l n : ℕ}
    (hx : IsLeast {m | x ∈ intersectionFiltration o R A 𝒜 m} k)
    (hy : IsLeast {m | y ∈ intersectionFiltration o R A 𝒜 m} l)
    (hxy : x * y ∈ intersectionFiltration o R A 𝒜 n) (hn : n < k + l) :
    pantsLt o R A 𝒜 x * pantsLt o R A 𝒜 y = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, k + l = j + 1 := ⟨k + l - 1, by omega⟩
  have h1 : x * y ∈ intersectionFiltration o R A 𝒜 j :=
    intersectionFiltration_mono o R A 𝒜 (by omega) hxy
  have h2 : x * y ∈ intersectionFiltration o R A 𝒜 (k + l) :=
    intersectionFiltration_mono o R A 𝒜 (by omega) hxy
  rw [pantsLt_eq_of_isLeast hx, pantsLt_eq_of_isLeast hy,
    pantsGradedProj_mul o R A 𝒜 ⟨x, hx.1⟩ ⟨y, hy.1⟩ h2]
  revert h2
  rw [hj]
  intro h2
  exact pantsGradedProj_succ_of_mem o R A 𝒜 h1 h2

end General

/-! ### Filtrations of the algebra -/

section Filtered

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) (𝒜 : Finset (Set F))
  (Fil : AlgebraFiltration R (SkeinAlgebra o R A))
  (h : ∀ n, Fil.piece n = intersectionFiltration o R A 𝒜 n)

include h

/-- **The source's setting gives the Rees algebra.**  When the terms `F_n` are the pieces of a
filtration of the skein algebra, that is, `F_k F_l ⊆ F_{k+l}` and the terms exhaust the
algebra, the subalgebra of `K[X]` generated by `X` and the `x Xⁿ` with `x ∈ F_n` is the Rees
algebra `⊕ F_n Xⁿ` of the filtration: the polynomials whose coefficient of `Xⁿ` lies in `F_n`
for all `n`. -/
theorem pantsRees_eq_rees_of_algebraFiltration : pantsRees o R A 𝒜 = Fil.rees :=
  pantsRees_eq_rees o R A 𝒜 Fil h

/-- **The graded algebra is the associated graded algebra of the filtration**
(`AlgebraFiltration.AssociatedGraded`): an element of the Rees algebra has the class zero in
the one exactly when it has the class zero in the other. -/
theorem mk_eq_zero_iff_reesMk_eq_zero (g : pantsRees o R A 𝒜) :
    PantsGraded.mk o R A 𝒜 g = 0 ↔
      Fil.reesMk ⟨g, pantsRees_eq_rees o R A 𝒜 Fil h ▸ g.2⟩ = 0 := by
  rw [PantsGraded.mk_eq_zero_iff, mem_span_pantsReesX_iff o R A 𝒜 Fil h,
    AlgebraFiltration.reesMk_eq_zero_iff]
  simp only [h]

/-- **The pieces are the quotients `F_{n+1} / F_n`**, second half: for a filtration of the
algebra, the class of `x ∈ F_{n+1}` in degree `n + 1` is zero exactly when `x ∈ F_n`. -/
theorem pantsGradedProj_succ_eq_zero_iff_mem {n : ℕ}
    (x : intersectionFiltration o R A 𝒜 (n + 1)) :
    pantsGradedProj o R A 𝒜 (n + 1) x = 0 ↔
      (x : SkeinAlgebra o R A) ∈ intersectionFiltration o R A 𝒜 n :=
  pantsGradedProj_succ_eq_zero_iff o R A 𝒜 Fil h x

/-- **The graded algebra is the direct sum `⊕ F_n / F_{n-1}`.**  For a filtration of the
algebra, the graded algebra is the direct sum of the images of the terms `F_n`, the `n`-th in
degree `n`: every element is a sum of classes of elements of the terms, and a sum of classes
in distinct degrees vanishes only if every class does.  The image of `F_0` is `F_0`, and the
image of `F_{n+1}` is `F_{n+1} / F_n`. -/
theorem isInternal_range_pantsGradedProj_of_algebraFiltration :
    DirectSum.IsInternal fun n => LinearMap.range (pantsGradedProj o R A 𝒜 n) :=
  isInternal_range_pantsGradedProj o R A 𝒜 Fil h

end Filtered

/-! ### The source's setting: the terms multiply and exhaust the algebra -/

section Multiplicative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) (𝒜 : Finset (Set F))
  (hmul : ∀ (k l : ℕ) (x y : SkeinAlgebra o R A), x ∈ intersectionFiltration o R A 𝒜 k →
    y ∈ intersectionFiltration o R A 𝒜 l → x * y ∈ intersectionFiltration o R A 𝒜 (k + l))
  (hex : ∀ x : SkeinAlgebra o R A, ∃ n, x ∈ intersectionFiltration o R A 𝒜 n)

include hmul hex

/-- **The source's remark after (4.16).**  When `F_k F_l ⊆ F_{k+l}` and the terms exhaust the
skein algebra, the leading term of a skein other than zero is not zero. -/
theorem pantsLt_ne_zero_of_mul_mem {x : SkeinAlgebra o R A} (hx : x ≠ 0) :
    pantsLt o R A 𝒜 x ≠ 0 := by
  obtain ⟨Fil, h⟩ := exists_algebraFiltration_of_mul_mem o R A 𝒜 hmul hex
  exact pantsLt_ne_zero_of_filtration o R A 𝒜 Fil h hx

/-- **The pieces are the quotients `F_{n+1} / F_n`.**  When `F_k F_l ⊆ F_{k+l}` and the terms
exhaust the skein algebra, two skeins of degree `n + 1` have the same leading term exactly
when their difference lies in `F_n`. -/
theorem pantsLt_eq_iff_sub_mem {x y : SkeinAlgebra o R A} {n : ℕ}
    (hx : IsLeast {m | x ∈ intersectionFiltration o R A 𝒜 m} (n + 1))
    (hy : IsLeast {m | y ∈ intersectionFiltration o R A 𝒜 m} (n + 1)) :
    pantsLt o R A 𝒜 x = pantsLt o R A 𝒜 y ↔
      x - y ∈ intersectionFiltration o R A 𝒜 n := by
  obtain ⟨Fil, h⟩ := exists_algebraFiltration_of_mul_mem o R A 𝒜 hmul hex
  rw [pantsLt_eq_of_isLeast hx, pantsLt_eq_of_isLeast hy, ← sub_eq_zero,
    ← map_sub, pantsGradedProj_succ_eq_zero_iff o R A 𝒜 Fil h]
  rfl

/-- **The graded algebra is spanned by the leading terms.**  When `F_k F_l ⊆ F_{k+l}` and the
terms exhaust the skein algebra, every element of the graded algebra is a finite sum of leading
terms of skeins of pairwise different degrees. -/
theorem exists_eq_sum_pantsLt (b : PantsGraded o R A 𝒜) :
    ∃ (s : Finset ℕ) (x : ℕ → SkeinAlgebra o R A),
      (∀ n ∈ s, IsLeast {m | x n ∈ intersectionFiltration o R A 𝒜 m} n) ∧
        b = ∑ n ∈ s, pantsLt o R A 𝒜 (x n) := by
  classical
  obtain ⟨Fil, h⟩ := exists_algebraFiltration_of_mul_mem o R A 𝒜 hmul hex
  obtain ⟨N, x, rfl⟩ := exists_eq_sum_pantsGradedProj o R A 𝒜 Fil h b
  have hleast : ∀ n, pantsGradedProj o R A 𝒜 n (x n) ≠ 0 →
      IsLeast {m | (x n : SkeinAlgebra o R A) ∈ intersectionFiltration o R A 𝒜 m} n := by
    intro n hn
    refine ⟨(x n).2, fun m hm => ?_⟩
    by_contra hlt
    rcases n with _ | k
    · exact hlt (Nat.zero_le m)
    · exact hn (pantsGradedProj_succ_of_mem o R A 𝒜
        (intersectionFiltration_mono o R A 𝒜 (by omega) hm) (x (k + 1)).2)
  refine ⟨(Finset.range N).filter fun n => pantsGradedProj o R A 𝒜 n (x n) ≠ 0,
    fun n => (x n : SkeinAlgebra o R A), fun n hn => hleast n (Finset.mem_filter.1 hn).2, ?_⟩
  have e : ∑ n ∈ (Finset.range N).filter (fun n => pantsGradedProj o R A 𝒜 n (x n) ≠ 0),
      pantsLt o R A 𝒜 (x n : SkeinAlgebra o R A) =
      ∑ n ∈ (Finset.range N).filter (fun n => pantsGradedProj o R A 𝒜 n (x n) ≠ 0),
        pantsGradedProj o R A 𝒜 n (x n) :=
    Finset.sum_congr rfl fun n hn =>
      pantsLt_eq_of_isLeast (hleast n (Finset.mem_filter.1 hn).2)
  rw [e, Finset.sum_filter_of_ne fun n _ hn => hn]

/-- **The sum of the pieces is direct.**  When `F_k F_l ⊆ F_{k+l}` and the terms exhaust the
skein algebra, a sum of leading terms of skeins of pairwise different degrees vanishes only
if all these skeins are zero. -/
theorem eq_zero_of_sum_pantsLt_eq_zero (s : Finset ℕ) (x : ℕ → SkeinAlgebra o R A)
    (hx : ∀ n ∈ s, IsLeast {m | x n ∈ intersectionFiltration o R A 𝒜 m} n)
    (h0 : ∑ n ∈ s, pantsLt o R A 𝒜 (x n) = 0) : ∀ n ∈ s, x n = 0 := by
  classical
  obtain ⟨Fil, h⟩ := exists_algebraFiltration_of_mul_mem o R A 𝒜 hmul hex
  have e : ∀ n ∈ s, pantsLt o R A 𝒜 (x n) =
      pantsGradedProj o R A 𝒜 n
        (if hn : n ∈ s then ⟨x n, (hx n hn).1⟩ else 0) := by
    intro n hn
    rw [pantsLt_eq_of_isLeast (hx n hn), dif_pos hn]
  rw [Finset.sum_congr rfl e, sum_pantsGradedProj_eq_zero_iff o R A 𝒜 Fil h] at h0
  intro n hn
  by_contra hne
  exact pantsLt_ne_zero_of_filtration o R A 𝒜 Fil h hne ((e n hn).trans (h0 n hn))

end Multiplicative

/-! ### The torus -/

section Torus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The curve of slope `(1, 0)` of the torus is the meridian `Circle × {1}`. -/
theorem torusCurve_one_zero : torusCurve 1 0 = {x : Circle × Circle | x.2 = 1} :=
  Torus.range_slopeMap_one_zero

/-- The curve of slope `(0, 1)` of the torus is the longitude `{1} × Circle`. -/
theorem torusCurve_zero_one : torusCurve 0 1 = {x : Circle × Circle | x.1 = 1} := by
  rw [TorusEven.setOf_fst_eq_one]
  unfold torusCurve
  simp

/-- On the torus, for the meridian `Circle × {1}` alone, the class of the meridian has degree
`0`: its leading term is its class in degree `0`. -/
theorem pantsLt_torus_meridian :
    pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1}) =
      pantsGradedProj Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 0
        ⟨_, curveClass_torus_meridian_mem_zero R A⟩ :=
  pantsLt_eq_of_isLeast
    ⟨curveClass_torus_meridian_mem_zero R A, fun _ _ => Nat.zero_le _⟩

/-- The class of the longitude has degree `1` for the meridian, when `A + A⁻¹ = 1` and `2 ≠ 0`
in the ring of coefficients. -/
theorem isLeast_torus_longitude (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    IsLeast {m | curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} m} 1 := by
  refine ⟨curveClass_torus_longitude_mem_one R A, fun m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact absurd hm (curveClass_torus_longitude_notMem_zero R A hA h2)
  · exact hpos

/-- **A leading term of degree `1`.**  On the torus, for the meridian alone, the leading term
of the class of the longitude, which crosses the meridian once, is its class in degree `1`,
when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients. -/
theorem pantsLt_torus_longitude (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) :
    pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) =
      pantsGradedProj Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 1
        ⟨_, curveClass_torus_longitude_mem_one R A⟩ :=
  pantsLt_eq_of_isLeast (isLeast_torus_longitude R A hA h2)

/-- The two sign characters of the skein algebra of the torus agree on the term `F_0` for the
meridian. -/
theorem sqrtSignChar_eq_of_mem_zero (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    {y : SkeinAlgebra Surface.torusOrientation R A}
    (hy : y ∈ intersectionFiltration Surface.torusOrientation R A
      {{x : Circle × Circle | x.2 = 1}} 0) :
    SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
        (fun p : Circle × Circle => ((p.2 : Circle) : ℂ)) TorusEven.continuous_snd_coe
        (fun p => Circle.coe_ne_zero p.2) hA y =
      SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
        (fun _ : Circle × Circle => (1 : ℂ)) continuous_const (fun _ => one_ne_zero) hA y := by
  refine TorusEven.sqrtSignChar_eq_of_mem_span_even A hA
    (Submodule.span_mono (image_mono ?_) hy)
  rintro α ⟨hα, hn⟩
  rw [Finset.sum_singleton] at hn
  exact ⟨hα, 0, Even.zero, le_antisymm hn zero_le⟩

/-- **The graded algebra is not zero in degree `1`.**  On the torus, for the meridian alone,
the leading term of the class of the longitude is not zero, when `A + A⁻¹ = 1` and `2 ≠ 0` in
the ring of coefficients: two characters of the skein algebra agree on `F_0` and differ on the
longitude. -/
theorem pantsLt_torus_longitude_ne_zero (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) :
    pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
      (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) ≠ 0 := by
  rw [pantsLt_torus_longitude R A hA h2]
  exact pantsGradedProj_one_ne_zero_of_algHom Surface.torusOrientation R A _ _ _
    (fun y hy => sqrtSignChar_eq_of_mem_zero R A hA hy) _
    (TorusEven.sqrtSignChar_longitude_ne A hA h2)

/-- **In the source's setting**, over the complex numbers at the primitive sixth root of unity
`1/2 + (√3/2) i`, the leading term of the class of the longitude of the torus, for the
meridian alone, is not zero. -/
theorem pantsLt_torus_longitude_complex_ne_zero :
    pantsLt Surface.torusOrientation ℂ SixthRoot.unit
      {{x : Circle × Circle | x.2 = 1}}
      (curveClass Surface.torusOrientation ℂ SixthRoot.unit
        {x : Circle × Circle | x.1 = 1}) ≠ 0 :=
  pantsLt_torus_longitude_ne_zero ℂ SixthRoot.unit SixthRoot.unit_add_inv two_ne_zero

/-- The class of the curve of slope `(1, 1)` of the torus lies in the term `F_1` for the
meridian: the curve crosses the meridian once. -/
theorem curveClass_torusCurve_one_one_mem :
    curveClass Surface.torusOrientation R A (torusCurve 1 1) ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 1 := by
  have h := curveClass_torusCurve_mem R A (p := 1) (q := 1) isCoprime_one_left
  rwa [Int.natAbs_one] at h

/-- The class of the curve of slope `(1, -1)` of the torus lies in the term `F_1` for the
meridian: the curve crosses the meridian once. -/
theorem curveClass_torusCurve_one_neg_one_mem :
    curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 1 := by
  have h := curveClass_torusCurve_mem R A (p := 1) (q := -1) isCoprime_one_left
  rwa [Int.natAbs_neg, Int.natAbs_one] at h

/-- In the skein algebra of the torus the product of the classes of the meridian and of the
longitude is `A` times the class of the curve of slope `(1, 1)` plus `A⁻¹` times the class of
the curve of slope `(1, -1)`: the skein relation at the one crossing. -/
theorem curveClass_torus_meridian_mul_longitude :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1} *
        curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} =
      (A : R) • curveClass Surface.torusOrientation R A (torusCurve 1 1) +
        ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) := by
  have h := curveClass_torusCurve_mul_of_det_eq_one R A (p := 1) (q := 0) (r := 0) (s := 1)
    (by norm_num)
  rw [torusCurve_one_zero, torusCurve_zero_one] at h
  rw [h]
  norm_num

/-- The product of the classes of the meridian and of the longitude lies in the term `F_1`
for the meridian. -/
theorem curveClass_torus_meridian_mul_longitude_mem_one :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1} *
        curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 1 := by
  rw [curveClass_torus_meridian_mul_longitude]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (curveClass_torusCurve_one_one_mem R A))
    (Submodule.smul_mem _ _ (curveClass_torusCurve_one_neg_one_mem R A))

/-- **A product in the graded algebra.**  On the torus, for the meridian alone, the product of
the class of the meridian in degree `0` and of the class of the longitude in degree `1` is
`A` times the class of the curve of slope `(1, 1)` plus `A⁻¹` times the class of the curve of
slope `(1, -1)`, in degree `1`: the product of the skein algebra, resolved by the skein
relation at the one crossing. -/
theorem pantsGradedProj_torus_meridian_mul_longitude :
    pantsGradedProj Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 0
        ⟨curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1},
          curveClass_torus_meridian_mem_zero R A⟩ *
      pantsGradedProj Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 1
        ⟨curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1},
          curveClass_torus_longitude_mem_one R A⟩ =
      (A : R) • pantsGradedProj Surface.torusOrientation R A
          {{x : Circle × Circle | x.2 = 1}} 1
          ⟨curveClass Surface.torusOrientation R A (torusCurve 1 1),
            curveClass_torusCurve_one_one_mem R A⟩ +
        ((A⁻¹ : Rˣ) : R) • pantsGradedProj Surface.torusOrientation R A
          {{x : Circle × Circle | x.2 = 1}} 1
          ⟨curveClass Surface.torusOrientation R A (torusCurve 1 (-1)),
            curveClass_torusCurve_one_neg_one_mem R A⟩ := by
  have hmem : curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1} *
      curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} (0 + 1) :=
    curveClass_torus_meridian_mul_longitude_mem_one R A
  have hmul := pantsGradedProj_mul Surface.torusOrientation R A
    {{x : Circle × Circle | x.2 = 1}}
    (⟨curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1},
      curveClass_torus_meridian_mem_zero R A⟩ :
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 0)
    (⟨curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1},
      curveClass_torus_longitude_mem_one R A⟩ :
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 1) hmem
  rw [hmul, ← map_smul, ← map_smul, ← map_add]
  exact congrArg (pantsGradedProj Surface.torusOrientation R A
    {{x : Circle × Circle | x.2 = 1}} 1)
    (Subtype.ext (curveClass_torus_meridian_mul_longitude R A))

/-- The product of the classes of the meridian and of the longitude does not lie in the term
`F_0` for the meridian, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients: the two
sign characters agree on `F_0` and differ on this product. -/
theorem curveClass_torus_meridian_mul_longitude_notMem_zero
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1} *
        curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} ∉
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 0 := by
  intro hmem
  have h := sqrtSignChar_eq_of_mem_zero R A hA hmem
  have h1 : SkeinAlgebra.sqrtSignChar Surface.torusOrientation R A
      (fun _ : Circle × Circle => (1 : ℂ)) continuous_const (fun _ => one_ne_zero) hA
      (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1}) = 1 := by
    rw [curveClass_of_boundaryless, SkeinAlgebra.sqrtSignChar_mk, FramedLink.sqrtSign_one]
    simp
  rw [map_mul, map_mul,
    sqrtSignChar_eq_of_mem_zero R A hA (curveClass_torus_meridian_mem_zero R A), h1, one_mul,
    one_mul] at h
  exact TorusEven.sqrtSignChar_longitude_ne A hA h2 h

/-- **The source's (4.15) on the torus.**  For the meridian alone, when `A + A⁻¹ = 1` and
`2 ≠ 0` in the ring of coefficients, the product of the leading terms of the classes of the
meridian and of the longitude is the leading term of the product of the two skeins: the
degrees `0` and `1` add up to the degree `1` of the product. -/
theorem pantsLt_torus_meridian_mul_longitude
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1}) *
      pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) =
      pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.2 = 1} *
          curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) := by
  refine pantsLt_mul_of_isLeast Surface.torusOrientation R A _
    (k := 0) (l := 1) ⟨curveClass_torus_meridian_mem_zero R A, fun _ _ => Nat.zero_le _⟩
    (isLeast_torus_longitude R A hA h2)
    ⟨curveClass_torus_meridian_mul_longitude_mem_one R A, fun m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact absurd hm (curveClass_torus_meridian_mul_longitude_notMem_zero R A hA h2)
  · exact hpos

/-- The sum of the class of the longitude and of the unit has degree `1` for the meridian,
when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients. -/
theorem isLeast_torus_longitude_add_one (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) :
    IsLeast {m | curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} + 1 ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} m} 1 := by
  have h1 : (1 : SkeinAlgebra Surface.torusOrientation R A) ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 0 :=
    one_mem_intersectionFiltration _ R A _ 0
  refine ⟨Submodule.add_mem _ (curveClass_torus_longitude_mem_one R A)
    (intersectionFiltration_le_succ _ R A _ 0 h1), fun m hm => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have h3 := Submodule.sub_mem _ hm h1
    rw [add_sub_cancel_right] at h3
    exact absurd h3 (curveClass_torus_longitude_notMem_zero R A hA h2)
  · exact hpos

/-- **Terms of lower degree do not change the leading term.**  On the torus, for the meridian
alone, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, the sum of the class of the
longitude, of degree `1`, and of the unit, of degree `0`, has the leading term of the class of
the longitude: the unit has the class zero in degree `1`. -/
theorem pantsLt_torus_longitude_add_one
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} + 1) =
      pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) := by
  have hl := isLeast_torus_longitude R A hA h2
  have hsum := isLeast_torus_longitude_add_one R A hA h2
  have h1 : (1 : SkeinAlgebra Surface.torusOrientation R A) ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 0 :=
    one_mem_intersectionFiltration _ R A _ 0
  have h1' : (1 : SkeinAlgebra Surface.torusOrientation R A) ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} (0 + 1) :=
    intersectionFiltration_le_succ _ R A _ 0 h1
  have e : (⟨curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} + 1,
      hsum.1⟩ : intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 1) = ⟨_, hl.1⟩ + ⟨1, h1'⟩ := Subtype.ext rfl
  rw [pantsLt_eq_of_isLeast hsum, pantsLt_eq_of_isLeast hl, e, map_add,
    pantsGradedProj_succ_of_mem Surface.torusOrientation R A _ h1 h1', add_zero]

/-- **The leading term is not additive.**  On the torus, for the meridian alone, when
`A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients, the leading term of the sum of the
class of the longitude and of the unit is not the sum of their leading terms. -/
theorem pantsLt_torus_longitude_add_one_ne
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1} + 1) ≠
      pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          (curveClass Surface.torusOrientation R A {x : Circle × Circle | x.1 = 1}) +
        pantsLt Surface.torusOrientation R A {{x : Circle × Circle | x.2 = 1}} 1 := by
  have h1 : (1 : SkeinAlgebra Surface.torusOrientation R A) ∈
      intersectionFiltration Surface.torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} 0 :=
    one_mem_intersectionFiltration _ R A _ 0
  rw [pantsLt_torus_longitude_add_one R A hA h2, pantsLt_one_eq_one]
  intro h
  rw [left_eq_add, ← pantsGradedProj_zero_one Surface.torusOrientation R A _ h1] at h
  have h0 := congrArg Subtype.val (pantsGradedProj_zero_injective Surface.torusOrientation R A
    {{x : Circle × Circle | x.2 = 1}} (h.trans (map_zero _).symm))
  have : Nontrivial R := nontrivial_of_ne 2 0 h2
  exact TorusEven.skeinAlgebra_one_ne_zero A hA h0

end Torus

/-! ### Genus two -/

section GenusTwo

open Surface.GenusTwo

open Classical in
/-- **A surface of the source's kind.**  On the standard closed surface of genus two the outer
seam and the boundary circles of the two holes form a pants decomposition.  For these three
curves the section of the surface by the plane `x = 0`, a simple diagram which misses the two
hole circles and meets the outer seam in two points, has degree at most `2`: its leading term
is its class in a degree `n ≤ 2`, for every `ζ`. -/
theorem pantsLt_genusTwo_sepLoop (ζ : ℂˣ) :
    IsPantsDecomposition (({range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} :
      Finset (Set (standard 2))) : Set (Set (standard 2))) ∧
    ∃ n ≤ 2, ∃ h : curveClass (standardOrientation 2) ℂ ζ (range sepLoop) ∈
        intersectionFiltration (standardOrientation 2) ℂ ζ
          {range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} n,
      pantsLt (standardOrientation 2) ℂ ζ
          {range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)}
          (curveClass (standardOrientation 2) ℂ ζ (range sepLoop)) =
        pantsGradedProj (standardOrientation 2) ℂ ζ
          {range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} n ⟨_, h⟩ := by
  constructor
  · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    exact PantsDecompositionSanity.isPantsDecomposition_genusTwo_seams
  · have hmem : curveClass (standardOrientation 2) ℂ ζ (range sepLoop) ∈
        intersectionFiltration (standardOrientation 2) ℂ ζ
          {range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} 2 := by
      refine curveClass_mem_intersectionFiltration _ ℂ ζ isMulticurve_range_sepLoop ?_
      have h1 : range outerLoop ∉ ({range (holeLoop 2 0), range (holeLoop 2 1)} :
          Finset (Set (standard 2))) := by
        rw [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact (disjoint_range_outerLoop_holeLoop 0).ne (range_nonempty _).ne_empty h
        · exact (disjoint_range_outerLoop_holeLoop 1).ne (range_nonempty _).ne_empty h
      have h2 : range (holeLoop 2 0) ∉ ({range (holeLoop 2 1)} :
          Finset (Set (standard 2))) := by
        rw [Finset.mem_singleton]
        exact PantsDecompositionSanity.range_holeLoop_zero_ne_one
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
        geometricIntersection_range_sepLoop_range_holeLoop,
        geometricIntersection_range_sepLoop_range_holeLoop, add_zero, add_zero]
      exact geometricIntersection_range_sepLoop_range_outerLoop_le
    have hex : ∃ n, curveClass (standardOrientation 2) ℂ ζ (range sepLoop) ∈
        intersectionFiltration (standardOrientation 2) ℂ ζ
          {range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} n := ⟨2, hmem⟩
    exact ⟨Nat.find hex, Nat.find_min' hex hmem, Nat.find_spec hex,
      pantsLt_eq_of_isLeast
        ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩⟩

end GenusTwo

/-! ### The filtration with its degree, its graded algebra and the leading term

The tests above, read on the components of `Skein.pantsDegreeFiltration`: `.1` the terms `F_n`,
`.2.1` the degree `gr`, `.2.2.1` the algebra `B`, `.2.2.2.1` the classes and `.2.2.2.2` the
leading term `lt`. -/

section Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) (𝒜 : Finset (Set F))
  (hP : IsPantsDecomposition (𝒜 : Set (Set F)))

/-- **The degree is the least index.**  If `n` is the least index with `x ∈ F_n`, then
`gr(x) = n`. -/
theorem degree_eq_of_isLeast {x : SkeinAlgebra o R A} {n : ℕ}
    (h : IsLeast {m | x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m} n) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.1 x = n :=
  pantsDegree_eq_of_isLeast h

/-- **The terms are the skeins of bounded degree.**  A skein which lies in some term lies in
`F_n` exactly when `gr(x) ≤ n`. -/
theorem mem_term_iff_degree_le {x : SkeinAlgebra o R A}
    (hx : ∃ m, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m) (n : ℕ) :
    x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n ↔ (pantsDegreeFiltration o R A 𝒜 hP).2.1 x ≤ n :=
  mem_intersectionFiltration_iff_pantsDegree_le hx n

/-- The zero skein has the degree `0`. -/
theorem degree_zero_eq_zero : (pantsDegreeFiltration o R A 𝒜 hP).2.1 0 = 0 :=
  pantsDegree_eq_of_isLeast
    ⟨Submodule.zero_mem (intersectionFiltration o R A 𝒜 0), fun _ _ => Nat.zero_le _⟩

/-- A skein which lies in no term of the filtration has the degree `0` and the leading term
`0`, the stated defaults. -/
theorem degree_and_leadingTerm_eq_zero_of_forall_notMem {x : SkeinAlgebra o R A}
    (h : ∀ n, x ∉ (pantsDegreeFiltration o R A 𝒜 hP).1 n) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.1 x = 0 ∧
        (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 x = 0 :=
  ⟨pantsDegree_of_forall_notMem h, pantsLt_of_forall_notMem h⟩

/-- **The source's (4.14).**  The leading term of a skein which lies in some term is its class
in its degree. -/
theorem leadingTerm_eq_cls_degree {x : SkeinAlgebra o R A}
    (hx : ∃ m, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m) :
    ∃ h : x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 ((pantsDegreeFiltration o R A 𝒜 hP).2.1 x),
      (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 x =
        (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1
        ((pantsDegreeFiltration o R A 𝒜 hP).2.1 x) ⟨x, h⟩ :=
  ⟨(isLeast_pantsDegree hx).1, pantsLt_eq_pantsGradedProj_pantsDegree hx⟩

/-- **The product of the graded algebra**, the source's (4.13): the product of the classes of
`x ∈ F_k` and `y ∈ F_l` is the class of `x y` in degree `k + l`. -/
theorem cls_mul_eq {k l : ℕ} (x : (pantsDegreeFiltration o R A 𝒜 hP).1 k)
    (y : (pantsDegreeFiltration o R A 𝒜 hP).1 l)
    (h : (x : SkeinAlgebra o R A) * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 (k + l)) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 k x *
        (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 l y =
      (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 (k + l) ⟨(x : SkeinAlgebra o R A) * y, h⟩ :=
  pantsGradedProj_mul o R A 𝒜 x y h

/-- **The pieces are the quotients `F_{n+1} / F_n`**, first half: the class in degree `n + 1`
of an element of `F_n` is zero. -/
theorem cls_succ_eq_zero_of_mem {n : ℕ} {x : SkeinAlgebra o R A}
    (hx : x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n)
    (h : x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 (n + 1)) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 (n + 1) ⟨x, h⟩ = 0 :=
  pantsGradedProj_succ_of_mem o R A 𝒜 hx h

/-- The unit of the graded algebra is the class of the unit of the skein algebra in degree
`0`. -/
theorem cls_zero_one_eq_one (h : (1 : SkeinAlgebra o R A) ∈
    (pantsDegreeFiltration o R A 𝒜 hP).1 0) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 0 ⟨1, h⟩ = 1 :=
  pantsGradedProj_zero_one o R A 𝒜 h

/-- **The piece of degree `0` is `F_0`**: the class map from `F_0` to the graded algebra is
injective. -/
theorem cls_zero_injective : Function.Injective ((pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 0) :=
  pantsGradedProj_zero_injective o R A 𝒜

/-- `lt(0) = 0`. -/
theorem leadingTerm_zero_eq_zero : (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 0 = 0 :=
  pantsLt_zero o R A 𝒜

/-- A scalar is its own leading term. -/
theorem leadingTerm_algebraMap (r : R) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 (algebraMap R (SkeinAlgebra o R A) r) =
      algebraMap R (pantsDegreeFiltration o R A 𝒜 hP).2.2.1 r :=
  pantsLt_algebraMap o R A 𝒜 r

/-- `lt(1) = 1`. -/
theorem leadingTerm_one_eq_one : (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 1 = 1 :=
  pantsLt_one_eq_one o R A 𝒜

/-- **The source's (4.15), first case.**  If `gr(x y) = gr(x) + gr(y)`, then
`lt(x) lt(y) = lt(x y)`. -/
theorem leadingTerm_mul_of_degree_eq {x y : SkeinAlgebra o R A}
    (hx : ∃ m, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m)
    (hy : ∃ m, y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m)
    (hxy : ∃ m, x * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m)
    (h : (pantsDegreeFiltration o R A 𝒜 hP).2.1 (x * y) =
      (pantsDegreeFiltration o R A 𝒜 hP).2.1 x + (pantsDegreeFiltration o R A 𝒜 hP).2.1 y) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 x * (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 y =
      (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 (x * y) := by
  have hxy' := isLeast_pantsDegree hxy
  rw [show pantsDegree o R A 𝒜 (x * y) = pantsDegree o R A 𝒜 x + pantsDegree o R A 𝒜 y from h]
    at hxy'
  exact pantsLt_mul_of_isLeast o R A 𝒜 (isLeast_pantsDegree hx) (isLeast_pantsDegree hy) hxy'

/-- **The source's (4.15), second case.**  If `gr(x y) < gr(x) + gr(y)`, then
`lt(x) lt(y) = 0`. -/
theorem leadingTerm_mul_eq_zero_of_degree_lt {x y : SkeinAlgebra o R A}
    (hx : ∃ m, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m)
    (hy : ∃ m, y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m)
    (hxy : ∃ m, x * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 m)
    (h : (pantsDegreeFiltration o R A 𝒜 hP).2.1 (x * y) <
      (pantsDegreeFiltration o R A 𝒜 hP).2.1 x + (pantsDegreeFiltration o R A 𝒜 hP).2.1 y) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 x *
        (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 y = 0 :=
  pantsLt_mul_eq_zero_of_lt o R A 𝒜 (isLeast_pantsDegree hx) (isLeast_pantsDegree hy)
    (isLeast_pantsDegree hxy).1 h

/-- **The pieces are the quotients `F_{n+1} / F_n`**, second half: when the terms are the
pieces of a filtration of the algebra, the class of `x ∈ F_{n+1}` in degree `n + 1` is zero
exactly when `x ∈ F_n`. -/
theorem cls_succ_eq_zero_iff_mem (Fil : AlgebraFiltration R (SkeinAlgebra o R A))
    (h : ∀ n, Fil.piece n = (pantsDegreeFiltration o R A 𝒜 hP).1 n) {n : ℕ}
    (x : (pantsDegreeFiltration o R A 𝒜 hP).1 (n + 1)) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 (n + 1) x = 0 ↔
      (x : SkeinAlgebra o R A) ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n :=
  pantsGradedProj_succ_eq_zero_iff o R A 𝒜 Fil h x

/-- **The graded algebra is the direct sum `⊕ F_n / F_{n-1}`.**  When the terms are the pieces
of a filtration of the algebra, the graded algebra is the direct sum of the images of the
terms `F_n`, the `n`-th in degree `n`. -/
theorem isInternal_range_cls (Fil : AlgebraFiltration R (SkeinAlgebra o R A))
    (h : ∀ n, Fil.piece n = (pantsDegreeFiltration o R A 𝒜 hP).1 n) :
    DirectSum.IsInternal fun n => LinearMap.range ((pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 n) :=
  isInternal_range_pantsGradedProj o R A 𝒜 Fil h

/-- **The degree of a product**: when `F_k F_l ⊆ F_{k+l}` and the terms exhaust the skein
algebra, `gr(x y) ≤ gr(x) + gr(y)`. -/
theorem degree_mul_le
    (hmul : ∀ (k l : ℕ) (x y : SkeinAlgebra o R A), x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 k →
      y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 l → x * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1
          (k + l))
    (hex : ∀ x : SkeinAlgebra o R A, ∃ n, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n)
    (x y : SkeinAlgebra o R A) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.1 (x * y) ≤
      (pantsDegreeFiltration o R A 𝒜 hP).2.1 x + (pantsDegreeFiltration o R A 𝒜 hP).2.1 y :=
  (mem_intersectionFiltration_iff_pantsDegree_le (hex (x * y)) _).1
    (hmul _ _ x y (isLeast_pantsDegree (hex x)).1 (isLeast_pantsDegree (hex y)).1)

/-- **The source's remark after (4.16).**  When `F_k F_l ⊆ F_{k+l}` and the terms exhaust the
skein algebra, the leading term of a skein other than zero is not zero. -/
theorem leadingTerm_ne_zero
    (hmul : ∀ (k l : ℕ) (x y : SkeinAlgebra o R A), x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 k →
      y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 l → x * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1
          (k + l))
    (hex : ∀ x : SkeinAlgebra o R A, ∃ n, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n)
    {x : SkeinAlgebra o R A} (hx : x ≠ 0) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 x ≠ 0 :=
  pantsLt_ne_zero_of_mul_mem o R A 𝒜 hmul hex hx

/-- **The pieces are the quotients `F_{n+1} / F_n`.**  When `F_k F_l ⊆ F_{k+l}` and the terms
exhaust the skein algebra, two skeins of degree `n + 1` have the same leading term exactly
when their difference lies in `F_n`. -/
theorem leadingTerm_eq_iff_sub_mem
    (hmul : ∀ (k l : ℕ) (x y : SkeinAlgebra o R A), x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 k →
      y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 l → x * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1
          (k + l))
    (hex : ∀ x : SkeinAlgebra o R A, ∃ n, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n)
    {x y : SkeinAlgebra o R A} {n : ℕ}
    (hx : (pantsDegreeFiltration o R A 𝒜 hP).2.1 x = n + 1)
    (hy : (pantsDegreeFiltration o R A 𝒜 hP).2.1 y = n + 1) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 x = (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 y ↔
      x - y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n := by
  have hx' := isLeast_pantsDegree (hex x)
  have hy' := isLeast_pantsDegree (hex y)
  rw [show pantsDegree o R A 𝒜 x = n + 1 from hx] at hx'
  rw [show pantsDegree o R A 𝒜 y = n + 1 from hy] at hy'
  exact pantsLt_eq_iff_sub_mem o R A 𝒜 hmul hex hx' hy'

/-- **The graded algebra is spanned by the leading terms.**  When `F_k F_l ⊆ F_{k+l}` and the
terms exhaust the skein algebra, every element of the graded algebra is a finite sum of leading
terms of skeins of pairwise different degrees. -/
theorem exists_eq_sum_leadingTerm
    (hmul : ∀ (k l : ℕ) (x y : SkeinAlgebra o R A), x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 k →
      y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 l → x * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1
          (k + l))
    (hex : ∀ x : SkeinAlgebra o R A, ∃ n, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n)
    (b : (pantsDegreeFiltration o R A 𝒜 hP).2.2.1) :
    ∃ (s : Finset ℕ) (x : ℕ → SkeinAlgebra o R A),
      (∀ n ∈ s, (pantsDegreeFiltration o R A 𝒜 hP).2.1 (x n) = n) ∧
        b = ∑ n ∈ s, (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 (x n) := by
  obtain ⟨s, x, hx, hb⟩ := exists_eq_sum_pantsLt o R A 𝒜 hmul hex b
  exact ⟨s, x, fun n hn => pantsDegree_eq_of_isLeast (hx n hn), hb⟩

/-- **The sum of the pieces is direct.**  When `F_k F_l ⊆ F_{k+l}` and the terms exhaust the
skein algebra, a sum of leading terms of skeins of pairwise different degrees vanishes only
if all these skeins are zero. -/
theorem eq_zero_of_sum_leadingTerm_eq_zero
    (hmul : ∀ (k l : ℕ) (x y : SkeinAlgebra o R A), x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 k →
      y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 l → x * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1
          (k + l))
    (hex : ∀ x : SkeinAlgebra o R A, ∃ n, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n)
    (s : Finset ℕ) (x : ℕ → SkeinAlgebra o R A)
    (hx : ∀ n ∈ s, (pantsDegreeFiltration o R A 𝒜 hP).2.1 (x n) = n)
    (h0 : ∑ n ∈ s, (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 (x n) = 0) : ∀ n ∈ s, x n = 0 := by
  refine eq_zero_of_sum_pantsLt_eq_zero o R A 𝒜 hmul hex s x (fun n hn => ?_) h0
  have hn' := isLeast_pantsDegree (hex (x n))
  rwa [show pantsDegree o R A 𝒜 (x n) = n from hx n hn] at hn'

end Components

/-! ### The filtration of the torus for its meridian -/

section ComponentsTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- On the torus, for the meridian alone, the unit has the degree `0`. -/
theorem degree_torus_one :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.1 1 = 0 :=
  pantsDegree_eq_of_isLeast
    ⟨one_mem_intersectionFiltration _ R A _ 0, fun _ _ => Nat.zero_le _⟩

/-- The class of the meridian has the degree `0`, and its leading term is its class in degree
`0`. -/
theorem degree_torus_meridian :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.1
        (curveClass torusOrientation R A {x : Circle × Circle | x.2 = 1}) = 0 ∧
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.2
        (curveClass torusOrientation R A {x : Circle × Circle | x.2 = 1}) =
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.1 0
        ⟨curveClass torusOrientation R A {x : Circle × Circle | x.2 = 1},
          curveClass_torus_meridian_mem_zero R A⟩ :=
  ⟨pantsDegree_eq_of_isLeast ⟨curveClass_torus_meridian_mem_zero R A, fun _ _ => Nat.zero_le _⟩,
    pantsLt_torus_meridian R A⟩

/-- The class of the longitude does not lie in the term `F_0`, when `A + A⁻¹ = 1` and `2 ≠ 0`
in the ring of coefficients. -/
theorem longitude_notMem_term_zero (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1} ∉
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).1 0 :=
  curveClass_torus_longitude_notMem_zero R A hA h2

/-- **A skein of degree `1`.**  The class of the longitude, which crosses the meridian once,
has the degree `1`, and its leading term is its class in degree `1`, when `A + A⁻¹ = 1` and
`2 ≠ 0` in the ring of coefficients. -/
theorem degree_torus_longitude (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.1
        (curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1}) = 1 ∧
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.2
        (curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1}) =
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.1 1
        ⟨curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1},
          curveClass_torus_longitude_mem_one R A⟩ :=
  ⟨pantsDegree_eq_of_isLeast (isLeast_torus_longitude R A hA h2),
    pantsLt_torus_longitude R A hA h2⟩

/-- **The graded algebra is not zero in degree `1`.**  The leading term of the class of the
longitude is not zero, when `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients. -/
theorem leadingTerm_torus_longitude_ne_zero (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.2
      (curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1}) ≠ 0 :=
  pantsLt_torus_longitude_ne_zero R A hA h2

/-- **In the source's setting**, over the complex numbers at the primitive sixth root of unity
`1/2 + (√3/2) i`, the leading term of the class of the longitude of the torus, for the
meridian alone, is not zero. -/
theorem leadingTerm_torus_longitude_complex_ne_zero :
    (pantsDegreeFiltration torusOrientation ℂ SixthRoot.unit
        {{x : Circle × Circle | x.2 = 1}} Surface.isPantsDecomposition_finset_meridian).2.2.2.2
      (curveClass torusOrientation ℂ SixthRoot.unit {x : Circle × Circle | x.1 = 1}) ≠ 0 :=
  pantsLt_torus_longitude_complex_ne_zero

/-- **A product in the graded algebra.**  The product of the class of the meridian in degree
`0` and of the class of the longitude in degree `1` is `A` times the class of the curve of
slope `(1, 1)` plus `A⁻¹` times the class of the curve of slope `(1, -1)`, in degree `1`. -/
theorem cls_torus_meridian_mul_longitude :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.1 0
        ⟨curveClass torusOrientation R A {x : Circle × Circle | x.2 = 1},
          curveClass_torus_meridian_mem_zero R A⟩ *
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.1 1
        ⟨curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1},
          curveClass_torus_longitude_mem_one R A⟩ =
    (A : R) •
        (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.1 1
          ⟨curveClass torusOrientation R A (torusCurve 1 1),
            curveClass_torusCurve_one_one_mem R A⟩ +
      ((A⁻¹ : Rˣ) : R) •
        (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.1 1
          ⟨curveClass torusOrientation R A (torusCurve 1 (-1)),
            curveClass_torusCurve_one_neg_one_mem R A⟩ :=
  pantsGradedProj_torus_meridian_mul_longitude R A

/-- **The source's (4.15) on the torus.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients, the product of the meridian and of the longitude has the degree `1 = 0 + 1`, and
the product of the leading terms of the two classes is the leading term of their product. -/
theorem leadingTerm_torus_meridian_mul_longitude (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.1
        (curveClass torusOrientation R A {x : Circle × Circle | x.2 = 1} *
          curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1}) = 1 ∧
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.2
          (curveClass torusOrientation R A {x : Circle × Circle | x.2 = 1}) *
        (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.2
          (curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1}) =
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.2
        (curveClass torusOrientation R A {x : Circle × Circle | x.2 = 1} *
          curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1}) := by
  refine ⟨pantsDegree_eq_of_isLeast
    ⟨curveClass_torus_meridian_mul_longitude_mem_one R A, fun m hm => ?_⟩,
    pantsLt_torus_meridian_mul_longitude R A hA h2⟩
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact absurd hm (curveClass_torus_meridian_mul_longitude_notMem_zero R A hA h2)
  · exact hpos

/-- **Terms of lower degree do not change the leading term.**  When `A + A⁻¹ = 1` and `2 ≠ 0`
in the ring of coefficients, the sum of the class of the longitude, of degree `1`, and of the
unit, of degree `0`, has the leading term of the class of the longitude. -/
theorem leadingTerm_torus_longitude_add_one (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.2
        (curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1} + 1) =
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.2
        (curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1}) :=
  pantsLt_torus_longitude_add_one R A hA h2

/-- **The leading term is not additive.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients, the leading term of the sum of the class of the longitude and of the unit is not
the sum of their leading terms. -/
theorem leadingTerm_torus_longitude_add_one_ne (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (h2 : (2 : R) ≠ 0) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.2
        (curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1} + 1) ≠
      (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          Surface.isPantsDecomposition_finset_meridian).2.2.2.2
          (curveClass torusOrientation R A {x : Circle × Circle | x.1 = 1}) +
        (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.2 1 :=
  pantsLt_torus_longitude_add_one_ne R A hA h2

end ComponentsTorus

/-! ### The filtration of the torus for its meridian satisfies the source's statements -/

section ComponentsTorusBasis

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The terms of the filtration.**  On the torus, for its meridian, `F_n` is the span of the
classes of the links labelled by the pairs `(p, q)` with `|q| ≤ n`: every simple diagram is, in
the skein algebra, such a link, and it cannot be pulled to meet the meridian in fewer points. -/
theorem term_torus_eq_span (n : ℕ) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).1 n = Submodule.span R
      ((fun v : ℤ × ℤ => curveClass torusOrientation R A (torusMulticurve v)) ''
        {v | v.2.natAbs ≤ n}) := by
  refine le_antisymm (intersectionFiltration_torus_meridian_le_span R A n) (Submodule.span_le.2 ?_)
  rintro _ ⟨v, hv, rfl⟩
  refine IntersectionFiltrationSanity.curveClass_mem_intersectionFiltration torusOrientation R A
    (TorusMulticurveSanity.isMulticurve_torusMulticurve v) ?_
  rw [Finset.sum_singleton]
  exact (geometricIntersection_torusMulticurve_meridian_le v).trans (Nat.cast_le.2 hv)

/-- **`F_k F_l ⊆ F_{k+l}`** on the torus for its meridian, at every unit of every ring. -/
theorem mul_mem_term_torus {k l : ℕ} {x y : SkeinAlgebra torusOrientation R A}
    (hx : x ∈ (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).1 k)
    (hy : y ∈ (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).1 l) :
    x * y ∈ (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).1 (k + l) := by
  have hle : ∀ m, Submodule.span R
      ((fun v : ℤ × ℤ => curveClass torusOrientation R A (torusMulticurve v)) ''
        {v | v.2.natAbs ≤ m}) ≤
      Submodule.span R (insert (1 : SkeinAlgebra torusOrientation R A)
        (torusThreaded R A '' {v : ℤ × ℤ | v.2.natAbs ≤ m})) := fun m => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    refine Submodule.span_mono (insert_subset_insert (image_mono fun w hw => ?_))
      (curveClass_torusMulticurve_mem_span_torusThreaded R A v)
    exact Nat.le_trans hw hv
  rw [term_torus_eq_span] at hx hy ⊢
  exact span_torusThreaded_le_span_curveClass R A (k + l)
    ((torusThreaded_isThreadedFamily R A).span_mul_span_le k l
      (Submodule.mul_mem_mul (hle k hx) (hle l hy)))

/-- **The terms exhaust the skein algebra** of the torus, for its meridian. -/
theorem exists_mem_term_torus (x : SkeinAlgebra torusOrientation R A) :
    ∃ n, x ∈ (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).1 n := by
  have hx : x ∈ Submodule.span R (range fun v : ℤ × ℤ =>
      curveClass torusOrientation R A (torusMulticurve v)) :=
    span_range_curveClass_torusMulticurve R A ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    refine ⟨v.2.natAbs, ?_⟩
    rw [term_torus_eq_span]
    exact Submodule.subset_span ⟨v, Nat.le_refl _, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, Submodule.add_mem _
      (intersectionFiltration_le_of_le torusOrientation R A _ (le_max_left a b) ha)
      (intersectionFiltration_le_of_le torusOrientation R A _ (le_max_right a b) hb)⟩
  | smul r x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, Submodule.smul_mem _ r ha⟩

/-- **The degree of every simple diagram is its number `n_i`.**  Over a ring with `0 ≠ 1`, the
class of the link of the torus labelled `(p, q)` has the degree `|q|`, its intersection number
with the meridian. -/
theorem degree_torusMulticurve [Nontrivial R] (v : ℤ × ℤ) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.1
      (curveClass torusOrientation R A (torusMulticurve v)) = v.2.natAbs := by
  refine pantsDegree_eq_of_isLeast ⟨?_, fun m hm => ?_⟩
  · exact (term_torus_eq_span R A v.2.natAbs).ge
      (Submodule.subset_span ⟨v, Nat.le_refl _, rfl⟩)
  · by_contra hlt
    exact curveClass_torusMulticurve_notMem_span R A (Nat.not_le.1 hlt)
      ((term_torus_eq_span R A m).le hm)

/-- **The leading term of a skein other than zero is not zero**, on the torus for its
meridian. -/
theorem leadingTerm_torus_ne_zero {x : SkeinAlgebra torusOrientation R A} (hx : x ≠ 0) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.2 x ≠ 0 :=
  pantsLt_ne_zero_of_mul_mem torusOrientation R A _
    (fun _ _ _ _ => mul_mem_term_torus R A) (exists_mem_term_torus R A) hx

/-- The labelled links, one pair from each `±(p, q)`, are adapted to the filtration of the
torus for its meridian: those with `|q| ≤ n` span `F_n`. -/
theorem term_torus_le_span_halfPlane (n : ℕ) :
    (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).1 n ≤ Submodule.span R
      ((fun v : {v : ℤ × ℤ // 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
        curveClass torusOrientation R A (torusMulticurve v.1)) '' {v | v.1.2.natAbs ≤ n}) := by
  refine (intersectionFiltration_torus_meridian_le_span R A n).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨w, hw, rfl⟩
  by_cases hS : 0 < w.1 ∨ (w.1 = 0 ∧ 0 ≤ w.2)
  · exact Submodule.subset_span ⟨⟨w, hS⟩, hw, rfl⟩
  · refine Submodule.subset_span ⟨⟨-w, ?_⟩, ?_, ?_⟩
    · simp only [not_or, not_and, Prod.fst_neg, Prod.snd_neg] at hS ⊢
      omega
    · show (-w).2.natAbs ≤ n
      rw [Prod.snd_neg, Int.natAbs_neg]
      exact hw
    · simp only [torusMulticurve_neg]

/-- The leading terms `Skein.pantsLt` of the labelled links, one pair from each `±(p, q)`, are a
basis of the graded algebra of the torus for its meridian. -/
theorem pantsLt_torusMulticurve_basis [Nontrivial R] :
    LinearIndependent R (fun v : {v : ℤ × ℤ // 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
        pantsLt torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          (curveClass torusOrientation R A (torusMulticurve v.1))) ∧
      Submodule.span R (range fun v : {v : ℤ × ℤ // 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
        pantsLt torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          (curveClass torusOrientation R A (torusMulticurve v.1))) = ⊤ := by
  have hmul : ∀ (k l : ℕ) (x y : SkeinAlgebra torusOrientation R A),
      x ∈ intersectionFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}} k →
      y ∈ intersectionFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}} l →
      x * y ∈ intersectionFiltration torusOrientation R A
        {{x : Circle × Circle | x.2 = 1}} (k + l) :=
    fun k l x y hx hy => mul_mem_term_torus R A (x := x) (y := y) (k := k) (l := l) hx hy
  have hex : ∀ x : SkeinAlgebra torusOrientation R A, ∃ n,
      x ∈ intersectionFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}} n :=
    exists_mem_term_torus R A
  obtain ⟨Fil, hFil⟩ := exists_algebraFiltration_of_mul_mem torusOrientation R A
    {{x : Circle × Circle | x.2 = 1}} hmul hex
  have hmem : ∀ v : {v : ℤ × ℤ // 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)},
      curveClass torusOrientation R A (torusMulticurve v.1) ∈
        intersectionFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
          v.1.2.natAbs := fun v =>
    (term_torus_eq_span R A _).ge (Submodule.subset_span ⟨v.1, Nat.le_refl _, rfl⟩)
  have key := linearIndependent_pantsLt_of_adapted torusOrientation R A
    {{x : Circle × Circle | x.2 = 1}}
    (f := fun v : {v : ℤ × ℤ // 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
      curveClass torusOrientation R A (torusMulticurve v.1))
    (d := fun v => v.1.2.natAbs)
    (linearIndepOn_curveClass_torusMulticurve R A) hmem (term_torus_le_span_halfPlane R A) Fil hFil
  have key' := span_range_pantsLt_eq_top_of_adapted torusOrientation R A
    {{x : Circle × Circle | x.2 = 1}}
    (f := fun v : {v : ℤ × ℤ // 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
      curveClass torusOrientation R A (torusMulticurve v.1))
    (d := fun v => v.1.2.natAbs)
    (linearIndepOn_curveClass_torusMulticurve R A) hmem (term_torus_le_span_halfPlane R A) Fil hFil
  exact ⟨key, key'⟩

/-- **The leading terms of the simple diagrams are a basis of `B`**, on the torus for its
meridian, over every ring with `0 ≠ 1` and at every unit: the leading terms of the links
labelled by one pair from each `±(p, q)` are linearly independent and span the graded algebra. -/
theorem leadingTerm_torusMulticurve_basis [Nontrivial R] :
    LinearIndependent R (fun v : {v : ℤ × ℤ // 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
        (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.2
          (curveClass torusOrientation R A (torusMulticurve v.1))) ∧
      Submodule.span R (range fun v : {v : ℤ × ℤ // 0 < v.1 ∨ (v.1 = 0 ∧ 0 ≤ v.2)} =>
        (pantsDegreeFiltration torusOrientation R A {{x : Circle × Circle | x.2 = 1}}
        Surface.isPantsDecomposition_finset_meridian).2.2.2.2
          (curveClass torusOrientation R A (torusMulticurve v.1))) = ⊤ :=
  pantsLt_torusMulticurve_basis R A

end ComponentsTorusBasis

/-! ### The filtration of every closed surface with a pants decomposition

The source's setting: the terms multiply and exhaust the skein algebra, so the statements above
hold without these hypotheses. -/

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) (𝒜 : Finset (Set F))
  (hP : IsPantsDecomposition (𝒜 : Set (Set F)))

/-- **The terms are a filtration of the skein algebra**, the source's (4.11), for every pants
decomposition of every closed surface, at every unit of every ring. -/
theorem exists_algebraFiltration_term : ∃ Fil : AlgebraFiltration R (SkeinAlgebra o R A),
    ∀ n, Fil.piece n = (pantsDegreeFiltration o R A 𝒜 hP).1 n := by
  obtain ⟨⟨g, hF⟩, hmax⟩ := id hP
  exact exists_algebraFiltration_of_isOfType o R A hF fun a ha =>
    ⟨(hmax.1.1 a ha).1, fun h => (hmax.1.1 a ha).2 h.isContractibleCurve⟩

/-- **`F_k F_l ⊆ F_{k+l}`.** -/
theorem mul_mem_term {k l : ℕ} {x y : SkeinAlgebra o R A}
    (hx : x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 k)
    (hy : y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 l) :
    x * y ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 (k + l) := by
  obtain ⟨Fil, h⟩ := exists_algebraFiltration_term o R A 𝒜 hP
  rw [← h] at hx hy ⊢
  exact Fil.mul_mem hx hy

/-- **The terms exhaust the skein algebra**: the simple diagrams span, and each of them can be moved
to meet the curves of the decomposition in finitely many points. -/
theorem exists_mem_term_of_isPantsDecomposition (x : SkeinAlgebra o R A) :
    ∃ n, x ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n := by
  obtain ⟨Fil, h⟩ := exists_algebraFiltration_term o R A 𝒜 hP
  simpa only [h] using Fil.exhaustive x

/-- **The product of `B`**, the source's (4.13): the product of the classes of `x ∈ F_k` and
`y ∈ F_l` is the class of `x y ∈ F_{k+l}`. -/
theorem cls_mul_cls {k l : ℕ} (x : (pantsDegreeFiltration o R A 𝒜 hP).1 k)
    (y : (pantsDegreeFiltration o R A 𝒜 hP).1 l) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 k x *
        (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 l y =
      (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 (k + l)
        ⟨(x : SkeinAlgebra o R A) * y, mul_mem_term o R A 𝒜 hP x.2 y.2⟩ :=
  cls_mul_eq o R A 𝒜 hP x y _

/-- **The piece of degree `n + 1` of `B` is `F_{n+1} / F_n`**: the class of `x ∈ F_{n+1}` in degree
`n + 1` is zero exactly when `x ∈ F_n`. -/
theorem cls_succ_eq_zero_iff {n : ℕ} (x : (pantsDegreeFiltration o R A 𝒜 hP).1 (n + 1)) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 (n + 1) x = 0 ↔
      (x : SkeinAlgebra o R A) ∈ (pantsDegreeFiltration o R A 𝒜 hP).1 n := by
  obtain ⟨Fil, h⟩ := exists_algebraFiltration_term o R A 𝒜 hP
  exact cls_succ_eq_zero_iff_mem o R A 𝒜 hP Fil h x

/-- **`B = ⊕ F_n / F_{n-1}`**, the source's (4.12): the algebra `B` is the direct sum of the images
of the terms `F_n`, the `n`-th in degree `n`. -/
theorem isInternal_cls : DirectSum.IsInternal fun n =>
    LinearMap.range ((pantsDegreeFiltration o R A 𝒜 hP).2.2.2.1 n) := by
  obtain ⟨Fil, h⟩ := exists_algebraFiltration_term o R A 𝒜 hP
  exact isInternal_range_cls o R A 𝒜 hP Fil h

/-- **The leading term of a skein other than zero is not zero.** -/
theorem leadingTerm_eq_zero_iff {x : SkeinAlgebra o R A} :
    (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => leadingTerm_ne_zero o R A 𝒜 hP
    (fun _ _ _ _ => mul_mem_term o R A 𝒜 hP)
    (exists_mem_term_of_isPantsDecomposition o R A 𝒜 hP) hx h,
    fun h => h ▸ leadingTerm_zero_eq_zero o R A 𝒜 hP⟩

/-- **The source's (4.15)**: always `gr(x y) ≤ gr(x) + gr(y)`, and `lt(x) lt(y)` is `lt(x y)` in the
case of equality and `0` otherwise. -/
theorem leadingTerm_mul_leadingTerm (x y : SkeinAlgebra o R A) :
    (pantsDegreeFiltration o R A 𝒜 hP).2.1 (x * y) ≤
        (pantsDegreeFiltration o R A 𝒜 hP).2.1 x + (pantsDegreeFiltration o R A 𝒜 hP).2.1 y ∧
      (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 x *
          (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 y =
        if (pantsDegreeFiltration o R A 𝒜 hP).2.1 (x * y) =
            (pantsDegreeFiltration o R A 𝒜 hP).2.1 x + (pantsDegreeFiltration o R A 𝒜 hP).2.1 y
        then (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 (x * y) else 0 := by
  have hex := exists_mem_term_of_isPantsDecomposition o R A 𝒜 hP
  have hle := degree_mul_le o R A 𝒜 hP (fun _ _ _ _ => mul_mem_term o R A 𝒜 hP) hex x y
  refine ⟨hle, ?_⟩
  split_ifs with h
  · exact leadingTerm_mul_of_degree_eq o R A 𝒜 hP (hex x) (hex y) (hex _) h
  · exact leadingTerm_mul_eq_zero_of_degree_lt o R A 𝒜 hP (hex x) (hex y) (hex _)
      (lt_of_le_of_ne hle h)

/-- **The degree of a simple diagram is `∑ n_i(α)`**, the source's (4.18): the sum of the
intersection numbers of `α` with the curves of the decomposition, over every ring with `0 ≠ 1`.  The
diagram is smooth: its vertical band is a framed link. -/
theorem degree_curveClass [Nontrivial R] {α : Set F} (hα : IsMulticurve α)
    {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = α ×ˢ Icc (-1 : ℝ) 1) :
    ((pantsDegreeFiltration o R A 𝒜 hP).2.1 (curveClass o R A α) : ℕ∞) =
      ∑ a ∈ 𝒜, geometricIntersection α a := by
  obtain ⟨⟨g, hF⟩, hmax⟩ := id hP
  obtain ⟨n, hn, hleast⟩ := isLeast_sum_geometricIntersection o R A hF
    (fun a ha => (hmax.1.1 a ha).1) hα hL
  rw [hn]
  exact congrArg Nat.cast (pantsDegree_eq_of_isLeast hleast)

end Closed

/-- **The leading terms of the simple diagrams are a basis of `B`**, one simple diagram from each
isotopy class, for every pants decomposition of every closed surface over the half-plane, over every
ring with `0 ≠ 1`. -/
theorem exists_basis_leadingTerm {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ)
    (𝒜 : Finset (Set F)) (hP : IsPantsDecomposition (𝒜 : Set (Set F))) :
    ∃ b : Module.Basis (SmoothMulticurveClass F) R (pantsDegreeFiltration o R A 𝒜 hP).2.2.1,
      ∀ c, ∀ C ∈ c, b c = (pantsDegreeFiltration o R A 𝒜 hP).2.2.2.2 (curveClass o R A C) := by
  obtain ⟨⟨g, hF⟩, hmax⟩ := id hP
  exact exists_basis_pantsLt o R A hF fun a ha =>
    ⟨(hmax.1.1 a ha).1, fun h => (hmax.1.1 a ha).2 h.isContractibleCurve⟩

/-! ### The filtration of the surface of genus two for a pants decomposition -/

section ComponentsGenusTwo

open Surface.GenusTwo

open Classical in
/-- The outer seam and the two hole circles are a pants decomposition of the surface of genus
two. -/
theorem isPantsDecomposition_seams :
    IsPantsDecomposition (({range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} :
      Finset (Set (standard 2))) : Set (Set (standard 2))) :=
  (pantsLt_genusTwo_sepLoop (1 : ℂˣ)).1

/-- **A surface of the source's kind.**  On the standard closed surface of genus two the outer
seam and the boundary circles of the two holes form a pants decomposition.  For these three
curves the section of the surface by the plane `x = 0`, a simple diagram which misses the two
hole circles and meets the outer seam in two points, has degree at most `2`, and its leading
term is its class in its degree, for every `ζ`. -/
theorem degree_genusTwo_sepLoop_le (ζ : ℂˣ) :
    IsPantsDecomposition (({range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} :
      Finset (Set (standard 2))) : Set (Set (standard 2))) ∧
    (pantsDegreeFiltration (standardOrientation 2) ℂ ζ
        {range outerLoop, range (holeLoop 2 0), range
        (holeLoop 2 1)} isPantsDecomposition_seams).2.1
      (curveClass (standardOrientation 2) ℂ ζ (range sepLoop)) ≤ 2 ∧
    ∃ h : curveClass (standardOrientation 2) ℂ ζ (range sepLoop) ∈
        (pantsDegreeFiltration (standardOrientation 2) ℂ ζ
        {range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} isPantsDecomposition_seams).1
          ((pantsDegreeFiltration (standardOrientation 2) ℂ ζ
        {range outerLoop, range (holeLoop 2 0), range
        (holeLoop 2 1)} isPantsDecomposition_seams).2.1
            (curveClass (standardOrientation 2) ℂ ζ (range sepLoop))),
      (pantsDegreeFiltration (standardOrientation 2) ℂ ζ
        {range outerLoop, range (holeLoop 2 0), range
        (holeLoop 2 1)} isPantsDecomposition_seams).2.2.2.2
          (curveClass (standardOrientation 2) ℂ ζ (range sepLoop)) =
        (pantsDegreeFiltration (standardOrientation 2) ℂ ζ
        {range outerLoop, range (holeLoop 2 0), range
        (holeLoop 2 1)} isPantsDecomposition_seams).2.2.2.1
          ((pantsDegreeFiltration (standardOrientation 2) ℂ ζ
        {range outerLoop, range (holeLoop 2 0), range
        (holeLoop 2 1)} isPantsDecomposition_seams).2.1
            (curveClass (standardOrientation 2) ℂ ζ (range sepLoop)))
          ⟨curveClass (standardOrientation 2) ℂ ζ (range sepLoop), h⟩ := by
  obtain ⟨hP, n, hn, hmem, -⟩ := pantsLt_genusTwo_sepLoop ζ
  have hex : ∃ m, curveClass (standardOrientation 2) ℂ ζ (range sepLoop) ∈
      intersectionFiltration (standardOrientation 2) ℂ ζ
        {range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)} m := ⟨n, hmem⟩
  exact ⟨hP, ((isLeast_pantsDegree hex).2 hmem).trans hn, (isLeast_pantsDegree hex).1,
    pantsLt_eq_pantsGradedProj_pantsDegree hex⟩

open Classical in
/-- **A simple diagram of degree `2` in genus two.**  For the same three curves the section of the
surface by the plane `y = 0` between the two holes crosses the boundary circle of each hole once and
misses the outer seam, and its class has the degree `2`, over every ring with `0 ≠ 1`. -/
theorem degree_genusTwo_middleSection (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    (pantsDegreeFiltration (standardOrientation 2) R A
        {range outerLoop, range (holeLoop 2 0), range (holeLoop 2 1)}
        isPantsDecomposition_seams).2.1
      (curveClass (standardOrientation 2) R A (axisSection (-1 / 3) (1 / 3))) = 2 := by
  obtain ⟨L, hL⟩ := exists_framedLink_middleSection
  have h1 : range outerLoop ∉ ({range (holeLoop 2 0), range (holeLoop 2 1)} :
      Finset (Set (standard 2))) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact (disjoint_range_outerLoop_holeLoop 0).ne (range_nonempty _).ne_empty h
    · exact (disjoint_range_outerLoop_holeLoop 1).ne (range_nonempty _).ne_empty h
  have h2 : range (holeLoop 2 0) ∉ ({range (holeLoop 2 1)} : Finset (Set (standard 2))) := by
    rw [Finset.mem_singleton]
    exact PantsDecompositionSanity.range_holeLoop_zero_ne_one
  have h := degree_curveClass (standardOrientation 2) R A _ isPantsDecomposition_seams
    isMulticurve_middleSection hL
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
    geometricIntersection_comm _ (range (holeLoop 2 0)), geometricIntersection_hole_middle,
    geometricIntersection_comm _ (range (holeLoop 2 1)), geometricIntersection_rightHole_middle,
    geometricIntersection_eq_zero_of_disjoint_self ?_] at h
  · exact_mod_cast h
  · exact disjoint_middleSection_range_outerLoop

end ComponentsGenusTwo

end PantsLeadingTermSanity

end Skein

end
