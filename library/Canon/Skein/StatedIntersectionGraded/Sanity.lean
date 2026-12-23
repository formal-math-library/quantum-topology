/-
Tests for the graded algebra associated with the filtration of a stated skein algebra by
intersection numbers, of `Canon.Skein.StatedIntersectionGraded`.
-/
import Canon.Skein.StatedIntersectionGraded
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.BigonSpanTop
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonCoproductTheorem
import Canon.Lemmas.Skein.BigonIntersectionFiltration
import Canon.Lemmas.Skein.BigonSimpleDiagram
import Canon.Lemmas.RingTheory.AlgebraFiltration
import Canon.Skein.SimpleTangleDiagram.Sanity
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for `Skein.statedIntersectionGraded`

* The quotient by the lower terms, for any family of submodules `F n` of an algebra with
  `1 ∈ F 0` and `F n * F m ⊆ F (n + m)`: the class in degree `0` of an element of `F 0` vanishes
  only if the element is zero, so the piece of degree `0` is `F 0`; the class in degree `n + 1`
  of an element of `F (n + 1)` vanishes exactly when the element lies in `F n`, so the piece of
  degree `n + 1` is `F (n + 1) / F n`; an element of the direct sum lies in the ideal exactly
  when each of its components does, so the quotient is the direct sum of its pieces; the class
  of `x` in degree `n` times the class of `y` in degree `m` is the class of `x y` in degree
  `n + m`, and the unit is the class of `1` in degree `0`.
* Polynomials filtered by the degree: the class of `X` in degree `1` is not zero, its class in
  degree `2` is zero, and the square of its class in degree `1`, the class of `X ^ 2` in degree
  `2`, is not zero.
* The filtration: the class of a stated tangle that stands vertically over a simple tangle
  diagram whose intersection indices with the members of `𝒜` add up to at most `n` lies in
  `F_n`, and `F_n` is the least submodule containing these classes; the terms grow with `n`; the
  unit and the scalars lie in every term; a larger `𝒜` gives smaller terms; without curves all
  the terms are equal.  When `F_k F_m ⊆ F_{k+m}`, as the source states, the graded algebra is
  formed from the terms `F_n`; otherwise from the whole algebra in every degree.
* The graded algebra: the classes of degree `n` lie in the piece of degree `n`; the product of
  the class of `x` in degree `n` and the class of `y` in degree `m` is the class of `x y` in
  degree `n + m`; the unit is the class in degree `0` of the unit, an element of `F_0`; so the
  pieces multiply with the degrees adding.  Every element of the piece of degree `0` is the
  class of exactly one element of the term of degree `0`; every element of the piece of degree
  `n + 1` is the class of an element of the term of degree `n + 1`, determined up to the term
  of degree `n`; in the source's setting these terms are `F_0`, `F_{n+1}` and `F_n`.  The class
  in degree `n + 1` of an element of `F_n` is zero.  The pieces span the graded algebra and are
  independent: the graded algebra is the direct sum of its pieces.
* The plane has no simple tangle diagram but the empty one, so every term is the scalars, the
  terms form an algebra filtration, every class of positive degree vanishes and the graded
  algebra is its piece of degree `0`, the scalars.
* The bigon `[0, 1] × ℝ`.  For `𝒜` its core `{1 / 2} × ℝ` alone, the class of `n` parallel
  arcs across the bigon, with any states at their ends, lies in `F_n` and has a class in the
  piece of degree `n`; the terms `F_n` together span the stated skein algebra, so that every
  element has a class in some degree: the filtration is exhaustive.  `F_n` is spanned by the
  classes of at most `n` parallel arcs, so `F_0` is the scalars and `F_k F_m ⊆ F_{k+m}`: the
  graded algebra is formed from the `F_n`, and over a nontrivial ring every piece is nonzero,
  the class of `n + 1` arcs with states `+` being nonzero in degree `n + 1`.  For the core and a
  second line parallel to it `F_n` is spanned by at most `n / 2` arcs.  For no curve at all every
  term is the whole algebra, the terms form an algebra filtration, and the graded algebra is
  the stated skein algebra of the bigon, in degree `0`, by a bijection that preserves the unit
  and the product.
* The comparison with the associated graded algebra of an algebra filtration
  (`AlgebraFiltration.AssociatedGraded`): the direct sum of the pieces of an algebra filtration
  maps onto its associated graded algebra with kernel the ideal of lower terms; so, when the
  terms `F_n` are the pieces of an algebra filtration of the stated skein algebra, the graded
  algebra is the associated graded algebra of that filtration, piece by piece, as for the bigon
  with no curve.
-/

noncomputable section

namespace Skein

namespace StatedIntersectionGradedSanity

open scoped Manifold ContDiff DirectSum Polynomial

open Set Surface Polynomial

/-! ### The quotient by the lower terms, for any multiplicative family of submodules -/

section LowerTerms

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  (F : ℕ → Submodule R A) [SetLike.GradedMonoid F]

/-- **`Gr_0 = F_0`.**  An element of `F 0`, placed in degree `0`, lies in the ideal of lower
terms only if it is zero: the quotient does nothing in degree `0`. -/
theorem of_zero_mem_lowerTermIdeal_iff (x : F 0) :
    DirectSum.of (fun n => F n) 0 x ∈ DirectSum.lowerTermIdeal F ↔ x = 0 := by
  constructor
  · intro h
    have h0 := h.1
    rw [DirectSum.of_eq_same] at h0
    exact Subtype.ext h0
  · rintro rfl
    rw [map_zero]
    exact zero_mem _

/-- **`Gr_{n+1} = F_{n+1} / F_n`.**  An element of `F (n + 1)`, placed in degree `n + 1`, lies
in the ideal of lower terms exactly when it lies in `F n`. -/
theorem of_succ_mem_lowerTermIdeal_iff (n : ℕ) (x : F (n + 1)) :
    DirectSum.of (fun n => F n) (n + 1) x ∈ DirectSum.lowerTermIdeal F ↔ (x : A) ∈ F n := by
  constructor
  · intro h
    have hn := h.2 n
    rwa [DirectSum.of_eq_same] at hn
  · intro h
    refine ⟨?_, fun m => ?_⟩
    · rw [DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero n).symm]
      rfl
    · by_cases hm : m = n
      · subst hm
        rwa [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (fun e => hm (Nat.succ_injective e))]
        exact zero_mem _

/-- **The quotient is the direct sum of its pieces.**  An element of the direct sum lies in the
ideal of lower terms exactly when each of its components does, placed in its degree: a sum of
classes of different degrees vanishes only if every class does. -/
theorem mem_lowerTermIdeal_iff_forall_of_mem (z : ⨁ n, F n) :
    z ∈ DirectSum.lowerTermIdeal F ↔
      ∀ n, DirectSum.of (fun n => F n) n (z n) ∈ DirectSum.lowerTermIdeal F := by
  constructor
  · intro h n
    rcases n with _ | n
    · rw [of_zero_mem_lowerTermIdeal_iff]
      exact Subtype.ext h.1
    · rw [of_succ_mem_lowerTermIdeal_iff]
      exact h.2 n
  · intro h
    refine ⟨?_, fun n => ?_⟩
    · have h0 := (of_zero_mem_lowerTermIdeal_iff F (z 0)).1 (h 0)
      rw [h0]
      rfl
    · exact (of_succ_mem_lowerTermIdeal_iff F n (z (n + 1))).1 (h (n + 1))

/-- **The product.**  In the quotient, the class of `x` in degree `n` times the class of `y` in
degree `m` is the class of `x y` in degree `n + m`. -/
theorem mk_of_mul_mk_of (n m : ℕ) (x : F n) (y : F m) :
    Ideal.Quotient.mk (DirectSum.lowerTermIdeal F) (DirectSum.of (fun n => F n) n x) *
        Ideal.Quotient.mk (DirectSum.lowerTermIdeal F) (DirectSum.of (fun n => F n) m y) =
      Ideal.Quotient.mk (DirectSum.lowerTermIdeal F) (DirectSum.of (fun n => F n) (n + m)
        ⟨(x : A) * y, SetLike.GradedMonoid.toGradedMul.mul_mem x.2 y.2⟩) := by
  rw [← map_mul, DirectSum.of_mul_of]
  rfl

/-- **The unit.**  The unit of the quotient is the class of `1` in degree `0`. -/
theorem mk_of_zero_one :
    Ideal.Quotient.mk (DirectSum.lowerTermIdeal F)
        (DirectSum.of (fun n => F n) 0 ⟨1, SetLike.GradedOne.one_mem⟩) = 1 := by
  have h : DirectSum.of (fun n => F n) 0 ⟨1, SetLike.GradedOne.one_mem⟩ = 1 :=
    (DirectSum.one_def (fun n => F n)).symm
  rw [h, map_one]

end LowerTerms

/-! ### Polynomials filtered by the degree -/

section Polynomials

variable (R : Type*) [CommRing R]

/-- The polynomials of degree at most `n`: the filtration of the polynomial algebra by the
degree, whose associated graded algebra is the polynomial algebra again. -/
abbrev degreeTerm (n : ℕ) : Submodule R R[X] :=
  Polynomial.degreeLE R n

/-- The filtration by the degree is an algebra filtration. -/
local instance degreeTerm.gradedMonoid : SetLike.GradedMonoid (degreeTerm R) where
  one_mem := Polynomial.mem_degreeLE.2 (by simp)
  mul_mem n m p q hp hq := by
    rw [Polynomial.mem_degreeLE] at hp hq ⊢
    refine (Polynomial.degree_mul_le p q).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hp hq

variable [Nontrivial R]

/-- **A class that is not zero.**  The class of `X` in degree `1` is not zero: `X` has degree
`1`, not at most `0`. -/
theorem mk_of_one_X_ne_zero :
    Ideal.Quotient.mk (DirectSum.lowerTermIdeal (degreeTerm R))
      (DirectSum.of (fun n => degreeTerm R n) 1
        ⟨X, Polynomial.mem_degreeLE.2 (by simp)⟩) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, of_succ_mem_lowerTermIdeal_iff (degreeTerm R) 0,
    Polynomial.mem_degreeLE, Polynomial.degree_X]
  exact not_le.2 (by exact_mod_cast zero_lt_one)

/-- **A class that is zero.**  The class of `X` in degree `2` is zero: `X` has degree at most
`1`. -/
theorem mk_of_two_X_eq_zero :
    Ideal.Quotient.mk (DirectSum.lowerTermIdeal (degreeTerm R))
      (DirectSum.of (fun n => degreeTerm R n) 2
        ⟨X, Polynomial.mem_degreeLE.2
          (Polynomial.degree_X_le.trans (by exact_mod_cast one_le_two))⟩) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, of_succ_mem_lowerTermIdeal_iff (degreeTerm R) 1,
    Polynomial.mem_degreeLE]
  simp

/-- **A product that is not zero.**  The square of the class of `X` in degree `1` is the class
of `X ^ 2` in degree `2`, and it is not zero: the leading terms are multiplied. -/
theorem mk_of_one_X_mul_self_ne_zero :
    Ideal.Quotient.mk (DirectSum.lowerTermIdeal (degreeTerm R))
        (DirectSum.of (fun n => degreeTerm R n) 1
          ⟨X, Polynomial.mem_degreeLE.2 (by simp)⟩) *
      Ideal.Quotient.mk (DirectSum.lowerTermIdeal (degreeTerm R))
        (DirectSum.of (fun n => degreeTerm R n) 1
          ⟨X, Polynomial.mem_degreeLE.2 (by simp)⟩) ≠ 0 := by
  rw [mk_of_mul_mk_of, Ne, Ideal.Quotient.eq_zero_iff_mem,
    of_succ_mem_lowerTermIdeal_iff (degreeTerm R) 1, Polynomial.mem_degreeLE]
  have h : (X * X : R[X]).degree = 2 := by
    rw [← sq, Polynomial.degree_X_pow]
    rfl
  change ¬ (X * X : R[X]).degree ≤ _
  rw [h]
  exact not_le.2 (by exact_mod_cast one_lt_two)

end Polynomials

/-! ### The filtration -/

section Filtration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of a stated tangle that stands vertically over a simple tangle diagram whose
intersection indices with the members of `𝒜` add up to at most `n` lies in `F_n`. -/
theorem mk_mem_statedIntersectionFiltration {𝒜 : Finset (Set S)} {n : ℕ}
    {T : StatedSurfaceTangle I S} (hD : IsSimpleTangleDiagram I (Prod.fst '' T.1.1))
    (hv : ∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected)
    (hn : ∑ a ∈ 𝒜, geometricIntersection a (Prod.fst '' T.1.1) ≤ n) :
    StatedSkein.mk o R r T ∈ statedIntersectionFiltration o R r 𝒜 n :=
  Submodule.subset_span ⟨T, hD, hv, hn, rfl⟩

/-- `F_n` lies in a submodule `N` exactly when `N` contains the class of every stated tangle
that stands vertically over a simple tangle diagram whose intersection indices with the members
of `𝒜` add up to at most `n`: `F_n` is the least such submodule. -/
theorem statedIntersectionFiltration_le_iff (𝒜 : Finset (Set S)) (n : ℕ)
    (N : Submodule R (StatedSkein o R r)) :
    statedIntersectionFiltration o R r 𝒜 n ≤ N ↔
      ∀ T : StatedSurfaceTangle I S, IsSimpleTangleDiagram I (Prod.fst '' T.1.1) →
        (∀ z : S, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected) →
        ∑ a ∈ 𝒜, geometricIntersection a (Prod.fst '' T.1.1) ≤ n →
        StatedSkein.mk o R r T ∈ N := by
  constructor
  · intro h T hD hv hn
    exact h (mk_mem_statedIntersectionFiltration o R r hD hv hn)
  · intro h
    refine Submodule.span_le.2 ?_
    rintro x ⟨T, hD, hv, hn, rfl⟩
    exact h T hD hv hn

/-- **`F_n ⊆ F_m` for `n ≤ m`**: the terms grow. -/
theorem statedIntersectionFiltration_mono (𝒜 : Finset (Set S)) {n m : ℕ} (h : n ≤ m) :
    statedIntersectionFiltration o R r 𝒜 n ≤ statedIntersectionFiltration o R r 𝒜 m := by
  refine Submodule.span_mono ?_
  rintro x ⟨T, hD, hv, hn, rfl⟩
  exact ⟨T, hD, hv, hn.trans (by exact_mod_cast h), rfl⟩

/-- The unit of the stated skein algebra, the class of the empty tangle, lies in every term:
the empty set is a simple tangle diagram, with all intersection indices zero. -/
theorem one_mem_statedIntersectionFiltration (𝒜 : Finset (Set S)) (n : ℕ) :
    (1 : StatedSkein o R r) ∈ statedIntersectionFiltration o R r 𝒜 n := by
  rw [StatedSkein.one_def]
  refine mk_mem_statedIntersectionFiltration o R r ?_ ?_ ?_
  · change IsSimpleTangleDiagram I (Prod.fst '' (∅ : Set (S × ℝ)))
    rw [image_empty]
    exact SimpleTangleDiagramSanity.isSimpleTangleDiagram_empty
  · intro z
    change {h : ℝ | (z, h) ∈ (∅ : Set (S × ℝ))}.OrdConnected
    simp only [mem_empty_iff_false]
    exact ordConnected_empty
  · change ∑ a ∈ 𝒜, geometricIntersection a (Prod.fst '' (∅ : Set (S × ℝ))) ≤ n
    simp

/-- The scalars lie in every term. -/
theorem algebraMap_mem_statedIntersectionFiltration (𝒜 : Finset (Set S)) (n : ℕ) (c : R) :
    algebraMap R (StatedSkein o R r) c ∈ statedIntersectionFiltration o R r 𝒜 n := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c (one_mem_statedIntersectionFiltration o R r 𝒜 n)

/-- A larger set of curves gives smaller terms: the intersection indices are added. -/
theorem statedIntersectionFiltration_anti {𝒜 ℬ : Finset (Set S)} (h : 𝒜 ⊆ ℬ) (n : ℕ) :
    statedIntersectionFiltration o R r ℬ n ≤ statedIntersectionFiltration o R r 𝒜 n := by
  refine Submodule.span_mono ?_
  rintro x ⟨T, hD, hv, hn, rfl⟩
  exact ⟨T, hD, hv, (Finset.sum_le_sum_of_subset h).trans hn, rfl⟩

/-- For no curve at all every term is the submodule spanned by the classes of all the stated
tangles that stand vertically over simple tangle diagrams. -/
theorem statedIntersectionFiltration_empty (n : ℕ) :
    statedIntersectionFiltration o R r (∅ : Finset (Set S)) n =
      statedIntersectionFiltration o R r (∅ : Finset (Set S)) 0 := by
  unfold statedIntersectionFiltration
  simp

/-- **The source's setting.**  When the terms `F_n` satisfy `F_k F_m ⊆ F_{k+m}`, as the source
states, the graded algebra is formed from the terms `F_n` themselves. -/
theorem statedIntersectionTerm_eq (𝒜 : Finset (Set S))
    (hmul : ∀ k m, statedIntersectionFiltration o R r 𝒜 k *
      statedIntersectionFiltration o R r 𝒜 m ≤ statedIntersectionFiltration o R r 𝒜 (k + m))
    (n : ℕ) :
    statedIntersectionTerm o R r 𝒜 n = statedIntersectionFiltration o R r 𝒜 n :=
  if_pos ⟨one_mem_statedIntersectionFiltration o R r 𝒜 0, hmul⟩

/-- **The default.**  When the terms `F_n` fail `F_k F_m ⊆ F_{k+m}`, the graded algebra is
formed from the whole algebra in every degree. -/
theorem statedIntersectionTerm_eq_top (𝒜 : Finset (Set S))
    (hmul : ¬ ∀ k m, statedIntersectionFiltration o R r 𝒜 k *
      statedIntersectionFiltration o R r 𝒜 m ≤ statedIntersectionFiltration o R r 𝒜 (k + m))
    (n : ℕ) :
    statedIntersectionTerm o R r 𝒜 n = ⊤ :=
  if_neg fun h => hmul h.2

/-- The term `F_n` lies in the term of degree `n` from which the graded algebra is formed, in
the source's setting and by default alike. -/
theorem statedIntersectionFiltration_le_statedIntersectionTerm (𝒜 : Finset (Set S)) (n : ℕ) :
    statedIntersectionFiltration o R r 𝒜 n ≤ statedIntersectionTerm o R r 𝒜 n := by
  unfold statedIntersectionTerm
  split_ifs
  · exact le_rfl
  · exact le_top

end Filtration

/-! ### The graded algebra -/

section Graded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) (𝒜 : Finset (Set S))

/-- The class in degree `n` of an element of the term of degree `n` lies in the piece of degree
`n` of the graded algebra. -/
theorem statedIntersectionClass_mem (n : ℕ) (x : statedIntersectionTerm o R r 𝒜 n) :
    (statedIntersectionClass o R r 𝒜 n x : (statedIntersectionGraded o R r 𝒜).1) ∈
      (statedIntersectionGraded o R r 𝒜).2 n :=
  ⟨x, rfl⟩

/-- **The product comes from that of the stated skein algebra.**  If `a` is the class of `x` in
degree `n` and `b` is the class of `y` in degree `m`, then `a * b` is the class of `x y` in degree
`n + m`. -/
theorem class_mul_class {n m : ℕ} {a b : (statedIntersectionGraded o R r 𝒜).1}
    (x : statedIntersectionTerm o R r 𝒜 n) (y : statedIntersectionTerm o R r 𝒜 m)
    (ha : statedIntersectionClass o R r 𝒜 n x = a)
    (hb : statedIntersectionClass o R r 𝒜 m y = b) :
    a * b = statedIntersectionClass o R r 𝒜 (n + m)
      ⟨(x : StatedSkein o R r) * y, SetLike.GradedMonoid.toGradedMul.mul_mem x.2 y.2⟩ := by
  subst ha hb
  exact mk_of_mul_mk_of (statedIntersectionTerm o R r 𝒜) n m x y

/-- The unit of the graded algebra is the class of the unit of the stated skein algebra in
degree `0`. -/
theorem class_zero_one :
    (1 : (statedIntersectionGraded o R r 𝒜).1) =
      statedIntersectionClass o R r 𝒜 0 ⟨1, SetLike.GradedOne.one_mem⟩ :=
  (mk_of_zero_one (statedIntersectionTerm o R r 𝒜)).symm

/-- **The unit comes from `F_0`.**  The unit of the graded algebra is the class in degree `0` of
an element of `F_0`, the unit of the stated skein algebra. -/
theorem exists_class_zero_eq_one :
    ∃ x : statedIntersectionTerm o R r 𝒜 0,
      (x : StatedSkein o R r) ∈ statedIntersectionFiltration o R r 𝒜 0 ∧
        (x : StatedSkein o R r) = 1 ∧
          statedIntersectionClass o R r 𝒜 0 x = (1 : (statedIntersectionGraded o R r 𝒜).1) :=
  ⟨⟨1, statedIntersectionFiltration_le_statedIntersectionTerm o R r 𝒜 0
      (one_mem_statedIntersectionFiltration o R r 𝒜 0)⟩,
    one_mem_statedIntersectionFiltration o R r 𝒜 0, rfl, (class_zero_one o R r 𝒜).symm⟩

/-- **The pieces multiply with the degrees adding**: the product of an element of the piece of
degree `n` and an element of the piece of degree `m` lies in the piece of degree `n + m`, and
the unit lies in the piece of degree `0`. -/
theorem mul_mem_statedIntersectionGraded {n m : ℕ} {a b : (statedIntersectionGraded o R r 𝒜).1}
    (ha : a ∈ (statedIntersectionGraded o R r 𝒜).2 n)
    (hb : b ∈ (statedIntersectionGraded o R r 𝒜).2 m) :
    a * b ∈ (statedIntersectionGraded o R r 𝒜).2 (n + m) ∧
      (1 : (statedIntersectionGraded o R r 𝒜).1) ∈
        (statedIntersectionGraded o R r 𝒜).2 0 := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨⟨_, (class_mul_class o R r 𝒜 x y hx hy).symm⟩, ⟨_, (class_zero_one o R r 𝒜).symm⟩⟩

/-- **`Gr_0 = F_0`.**  The class map of degree `0` is injective. -/
theorem class_zero_injective : Function.Injective (statedIntersectionClass o R r 𝒜 0) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  exact (of_zero_mem_lowerTermIdeal_iff (statedIntersectionTerm o R r 𝒜) x).1
    (Ideal.Quotient.eq_zero_iff_mem.1 hx)

/-- **`Gr_{n+1} = F_{n+1} / F_n`.**  The class in degree `n + 1` of an element of the term of
degree `n + 1` vanishes exactly when the element lies in the term of degree `n`. -/
theorem class_succ_eq_zero_iff (n : ℕ) (x : statedIntersectionTerm o R r 𝒜 (n + 1)) :
    statedIntersectionClass o R r 𝒜 (n + 1) x = 0 ↔
      (x : StatedSkein o R r) ∈ statedIntersectionTerm o R r 𝒜 n :=
  Ideal.Quotient.eq_zero_iff_mem.trans
    (of_succ_mem_lowerTermIdeal_iff (statedIntersectionTerm o R r 𝒜) n x)

/-- **In the source's setting**, where `F_k F_m ⊆ F_{k+m}`: the class in degree `n + 1` of an
element `x` of `F_{n+1}` vanishes exactly when `x` lies in `F_n`. -/
theorem class_succ_eq_zero_iff_mem_statedIntersectionFiltration
    (hmul : ∀ k m, statedIntersectionFiltration o R r 𝒜 k *
      statedIntersectionFiltration o R r 𝒜 m ≤ statedIntersectionFiltration o R r 𝒜 (k + m))
    (n : ℕ) (x : statedIntersectionTerm o R r 𝒜 (n + 1)) :
    statedIntersectionClass o R r 𝒜 (n + 1) x = 0 ↔
      (x : StatedSkein o R r) ∈ statedIntersectionFiltration o R r 𝒜 n := by
  rw [class_succ_eq_zero_iff, statedIntersectionTerm_eq o R r 𝒜 hmul]

/-- **`Gr_0 = F_0`.**  Every element of the piece of degree `0` of the graded algebra is the
class of exactly one element of the term of degree `0`. -/
theorem existsUnique_class_zero {a : (statedIntersectionGraded o R r 𝒜).1}
    (ha : a ∈ (statedIntersectionGraded o R r 𝒜).2 0) :
    ∃! x : statedIntersectionTerm o R r 𝒜 0, statedIntersectionClass o R r 𝒜 0 x = a := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨x, rfl, fun y hy => class_zero_injective o R r 𝒜 hy⟩

/-- **`Gr_{n+1} = F_{n+1} / F_n`.**  Every element of the piece of degree `n + 1` of the graded
algebra is the class of an element `x` of the term of degree `n + 1`, and the elements with
this class are those that differ from `x` by an element of the term of degree `n`. -/
theorem exists_class_succ (n : ℕ) {a : (statedIntersectionGraded o R r 𝒜).1}
    (ha : a ∈ (statedIntersectionGraded o R r 𝒜).2 (n + 1)) :
    ∃ x : statedIntersectionTerm o R r 𝒜 (n + 1),
      statedIntersectionClass o R r 𝒜 (n + 1) x = a ∧
      ∀ y : statedIntersectionTerm o R r 𝒜 (n + 1),
        statedIntersectionClass o R r 𝒜 (n + 1) y = a ↔
          (x : StatedSkein o R r) - y ∈ statedIntersectionTerm o R r 𝒜 n := by
  obtain ⟨x, rfl⟩ := ha
  refine ⟨x, rfl, fun y => ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← map_sub, class_succ_eq_zero_iff]
  exact Iff.rfl

/-- **The source's notion.**  When the terms `F_n` satisfy `F_k F_m ⊆ F_{k+m}`, as the source
states, the piece of degree `0` of the graded algebra is `F_0` and the piece of degree `n + 1`
is `F_{n+1} / F_n`: an element of the piece of degree `0` is the class of exactly one element,
which lies in `F_0`; an element of the piece of degree `n + 1` is the class of an element `x`
of `F_{n+1}`, and the elements with this class are those that differ from `x` by an element of
`F_n`. -/
theorem exists_class_of_filtration
    (hmul : ∀ k m, statedIntersectionFiltration o R r 𝒜 k *
      statedIntersectionFiltration o R r 𝒜 m ≤ statedIntersectionFiltration o R r 𝒜 (k + m))
    {a : (statedIntersectionGraded o R r 𝒜).1} :
    (a ∈ (statedIntersectionGraded o R r 𝒜).2 0 →
      ∃! x : statedIntersectionTerm o R r 𝒜 0,
        (x : StatedSkein o R r) ∈ statedIntersectionFiltration o R r 𝒜 0 ∧
          statedIntersectionClass o R r 𝒜 0 x = a) ∧
      ∀ n, a ∈ (statedIntersectionGraded o R r 𝒜).2 (n + 1) →
        ∃ x : statedIntersectionTerm o R r 𝒜 (n + 1),
          (x : StatedSkein o R r) ∈ statedIntersectionFiltration o R r 𝒜 (n + 1) ∧
          statedIntersectionClass o R r 𝒜 (n + 1) x = a ∧
          ∀ y : statedIntersectionTerm o R r 𝒜 (n + 1),
            statedIntersectionClass o R r 𝒜 (n + 1) y = a ↔
              (x : StatedSkein o R r) - y ∈ statedIntersectionFiltration o R r 𝒜 n := by
  refine ⟨fun ha => ?_, fun n ha => ?_⟩
  · obtain ⟨x, hx, hu⟩ := existsUnique_class_zero o R r 𝒜 ha
    exact ⟨x, ⟨statedIntersectionTerm_eq o R r 𝒜 hmul 0 ▸ x.2, hx⟩, fun y hy => hu y hy.2⟩
  · obtain ⟨x, hx, h⟩ := exists_class_succ o R r 𝒜 n ha
    refine ⟨x, statedIntersectionTerm_eq o R r 𝒜 hmul (n + 1) ▸ x.2, hx, fun y => ?_⟩
    rw [h y, statedIntersectionTerm_eq o R r 𝒜 hmul]

/-- **Lower terms die.**  An element of `F_n` lies in the term of degree `n + 1` from which the
graded algebra is formed, and its class in degree `n + 1` is zero. -/
theorem exists_class_succ_eq_zero {n : ℕ} {x : StatedSkein o R r}
    (hx : x ∈ statedIntersectionFiltration o R r 𝒜 n) :
    ∃ y : statedIntersectionTerm o R r 𝒜 (n + 1), (y : StatedSkein o R r) = x ∧
      statedIntersectionClass o R r 𝒜 (n + 1) y =
        (0 : (statedIntersectionGraded o R r 𝒜).1) :=
  ⟨⟨x, statedIntersectionFiltration_le_statedIntersectionTerm o R r 𝒜 (n + 1)
      (statedIntersectionFiltration_mono o R r 𝒜 (Nat.le_succ n) hx)⟩, rfl,
    (class_succ_eq_zero_iff o R r 𝒜 n _).2
      (statedIntersectionFiltration_le_statedIntersectionTerm o R r 𝒜 n hx)⟩

/-- **`Gr` is the sum of the `Gr_n`.**  The pieces together span the graded algebra. -/
theorem iSup_statedIntersectionGraded :
    ⨆ n, (statedIntersectionGraded o R r 𝒜).2 n = ⊤ := by
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction z using DirectSum.induction_on with
  | zero => exact zero_mem _
  | of n y =>
    exact Submodule.mem_iSup_of_mem n ⟨y, rfl⟩
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- If the class of an element `z` of the direct sum of the terms vanishes, then the class of
each component of `z`, in its degree, vanishes. -/
theorem class_apply_eq_zero_of_mk_eq_zero (z : ⨁ n, statedIntersectionTerm o R r 𝒜 n)
    (hz : Ideal.Quotient.mk (statedIntersectionLowerTerms o R r 𝒜) z = 0) (n : ℕ) :
    statedIntersectionClass o R r 𝒜 n (z n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2
    ((mem_lowerTermIdeal_iff_forall_of_mem (statedIntersectionTerm o R r 𝒜) z).1
      (Ideal.Quotient.eq_zero_iff_mem.1 hz) n)

/-- **The pieces are independent**: an element of one piece that is a sum of elements of the
other pieces is zero. -/
theorem iSupIndep_statedIntersectionGraded :
    iSupIndep (statedIntersectionGraded o R r 𝒜).2 := by
  rw [iSupIndep_def]
  intro n
  rw [Submodule.disjoint_def]
  rintro a ⟨x, rfl⟩ ha
  have hN : (⨆ m, ⨆ (_ : m ≠ n), (statedIntersectionGraded o R r 𝒜).2 m) ≤
      Submodule.map (Ideal.Quotient.mkₐ R (statedIntersectionLowerTerms o R r 𝒜)).toLinearMap
        (LinearMap.ker
          (DirectSum.component R ℕ (fun n => statedIntersectionTerm o R r 𝒜 n) n)) := by
    refine iSup_le fun m => iSup_le fun hm => ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨DirectSum.lof R ℕ (fun n => statedIntersectionTerm o R r 𝒜 n) m y,
      DirectSum.of_eq_of_ne _ _ _ hm.symm, rfl⟩
  obtain ⟨z, hz, hza⟩ := hN ha
  have hmem : DirectSum.lof R ℕ (fun n => statedIntersectionTerm o R r 𝒜 n) n x - z ∈
      statedIntersectionLowerTerms o R r 𝒜 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hza.symm
  have hn := (mem_lowerTermIdeal_iff_forall_of_mem (statedIntersectionTerm o R r 𝒜) _).1 hmem n
  have hcomp : (DirectSum.lof R ℕ (fun n => statedIntersectionTerm o R r 𝒜 n) n x - z) n =
      x := by
    have hz' : z n = 0 := hz
    rw [DirectSum.sub_apply, DirectSum.lof_apply, hz', sub_zero]
  rw [hcomp] at hn
  exact Ideal.Quotient.eq_zero_iff_mem.2 hn

/-- **The graded algebra is the direct sum of its pieces**: the pieces are independent and
together span it. -/
theorem isInternal_statedIntersectionGraded :
    DirectSum.IsInternal (statedIntersectionGraded o R r 𝒜).2 :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_statedIntersectionGraded o R r 𝒜) (iSup_statedIntersectionGraded o R r 𝒜)

end Graded

/-! ### The plane -/

section Plane

variable (R : Type*) [CommRing R] (r : Rˣ) (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
  (𝒜 : Finset (Set ℂ))

/-- The plane has no simple tangle diagram but the empty one: it has no boundary, and every
simple closed curve of the plane bounds a disc.  So every term of every filtration of its
stated skein algebra is the scalars. -/
theorem statedIntersectionFiltration_plane (n : ℕ) :
    statedIntersectionFiltration o R r 𝒜 n = Submodule.span R {(1 : StatedSkein o R r)} := by
  apply le_antisymm
  · refine (statedIntersectionFiltration_le_iff o R r 𝒜 n _).2 fun T hD _ _ => ?_
    have hT : Prod.fst '' T.1.1 = ∅ := isMulticurve_complex_iff.1
      (SimpleTangleDiagramSanity.isSimpleTangleDiagram_iff_isMulticurve.1 hD)
    rw [StatedTangle.eq_empty_of_fst_eq_empty (image_eq_empty.1 hT), ← StatedSkein.one_def]
    exact Submodule.mem_span_singleton_self _
  · refine Submodule.span_le.2 ?_
    rintro x rfl
    exact one_mem_statedIntersectionFiltration o R r 𝒜 n

/-- On the plane the terms form an algebra filtration, so the graded algebra is formed from
them: every term of it is the scalars. -/
theorem statedIntersectionTerm_plane (n : ℕ) :
    statedIntersectionTerm o R r 𝒜 n = Submodule.span R {(1 : StatedSkein o R r)} := by
  rw [statedIntersectionTerm_eq o R r 𝒜 fun k m => ?_, statedIntersectionFiltration_plane]
  simp only [statedIntersectionFiltration_plane, Submodule.span_mul_span, singleton_mul_singleton,
    mul_one]
  exact le_rfl

/-- **An example.**  The graded algebra of the plane lies in degree `0`: every class of positive
degree vanishes, since all the terms are equal. -/
theorem class_succ_plane (n : ℕ) (x : statedIntersectionTerm o R r 𝒜 (n + 1)) :
    statedIntersectionClass o R r 𝒜 (n + 1) x = 0 := by
  rw [class_succ_eq_zero_iff, statedIntersectionTerm_plane]
  exact (statedIntersectionTerm_plane R r o 𝒜 (n + 1)) ▸ x.2

/-- The graded algebra of the plane is its piece of degree `0`, the scalars `F_0`: the class map
of degree `0` is bijective. -/
theorem class_zero_bijective_plane :
    Function.Bijective (statedIntersectionClass o R r 𝒜 0) := by
  refine ⟨class_zero_injective o R r 𝒜, LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)⟩
  rw [← iSup_statedIntersectionGraded o R r 𝒜]
  refine iSup_le fun n => ?_
  rcases n with _ | n
  · exact le_rfl
  · rintro _ ⟨x, rfl⟩
    rw [class_succ_plane]
    exact zero_mem _

/-- **The value on the plane.**  The graded algebra of the plane is concentrated in degree `0`:
its piece of degree `0` is the whole algebra and its pieces of positive degree are zero. -/
theorem statedIntersectionGraded_plane :
    (statedIntersectionGraded o R r 𝒜).2 0 = ⊤ ∧
      ∀ n, (statedIntersectionGraded o R r 𝒜).2 (n + 1) = ⊥ :=
  ⟨LinearMap.range_eq_top.2 (class_zero_bijective_plane R r o 𝒜).2, fun n =>
    LinearMap.range_eq_bot.2 (LinearMap.ext fun x => class_succ_plane R r o 𝒜 n x)⟩

end Plane

/-! ### The bigon -/

section Bigon

open StripBoundary

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The core of the bigon `[0, 1] × ℝ`: the line `{1 / 2} × ℝ`, an ideal arc that joins the
two punctures and separates the two boundary edges. -/
def core : Set (Icc (0 : ℝ) 1 × ℝ) :=
  {z | (z.1 : ℝ) = 1 / 2}

/-- The `n` parallel segments `[0, 1] × {j}`, `j < n`, across the bigon. -/
def crossSegments (n : ℕ) : Set (Icc (0 : ℝ) 1 × ℝ) :=
  {z | ∃ j : Fin n, z.2 = (j : ℕ)}

/-- The parallel segments across the bigon are properly embedded arcs. -/
theorem exists_isRelMulticurve_crossSegments (n : ℕ) :
    ∃ P : Set (Icc (0 : ℝ) 1 × ℝ),
      Surface.IsRelMulticurve ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) P (crossSegments n) := by
  set γ : Fin n → unitInterval → Icc (0 : ℝ) 1 × ℝ := fun j t => (t, ((j : ℕ) : ℝ))
  have hcont : ∀ j, Continuous (γ j) := fun j => continuous_id.prodMk continuous_const
  have hinj : ∀ j, Function.Injective (γ j) := fun j t t' h => congrArg Prod.fst h
  have hemb : ∀ j, Topology.IsEmbedding (γ j) := fun j =>
    ((hcont j).isClosedEmbedding (hinj j)).isEmbedding
  have hb : ∀ j t, γ j t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔
      t = 0 ∨ t = 1 := fun j t => by
    rw [mem_boundary_strip_iff]
    exact or_congr (Subtype.ext_iff (a1 := t) (a2 := 0)).symm
      (Subtype.ext_iff (a1 := t) (a2 := 1)).symm
  refine ⟨{x | ∃ j : Fin n, γ j 0 = x ∨ γ j 1 = x}, 0, n, Fin.elim0, γ, fun i => i.elim0,
    fun j => ⟨hemb j, hb j⟩, fun i => i.elim0, fun i j hij => ?_,
    fun i => i.elim0, ?_, rfl⟩
  · rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    have h2 : ((j : ℕ) : ℝ) = ((i : ℕ) : ℝ) := congrArg Prod.snd h
    exact hij (Fin.ext (by exact_mod_cast h2.symm))
  · rw [iUnion_of_empty, empty_union]
    ext z
    constructor
    · rintro ⟨j, hj⟩
      exact mem_iUnion.2 ⟨j, z.1, Prod.ext rfl hj.symm⟩
    · intro hz
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hz
      exact ⟨j, rfl⟩

/-- Two points on different segments lie in different components of the union of the
segments. -/
theorem notMem_connectedComponentIn_crossSegments {n : ℕ} {x y : Icc (0 : ℝ) 1 × ℝ}
    {j j' : ℕ} (hj : x.2 = j) (hj' : y.2 = j') (h : j < j') :
    y ∉ connectedComponentIn (crossSegments n) x ∧
      x ∉ connectedComponentIn (crossSegments n) y := by
  have hf : ContinuousOn (fun z : Icc (0 : ℝ) 1 × ℝ => z.2 - ((j : ℝ) + 1 / 2))
      (crossSegments n) := (continuous_snd.sub continuous_const).continuousOn
  have h0 : ∀ z ∈ crossSegments n, z.2 - ((j : ℝ) + 1 / 2) ≠ 0 := by
    rintro z ⟨k, hk⟩ e
    have e' : (2 * ((k : ℕ) : ℝ)) = 2 * (j : ℝ) + 1 := by rw [← hk]; linarith
    have e'' : 2 * (k : ℕ) = 2 * j + 1 := by exact_mod_cast e'
    omega
  have hlt : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast h
  have hx : x.2 - ((j : ℝ) + 1 / 2) < 0 := by rw [hj]; linarith
  have hy : 0 < y.2 - ((j : ℝ) + 1 / 2) := by rw [hj']; linarith
  exact ⟨SimpleTangleDiagramSanity.notMem_connectedComponentIn_of_mul_neg hf h0
      (mul_neg_of_neg_of_pos hx hy),
    SimpleTangleDiagramSanity.notMem_connectedComponentIn_of_mul_neg hf h0
      (mul_neg_of_pos_of_neg hy hx)⟩

/-- **Parallel arcs.**  The `n` parallel segments across the bigon form a simple tangle
diagram: each of them joins the two boundary edges. -/
theorem isSimpleTangleDiagram_crossSegments (n : ℕ) :
    IsSimpleTangleDiagram ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (crossSegments n) := by
  obtain ⟨P, hP⟩ := exists_isRelMulticurve_crossSegments n
  refine SimpleTangleDiagramSanity.isSimpleTangleDiagram_of_isRelMulticurve hP
    fun x hx y hy hxy hcomp => ?_
  have hsame : x.2 = y.2 := by
    obtain ⟨j, hj⟩ := hx.1
    obtain ⟨j', hj'⟩ := hy.1
    rcases lt_trichotomy (j : ℕ) (j' : ℕ) with h | h | h
    · exact absurd hcomp (notMem_connectedComponentIn_crossSegments hj hj' h).1
    · rw [hj, hj', h]
    · exact absurd hcomp (notMem_connectedComponentIn_crossSegments hj' hj h).2
  refine SimpleTangleDiagramSanity.notMem_connectedComponentIn_of_mul_neg
    (f := fun z => (z.1 : ℝ) - 1 / 2)
    ((continuous_subtype_val.comp continuous_fst).sub continuous_const).continuousOn
    (fun z hz => ?_) ?_
  · rcases (mem_boundary_strip_iff z).1 hz with h | h <;> rw [h] <;> norm_num
  · have hx1 := (mem_boundary_strip_iff x).1 hx.2
    have hy1 := (mem_boundary_strip_iff y).1 hy.2
    have hne : (x.1 : ℝ) ≠ (y.1 : ℝ) := fun e => hxy (Prod.ext (Subtype.ext e) hsame)
    rcases hx1 with h | h <;> rcases hy1 with h' | h' <;> rw [h, h'] at hne ⊢ <;>
      first | exact absurd rfl hne | norm_num

/-- A line parallel to the edges meets the `n` parallel segments in `n` points at most. -/
theorem encard_line_inter_crossSegments_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ({z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = c} ∩ crossSegments n).encard ≤ n := by
  have h : {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = c} ∩ crossSegments n ⊆
      (fun j : Fin n => ((⟨c, hc⟩ : Icc (0 : ℝ) 1), ((j : ℕ) : ℝ))) '' univ := by
    rintro z ⟨hz1, j, hj⟩
    exact ⟨j, mem_univ j, Prod.ext (Subtype.ext hz1.symm) hj.symm⟩
  refine (encard_le_encard h).trans ((encard_image_le _ _).trans ?_)
  simp

/-- The core meets the `n` parallel segments in `n` points at most. -/
theorem encard_core_inter_crossSegments_le (n : ℕ) : (core ∩ crossSegments n).encard ≤ n :=
  encard_line_inter_crossSegments_le ⟨by norm_num, by norm_num⟩ n

/-- The projection of `n` parallel arcs across the bigon is the union of the `n` parallel
segments. -/
theorem image_fst_arcs_tangle {n : ℕ} (ε : ℤˣ) (η μ : Fin n → ℤˣ) :
    Prod.fst '' (Bigon.arcs.tangle ε η μ).1.1 = crossSegments n := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, hj, -⟩ := (Bigon.mem_arcs_bands ε η μ q).1 hq
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨(z, ((ε : ℤ) : ℝ) * (j : ℕ) + ((j : ℕ) - ((ε : ℤ) : ℝ) * (j : ℕ)) * (z.1 : ℝ)),
      (Bigon.mem_arcs_bands ε η μ _).2 ⟨j, hj, ?_⟩, rfl⟩
    rw [sub_self, abs_zero]
    norm_num

/-- The points of the tangle of parallel arcs over one point of the bigon form an interval. -/
theorem ordConnected_arcs_tangle {n : ℕ} (η μ : Fin n → ℤˣ) (z : Icc (0 : ℝ) 1 × ℝ) :
    {h : ℝ | (z, h) ∈ (Bigon.arcs.tangle 1 η μ).1.1}.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  obtain ⟨j, hj, ha'⟩ := (Bigon.mem_arcs_bands 1 η μ (z, a)).1 ha
  obtain ⟨j', hj', hb'⟩ := (Bigon.mem_arcs_bands 1 η μ (z, b)).1 hb
  have e : j' = j := Fin.ext (by exact_mod_cast (hj'.symm.trans hj))
  subst e
  refine (Bigon.mem_arcs_bands 1 η μ (z, c)).2 ⟨j', hj, ?_⟩
  rw [abs_le] at ha' hb' ⊢
  exact ⟨by linarith [hc.1, ha'.1], by linarith [hc.2, hb'.2]⟩

/-- **An example with arcs.**  The class of `n` parallel arcs across the bigon, with any states
at their ends, lies in the term `F_n` of the filtration for the core of the bigon, which every
arc meets once. -/
theorem arcs_mem_statedIntersectionFiltration_core {n : ℕ} (η μ : Fin n → ℤˣ) :
    Bigon.arcs R r η μ ∈ statedIntersectionFiltration Bigon.orientation R r {core} n := by
  refine mk_mem_statedIntersectionFiltration Bigon.orientation R r ?_
    (ordConnected_arcs_tangle η μ) ?_
  · rw [image_fst_arcs_tangle]
    exact isSimpleTangleDiagram_crossSegments n
  · rw [Finset.sum_singleton, image_fst_arcs_tangle]
    exact (geometricIntersection_le_encard_inter_self _ _).trans
      (encard_core_inter_crossSegments_le n)

/-- **An example in the graded algebra.**  For the core of the bigon, the class of `n` parallel
arcs across the bigon, with any states at their ends, has a class in degree `n`, an element of
the piece of degree `n` of the graded algebra. -/
theorem exists_class_arcs_core {n : ℕ} (η μ : Fin n → ℤˣ) :
    ∃ x : statedIntersectionTerm Bigon.orientation R r {core} n,
      (x : StatedSkein Bigon.orientation R r) = Bigon.arcs R r η μ ∧
        (statedIntersectionClass Bigon.orientation R r {core} n x :
          (statedIntersectionGraded Bigon.orientation R r {core}).1) ∈
            (statedIntersectionGraded Bigon.orientation R r {core}).2 n :=
  ⟨⟨_, statedIntersectionFiltration_le_statedIntersectionTerm Bigon.orientation R r {core} n
    (arcs_mem_statedIntersectionFiltration_core R r η μ)⟩, rfl, ⟨_, rfl⟩⟩

/-- The class of parallel arcs across the bigon lies in every term of the filtration for no
curve at all. -/
theorem arcs_mem_statedIntersectionFiltration_empty {n : ℕ} (η μ : Fin n → ℤˣ) (k : ℕ) :
    Bigon.arcs R r η μ ∈
      statedIntersectionFiltration Bigon.orientation R r (∅ : Finset (Set _)) k := by
  refine mk_mem_statedIntersectionFiltration Bigon.orientation R r ?_
    (ordConnected_arcs_tangle η μ) ?_
  · rw [image_fst_arcs_tangle]
    exact isSimpleTangleDiagram_crossSegments n
  · simp

/-- **The filtration is exhaustive on the bigon**, for its core: the terms `F_n` together span
the stated skein algebra, which the classes of parallel arcs span. -/
theorem iSup_statedIntersectionFiltration_core :
    ⨆ n, statedIntersectionFiltration Bigon.orientation R r {core} n = ⊤ := by
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  obtain ⟨Δ, hΔ⟩ := Bigon.exists_isCoproduct R r
  rw [eq_top_iff, ← Bigon.span_arcs_eq_top R r ε hε Δ hΔ]
  refine Submodule.span_le.2 ?_
  rintro x ⟨n, η, μ, rfl⟩
  exact (le_iSup (fun n => statedIntersectionFiltration Bigon.orientation R r {core} n) n)
    (arcs_mem_statedIntersectionFiltration_core R r η μ)

/-- **Every element of the stated skein algebra of the bigon has a degree**, for the core: it
lies in a term `F_n`, and so has a class in the piece of degree `n` of the graded algebra. -/
theorem exists_class_bigon_core (x : StatedSkein Bigon.orientation R r) :
    ∃ n, x ∈ statedIntersectionFiltration Bigon.orientation R r {core} n ∧
      ∃ y : statedIntersectionTerm Bigon.orientation R r {core} n,
        (y : StatedSkein Bigon.orientation R r) = x ∧
          (statedIntersectionClass Bigon.orientation R r {core} n y :
            (statedIntersectionGraded Bigon.orientation R r {core}).1) ∈
              (statedIntersectionGraded Bigon.orientation R r {core}).2 n := by
  have hx : x ∈ ⨆ n, statedIntersectionFiltration Bigon.orientation R r {core} n := by
    rw [iSup_statedIntersectionFiltration_core]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ h =>
      statedIntersectionFiltration_mono Bigon.orientation R r {core} h)).1 hx
  exact ⟨n, hn, ⟨x, statedIntersectionFiltration_le_statedIntersectionTerm
    Bigon.orientation R r {core} n hn⟩, rfl, ⟨_, rfl⟩⟩

/-- For no curve at all, every term of the filtration of the bigon is the whole stated skein
algebra. -/
theorem statedIntersectionFiltration_bigon_empty (k : ℕ) :
    statedIntersectionFiltration Bigon.orientation R r (∅ : Finset (Set _)) k = ⊤ := by
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  obtain ⟨Δ, hΔ⟩ := Bigon.exists_isCoproduct R r
  rw [eq_top_iff, ← Bigon.span_arcs_eq_top R r ε hε Δ hΔ]
  refine Submodule.span_le.2 ?_
  rintro x ⟨n, η, μ, rfl⟩
  exact arcs_mem_statedIntersectionFiltration_empty R r η μ k

/-- For no curve at all, the terms of the bigon form an algebra filtration, so the graded
algebra is formed from them: every term is the whole algebra. -/
theorem statedIntersectionTerm_bigon_empty (k : ℕ) :
    statedIntersectionTerm Bigon.orientation R r (∅ : Finset (Set _)) k = ⊤ := by
  rw [statedIntersectionTerm_eq Bigon.orientation R r ∅ fun k m => ?_,
    statedIntersectionFiltration_bigon_empty]
  rw [statedIntersectionFiltration_bigon_empty R r (k + m)]
  exact le_top

/-- **A value.**  For no curve at all the graded algebra of the bigon is the stated skein
algebra of the bigon, in degree `0`: the class map of degree `0` is bijective, and its domain
`F_0` is the whole algebra. -/
theorem class_zero_bijective_bigon_empty :
    Function.Bijective
      (statedIntersectionClass Bigon.orientation R r (∅ : Finset (Set _)) 0) := by
  refine ⟨class_zero_injective _ R r _, LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)⟩
  rw [← iSup_statedIntersectionGraded Bigon.orientation R r ∅]
  refine iSup_le fun n => ?_
  rcases n with _ | n
  · exact le_rfl
  · rintro _ ⟨x, rfl⟩
    have hx : (x : StatedSkein Bigon.orientation R r) ∈
        statedIntersectionTerm Bigon.orientation R r (∅ : Finset (Set _)) n := by
      rw [statedIntersectionTerm_bigon_empty]
      exact Submodule.mem_top
    rw [(class_succ_eq_zero_iff Bigon.orientation R r ∅ n x).2 hx]
    exact zero_mem _

/-- **The graded algebra of the bigon for no curve is its stated skein algebra**: there is a
linear bijection from the stated skein algebra of the bigon onto the graded algebra that
preserves the unit and the product. -/
theorem exists_linearEquiv_bigon_empty :
    ∃ e : StatedSkein Bigon.orientation R r ≃ₗ[R]
        (statedIntersectionGraded Bigon.orientation R r (∅ : Finset (Set _))).1,
      e 1 = 1 ∧ ∀ a b, e (a * b) = e a * e b := by
  have htop := statedIntersectionTerm_bigon_empty R r 0
  refine ⟨(LinearEquiv.ofTop _ htop).symm.trans
    (LinearEquiv.ofBijective _ (class_zero_bijective_bigon_empty R r)), ?_, fun a b => ?_⟩
  · exact (class_zero_one Bigon.orientation R r ∅).symm
  · exact (class_mul_class Bigon.orientation R r ∅
      ((LinearEquiv.ofTop _ htop).symm a) ((LinearEquiv.ofTop _ htop).symm b) rfl rfl).symm

/-- For no curve at all the graded algebra of the bigon is concentrated in degree `0`: its piece
of degree `0` is the whole algebra and its pieces of positive degree are zero. -/
theorem statedIntersectionGraded_bigon_empty :
    (statedIntersectionGraded Bigon.orientation R r (∅ : Finset (Set _))).2 0 = ⊤ ∧
      ∀ n, (statedIntersectionGraded Bigon.orientation R r (∅ : Finset (Set _))).2 (n + 1) = ⊥ := by
  refine ⟨LinearMap.range_eq_top.2 (class_zero_bijective_bigon_empty R r).2, fun n =>
    LinearMap.range_eq_bot.2 (LinearMap.ext fun x => ?_)⟩
  have hx : (x : StatedSkein Bigon.orientation R r) ∈
      statedIntersectionTerm Bigon.orientation R r (∅ : Finset (Set _)) n := by
    rw [statedIntersectionTerm_bigon_empty]
    exact Submodule.mem_top
  exact (class_succ_eq_zero_iff Bigon.orientation R r ∅ n x).2 hx

end Bigon

/-! ### Comparison with the associated graded algebra of an algebra filtration -/

section AssociatedGraded

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- **The quotient by the lower terms is the associated graded algebra of an algebra
filtration.**  Let `G` be an algebra filtration of `A` and `F` a multiplicative family of
submodules with `F n = G.piece n` for all `n`.  There is a surjective homomorphism of algebras
from the direct sum of the `F n` onto the associated graded algebra of `G`
(`AlgebraFiltration.AssociatedGraded`) that sends an element of `F n` placed in degree `n` to its
class of degree `n`, and its kernel is the ideal of lower terms. -/
theorem exists_algHom_associatedGraded (F : ℕ → Submodule R A) [SetLike.GradedMonoid F]
    (G : AlgebraFiltration R A) (hF : ∀ n, F n = G.piece n) :
    ∃ f : (⨁ n, F n) →ₐ[R] G.AssociatedGraded,
      (∀ (n : ℕ) (x : F n), f (DirectSum.of (fun n => F n) n x) =
        G.gradedProj n ⟨x, hF n ▸ x.2⟩) ∧
      Function.Surjective f ∧ ∀ z, f z = 0 ↔ z ∈ DirectSum.lowerTermIdeal F := by
  classical
  obtain rfl : F = G.piece := funext hF
  let f : (⨁ n, G.piece n) →ₐ[R] G.AssociatedGraded :=
    DirectSum.toAlgebra R (fun n => G.piece n) (fun n => G.gradedProj n) G.gradedProj_one
      (fun x y => (G.gradedProj_mul x y).symm)
  have hf (n : ℕ) (x : G.piece n) : f (DirectSum.of (fun n => G.piece n) n x) = G.gradedProj n x :=
    DirectSum.toSemiring_of (fun i => (G.gradedProj i).toAddMonoidHom) G.gradedProj_one
      (fun x y => (G.gradedProj_mul x y).symm) n x
  refine ⟨f, hf, fun a => ?_, fun z => ?_⟩
  · obtain ⟨g, rfl⟩ := G.reesMk_surjective a
    refine ⟨∑ n ∈ Finset.range ((g : A[X]).natDegree + 1),
      DirectSum.of (fun n => G.piece n) n ⟨(g : A[X]).coeff n, g.2 n⟩, ?_⟩
    rw [map_sum, G.reesMk_eq_sum]
    exact Finset.sum_congr rfl fun n _ => hf n _
  · have hz : f z = ∑ n ∈ z.support, G.gradedProj n (z n) := by
      conv_lhs => rw [← DirectSum.sum_support_of z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ => hf n _
    rw [hz, G.sum_gradedProj_eq_zero_iff]
    constructor
    · intro h
      refine ⟨?_, fun n => ?_⟩
      · by_cases h0 : 0 ∈ z.support
        · have := G.gradedProj_zero_injective ((h 0 h0).trans (map_zero _).symm)
          rw [this]; rfl
        · rw [DFinsupp.notMem_support_iff.1 h0]; rfl
      · by_cases hn : n + 1 ∈ z.support
        · exact (G.gradedProj_succ_eq_zero_iff _).1 (h (n + 1) hn)
        · rw [DFinsupp.notMem_support_iff.1 hn]; exact zero_mem _
    · rintro ⟨h0, h⟩ n -
      rcases n with _ | n
      · have : z 0 = 0 := Subtype.ext h0
        rw [this, map_zero]
      · exact (G.gradedProj_succ_eq_zero_iff _).2 (h n)

end AssociatedGraded

section GradedComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ) (𝒜 : Finset (Set S))

/-- **The graded algebra is the associated graded algebra of the filtration.**  Suppose that the
terms `F_n` are the pieces of an algebra filtration `G` of the stated skein algebra
(`AlgebraFiltration`): they grow with `n`, contain the unit in degree `0`, multiply with the
degrees adding, and exhaust the algebra.  Then the graded algebra is isomorphic, as an algebra,
to the associated graded algebra of `G` (`AlgebraFiltration.AssociatedGraded`), by an
isomorphism that carries the class in degree `n` of an element of `F_n` to its class of degree
`n` there, and so the piece of degree `n` onto the piece of degree `n`
(`AlgebraFiltration.gradedPiece`). -/
theorem exists_algEquiv_associatedGraded (G : AlgebraFiltration R (StatedSkein o R r))
    (hG : ∀ n, G.piece n = statedIntersectionFiltration o R r 𝒜 n) :
    ∃ e : (statedIntersectionGraded o R r 𝒜).1 ≃ₐ[R] G.AssociatedGraded,
      (∀ (n : ℕ) (x : statedIntersectionTerm o R r 𝒜 n)
        (hx : (x : StatedSkein o R r) ∈ G.piece n),
          e (statedIntersectionClass o R r 𝒜 n x) = G.gradedProj n ⟨x, hx⟩) ∧
      ∀ n, ((statedIntersectionGraded o R r 𝒜).2 n).map e.toLinearMap = G.gradedPiece n := by
  have hmul : ∀ k m, statedIntersectionFiltration o R r 𝒜 k *
      statedIntersectionFiltration o R r 𝒜 m ≤ statedIntersectionFiltration o R r 𝒜 (k + m) :=
    fun k m => by
      rw [← hG k, ← hG m, ← hG (k + m)]
      exact Submodule.mul_le.2 fun x hx y hy => G.mul_mem hx hy
  have hF : ∀ n, statedIntersectionTerm o R r 𝒜 n = G.piece n := fun n => by
    rw [statedIntersectionTerm_eq o R r 𝒜 hmul, hG]
  obtain ⟨f, hf, hsurj, hker⟩ :=
    exists_algHom_associatedGraded (statedIntersectionTerm o R r 𝒜) G hF
  let g : ((⨁ n, statedIntersectionTerm o R r 𝒜 n) ⧸ statedIntersectionLowerTerms o R r 𝒜)
      →ₐ[R] G.AssociatedGraded :=
    Ideal.Quotient.liftₐ (statedIntersectionLowerTerms o R r 𝒜) f fun z hz => (hker z).2 hz
  have hg : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun a ha => ?_, fun b => ?_⟩
    · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker z).1 ha)
    · obtain ⟨z, rfl⟩ := hsurj b
      exact ⟨Ideal.Quotient.mk _ z, rfl⟩
  have hclass (n : ℕ) (x : statedIntersectionTerm o R r 𝒜 n)
      (hx : (x : StatedSkein o R r) ∈ G.piece n) :
      g (statedIntersectionClass o R r 𝒜 n x) = G.gradedProj n ⟨x, hx⟩ := hf n x
  refine ⟨AlgEquiv.ofBijective g hg, hclass, fun n => ?_⟩
  ext b
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨x, hF n ▸ x.2⟩, (hclass n x _).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨⟨y, (hF n).symm ▸ y.2⟩, rfl⟩, hclass n _ y.2⟩

/-- **The source's setting.**  When the terms `F_n` satisfy `F_k F_m ⊆ F_{k+m}`, as the source
states, and together span the stated skein algebra, they are the pieces of an algebra filtration
(`AlgebraFiltration`), and the graded algebra is the associated graded algebra of that
filtration, piece by piece. -/
theorem exists_algebraFiltration_algEquiv
    (hmul : ∀ k m, statedIntersectionFiltration o R r 𝒜 k *
      statedIntersectionFiltration o R r 𝒜 m ≤ statedIntersectionFiltration o R r 𝒜 (k + m))
    (hex : ⨆ n, statedIntersectionFiltration o R r 𝒜 n = ⊤) :
    ∃ (G : AlgebraFiltration R (StatedSkein o R r))
      (e : (statedIntersectionGraded o R r 𝒜).1 ≃ₐ[R] G.AssociatedGraded),
      (∀ n, G.piece n = statedIntersectionFiltration o R r 𝒜 n) ∧
        ∀ n, ((statedIntersectionGraded o R r 𝒜).2 n).map e.toLinearMap = G.gradedPiece n := by
  let G : AlgebraFiltration R (StatedSkein o R r) :=
    { piece := statedIntersectionFiltration o R r 𝒜
      mono := fun _ _ h => statedIntersectionFiltration_mono o R r 𝒜 h
      one_mem := one_mem_statedIntersectionFiltration o R r 𝒜 0
      mul_mem := fun hx hy => hmul _ _ (Submodule.mul_mem_mul hx hy)
      exhaustive := fun x => (Submodule.mem_iSup_of_directed _
        (Monotone.directed_le fun _ _ h => statedIntersectionFiltration_mono o R r 𝒜 h)).1
          (hex ▸ Submodule.mem_top) }
  obtain ⟨e, -, he⟩ := exists_algEquiv_associatedGraded o R r 𝒜 G fun _ => rfl
  exact ⟨G, e, fun _ => rfl, he⟩

/-- **The comparison applies.**  For no curve at all, the terms of the bigon, all equal to the
whole stated skein algebra, are the pieces of an algebra filtration, and the graded algebra of
the bigon is the associated graded algebra of that filtration, piece by piece. -/
theorem exists_algebraFiltration_algEquiv_bigon_empty (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (G : AlgebraFiltration R (StatedSkein Bigon.orientation R r))
      (e : (statedIntersectionGraded Bigon.orientation R r (∅ : Finset (Set _))).1 ≃ₐ[R]
        G.AssociatedGraded),
      (∀ n, G.piece n = ⊤) ∧
        ∀ n, ((statedIntersectionGraded Bigon.orientation R r (∅ : Finset (Set _))).2 n).map
          e.toLinearMap = G.gradedPiece n := by
  obtain ⟨G, e, hG, he⟩ := exists_algebraFiltration_algEquiv Bigon.orientation R r ∅
    (fun k m => (statedIntersectionFiltration_bigon_empty R r (k + m)).symm ▸ le_top)
    (eq_top_iff.2 (le_iSup_of_le 0 (statedIntersectionFiltration_bigon_empty R r 0).ge))
  exact ⟨G, e, fun n => (hG n).trans (statedIntersectionFiltration_bigon_empty R r n), he⟩

end GradedComparison

section BigonCore

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The terms of the bigon for its core.**  The term `F_n` is spanned by the classes of at most
`n` parallel arcs across the bigon. -/
theorem statedIntersectionFiltration_core_eq (n : ℕ) :
    statedIntersectionFiltration Bigon.orientation R r {core} n = Bigon.arcsSpan R r n := by
  apply le_antisymm
  · refine (statedIntersectionFiltration_le_iff Bigon.orientation R r {core} n _).2
      fun T hD hv hn => ?_
    rw [Finset.sum_singleton] at hn
    exact Bigon.mk_mem_arcsSpan_of_encard_le R r T hv
      ((Bigon.encard_right_le_geometricIntersection hD
        ⟨by norm_num, by norm_num⟩).trans hn)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, η, μ, hk, rfl⟩
    exact statedIntersectionFiltration_mono Bigon.orientation R r {core} hk
      (arcs_mem_statedIntersectionFiltration_core R r η μ)

/-- **The filtration property for the core of the bigon**: `F_k F_m ⊆ F_{k+m}`. -/
theorem statedIntersectionFiltration_core_mul_le (k m : ℕ) :
    statedIntersectionFiltration Bigon.orientation R r {core} k *
        statedIntersectionFiltration Bigon.orientation R r {core} m ≤
      statedIntersectionFiltration Bigon.orientation R r {core} (k + m) := by
  simp only [statedIntersectionFiltration_core_eq]
  exact Bigon.arcsSpan_mul_le R r k m

/-- For the core of the bigon the graded algebra is formed from the terms `F_n` themselves. -/
theorem statedIntersectionTerm_core (n : ℕ) :
    statedIntersectionTerm Bigon.orientation R r {core} n =
      statedIntersectionFiltration Bigon.orientation R r {core} n :=
  statedIntersectionTerm_eq Bigon.orientation R r {core}
    (statedIntersectionFiltration_core_mul_le R r) n

/-- For the core of the bigon `F_0` consists of the scalars. -/
theorem statedIntersectionFiltration_core_zero :
    statedIntersectionFiltration Bigon.orientation R r {core} 0 =
      Submodule.span R {(1 : StatedSkein Bigon.orientation R r)} := by
  rw [statedIntersectionFiltration_core_eq, Bigon.arcsSpan]
  congr 1
  ext x
  constructor
  · rintro ⟨k, η, μ, hk, rfl⟩
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    rw [Bigon.arcs, Bigon.arcs_zero, ← StatedSkein.one_def]
    rfl
  · rintro rfl
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, le_rfl, ?_⟩
    rw [Bigon.arcs, Bigon.arcs_zero, ← StatedSkein.one_def]

/-- **A class of positive degree that is not zero.**  Over a nontrivial ring, for the core of the
bigon, the class in degree `n + 1` of `n + 1` parallel arcs with all states `+` is not zero: so
the piece of degree `n + 1` is not zero, and the terms are not the whole algebra. -/
theorem exists_class_core_ne_zero [Nontrivial R] (n : ℕ) :
    ∃ x : statedIntersectionTerm Bigon.orientation R r {core} (n + 1),
      (x : StatedSkein Bigon.orientation R r) =
          Bigon.arcs R r (fun _ : Fin (n + 1) => (1 : ℤˣ)) (fun _ => 1) ∧
        statedIntersectionClass Bigon.orientation R r {core} (n + 1) x ≠ 0 ∧
        (statedIntersectionGraded Bigon.orientation R r {core}).2 (n + 1) ≠ ⊥ ∧
        statedIntersectionFiltration Bigon.orientation R r {core} n ≠ ⊤ := by
  obtain ⟨x, hx, hmem⟩ := exists_class_arcs_core R r (fun _ : Fin (n + 1) => (1 : ℤˣ)) fun _ => 1
  have hnot : (x : StatedSkein Bigon.orientation R r) ∉
      statedIntersectionFiltration Bigon.orientation R r {core} n := by
    rw [hx, statedIntersectionFiltration_core_eq]
    exact Bigon.arcs_one_notMem_arcsSpan R r n
  have hne : statedIntersectionClass Bigon.orientation R r {core} (n + 1) x ≠ 0 := by
    rw [Ne, class_succ_eq_zero_iff, statedIntersectionTerm_core]
    exact hnot
  exact ⟨x, hx, hne, fun h => hne ((Submodule.eq_bot_iff _).1 h _ hmem),
    fun h => hnot (h ▸ Submodule.mem_top)⟩

/-- **The graded algebra of the bigon for its core is the associated graded algebra of an algebra
filtration**, the one by the numbers of parallel arcs, piece by piece. -/
theorem exists_algebraFiltration_algEquiv_bigon_core :
    ∃ (G : AlgebraFiltration R (StatedSkein Bigon.orientation R r))
      (e : (statedIntersectionGraded Bigon.orientation R r {core}).1 ≃ₐ[R] G.AssociatedGraded),
      (∀ k m, statedIntersectionFiltration Bigon.orientation R r {core} k *
          statedIntersectionFiltration Bigon.orientation R r {core} m ≤
            statedIntersectionFiltration Bigon.orientation R r {core} (k + m)) ∧
      (∀ n, G.piece n = statedIntersectionFiltration Bigon.orientation R r {core} n ∧
        G.piece n = Bigon.arcsSpan R r n) ∧
        ∀ n, ((statedIntersectionGraded Bigon.orientation R r {core}).2 n).map e.toLinearMap =
          G.gradedPiece n := by
  obtain ⟨G, e, hG, he⟩ := exists_algebraFiltration_algEquiv Bigon.orientation R r {core}
    (statedIntersectionFiltration_core_mul_le R r) (iSup_statedIntersectionFiltration_core R r)
  exact ⟨G, e, statedIntersectionFiltration_core_mul_le R r,
    fun n => ⟨hG n, (hG n).trans (statedIntersectionFiltration_core_eq R r n)⟩, he⟩

/-- The line `{1/4} × ℝ` of the bigon, a second ideal arc parallel to the core. -/
def sideLine : Set (Icc (0 : ℝ) 1 × ℝ) :=
  {z | (z.1 : ℝ) = 1 / 4}

open Classical in
/-- **Two curves: the indices are added.**  For the core and a second line parallel to it, each of
which every arc across the bigon meets once, `F_n` is spanned by the classes of at most `n / 2`
parallel arcs. -/
theorem statedIntersectionFiltration_twoLines_eq (n : ℕ) :
    statedIntersectionFiltration Bigon.orientation R r {core, sideLine} n =
      Bigon.arcsSpan R r (n / 2) := by
  have hne : core ≠ sideLine := fun h => by
    have h0 : ((⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1), (0 : ℝ)) ∈ sideLine :=
      h ▸ (rfl : ((1 / 2 : ℝ)) = 1 / 2)
    simp only [sideLine, mem_ofPred_eq] at h0
    norm_num at h0
  apply le_antisymm
  · refine (statedIntersectionFiltration_le_iff Bigon.orientation R r {core, sideLine} n _).2
      fun T hD hv hn => ?_
    rw [Finset.sum_pair hne] at hn
    have h1 := Bigon.encard_right_le_geometricIntersection hD
      (c := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := Bigon.encard_right_le_geometricIntersection hD
      (c := 1 / 4) ⟨by norm_num, by norm_num⟩
    refine Bigon.mk_mem_arcsSpan_of_encard_le R r T hv ?_
    have h := (add_le_add h1 h2).trans hn
    revert h
    generalize {z ∈ Prod.fst '' T.1.1 | (z.1 : ℝ) = 1}.encard = k
    intro h
    induction k using ENat.recTopCoe with
    | top => exact absurd h (by simp)
    | coe k =>
      norm_cast at h ⊢
      omega
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨k, η, μ, hk, rfl⟩
    refine mk_mem_statedIntersectionFiltration Bigon.orientation R r ?_
      (ordConnected_arcs_tangle η μ) ?_
    · rw [image_fst_arcs_tangle]
      exact isSimpleTangleDiagram_crossSegments k
    · rw [Finset.sum_pair hne, image_fst_arcs_tangle]
      refine (add_le_add
        ((geometricIntersection_le_encard_inter_self _ _).trans
          (encard_core_inter_crossSegments_le k))
        ((geometricIntersection_le_encard_inter_self _ _).trans
          (encard_line_inter_crossSegments_le ⟨by norm_num, by norm_num⟩ k))).trans ?_
      norm_cast
      omega

open Classical in
/-- **The graded algebra for two curves.**  For the core and a parallel line the terms `F_n`, the
combinations of at most `n / 2` arcs, form an algebra filtration, so the graded algebra is formed
from them.  Its piece of degree `1` is zero and, over a nontrivial ring, its piece of degree `2`
is not: the intersection indices are added, not compared one by one. -/
theorem statedIntersectionGraded_twoLines :
    (∀ n, statedIntersectionTerm Bigon.orientation R r {core, sideLine} n =
          statedIntersectionFiltration Bigon.orientation R r {core, sideLine} n ∧
        statedIntersectionFiltration Bigon.orientation R r {core, sideLine} n =
          Bigon.arcsSpan R r (n / 2)) ∧
      (statedIntersectionGraded Bigon.orientation R r {core, sideLine}).2 1 = ⊥ ∧
      (Nontrivial R →
        (statedIntersectionGraded Bigon.orientation R r {core, sideLine}).2 2 ≠ ⊥) := by
  have hterm : ∀ n, statedIntersectionTerm Bigon.orientation R r {core, sideLine} n =
      statedIntersectionFiltration Bigon.orientation R r {core, sideLine} n := fun n => by
    refine statedIntersectionTerm_eq Bigon.orientation R r _ (fun k m => ?_) n
    simp only [statedIntersectionFiltration_twoLines_eq]
    refine (Bigon.arcsSpan_mul_le R r _ _).trans (Submodule.span_mono ?_)
    rintro _ ⟨j, η, μ, hj, rfl⟩
    exact ⟨j, η, μ, hj.trans (by omega), rfl⟩
  have heq : ∀ n, statedIntersectionTerm Bigon.orientation R r {core, sideLine} n =
      Bigon.arcsSpan R r (n / 2) := fun n => by
    rw [hterm, statedIntersectionFiltration_twoLines_eq]
  refine ⟨fun n => ⟨hterm n, statedIntersectionFiltration_twoLines_eq R r n⟩, ?_, fun hR h => ?_⟩
  · refine LinearMap.range_eq_bot.2 (LinearMap.ext fun x => ?_)
    rw [LinearMap.zero_apply, class_succ_eq_zero_iff _ _ _ _ 0, heq 0]
    exact heq 1 ▸ x.2
  · have hmem : Bigon.arcs R r (fun _ : Fin 1 => (1 : ℤˣ)) (fun _ => 1) ∈
        statedIntersectionTerm Bigon.orientation R r {core, sideLine} 2 := by
      rw [heq]
      exact Submodule.subset_span ⟨1, _, _, le_rfl, rfl⟩
    have h0 := (Submodule.eq_bot_iff _).1 h _ ⟨⟨_, hmem⟩, rfl⟩
    rw [class_succ_eq_zero_iff _ _ _ _ 1, heq] at h0
    exact Bigon.arcs_one_notMem_arcsSpan R r 0 h0

end BigonCore

end StatedIntersectionGradedSanity

end Skein

end
