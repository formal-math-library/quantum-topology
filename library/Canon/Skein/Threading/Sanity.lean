/-
Tests for threading polynomials along framed links.
-/
import Canon.Skein.Threading
import Canon.Skein.Cable.Sanity
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CableClass
import Canon.Lemmas.Skein.Chebyshev
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.RootOfUnity
import Canon.Lemmas.Skein.StackUnion
import Canon.Lemmas.Skein.ThreadSum
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TorusDoubleCrossing
import Canon.Lemmas.Skein.TorusThreaded
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `Skein.thread` and its multilinear extension `Skein.threadFamily`

The tests compute threading, of one polynomial and of a family of polynomials, one for each
component, on monomials, where it gives the classes of the parallel cables, and
show that it is additive and homogeneous in the polynomial of each component.  They give the formula
for one polynomial along all components and for a knot, show that threading does not depend on the
order of the components, on the directions of the bands or on the placement of the parallel copies,
and that it depends only on the framed link swept out by the bands, not on their parametrisation,
and evaluate two linear functionals on it: the coefficient of the empty link when `A ^ 4 = -1`,
which reads off the product of the constant terms, and the augmentation when `A ^ 3 = -1`, which
reads off the product of the values of the polynomials at `A + A⁻¹`.  For simple closed curves of a
surface with their vertical framing, threading is evaluation of the polynomials in the skein algebra
of the surface.  In a thickened surface, threading along a stack of two families of bands is the
product of the threadings along the two families.  The examples thread polynomials along round
cylinders in the thickened plane, where threading `p` along one cylinder gives `p (-(A² + A⁻²))`
times the class of the empty link.  On the torus, threading the Chebyshev polynomial `T_N` along the
curve of a coprime slope gives the threaded element of Frohman and Gelca; its products with a curve
meeting it once are computed in both orders, so that it commutes with that curve when
`A ^ (2 N) = 1` and anticommutes when `A ^ (2 N) = -1`, and the threadings of `T_N` along two
curves meeting once satisfy the skein relation at `A ^ N ^ 2`.  Along the band with one full twist
in Euclidean 3-space, threading `X ^ 2` gives the class of a link that is not isotopic to the
square of the knot; and in the skein algebra of the Euclidean plane, at a primitive twelfth root of
unity, threading `X ^ 2` along this band is not the square of the element obtained by threading
`X` along it.
-/

namespace Skein.ThreadingSanity

open scoped Manifold ContDiff
open Polynomial Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-! ### Monomials -/

/-- Threading the monomials `c i • X ^ k i` gives the class of the cable with multiplicities `k`,
multiplied by the product of the `c i`. -/
theorem thread_monomial {n : ℕ} (k : Fin n → ℕ) (c : Fin n → R) (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (fun i => monomial (k i) (c i)) b =
      (∏ i, c i) • SkeinModule.mk o R A (cable I b k) :=
  threadSum_monomial k c _

/-- Threading the powers `X ^ k i` gives the class of the cable with multiplicities `k`. -/
theorem thread_X_pow {n : ℕ} (k : Fin n → ℕ) (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (fun i => (X : R[X]) ^ k i) b = SkeinModule.mk o R A (cable I b k) :=
  threadSum_X_pow k _

/-- Threading `X` along every component of a framed link gives the class of the link. -/
theorem thread_X {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b) :
    thread o A (X : R[X]) b = SkeinModule.mk o R A L := by
  unfold thread
  have h := thread_X_pow o A (fun _ => 1) b
  simp only [pow_one] at h
  rw [h, cable_one hb L hL]

/-- Threading the constant polynomials `c i` gives the class of the empty link multiplied by the
product of the `c i`, whatever the maps `b`. -/
theorem thread_C {n : ℕ} (c : Fin n → R) (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (fun i => C (c i)) b = (∏ i, c i) • SkeinModule.mk o R A ∅ := by
  have h := thread_monomial o A (fun _ => 0) c b
  simp only [monomial_zero_left] at h
  rw [h, cable_zero]

/-- Threading the constant polynomial `1` along every component gives the class of the empty
link. -/
theorem thread_one {n : ℕ} (b : Fin n → ℝ × ℝ → M) :
    thread o A (1 : R[X]) b = SkeinModule.mk o R A ∅ := by
  unfold thread
  have h := thread_C o A (fun _ : Fin n => (1 : R)) b
  simpa using h

/-! ### Multilinearity -/

/-- Threading is additive in the polynomial of each component. -/
theorem thread_update_add {n : ℕ} (P : Fin n → R[X]) (i : Fin n) (p q : R[X])
    (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (Function.update P i (p + q)) b =
      threadFamily o A (Function.update P i p) b + threadFamily o A (Function.update P i q) b :=
  threadSum_update_add P i p q _

/-- Threading is homogeneous in the polynomial of each component. -/
theorem thread_update_smul {n : ℕ} (P : Fin n → R[X]) (i : Fin n) (c : R) (p : R[X])
    (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A (Function.update P i (c • p)) b = c • threadFamily o A (Function.update P i p) b :=
  threadSum_update_smul P i c p _

/-- Threading vanishes as soon as one of the polynomials is zero. -/
theorem thread_eq_zero {n : ℕ} (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → M) {i : Fin n}
    (hi : P i = 0) : threadFamily o A P b = 0 :=
  threadSum_eq_zero P _ hi

/-! ### One polynomial along all components -/

/-- Threading one polynomial `p` of degree at most `d` along all components of a link: the sum
over all multi-indices `j` with entries in `{0, …, d}` of the class of the cable with
multiplicities `j`, multiplied by the product of the coefficients of `X ^ j i` in `p`. -/
theorem thread_eq_sum_range {n : ℕ} (p : R[X]) (d : ℕ) (hd : p.natDegree ≤ d)
    (b : Fin n → ℝ × ℝ → M) :
    thread o A p b =
      ∑ j ∈ Fintype.piFinset fun _ : Fin n => Finset.range (d + 1),
        (∏ i, p.coeff (j i)) • SkeinModule.mk o R A (cable I b j) :=
  threadSum_eq_sum_of_subset _ _ _ fun _ => supp_subset_range (Nat.lt_succ_of_le hd)

/-! ### Knots, and the link with no components -/

/-- Threading a polynomial `p` along a knot with band `β`: the coefficient of `X ^ j` in `p`
multiplies the class of `j` parallel copies of the knot. -/
theorem thread_knot (p : R[X]) (β : ℝ × ℝ → M) :
    thread o A p (fun _ : Fin 1 => β) =
      p.sum fun j a => a • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j) :=
  threadSum_unique _ _

/-- Threading the Chebyshev polynomial `X ^ 2 - 2`, Mathlib's `Polynomial.Chebyshev.C R 2`, along
a knot gives the class of two parallel copies of the knot minus twice the class of the empty
link. -/
theorem thread_knot_chebyshev_two (β : ℝ × ℝ → M) :
    thread o A (Chebyshev.C R 2) (fun _ : Fin 1 => β) =
      SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => 2) -
        (2 : R) • SkeinModule.mk o R A ∅ := by
  have h : Chebyshev.C R 2 = monomial 2 1 + C (-2) := by
    rw [Chebyshev.C_two, ← X_pow_eq_monomial, C_neg, sub_eq_add_neg]
    rfl
  rw [thread_knot, h, sum_add_index (monomial 2 1) (C (-2))
      (fun j a => a • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j))
      (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _),
    sum_monomial_index _ _ (zero_smul R _), sum_C_index (zero_smul R _), one_smul, neg_smul,
    cable_zero, ← sub_eq_add_neg]

/-- Threading along the link with no components gives the class of the empty link. -/
theorem thread_fin_zero (P : Fin 0 → R[X]) (b : Fin 0 → ℝ × ℝ → M) :
    threadFamily o A P b = SkeinModule.mk o R A ∅ := by
  have hP : P = fun _ => (1 : R[X]) := funext fun i => i.elim0
  rw [hP]
  exact thread_one o A b

/-! ### Independence of the parametrisation -/

/-- Threading does not depend on the order of the components: renumbering the bands and their
polynomials together gives the same element. -/
theorem thread_reindex {n : ℕ} (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → M)
    (σ : Equiv.Perm (Fin n)) :
    threadFamily o A (fun i => P (σ i)) (fun i => b (σ i)) = threadFamily o A P b := by
  unfold threadFamily
  refine Finset.sum_nbij' (fun k i => k (σ.symm i)) (fun k i => k (σ i)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk ⊢
    intro i
    simpa using hk (σ.symm i)
  · intro k hk
    rw [Fintype.mem_piFinset] at hk ⊢
    intro i
    exact hk (σ i)
  · intro k _
    funext i
    simp
  · intro k _
    funext i
    simp
  · intro k _
    have h1 : ∏ i, (P (σ i)).coeff (k i) = ∏ i, (P i).coeff (k (σ.symm i)) :=
      Fintype.prod_equiv σ _ _ fun i => by simp
    have h2 : cable I (fun i => b (σ i)) k = cable I b (fun i => k (σ.symm i)) := by
      have h := CableSanity.cable_reindex (I := I) b (fun i => k (σ.symm i)) σ
      simpa using h
    rw [h1, h2]

/-- Threading does not depend on the direction across the bands. -/
theorem thread_flip {n : ℕ} (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → M) :
    threadFamily o A P (fun i p => b i (p.1, -p.2)) = threadFamily o A P b := by
  unfold threadFamily
  exact Finset.sum_congr rfl fun k _ => by rw [CableSanity.cable_flip]

/-- Threading does not depend on the direction along the bands, nor on where their parameters
start. -/
theorem thread_reverse_shift {n : ℕ} (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → M)
    (a : Fin n → ℝ) :
    threadFamily o A P (fun i p => b i (a i - p.1, p.2)) = threadFamily o A P b := by
  unfold threadFamily
  exact Finset.sum_congr rfl fun k _ => by rw [CableSanity.cable_reverse_shift]

/-- The placement of the parallel copies inside the bands is harmless: threading the powers
`X ^ k i` gives the class of the framed link made, for every `i`, of any `k i` sub-bands of the
`i`-th band over disjoint closed intervals `[u i j, v i j]`, `j < k i`, inside `[-1, 1]`, listed
in increasing order. -/
theorem thread_X_pow_eq_of_placement {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ) (huv : ∀ i, ∀ j < k i, u i j < v i j)
    (hlo : ∀ i, ∀ j < k i, -1 ≤ u i j) (hhi : ∀ i, ∀ j < k i, v i j ≤ 1)
    (hord : ∀ i, ∀ j' < k i, ∀ j < j', v i j < u i j') (L : FramedLink I M)
    (hL : (L : Set M) =
      ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range (k i), Icc (u i j) (v i j))) :
    threadFamily o A (fun i => (X : R[X]) ^ k i) b = SkeinModule.mk o R A L := by
  rw [thread_X_pow]
  exact SkeinModule.mk_eq_of_isotopic o R A
    (FramedLink.cable_bandIsotopic hb k u v huv hlo hhi hord L hL).isotopic

/-- **Threading depends only on the framed link.**  If two families of bands in a Hausdorff
manifold sweep out the same set, their bands can be matched so that matching bands are the same
subsets of the manifold, and threading polynomials along one family is threading the matching
polynomials along the other.  So the parametrisation `b` of the bands, which `thread` takes as
an argument, only matters through the framed link it sweeps out. -/
theorem exists_equiv_thread_eq [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ e : Fin n ≃ Fin n',
      (∀ i, b i '' (univ ×ˢ Icc (-1) 1) = b' (e i) '' (univ ×ˢ Icc (-1) 1)) ∧
        ∀ P : Fin n' → R[X], threadFamily o A P b' = threadFamily o A (fun i => P (e i)) b :=
  exists_equiv_threadSum_mk_cable_eq o A hb hb' h

/-- The element `p(L)` is well defined: threading one polynomial `p` along all the components
gives the same element of the skein module for any two families of bands sweeping out the same
framed link. -/
theorem thread_eq_of_bandSet_eq [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') (p : R[X]) :
    thread o A p b' = thread o A p b := by
  obtain ⟨e, -, he⟩ := exists_equiv_thread_eq o A hb hb' h
  exact he fun _ => p

/-- Maps that do not parametrise bands contribute the default value: along constant maps every
cable is the empty link, and threading gives the class of the empty link multiplied by the
product of the sums of the coefficients. -/
theorem thread_const {n : ℕ} (P : Fin n → R[X]) (x : Fin n → M) :
    threadFamily o A P (fun i _ => x i) = (∏ i, (P i).eval 1) • SkeinModule.mk o R A ∅ := by
  have hc : ∀ k : Fin n → ℕ, cable I (fun i (_ : ℝ × ℝ) => x i) k = ∅ := by
    intro k
    refine FramedLink.ext ?_
    rw [FramedLink.coe_empty, eq_empty_iff_forall_notMem]
    intro y hy
    unfold cable FramedLink.ofSet at hy
    split_ifs at hy with h
    · obtain ⟨m, b', hb', hS⟩ := h
      have hy' : y ∈ bandSet b' := hS ▸ hy
      obtain ⟨i, s, t, -, -⟩ := hy'
      have hinj : InjOn (fun t : ℝ => b' i (s, t)) (Icc (-1) 1) := by
        intro t1 ht1 t2 ht2 h12
        exact (hb'.2.2.2.1 i i s t1 s t2 (abs_le.mpr ht1) (abs_le.mpr ht2) h12).2.1
      have hmaps : MapsTo (fun t : ℝ => b' i (s, t)) (Icc (-1) 1) (range x) := by
        intro t1 ht1
        have h1 : b' i (s, t1) ∈ bandSet b' := ⟨i, s, t1, abs_le.mpr ht1, rfl⟩
        rw [← hS] at h1
        obtain ⟨i', s', t', ht', h'⟩ := h1
        exact ⟨i', h'⟩
      exact infinite_of_injOn_mapsTo hinj hmaps (Icc_infinite (by norm_num)) (finite_range x)
    · exact hy
  have h : threadFamily o A P (fun i _ => x i) =
      threadSum P fun k => (1 : R) ^ (∑ i, k i) • SkeinModule.mk o R A ∅ := by
    unfold threadFamily threadSum
    exact Finset.sum_congr rfl fun k _ => by simp only [hc k, one_pow, one_smul]
  rw [h, threadSum_pow_sum_smul]

/-! ### Two linear functionals -/

/-- The parallel cable of a family of bands is the empty link exactly when no copy of any
component is taken. -/
theorem coe_cable_eq_empty_iff {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (k : Fin n → ℕ) : (cable I b k : Set M) = ∅ ↔ ∀ i, k i = 0 := by
  rw [coe_cable hb k]
  constructor
  · intro h i
    by_contra hi
    have hk : (0 : ℝ) < 2 * (k i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      linarith
    have hx : b i (0, -1 + (4 * ((0 : ℕ) : ℝ) + 1) / (2 * (k i : ℝ) - 1)) ∈
        {x | ∃ i s t, t ∈ parallelStrip (k i) ∧ b i (s, t) = x} :=
      ⟨i, 0, _, ⟨0, Nat.pos_of_ne_zero hi, by rw [sub_self, abs_zero]; positivity⟩, rfl⟩
    rw [h] at hx
    exact hx
  · intro h
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨i, s, t, ⟨j, hj, -⟩, -⟩
    rw [h i] at hj
    exact Nat.not_lt_zero j hj

/-- For `A ^ 4 = -1` the coefficient of the empty link of a threading along a family of bands is
the product of the constant terms of the polynomials. -/
theorem emptyIndicator_thread (hA : (A : R) ^ 4 = -1) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (P : Fin n → R[X]) :
    SkeinModule.emptyIndicator o R A hA (threadFamily o A P b) = ∏ i, (P i).coeff 0 := by
  have h : threadFamily o A P b = threadSum P fun k => SkeinModule.mk o R A (cable I b k) := rfl
  have hg : (fun k : Fin n → ℕ =>
      SkeinModule.emptyIndicator o R A hA (SkeinModule.mk o R A (cable I b k))) =
      fun k => (0 : R) ^ (∑ i, k i) • (1 : R) := by
    funext k
    have hiff : (cable I b k : Set M) = ∅ ↔ ∑ i, k i = 0 := by
      rw [coe_cable_eq_empty_iff hb k]
      simp
    rw [SkeinModule.emptyIndicator_mk, smul_eq_mul, mul_one, zero_pow_eq]
    by_cases hk : ∑ i, k i = 0
    · rw [if_pos (hiff.mpr hk), if_pos hk]
    · rw [if_neg (mt hiff.mp hk), if_neg hk]
  rw [h, map_threadSum, hg, threadSum_pow_sum_smul, smul_eq_mul, mul_one]
  simp [coeff_zero_eq_eval_zero]

/-- For `A ^ 3 = -1` the augmentation of the skein module of a Hausdorff manifold, which sends
the class of a link with `k` components to `(A + A⁻¹) ^ k`, takes a threading along a family of
bands to the product of the values of the polynomials at `A + A⁻¹`. -/
theorem augmentation_thread [T2Space M] (hA : (A : R) ^ 3 = -1) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (P : Fin n → R[X]) :
    SkeinModule.augmentation o R A hA (threadFamily o A P b) =
      ∏ i, (P i).eval ((A : R) + ((A⁻¹ : Rˣ) : R)) := by
  have h : threadFamily o A P b = threadSum P fun k => SkeinModule.mk o R A (cable I b k) := rfl
  have hg : (fun k : Fin n → ℕ =>
      SkeinModule.augmentation o R A hA (SkeinModule.mk o R A (cable I b k))) =
      fun k => ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ (∑ i, k i) • (1 : R) := by
    funext k
    rw [SkeinModule.augmentation_mk, CableSanity.numComponents_cable hb k, smul_eq_mul, mul_one]
  rw [h, map_threadSum, hg, threadSum_pow_sum_smul, smul_eq_mul, mul_one]

/-- For `A ^ 3 = -1`, threading the `N`-th Chebyshev polynomial along every component of a framed
link with `n` components gives an element of augmentation `(A ^ N + A⁻¹ ^ N) ^ n`. -/
theorem augmentation_thread_chebyshev [T2Space M] (hA : (A : R) ^ 3 = -1) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (N : ℕ) :
    SkeinModule.augmentation o R A hA (thread o A (Chebyshev.C R N) b) =
      ((A : R) ^ N + ((A⁻¹ : Rˣ) : R) ^ N) ^ n := by
  unfold thread
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  rw [augmentation_thread o A hA hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Chebyshev.eval_C_add_of_mul_eq_one hab]

/-- For `A ^ 3 = -1`, threading one polynomial `p` along all `n` components of a framed link gives
an element of augmentation `p (A + A⁻¹) ^ n`: every component takes every power of the variable,
independently of the others, and `X ^ j` makes `j` components out of one. -/
theorem augmentation_thread_eq_pow (hA : (A : R) ^ 3 = -1) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (p : R[X]) :
    SkeinModule.augmentation o R A hA (thread o A p b) =
      p.eval ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ n := by
  unfold thread
  rw [augmentation_thread o A hA hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For `A ^ 4 = -1`, threading one polynomial `p` along all `n` components of a framed link gives
an element in which the empty link has the `n`-th power of the constant term of `p` as its
coefficient. -/
theorem emptyIndicator_thread_eq_pow (hA : (A : R) ^ 4 = -1) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (p : R[X]) :
    SkeinModule.emptyIndicator o R A hA (thread o A p b) = p.coeff 0 ^ n := by
  unfold thread
  rw [emptyIndicator_thread o A hA hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Threading `X + 1` along a link with two components: the sum of the classes of the link, of its
two components and of the empty link. -/
theorem thread_X_add_one_two (b : Fin 2 → ℝ × ℝ → M) :
    thread o A (X + 1 : R[X]) b =
      SkeinModule.mk o R A (cable I b ![1, 1]) + SkeinModule.mk o R A (cable I b ![1, 0]) +
        (SkeinModule.mk o R A (cable I b ![0, 1]) + SkeinModule.mk o R A ∅) := by
  have hP : ∀ f g : R[X], Function.update (![f, g] : Fin 2 → R[X]) 0 (X + 1) = ![X + 1, g] :=
    fun f g => by funext i; fin_cases i <;> simp
  have hQ : ∀ f g : R[X], Function.update (![f, g] : Fin 2 → R[X]) 1 (X + 1) = ![f, X + 1] :=
    fun f g => by funext i; fin_cases i <;> simp
  have hval : ∀ k : Fin 2 → ℕ,
      threadFamily o A (![X ^ k 0, X ^ k 1] : Fin 2 → R[X]) b =
        SkeinModule.mk o R A (cable I b k) := fun k => by
    rw [← thread_X_pow]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h1 : ∀ g : R[X], threadFamily o A (![X + 1, g] : Fin 2 → R[X]) b =
      threadFamily o A ![X, g] b + threadFamily o A ![1, g] b := fun g => by
    rw [← hP X g, thread_update_add]
    congr 2 <;> · funext i; fin_cases i <;> simp
  have h2 : ∀ f : R[X], threadFamily o A (![f, X + 1] : Fin 2 → R[X]) b =
      threadFamily o A ![f, X] b + threadFamily o A ![f, 1] b := fun f => by
    rw [← hQ f X, thread_update_add]
    congr 2 <;> · funext i; fin_cases i <;> simp
  have h0 : (fun _ : Fin 2 => (X + 1 : R[X])) = ![X + 1, X + 1] := by
    funext i
    fin_cases i <;> rfl
  unfold thread
  rw [h0, h1, h2, h2]
  have e11 := hval ![1, 1]
  have e10 := hval ![1, 0]
  have e01 := hval ![0, 1]
  have e00 := hval ![0, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, pow_zero] at e11 e10 e01 e00
  rw [e11, e10, e01, e00, show (![0, 0] : Fin 2 → ℕ) = fun _ => 0 from funext fun i => by
    fin_cases i <;> rfl, cable_zero]

/-- For `A ^ 4 = -1` over a nontrivial ring, threading `X` along a framed link with at least one
component does not give the same element as threading `1`: the class of the link is not the
class of the empty link. -/
theorem thread_X_ne_thread_one [Nontrivial R] (hA : (A : R) ^ 4 = -1) {n : ℕ} (hn : n ≠ 0)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    thread o A (X : R[X]) b ≠ thread o A (1 : R[X]) b := by
  unfold thread
  intro h
  have h1 := congrArg (SkeinModule.emptyIndicator o R A hA) h
  rw [emptyIndicator_thread o A hA hb, emptyIndicator_thread o A hA hb] at h1
  simp [hn] at h1

end General

/-! ### Simple closed curves of a surface with their vertical framing -/

section Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {R : Type*} [CommRing R] (o : Manifold.Orientation I F) (A : Rˣ)

/-- Threading along a simple closed curve of an oriented surface with its vertical framing is
evaluation in the skein algebra of the surface: threading `p` along the vertical band
`(s, t) ↦ (γ s, m + r * t)` over the curve gives the value of `p` at the class of the vertical
annulus over the curve, for the product given by stacking. -/
theorem thread_verticalBand_eq_aeval {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (m : ℝ) {r : ℝ} (hr : 0 < r) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (m - r) (m + r)) (p : R[X]) :
    thread (thickenedOrientation o) A p
        (fun (_ : Fin 1) (q : ℝ × ℝ) => (γ q.1, m + r * q.2)) =
      aeval (SkeinModule.mk (thickenedOrientation o) R A K) p := by
  rw [thread_knot, aeval_def, eval₂_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [CableSanity.mk_cable_verticalBand_eq_pow o R A hγ hγp himm hinj hint m hr hK j,
    Algebra.smul_def]

/-- Threading along pairwise disjoint simple closed curves of an oriented surface with their
vertical framings: threading the polynomials `P i` along the vertical bands
`(s, t) ↦ (γ i s, t)` over the curves `γ i`, between the heights `-1` and `1`, gives the
product, in the order of the curves, of the values of the `P i` at the classes of the vertical
annuli over the curves. -/
theorem thread_verticalBand_eq_prod {n : ℕ} {γ : Fin n → ℝ → F}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t))
    {K : Fin n → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : ∀ i, (K i : Set (F × ℝ)) = range (γ i) ×ˢ Icc (-1) 1) (P : Fin n → R[X]) :
    threadFamily (thickenedOrientation o) A P (fun (i : Fin n) (q : ℝ × ℝ) => (γ i q.1, q.2)) =
      (List.ofFn fun i =>
        aeval (SkeinModule.mk (thickenedOrientation o) R A (K i)) (P i)).prod := by
  have h : threadFamily (thickenedOrientation o) A P (fun (i : Fin n) (q : ℝ × ℝ) => (γ i q.1, q.2)) =
      threadSum P fun k => SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (fun (i : Fin n) (q : ℝ × ℝ) => (γ i q.1, q.2)) k) := rfl
  rw [h]
  simp only [CableSanity.mk_cable_verticalBand_eq_prod o R A hγ hγp himm hinj hint hK]
  exact threadSum_ofFn_prod_pow P _

end Vertical

/-! ### Threading along a stack in a thickened surface -/

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) {R : Type*} [CommRing R] (A : Rˣ)

/-- **Threading along a stack is the product of the threadings.**  In a thickened surface, push
a family of bands `b` to the positive heights by `(x, t) ↦ (x, exp t)` and a family `b'` to the
negative heights by `(x, t) ↦ (x, -exp (-t))`.  Threading the polynomials `P i` along the bands
of `b` and `Q j` along those of `b'`, in this stacked family, gives the product in the skein
algebra of the threading of the `P i` along `b` and the threading of the `Q j` along `b'`. -/
theorem thread_stack {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ} {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (P : Fin n → R[X]) (Q : Fin n' → R[X]) :
    threadFamily (thickenedOrientation o) A (Fin.append P Q)
        (Fin.append (fun i p => ((b i p).1, Real.exp (b i p).2))
          fun j p => ((b' j p).1, -Real.exp (-(b' j p).2))) =
      threadFamily (thickenedOrientation o) A P b * threadFamily (thickenedOrientation o) A Q b' :=
  threadSum_mk_cable_stack o A hb hb' P Q

/-- The element `p(L)` is multiplicative on stacks: threading one polynomial `p` along all the
bands of a stack of two families gives the product of its threadings along the two families. -/
theorem thread_const_stack {n n' : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ} {b' : Fin n' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b')
    (p : R[X]) :
    thread (thickenedOrientation o) A p
        (Fin.append (fun i p => ((b i p).1, Real.exp (b i p).2))
          fun j p => ((b' j p).1, -Real.exp (-(b' j p).2))) =
      thread (thickenedOrientation o) A p b *
        thread (thickenedOrientation o) A p b' := by
  unfold thread
  rw [← thread_stack o A hb hb']
  congr 1
  funext i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]
  | right j => rw [Fin.append_right]

end Stack

/-! ### Round cylinders in the thickened plane -/

section ThickenedPlane

open CableSanity

variable {R : Type*} [CommRing R]
  (o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) (A : Rˣ)

/-- Threading `X` along both of the two round cylinders gives the class of the framed link made
of the two cylinders, which occupy the heights `[-1, 1]` and `[2, 4]` over the unit circle. -/
theorem thread_X_cyl (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ))
    (hL : (L : Set ((ℝ × ℝ) × ℝ)) =
      {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧ (x.2 ∈ Icc (-1 : ℝ) 1 ∨ x.2 ∈ Icc (2 : ℝ) 4)}) :
    thread o A (X : R[X]) (cyl 2) = SkeinModule.mk o R A L := by
  unfold thread
  have h := thread_X_pow o A (fun _ : Fin 2 => 1) (cyl 2)
  simp only [pow_one] at h
  rw [h]
  congr 1
  refine FramedLink.ext ?_
  ext x
  rw [SetLike.mem_coe, mem_cable_cyl, hL]
  simp only [CableSanity.parallelStrip_one, Fin.exists_fin_two, mem_ofPred_eq, mem_Icc,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, mul_one]
  refine and_congr_right fun _ => or_congr Iff.rfl ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Threading `X ^ 2` along the first of the two round cylinders and `1` along the second gives
the class of the framed link made of two parallel copies of the first cylinder, in the outer
thirds of its heights; the second cylinder is removed. -/
theorem thread_sq_one_cyl (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ))
    (hL : (L : Set ((ℝ × ℝ) × ℝ)) =
      {x | x.1.1 ^ 2 + x.1.2 ^ 2 = 1 ∧
        (x.2 ∈ Icc (-1 : ℝ) (-1 / 3) ∨ x.2 ∈ Icc (1 / 3 : ℝ) 1)}) :
    threadFamily o A (![X ^ 2, 1] : Fin 2 → R[X]) (cyl 2) = SkeinModule.mk o R A L := by
  have hP : (![X ^ 2, 1] : Fin 2 → R[X]) = fun i => X ^ (![2, 0] : Fin 2 → ℕ) i := by
    funext i
    fin_cases i <;> simp
  rw [hP, thread_X_pow]
  congr 1
  refine FramedLink.ext ?_
  ext x
  rw [SetLike.mem_coe, mem_cable_cyl, hL]
  simp [Fin.exists_fin_two, CableSanity.parallelStrip_two, CableSanity.parallelStrip_zero]

/-- For `A ^ 4 = -1`: threading `X ^ 2 - 2` along the first of the two round cylinders and
`X + 3` along the second gives an element in which the empty link has coefficient
`(-2) * 3 = -6`. -/
theorem emptyIndicator_thread_cyl (hA : (A : R) ^ 4 = -1) :
    SkeinModule.emptyIndicator o R A hA
      (threadFamily o A (![X ^ 2 - C 2, X + C 3] : Fin 2 → R[X]) (cyl 2)) = -6 := by
  rw [emptyIndicator_thread o A hA (isBandFamily_cyl 2)]
  simp [Fin.prod_univ_two]
  norm_num

/-- For `A ^ 3 = -1` the augmentation of the same element is the product of the values of the
two polynomials at `A + A⁻¹`. -/
theorem augmentation_thread_cyl (hA : (A : R) ^ 3 = -1) :
    SkeinModule.augmentation o R A hA
      (threadFamily o A (![X ^ 2 - C 2, X + C 3] : Fin 2 → R[X]) (cyl 2)) =
      (((A : R) + ((A⁻¹ : Rˣ) : R)) ^ 2 - 2) * ((A : R) + ((A⁻¹ : Rˣ) : R) + 3) := by
  rw [augmentation_thread o A hA (isBandFamily_cyl 2)]
  simp [Fin.prod_univ_two]

/-- Over the integers modulo `17`, where the unit `2` has fourth power `-1`, the element above is
not zero. -/
theorem thread_cyl_ne_zero_of_pow_four
    (o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) (A : (ZMod 17)ˣ)
    (hA : (A : ZMod 17) = 2) :
    threadFamily o A (![X ^ 2 - C 2, X + C 3] : Fin 2 → (ZMod 17)[X]) (cyl 2) ≠ 0 := by
  intro h
  have h4 : (A : ZMod 17) ^ 4 = -1 := by
    rw [hA]
    decide
  have h1 := emptyIndicator_thread_cyl o A h4
  rw [h, map_zero] at h1
  revert h1
  decide

/-- Over the integers at `A = -1` the augmentation of the element above is
`((-2) ^ 2 - 2) * (-2 + 3) = 2`, so the element is not zero. -/
theorem thread_cyl_ne_zero_of_neg_one
    (o : Manifold.Orientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)) (A : ℤˣ) (hA : A = -1) :
    threadFamily o A (![X ^ 2 - C 2, X + C 3] : Fin 2 → ℤ[X]) (cyl 2) ≠ 0 := by
  subst hA
  intro h
  have h3 : (((-1 : ℤˣ) : ℤ)) ^ 3 = -1 := by norm_num
  have h1 := augmentation_thread_cyl o (-1 : ℤˣ) h3
  rw [h, map_zero] at h1
  norm_num at h1

/-- Threading along a trivial framed knot: in the thickened plane, threading a polynomial `p`
along the round cylinder gives the value of `p` at `-(A² + A⁻²)` times the class of the empty
link. -/
theorem thread_cyl_eq_eval (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (p : R[X]) :
    thread (thickenedOrientation oP) A p (cyl 1) =
      p.eval (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ := by
  have hcyl : (fun _ : Fin 1 => cyl 1 0) = cyl 1 := by
    funext i
    rw [Subsingleton.elim i 0]
  have h := thread_knot (thickenedOrientation oP) A p (cyl 1 0)
  rw [hcyl] at h
  rw [h, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mk_cable_cyl oP R A j, mul_smul]

/-- Threading the `N`-th Chebyshev polynomial along the round cylinder in the thickened plane
gives `(-A²) ^ N + (-A⁻²) ^ N` times the class of the empty link. -/
theorem thread_chebyshev_cyl (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (N : ℕ) :
    thread (thickenedOrientation oP) A (Chebyshev.C R N) (cyl 1) =
      ((-(A : R) ^ 2) ^ N + (-((A⁻¹ : Rˣ) : R) ^ 2) ^ N) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ := by
  have hab : -(A : R) ^ 2 * -((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    have h1 : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
    linear_combination ((A : R) * ((A⁻¹ : Rˣ) : R) + 1) * h1
  rw [thread_cyl_eq_eval,
    show -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) = -(A : R) ^ 2 + -((A⁻¹ : Rˣ) : R) ^ 2 by ring,
    Chebyshev.eval_C_add_of_mul_eq_one hab]

/-- When `A ^ 4` is a primitive `N`-th root of unity, threading the `N`-th Chebyshev polynomial
along the round cylinder in the thickened plane gives `-(ε² + ε⁻²)` times the class of the empty
link, where `ε = A ^ N ^ 2`: the coefficient of a trivial framed knot at the parameter `ε`. -/
theorem thread_chebyshev_cyl_of_isPrimitiveRoot [IsDomain R]
    (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) {N : ℕ} (hN : N ≠ 0)
    (h : IsPrimitiveRoot ((A : R) ^ 4) N) :
    thread (thickenedOrientation oP) A (Chebyshev.C R N) (cyl 1) =
      (-(((A : R) ^ N ^ 2) ^ 2 + (((A⁻¹ : Rˣ) : R) ^ N ^ 2) ^ 2)) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ := by
  rw [thread_cyl_eq_eval, neg_add, ← sub_eq_add_neg, RootOfUnity.eval_C_unknot (by simp) h hN,
    neg_add, ← sub_eq_add_neg]

/-- Threading the Chebyshev polynomial `S_n`, with `S_0 = 1` and `S_1 = X`, along the round
cylinder in the thickened plane gives `(-1) ^ n` times the quantum integer
`[n + 1] = (A ^ (2 * (n + 1)) - A⁻¹ ^ (2 * (n + 1))) / (A ^ 2 - A⁻¹ ^ 2)` times the class of the
empty link; the denominator is cleared here. -/
theorem thread_chebyshev_S_cyl (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (n : ℕ) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
        thread (thickenedOrientation oP) A (Chebyshev.S R n) (cyl 1) =
      ((-1) ^ n * ((A : R) ^ (2 * (n + 1)) - ((A⁻¹ : Rˣ) : R) ^ (2 * (n + 1)))) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ := by
  rw [thread_cyl_eq_eval, smul_smul, neg_add, ← sub_eq_add_neg, mul_comm,
    RootOfUnity.eval_S_unknot (by simp)]

end ThickenedPlane

/-! ### Slope curves of the torus -/

section Torus

open scoped Real

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Threading along a slope curve of the torus with its vertical framing: for coprime `p` and
`q`, threading `P` along the vertical band over the curve `s ↦ (exp (2π i p s), exp (2π i q s))`
of slope `(p, q)` gives the value of `P` at the class of that curve in the skein algebra of the
torus. -/
theorem thread_torus_eq_aeval {p q : ℤ} (h : IsCoprime p q) (P : R[X]) :
    thread (thickenedOrientation Surface.torusOrientation) A P
        (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) =
      aeval (curveClass Surface.torusOrientation R A (torusCurve p q)) P := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  have hK : ((FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (torusCurve p q ×ˢ Icc (-1 : ℝ) 1) :
        FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
          Set ((Circle × Circle) × ℝ)) =
      range (Torus.slopeParam p q) ×ˢ Icc ((0 : ℝ) - 1) (0 + 1) := by
    rw [coe_ofSet_torusCurve_prod_Icc h (by norm_num), range_slopeParam_eq_torusCurve]
    norm_num
  have key := thread_verticalBand_eq_aeval Surface.torusOrientation A
    (Torus.contMDiff_slopeParam p q) (Torus.periodic_slopeParam p q)
    (fun t => Torus.mfderiv_slopeParam_ne_zero hne t)
    (fun t t' e => (Torus.slopeParam_eq_iff h).1 e)
    (fun t => BoundarylessManifold.isInteriorPoint) 0 one_pos hK P
  simpa [Torus.slopeParam, curveClass] using key

/-- Threading the Chebyshev polynomial `T_n`, with `T_0 = 2` and `T_1 = X`, along the curve of
coprime slope `(p, q)` of the torus gives the threaded element `(n p, n q)_T` of Frohman and
Gelca. -/
theorem thread_chebyshev_torus {p q : ℤ} (h : IsCoprime p q) (n : ℕ) :
    thread (thickenedOrientation Surface.torusOrientation) A (Chebyshev.C R n)
        (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) =
      torusThreaded R A (n * p, n * q) := by
  rw [thread_torus_eq_aeval A h]
  have key := torusThreaded_zsmul R A (u := (p, q)) h n
  simpa using key.symm

/-- The product-to-sum formula of Frohman and Gelca for the threaded elements of the torus:
`(p, q)_T * (r, s)_T = A ^ (p s - q r) (p + r, q + s)_T + A ^ (-(p s - q r)) (p - r, q - s)_T`. -/
theorem torusThreaded_mul (p q r s : ℤ) :
    torusThreaded R A (p, q) * torusThreaded R A (r, s) =
      ((A ^ (p * s - q * r) : Rˣ) : R) • torusThreaded R A (p + r, q + s) +
        ((A ^ (-(p * s - q * r)) : Rˣ) : R) • torusThreaded R A (p - r, q - s) :=
  torusThreaded_mul_torusThreaded_of_basis R A
    (fun _ _ _ _ h => curveClass_torusCurve_mul_of_det_eq_one R A h)
    (fun _ _ _ _ h => curveClass_torusCurve_add_mul_sub_of_det_eq_one R A h) p q r s

/-- **Threading a Chebyshev polynomial along a curve of the torus, times a curve meeting it
once.**  Let `p s - q r = 1`.  The threading of `T_N` along the curve of slope `(p, q)`,
multiplied on the right by the class of the curve of slope `(r, s)`, is
`A ^ N [N p + r, N q + s] + A⁻¹ ^ N [N p - r, N q - s]`, the classes of two simple closed
curves. -/
theorem thread_chebyshev_torus_mul_curveClass {p q r s : ℤ} (h : p * s - q * r = 1) (N : ℕ) :
    thread (thickenedOrientation Surface.torusOrientation) A (Chebyshev.C R N)
          (fun (_ : Fin 1) (x : ℝ × ℝ) =>
            ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) *
        curveClass Surface.torusOrientation R A (torusCurve r s) =
      (A : R) ^ N • curveClass Surface.torusOrientation R A (torusCurve (N * p + r) (N * q + s)) +
        ((A⁻¹ : Rˣ) : R) ^ N •
          curveClass Surface.torusOrientation R A (torusCurve (N * p - r) (N * q - s)) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linarith⟩
  have h3 : IsCoprime (N * p + r) (N * q + s) := ⟨-q, p, by linear_combination h⟩
  have h4 : IsCoprime (N * p - r) (N * q - s) := ⟨q, -p, by linear_combination h⟩
  rw [thread_chebyshev_torus A h1, ← torusThreaded_of_isCoprime R A h2,
    ← torusThreaded_of_isCoprime R A h3, ← torusThreaded_of_isCoprime R A h4, torusThreaded_mul,
    show (N : ℤ) * p * s - N * q * r = N by linear_combination (N : ℤ) * h]
  simp

/-- The product in the other order: for `p s - q r = 1`, the class of the curve of slope
`(r, s)` times the threading of `T_N` along the curve of slope `(p, q)` is
`A⁻¹ ^ N [N p + r, N q + s] + A ^ N [N p - r, N q - s]`. -/
theorem curveClass_mul_thread_chebyshev_torus {p q r s : ℤ} (h : p * s - q * r = 1) (N : ℕ) :
    curveClass Surface.torusOrientation R A (torusCurve r s) *
        thread (thickenedOrientation Surface.torusOrientation) A
          (Chebyshev.C R N)
          (fun (_ : Fin 1) (x : ℝ × ℝ) =>
            ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) =
      ((A⁻¹ : Rˣ) : R) ^ N •
          curveClass Surface.torusOrientation R A (torusCurve (N * p + r) (N * q + s)) +
        (A : R) ^ N •
          curveClass Surface.torusOrientation R A (torusCurve (N * p - r) (N * q - s)) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linarith⟩
  have h3 : IsCoprime (N * p + r) (N * q + s) := ⟨-q, p, by linear_combination h⟩
  have h4 : IsCoprime (N * p - r) (N * q - s) := ⟨q, -p, by linear_combination h⟩
  have hn := torusThreaded_neg R A (r - N * p, s - N * q)
  simp only [Prod.neg_mk, neg_sub] at hn
  rw [thread_chebyshev_torus A h1, ← torusThreaded_of_isCoprime R A h2,
    ← torusThreaded_of_isCoprime R A h3, ← torusThreaded_of_isCoprime R A h4, torusThreaded_mul,
    show r * ((N : ℤ) * q) - s * (N * p) = -N by linear_combination -(N : ℤ) * h,
    add_comm r, add_comm s, ← hn]
  simp

/-- **Threaded Chebyshev polynomials are transparent on the torus.**  If `A ^ (2 N) = 1`, the
threading of `T_N` along the curve of slope `(p, q)` of the torus commutes with the class of
every curve meeting that curve once. -/
theorem thread_chebyshev_torus_commute {p q r s : ℤ} (h : p * s - q * r = 1) {N : ℕ}
    (hA : (A : R) ^ (2 * N) = 1) :
    Commute
      (thread (thickenedOrientation Surface.torusOrientation) A
        (Chebyshev.C R N)
        (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)))
      (curveClass Surface.torusOrientation R A (torusCurve r s)) := by
  have hinv : ((A⁻¹ : Rˣ) : R) ^ N = (A : R) ^ N := by
    have h1 : ((A⁻¹ : Rˣ) : R) ^ N * (A : R) ^ N = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    calc ((A⁻¹ : Rˣ) : R) ^ N = ((A⁻¹ : Rˣ) : R) ^ N * (A : R) ^ (2 * N) := by rw [hA, mul_one]
      _ = ((A⁻¹ : Rˣ) : R) ^ N * (A : R) ^ N * (A : R) ^ N := by rw [two_mul, pow_add, mul_assoc]
      _ = (A : R) ^ N := by rw [h1, one_mul]
  rw [Commute, SemiconjBy, thread_chebyshev_torus_mul_curveClass A h,
    curveClass_mul_thread_chebyshev_torus A h, hinv]

/-- **Threaded Chebyshev polynomials are skew-transparent on the torus when `A ^ (2 N) = -1`.**
Then the threading of `T_N` along the curve of slope `(p, q)` anticommutes with the class of
every curve meeting that curve once. -/
theorem thread_chebyshev_torus_anticommute {p q r s : ℤ} (h : p * s - q * r = 1) {N : ℕ}
    (hA : (A : R) ^ (2 * N) = -1) :
    thread (thickenedOrientation Surface.torusOrientation) A
          (Chebyshev.C R N)
          (fun (_ : Fin 1) (x : ℝ × ℝ) =>
            ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) *
        curveClass Surface.torusOrientation R A (torusCurve r s) =
      -(curveClass Surface.torusOrientation R A (torusCurve r s) *
        thread (thickenedOrientation Surface.torusOrientation) A
          (Chebyshev.C R N)
          (fun (_ : Fin 1) (x : ℝ × ℝ) =>
            ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2))) := by
  have hinv : ((A⁻¹ : Rˣ) : R) ^ N = -(A : R) ^ N := by
    have h1 : ((A⁻¹ : Rˣ) : R) ^ N * (A : R) ^ N = 1 := by
      rw [← mul_pow, Units.inv_mul, one_pow]
    calc ((A⁻¹ : Rˣ) : R) ^ N = -(((A⁻¹ : Rˣ) : R) ^ N * (A : R) ^ (2 * N)) := by
          rw [hA, mul_neg, mul_one, neg_neg]
      _ = -(((A⁻¹ : Rˣ) : R) ^ N * (A : R) ^ N * (A : R) ^ N) := by
          rw [two_mul, pow_add, mul_assoc]
      _ = -(A : R) ^ N := by rw [h1, one_mul]
  rw [thread_chebyshev_torus_mul_curveClass A h, curveClass_mul_thread_chebyshev_torus A h, hinv]
  module

/-- **Threading `T_N` turns the skein relation at `A ^ N ^ 2` into a relation among threaded
curves.**  Let `p s - q r = 1`, so that the curves of slopes `(p, q)` and `(r, s)` of the torus
meet once and the skein relation resolves their product into the curves of slopes
`(p + r, q + s)` and `(p - r, q - s)`.  The threadings of `T_N` along these four curves satisfy
the same relation with `A ^ N ^ 2` in the place of `A`, for every `A`. -/
theorem thread_chebyshev_torus_mul_thread {p q r s : ℤ} (h : p * s - q * r = 1) (N : ℕ) :
    thread (thickenedOrientation Surface.torusOrientation) A (Chebyshev.C R N)
          (fun (_ : Fin 1) (x : ℝ × ℝ) =>
            ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) *
        thread (thickenedOrientation Surface.torusOrientation) A
          (Chebyshev.C R N)
          (fun (_ : Fin 1) (x : ℝ × ℝ) =>
            ((Circle.exp (2 * π * r * x.1), Circle.exp (2 * π * s * x.1)), x.2)) =
      (A : R) ^ N ^ 2 •
          thread (thickenedOrientation Surface.torusOrientation) A
            (Chebyshev.C R N)
            (fun (_ : Fin 1) (x : ℝ × ℝ) =>
              ((Circle.exp (2 * π * (p + r : ℤ) * x.1), Circle.exp (2 * π * (q + s : ℤ) * x.1)),
                x.2)) +
        ((A⁻¹ : Rˣ) : R) ^ N ^ 2 •
          thread (thickenedOrientation Surface.torusOrientation) A
            (Chebyshev.C R N)
            (fun (_ : Fin 1) (x : ℝ × ℝ) =>
              ((Circle.exp (2 * π * (p - r : ℤ) * x.1), Circle.exp (2 * π * (q - s : ℤ) * x.1)),
                x.2)) := by
  have h1 : IsCoprime p q := ⟨s, -r, by linarith⟩
  have h2 : IsCoprime r s := ⟨-q, p, by linarith⟩
  have h3 : IsCoprime (p + r) (q + s) := ⟨s, -r, by linear_combination h⟩
  have h4 : IsCoprime (p - r) (q - s) := ⟨s, -r, by linear_combination h⟩
  rw [thread_chebyshev_torus A h1, thread_chebyshev_torus A h2, thread_chebyshev_torus A h3,
    thread_chebyshev_torus A h4, torusThreaded_mul,
    show (N : ℤ) * p * (N * s) - N * q * (N * r) = (N ^ 2 : ℕ) by
      push_cast; linear_combination (N : ℤ) ^ 2 * h,
    ← mul_add, ← mul_add, ← mul_sub, ← mul_sub, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

/-- If `A ^ (2 N) = 1`, the threading of `T_N` along a curve of coprime slope of the torus
commutes with every threaded element `(r, s)_T`. -/
theorem thread_chebyshev_torus_commute_torusThreaded {p q : ℤ} (h : IsCoprime p q) {N : ℕ}
    (hA : (A : R) ^ (2 * N) = 1) (r s : ℤ) :
    Commute
      (thread (thickenedOrientation Surface.torusOrientation) A
        (Chebyshev.C R N)
        (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)))
      (torusThreaded R A (r, s)) := by
  have hn := torusThreaded_neg R A (r - N * p, s - N * q)
  simp only [Prod.neg_mk, neg_sub] at hn
  have hu : A ^ (2 * N) = 1 := Units.ext (by simpa using hA)
  have e : ∀ k : ℤ, A ^ (-(N * k)) = A ^ (N * k) := by
    intro k
    have h2 : A ^ ((N : ℤ) * k) * A ^ ((N : ℤ) * k) = 1 := by
      rw [← zpow_add, show (N : ℤ) * k + N * k = ((2 * N : ℕ) : ℤ) * k by push_cast; ring,
        zpow_mul, zpow_natCast, hu, one_zpow]
    rw [zpow_neg]
    exact inv_eq_of_mul_eq_one_left h2
  rw [Commute, SemiconjBy, thread_chebyshev_torus A h, torusThreaded_mul, torusThreaded_mul,
    show (N : ℤ) * p * s - N * q * r = N * (p * s - q * r) by ring,
    show r * ((N : ℤ) * q) - s * (N * p) = -(N * (p * s - q * r)) by ring, neg_neg, e,
    add_comm r, add_comm s, ← hn, add_comm]

end Torus

/-! ### A band that is not vertical: threading is not evaluation -/

section Twisted

open CableSanity

variable {R : Type*} [CommRing R]

/-- **Threading along a band that is not vertical is not evaluation of the polynomial.**
Threading `X ^ 2` along the band with one full twist around the unit circle of Euclidean 3-space
gives the class of a framed link `L`, the two parallel copies of the band, whose total
self-linking number is `0` modulo `4` because the two copies are linked once.  Evaluation of
`X ^ 2`, the square of the knot, is formed by putting a second copy of the band far above the
first; that framed link has total self-linking number `2`, and `L` is not isotopic to it. -/
theorem thread_sq_twist
    (o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (A : Rˣ) :
    ∃ L : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      thread o A ((X : R[X]) ^ 2) (fun _ : Fin 1 => twist 1) =
          SkeinModule.mk o R A L ∧
        L.selfLinking = 0 ∧
        (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (bandSet (fun _ : Fin 1 => twist 1) ∪ (fun x => x + EuclideanSpace.single 2 10) ''
            bandSet (fun _ : Fin 1 => twist 1))).selfLinking = 2 ∧
        ¬ L.IsotopicB (FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (bandSet (fun _ : Fin 1 => twist 1) ∪ (fun x => x + EuclideanSpace.single 2 10) ''
            bandSet (fun _ : Fin 1 => twist 1))) :=
  ⟨_, thread_X_pow o A (fun _ => 2) _, selfLinking_cable_two_twist_stack.1,
    selfLinking_cable_two_twist_stack.2, not_isotopic_cable_two_twist_stack⟩

end Twisted

/-! ### A band that is not vertical: threading is not evaluation in the skein algebra -/

section PlaneTwist

open CableSanity

variable {R : Type*} [CommRing R]

/-- The band with one full twist around the unit circle, placed in the thickened Euclidean plane:
the point `(x, y, z)` of the band `twist 1` of Euclidean 3-space lies at the height `z` over the
point `(x, y)` of the plane. -/
noncomputable def planeTwist : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun p =>
  (!₂[twist 1 p 0, twist 1 p 1], twist 1 p 2)

/-- The band `planeTwist` is a family of bands of the thickened plane, with one band. -/
theorem isBandFamily_planeTwist :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => planeTwist) :=
  (isBandFamily_twist 1).comp_of_preserves contMDiff_splitEuclidean injective_splitEuclidean
    preserves_splitEuclidean

/-- **Threading is not evaluation of the polynomial when the framing is not vertical.**  In the
skein algebra of the Euclidean plane over a domain, at a primitive twelfth root of unity `A`,
threading `X ^ 2` along the band with one full twist is not the square of the element obtained by
threading `X` along it, which is the class of the framed knot swept out by the band. -/
theorem thread_sq_planeTwist_ne_sq [IsDomain R] {A : Rˣ} (hA : IsPrimitiveRoot A 12) :
    thread (thickenedOrientation (Manifold.Orientation.euclidean 2)) A
        ((X : R[X]) ^ 2) (fun _ : Fin 1 => planeTwist) ≠
      (thread (thickenedOrientation (Manifold.Orientation.euclidean 2)) A
        (X : R[X]) (fun _ : Fin 1 => planeTwist) :
          SkeinAlgebra (Manifold.Orientation.euclidean 2) R A) ^ 2 := by
  have hb₀ := isBandFamily_twist 1
  have hb := isBandFamily_planeTwist
  have hcable : ∀ m : ℕ,
      (cable ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => planeTwist) (fun _ => m) :
        Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) ''
        (cable (𝓡 3) (fun _ : Fin 1 => twist 1) (fun _ => m) :
          Set (EuclideanSpace ℝ (Fin 3))) := by
    intro m
    rw [coe_cable hb, coe_cable hb₀]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨twist 1 (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, rfl⟩
  have hone : (cable (𝓡 3) (fun _ : Fin 1 => twist 1) (fun _ => 1) :
      Set (EuclideanSpace ℝ (Fin 3))) = bandSet (fun _ : Fin 1 => twist 1) :=
    congrArg _ (cable_one hb₀ ⟨_, 1, _, hb₀, rfl⟩ rfl)
  have hK : (FramedLink.ofSet (𝓡 3) (bandSet (fun _ : Fin 1 => twist 1) ∪
      (fun x => x + EuclideanSpace.single 2 10) '' bandSet (fun _ : Fin 1 => twist 1)) :
      Set (EuclideanSpace ℝ (Fin 3))) =
      bandSet (fun _ : Fin 1 => twist 1) ∪
        (fun x => x + EuclideanSpace.single 2 10) '' bandSet (fun _ : Fin 1 => twist 1) := by
    have h1 := CableSanity.coe_ofSet_bandSet (hb₀.append_add_vertical (twist_apply_two_sub_le 1)
      (show (6 : ℝ) < 10 by norm_num))
    rwa [bandSet_append, bandSet_comp (fun x => x + EuclideanSpace.single 2 10)
      (fun _ : Fin 1 => twist 1)] at h1
  have hU := FramedLink.coe_map contMDiff_splitEuclidean injective_splitEuclidean
    preserves_splitEuclidean (FramedLink.ofSet (𝓡 3) (bandSet (fun _ : Fin 1 => twist 1) ∪
      (fun x => x + EuclideanSpace.single 2 10) '' bandSet (fun _ : Fin 1 => twist 1)))
  unfold thread
  rw [thread_X_pow, show (fun _ : Fin 1 => (X : R[X])) = fun _ => X ^ 1 by simp, thread_X_pow,
    pow_two, SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height _ R A (c := 10)
      (U := FramedLink.map (fun p : EuclideanSpace ℝ (Fin 3) =>
        ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) (FramedLink.ofSet (𝓡 3)
          (bandSet (fun _ : Fin 1 => twist 1) ∪
            (fun x => x + EuclideanSpace.single 2 10) '' bandSet (fun _ : Fin 1 => twist 1))))
      ?_ ?_]
  · exact SkeinModule.mk_ne_mk_of_image_splitEuclidean R A (hcable 2) hU
      (mk_cable_two_twist_ne_mk_stack A hA)
  · intro p hp q hq _
    rw [hcable 1, hone] at hp hq
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    have := twist_apply_two_sub_le 1 y hy x hx
    show y 2 < x 2 + 10
    linarith
  · rw [hU, hK, hcable 1, hone, image_union, image_image, image_image, union_comm]
    congr 1
    refine image_congr fun x _ => ?_
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp
    · simp

end PlaneTwist

end Skein.ThreadingSanity
