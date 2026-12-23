/-
Tests for threading a polynomial along a framed link of a thickened surface.
-/
import Canon.Skein.ThreadPolynomial
import Canon.Skein.ChebyshevThreading
import Canon.Skein.Threading.Sanity
import Canon.Lemmas.Skein.Threading

/-!
# Tests for `Skein.threadPolynomial`

The tests write `[K^P]` as the sum over the tuples of multiplicities between `0` and `n` for a
polynomial of degree at most `n`, and as the sum of the `a_i` times the classes of `i` parallel
copies for a framed knot.  They give the first values: threading `x` gives the class of the link,
threading `1` the class of the empty link, threading `x ^ k` the class of `k` parallel copies of
every component, and threading a constant `c` along `l` components gives `c ^ l` times the class
of the empty link.  Threading is linear in the polynomial along a framed knot, and homogeneous of
degree `l` along a link with `l` components, so that it is not additive along two components; along
two components `a + c x` gives four terms.
The element `[K^P]` depends only on the framed link and not on the parametrisation of its bands,
and two linear functionals are evaluated on it.

For a simple closed curve of the surface with its vertical framing, `[K^P]` is the value of `P`
at the class of `K` in the skein algebra, and for disjoint simple closed curves it is the product
of these values; on stacks threading is multiplicative.  Along a trivial framed knot of the
thickened plane `[K^P]` is `P (-(A² + A⁻²))` times the class of the empty link, and along a curve
of coprime slope of the torus it is the value of `P` at the class of the curve.  Along a band with
a full twist in the thickened plane, threading `x ^ 2` does not give the square of the class of
the knot.  Threading the Chebyshev polynomial `T_n` is the Chebyshev threading.
-/

namespace Skein.ThreadPolynomialSanity

open scoped Manifold ContDiff
open Polynomial Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {R : Type*} [CommRing R] (o : Manifold.Orientation I F) (A : Rˣ)

/-! ### The defining sums -/

/-- The sum over the tuples: for `P = a_0 + a_1 x + ⋯ + a_n x ^ n`, the element `[K^P]` is the
sum over all `l`-tuples `(i_1, …, i_l)` with `0 ≤ i_j ≤ n` of `a_(i_1) ⋯ a_(i_l)` times the class
of the link with `i_j` parallel copies of the `j`-th component. -/
theorem threadPolynomial_eq_sum_range [T2Space F] (P : R[X]) (n : ℕ) (hn : P.natDegree ≤ n) {l : ℕ}
    (b : Fin l → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A P b =
      ∑ i ∈ Fintype.piFinset fun _ : Fin l => Finset.range (n + 1),
        (∏ j, P.coeff (i j)) •
          SkeinModule.mk (thickenedOrientation o) R A (cable (I.prod 𝓘(ℝ, ℝ)) b i) :=
  ThreadingSanity.thread_eq_sum_range (thickenedOrientation o) A P n hn b

/-- For a framed knot `K` with band `β`, the element `[K^P]` is the sum of the `a_i` times the
classes of `i` parallel copies of `K`. -/
theorem threadPolynomial_knot [T2Space F] (P : R[X]) (β : ℝ × ℝ → F × ℝ) :
    threadPolynomial o A P (fun _ : Fin 1 => β) =
      P.sum fun i a => a • SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => β) fun _ => i) :=
  thread_knot (thickenedOrientation o) A P β

/-- For a framed knot and a polynomial of degree at most `n`, the sum runs over `0 ≤ i ≤ n`. -/
theorem threadPolynomial_knot_eq_sum_range [T2Space F] (P : R[X]) (n : ℕ) (hn : P.natDegree ≤ n)
    (β : ℝ × ℝ → F × ℝ) :
    threadPolynomial o A P (fun _ : Fin 1 => β) =
      ∑ i ∈ Finset.range (n + 1), P.coeff i • SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => β) fun _ => i) :=
  thread_knot_eq_sum_range (thickenedOrientation o) A P β (n + 1) (Nat.lt_succ_of_le hn)

/-! ### First values -/

/-- Threading along the link without components gives the class of the empty link, the unit of
the skein algebra. -/
theorem threadPolynomial_fin_zero [T2Space F] (P : R[X]) (b : Fin 0 → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A P b = SkeinModule.mk (thickenedOrientation o) R A ∅ :=
  thread_fin_zero (thickenedOrientation o) A _ b

/-- Threading `x` gives the class of the framed link. -/
theorem threadPolynomial_X [T2Space F] {l : ℕ} {b : Fin l → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hK : (K : Set (F × ℝ)) = bandSet b) :
    threadPolynomial o A X b = SkeinModule.mk (thickenedOrientation o) R A K :=
  thread_X (thickenedOrientation o) A hb K hK

/-- Threading the constant polynomial `1` gives the class of the empty link. -/
theorem threadPolynomial_one [T2Space F] {l : ℕ} (b : Fin l → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A 1 b = SkeinModule.mk (thickenedOrientation o) R A ∅ :=
  thread_one (thickenedOrientation o) A b

/-- Threading a constant `c` along a link with `l` components gives `c ^ l` times the class of
the empty link. -/
theorem threadPolynomial_C [T2Space F] (c : R) {l : ℕ} (b : Fin l → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A (C c) b = c ^ l • SkeinModule.mk (thickenedOrientation o) R A ∅ := by
  have h := thread_C (thickenedOrientation o) A (fun _ : Fin l => c) b
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

/-- Threading `x ^ k` gives the class of the link in which every component is replaced by `k`
parallel copies of itself. -/
theorem threadPolynomial_X_pow [T2Space F] (k : ℕ) {l : ℕ} (b : Fin l → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A (X ^ k) b =
      SkeinModule.mk (thickenedOrientation o) R A (cable (I.prod 𝓘(ℝ, ℝ)) b fun _ => k) :=
  thread_X_pow (thickenedOrientation o) A (fun _ => k) b

/-- Threading `x ^ 2 - 2` along a framed knot gives the class of two parallel copies of the knot
minus twice the class of the empty link. -/
theorem threadPolynomial_sq_sub_two_knot [T2Space F] (β : ℝ × ℝ → F × ℝ) :
    threadPolynomial o A (X ^ 2 - 2) (fun _ : Fin 1 => β) =
      SkeinModule.mk (thickenedOrientation o) R A
          (cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => β) fun _ => 2) -
        (2 : R) • SkeinModule.mk (thickenedOrientation o) R A ∅ := by
  have h := ThreadingSanity.thread_knot_chebyshev_two (thickenedOrientation o) A β
  rwa [Chebyshev.C_two] at h

/-! ### Dependence on the polynomial -/

/-- Along a framed knot threading is additive in the polynomial. -/
theorem threadPolynomial_knot_add [T2Space F] (P Q : R[X]) (β : ℝ × ℝ → F × ℝ) :
    threadPolynomial o A (P + Q) (fun _ : Fin 1 => β) =
      threadPolynomial o A P (fun _ : Fin 1 => β) + threadPolynomial o A Q fun _ : Fin 1 => β :=
  thread_knot_add (thickenedOrientation o) A P Q β

/-- Along a link with `l` components threading is homogeneous of degree `l` in the polynomial:
the coefficients of the components are multiplied out. -/
theorem threadPolynomial_smul [T2Space F] (c : R) (P : R[X]) {l : ℕ} (b : Fin l → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A (c • P) b = c ^ l • threadPolynomial o A P b := by
  rw [threadPolynomial_eq_sum_range o A (c • P) P.natDegree (natDegree_smul_le c P),
    threadPolynomial_eq_sum_range o A P P.natDegree le_rfl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  simp only [coeff_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Along two components threading is not additive in the polynomial: when `A ^ 4 = -1` and
`2 ≠ 0` in `R`, threading `1 + 1` gives four times the class of the empty link, and not the sum
of the two threadings of `1`. -/
theorem threadPolynomial_add_ne [T2Space F] (hA : (A : R) ^ 4 = -1) (h2 : (2 : R) ≠ 0)
    (b : Fin 2 → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A (1 + 1) b ≠ threadPolynomial o A 1 b + threadPolynomial o A 1 b := by
  intro h
  have h11 : (1 + 1 : R[X]) = C (2 : R) := by
    rw [one_add_one_eq_two]
    exact (map_ofNat (C : R →+* R[X]) 2).symm
  rw [h11, threadPolynomial_C, threadPolynomial_one] at h
  have h1 := congrArg (SkeinModule.emptyIndicator (thickenedOrientation o) R A hA) h
  rw [map_smul, map_add, SkeinModule.emptyIndicator_mk_empty, smul_eq_mul, mul_one] at h1
  refine h2 ?_
  linear_combination h1

/-! ### Independence of the parametrisation -/

/-- **The element `[K^P]` depends only on the framed link `K`.**  Two families of bands of the
thickened surface of a Hausdorff surface that sweep out the same framed link give the same
element. -/
theorem threadPolynomial_eq_of_bandSet_eq [T2Space F] {l l' : ℕ} {b : Fin l → ℝ × ℝ → F × ℝ}
    {b' : Fin l' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') (h : bandSet b = bandSet b') (P : R[X]) :
    threadPolynomial o A P b' = threadPolynomial o A P b :=
  ThreadingSanity.thread_eq_of_bandSet_eq (thickenedOrientation o) A hb hb' h P

/-- Maps that do not parametrise bands: along constant maps every parallel copy is empty, and the
value is the `l`-th power of the sum of the coefficients of `P` times the class of the empty
link. -/
theorem threadPolynomial_const [T2Space F] (P : R[X]) {l : ℕ} (x : Fin l → F × ℝ) :
    threadPolynomial o A P (fun i _ => x i) =
      P.eval 1 ^ l • SkeinModule.mk (thickenedOrientation o) R A ∅ := by
  have h := ThreadingSanity.thread_const (thickenedOrientation o) A (fun _ : Fin l => P) x
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

/-! ### Two linear functionals -/

/-- For `A ^ 4 = -1` the coefficient of the empty link in `[K^P]`, for a link with `l`
components, is the `l`-th power of the constant term of `P`. -/
theorem emptyIndicator_threadPolynomial [T2Space F] (hA : (A : R) ^ 4 = -1) {l : ℕ}
    {b : Fin l → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (P : R[X]) :
    SkeinModule.emptyIndicator (thickenedOrientation o) R A hA (threadPolynomial o A P b) =
      P.coeff 0 ^ l := by
  have h := emptyIndicator_thread (thickenedOrientation o) A hA hb (fun _ : Fin l => P)
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

/-- For `A ^ 3 = -1` the augmentation, which sends the class of a link with `k` components to
`(A + A⁻¹) ^ k`, takes `[K^P]`, for a link with `l` components, to the `l`-th power of the value
of `P` at `A + A⁻¹`. -/
theorem augmentation_threadPolynomial [T2Space F] (hA : (A : R) ^ 3 = -1) {l : ℕ}
    {b : Fin l → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (P : R[X]) :
    SkeinModule.augmentation (thickenedOrientation o) R A hA (threadPolynomial o A P b) =
      P.eval ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ l := by
  have h := ThreadingSanity.augmentation_thread (thickenedOrientation o) A hA hb
    (fun _ : Fin l => P)
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

/-- For `A ^ 4 = -1` over a nontrivial ring, threading `x` along a framed link with at least one
component does not give the same element as threading `1`. -/
theorem threadPolynomial_X_ne_threadPolynomial_one [T2Space F] [Nontrivial R]
    (hA : (A : R) ^ 4 = -1)
    {l : ℕ} (hl : l ≠ 0) {b : Fin l → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) :
    threadPolynomial o A X b ≠ threadPolynomial o A 1 b :=
  ThreadingSanity.thread_X_ne_thread_one (thickenedOrientation o) A hA hl hb

/-! ### Simple closed curves of the surface with their vertical framing -/

/-- For a simple closed curve `K` of the surface with its vertical framing, the `i` parallel
copies are the power `K ^ i` in the skein algebra, and `[K^P]` is the value of the polynomial `P`
at the class of `K`. -/
theorem threadPolynomial_verticalBand_eq_aeval [T2Space F] {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (m : ℝ) {r : ℝ} (hr : 0 < r) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (m - r) (m + r)) (P : R[X]) :
    threadPolynomial o A P (fun (_ : Fin 1) (q : ℝ × ℝ) => (γ q.1, m + r * q.2)) =
      aeval (SkeinModule.mk (thickenedOrientation o) R A K) P :=
  ThreadingSanity.thread_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK P

/-- For pairwise disjoint simple closed curves `K_1, …, K_l` of the surface with their vertical
framings, `[K^P]` is the product, in the order of the curves, of the values of `P` at the classes
of the `K_j`. -/
theorem threadPolynomial_verticalBand_eq_prod [T2Space F] {l : ℕ} {γ : Fin l → ℝ → F}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t))
    {K : Fin l → FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : ∀ i, (K i : Set (F × ℝ)) = range (γ i) ×ˢ Icc (-1) 1) (P : R[X]) :
    threadPolynomial o A P (fun (i : Fin l) (q : ℝ × ℝ) => (γ i q.1, q.2)) =
      (List.ofFn fun i => aeval (SkeinModule.mk (thickenedOrientation o) R A (K i)) P).prod :=
  ThreadingSanity.thread_verticalBand_eq_prod o A hγ hγp himm hinj hint hK fun _ => P

/-! ### Stacks -/

/-- **Threading is multiplicative on stacks.**  Put the link swept out by `b` above the one swept
out by `b'`; threading `P` along the union gives the product, in the skein algebra, of the
threadings of `P` along the two links. -/
theorem threadPolynomial_stack [T2Space F] {l l' : ℕ} {b : Fin l → ℝ × ℝ → F × ℝ}
    {b' : Fin l' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') (P : R[X]) :
    threadPolynomial o A P
        (Fin.append (fun i p => ((b i p).1, Real.exp (b i p).2))
          fun j p => ((b' j p).1, -Real.exp (-(b' j p).2))) =
      threadPolynomial o A P b * threadPolynomial o A P b' :=
  thread_const_stack o A hb hb' P

/-! ### A link with two components -/

/-- Threading `a + c x` along a framed link with two components gives four terms: `a * a` times
the class of the empty link, `a * c` times the class of each component, and `c * c` times the
class of the link. -/
theorem threadPolynomial_linear_two [T2Space F] (a c : R) (b : Fin 2 → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A (C a + C c * X) b =
      (a * a) • SkeinModule.mk (thickenedOrientation o) R A ∅ +
        (a * c) • SkeinModule.mk (thickenedOrientation o) R A (cable (I.prod 𝓘(ℝ, ℝ)) b ![0, 1]) +
        (a * c) • SkeinModule.mk (thickenedOrientation o) R A (cable (I.prod 𝓘(ℝ, ℝ)) b ![1, 0]) +
        (c * c) • SkeinModule.mk (thickenedOrientation o) R A
          (cable (I.prod 𝓘(ℝ, ℝ)) b ![1, 1]) := by
  have hdeg : (C a + C c * X : R[X]).natDegree ≤ 1 := by
    rw [add_comm]
    exact natDegree_linear_le
  rw [threadPolynomial_eq_sum_range o A _ 1 hdeg]
  have hset : (Fintype.piFinset fun _ : Fin 2 => Finset.range (1 + 1)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  have h0 : cable (I.prod 𝓘(ℝ, ℝ)) b ![0, 0] = ∅ := by
    rw [← cable_zero b]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h0]
  simp [Fin.prod_univ_two, mul_comm a c, add_assoc]

/-! ### The Chebyshev threading -/

/-- Threading the Chebyshev polynomial `T_n`, with `T_0 = 2` and `T_1 = x`, is the Chebyshev
threading `Skein.chebyshevThread` of the framed link in the thickened surface. -/
theorem threadPolynomial_chebyshev [T2Space F] (n : ℕ) {l : ℕ} (b : Fin l → ℝ × ℝ → F × ℝ) :
    threadPolynomial o A (Chebyshev.C R n) b = chebyshevThread (thickenedOrientation o) A n b :=
  rfl

end General

/-! ### A trivial framed knot in the thickened plane -/

section ThickenedPlane

open CableSanity

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- Threading along a trivial framed knot, the round cylinder in the thickened plane, gives the
value of `P` at the value `-(A² + A⁻²)` of the trivial framed knot, times the class of the empty
link. -/
theorem threadPolynomial_cyl (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (P : R[X]) :
    threadPolynomial oP A P (cyl 1) =
      P.eval (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ :=
  ThreadingSanity.thread_cyl_eq_eval A oP P

/-- Over the integers at `A = 1`, where a trivial framed knot has the value `-2`, threading
`x ^ 3 - 3 x + 5` along the trivial framed knot gives `3` times the class of the empty link. -/
theorem threadPolynomial_cubic_cyl (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    threadPolynomial oP (1 : ℤˣ) (X ^ 3 - 3 * X + 5) (cyl 1) =
      (3 : ℤ) • SkeinModule.mk (thickenedOrientation oP) ℤ 1 ∅ := by
  rw [threadPolynomial_cyl]
  congr 1
  norm_num

end ThickenedPlane

/-! ### Curves of the torus -/

section Torus

open scoped Real

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- On the torus, threading `P` along the curve of coprime slope `(p, q)` with its vertical
framing gives the value of `P` at the class of that curve in the skein algebra of the torus. -/
theorem threadPolynomial_torus {p q : ℤ} (h : IsCoprime p q) (P : R[X]) :
    threadPolynomial Surface.torusOrientation A P
        (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) =
      aeval (curveClass Surface.torusOrientation R A (torusCurve p q)) P :=
  ThreadingSanity.thread_torus_eq_aeval A h P

end Torus

/-! ### A band that is not vertical -/

section PlaneTwist

variable {R : Type*} [CommRing R]

/-- **Threading is not the value of the polynomial when the framing is not vertical.**  In the
skein algebra of the Euclidean plane over a domain, at a primitive twelfth root of unity `A`,
threading `x ^ 2` along the knot `K` swept out by the band with one full twist does not give the
square of the class of `K`, which is the result of threading `x`: the two parallel copies of `K`
are linked. -/
theorem threadPolynomial_sq_planeTwist_ne_sq [IsDomain R] {A : Rˣ} (hA : IsPrimitiveRoot A 12) :
    threadPolynomial (Manifold.Orientation.euclidean 2) A ((X : R[X]) ^ 2)
        (fun _ : Fin 1 => ThreadingSanity.planeTwist) ≠
      threadPolynomial (Manifold.Orientation.euclidean 2) A (X : R[X])
        (fun _ : Fin 1 => ThreadingSanity.planeTwist) ^ 2 :=
  ThreadingSanity.thread_sq_planeTwist_ne_sq hA

/-- **Some framed knot of the thickened plane is not threaded by the value of the polynomial.**
Over a domain, at a primitive twelfth root of unity `A`, there is a band of the thickened
Euclidean plane along which threading `x ^ 2` is not the square of threading `x`: copies pushed
off along a framing that is not vertical are linked, while stacked copies are not. -/
theorem exists_threadPolynomial_sq_ne_sq [IsDomain R] {A : Rˣ} (hA : IsPrimitiveRoot A 12) :
    ∃ β : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
      IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => β) ∧
        threadPolynomial (Manifold.Orientation.euclidean 2) A ((X : R[X]) ^ 2)
            (fun _ : Fin 1 => β) ≠
          threadPolynomial (Manifold.Orientation.euclidean 2) A (X : R[X])
            (fun _ : Fin 1 => β) ^ 2 :=
  ⟨_, ThreadingSanity.isBandFamily_planeTwist, threadPolynomial_sq_planeTwist_ne_sq hA⟩

end PlaneTwist

end Skein.ThreadPolynomialSanity
