/-
Tests for the Chebyshev threading of a framed link.
-/
import Canon.Skein.ChebyshevThreading
import Canon.Skein.Threading.Sanity

/-!
# Tests for `Skein.chebyshevThread`

The tests give the first values of the Chebyshev threading: `T_n` of the link without components
is the class of the empty link, `T_0(L)` is `2 ^ l` times the class of the empty link for a link
with `l` components, `T_1(L)` is the class of `L`, and `T_2(K)` is the class of two parallel
copies of the knot `K` minus twice the class of the empty link.  They write `T_n(L)` as the sum
over the multiplicities between `0` and `n`, and as a sum over the monomials of `T_n` for a knot,
show that it depends only on the framed link and not on the parametrisation of its bands, and
evaluate the augmentation on it when `A ^ 3 = -1`.

For a simple closed curve `K` of a surface with its vertical framing, `T_n(K)` is the value of
the polynomial `T_n` at the class of `K` in the skein algebra, so that
`T_(n+2)(K) = K T_(n+1)(K) - T_n(K)`; on stacks the threading is multiplicative.  Along a
trivial framed knot of the thickened plane it is `(-A²) ^ n + (-A⁻²) ^ n` times the class of the
empty link, which is the value `-(ε² + ε⁻²)` of a trivial framed knot at `ε = A ^ n ^ 2` when
`A ^ 4` is a primitive `n`-th root of unity.  On the torus, `T_n` of the curve of a coprime slope
is the threaded element of Frohman and Gelca; the threadings along two curves meeting once
satisfy the skein relation at `A ^ n ^ 2`, and `T_n` of a curve commutes with the curves meeting
it once when `A ^ (2 n) = 1`.  Along a band with a full twist in the thickened plane `T_2` of
the knot is not the value of the polynomial `T_2` at the class of the knot.
-/

namespace Skein.ChebyshevThreadingSanity

open scoped Manifold ContDiff
open Polynomial Set ThreadingSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-! ### First values -/

/-- The Chebyshev threading of the link without components is the class of the empty link, for
every `n`. -/
theorem chebyshevThread_fin_zero [T2Space M] (n : ℕ) (b : Fin 0 → ℝ × ℝ → M) :
    chebyshevThread o A n b = SkeinModule.mk o R A ∅ :=
  thread_fin_zero o A _ b

/-- `T_0 = 2`: the Chebyshev threading `T_0(L)` of a link with `l` components is `2 ^ l` times
the class of the empty link. -/
theorem chebyshevThread_zero [T2Space M] {l : ℕ} (b : Fin l → ℝ × ℝ → M) :
    chebyshevThread o A 0 b = (2 : R) ^ l • SkeinModule.mk o R A ∅ := by
  have h := thread_C o A (fun _ : Fin l => (2 : R)) b
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  unfold chebyshevThread thread
  congr 1
  funext i
  rw [Nat.cast_zero, Chebyshev.C_zero]
  exact (map_ofNat (C : R →+* R[X]) 2).symm

/-- `T_1 = z`: the Chebyshev threading `T_1(L)` is the class of the framed link `L`. -/
theorem chebyshevThread_one [T2Space M] {l : ℕ} {b : Fin l → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (L : FramedLink I M) (hL : (L : Set M) = bandSet b) :
    chebyshevThread o A 1 b = SkeinModule.mk o R A L := by
  rw [← thread_X o A hb L hL]
  unfold chebyshevThread thread
  rw [Nat.cast_one, Chebyshev.C_one]

/-- `T_2 = z ^ 2 - 2`: the Chebyshev threading `T_2(K)` of a knot `K` with band `β` is the class
of two parallel copies of `K` minus twice the class of the empty link. -/
theorem chebyshevThread_two_knot [T2Space M] (β : ℝ × ℝ → M) :
    chebyshevThread o A 2 (fun _ : Fin 1 => β) =
      SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => 2) -
        (2 : R) • SkeinModule.mk o R A ∅ :=
  thread_knot_chebyshev_two o A β

/-! ### The sum over the multiplicities -/

/-- The Chebyshev threading as a sum: with `c i` the coefficient of `z ^ i` in `T_n`, the element
`T_n(L)` is the sum over all multiplicities `j 1, …, j l` between `0` and `n` of the product of
the `c (j i)` times the class of the link with `j i` parallel copies of the `i`-th component. -/
theorem chebyshevThread_eq_sum [T2Space M] (n : ℕ) {l : ℕ} (b : Fin l → ℝ × ℝ → M) :
    chebyshevThread o A n b =
      ∑ j ∈ Fintype.piFinset fun _ : Fin l => Finset.range (n + 1),
        (∏ i, (Chebyshev.C R n).coeff (j i)) • SkeinModule.mk o R A (cable I b j) := by
  by_cases hR : Nontrivial R
  · exact thread_eq_sum_range o A _ n (Chebyshev.natDegree_C_natCast R n).le b
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact thread_eq_sum_range o A _ n (by rw [Subsingleton.elim (Chebyshev.C R n) 0]; simp) b

/-- For a knot `K` with band `β`, the Chebyshev threading replaces each monomial `c z ^ i` of
`T_n` by `c` times the class of `i` parallel copies of `K`. -/
theorem chebyshevThread_knot [T2Space M] (n : ℕ) (β : ℝ × ℝ → M) :
    chebyshevThread o A n (fun _ : Fin 1 => β) =
      (Chebyshev.C R n).sum fun i c =>
        c • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => i) :=
  thread_knot o A _ β

/-! ### Independence of the parametrisation -/

/-- **The Chebyshev threading depends only on the framed link.**  Two families of bands of a
Hausdorff manifold that sweep out the same framed link have the same Chebyshev threading. -/
theorem chebyshevThread_eq_of_bandSet_eq [T2Space M] {l l' : ℕ} {b : Fin l → ℝ × ℝ → M}
    {b' : Fin l' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') (n : ℕ) :
    chebyshevThread o A n b' = chebyshevThread o A n b :=
  thread_eq_of_bandSet_eq o A hb hb' h _

/-- Maps that do not parametrise bands: along constant maps every parallel copy is empty, and the
value is the `l`-th power of the sum of the coefficients of `T_n` times the class of the empty
link. -/
theorem chebyshevThread_const [T2Space M] (n : ℕ) {l : ℕ} (x : Fin l → M) :
    chebyshevThread o A n (fun i _ => x i) =
      (Chebyshev.C R n).eval 1 ^ l • SkeinModule.mk o R A ∅ := by
  have h := thread_const o A (fun _ : Fin l => Chebyshev.C R n) x
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

/-! ### Two linear functionals -/

/-- For `A ^ 3 = -1` the augmentation, which sends the class of a link with `k` components to
`(A + A⁻¹) ^ k`, takes the Chebyshev threading `T_n(L)` of a link with `l` components to
`(A ^ n + A⁻¹ ^ n) ^ l`. -/
theorem augmentation_chebyshevThread [T2Space M] (hA : (A : R) ^ 3 = -1) {l : ℕ}
    {b : Fin l → ℝ × ℝ → M} (hb : IsBandFamily I b) (n : ℕ) :
    SkeinModule.augmentation o R A hA (chebyshevThread o A n b) =
      ((A : R) ^ n + ((A⁻¹ : Rˣ) : R) ^ n) ^ l :=
  augmentation_thread_chebyshev o A hA hb n

/-- For `A ^ 4 = -1` the coefficient of the empty link in the Chebyshev threading `T_n(L)` of a
link with `l` components is the `l`-th power of the constant term of `T_n`. -/
theorem emptyIndicator_chebyshevThread [T2Space M] (hA : (A : R) ^ 4 = -1) {l : ℕ}
    {b : Fin l → ℝ × ℝ → M} (hb : IsBandFamily I b) (n : ℕ) :
    SkeinModule.emptyIndicator o R A hA (chebyshevThread o A n b) =
      (Chebyshev.C R n).coeff 0 ^ l := by
  have h := emptyIndicator_thread o A hA hb (fun _ : Fin l => Chebyshev.C R n)
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h

/-- For `A ^ 4 = -1` over a nontrivial ring, `T_1(L)` of a framed link with at least one
component is not the class of the empty link. -/
theorem chebyshevThread_one_ne_mk_empty [T2Space M] [Nontrivial R] (hA : (A : R) ^ 4 = -1) {l : ℕ}
    (hl : l ≠ 0) {b : Fin l → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    chebyshevThread o A 1 b ≠ SkeinModule.mk o R A ∅ := by
  have h := thread_X_ne_thread_one o A hA hl hb
  rw [thread_one] at h
  unfold chebyshevThread thread
  rwa [Nat.cast_one, Chebyshev.C_one]

end General

/-! ### Simple closed curves of a surface with their vertical framing -/

section Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {R : Type*} [CommRing R] (o : Manifold.Orientation I F) (A : Rˣ)

/-- For a simple closed curve `K` of an oriented surface with its vertical framing, the `i`
parallel copies are the power `K ^ i` in the skein algebra, and the Chebyshev threading is the
value of the polynomial `T_n` at the class of `K`. -/
theorem chebyshevThread_verticalBand_eq_aeval [T2Space F] {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (m : ℝ) {r : ℝ} (hr : 0 < r) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (m - r) (m + r)) (n : ℕ) :
    chebyshevThread (thickenedOrientation o) A n
        (fun (_ : Fin 1) (q : ℝ × ℝ) => (γ q.1, m + r * q.2)) =
      aeval (SkeinModule.mk (thickenedOrientation o) R A K) (Chebyshev.C R n) :=
  thread_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK _

/-- The recursion of the Chebyshev polynomials for a simple closed curve `K` of a surface with its
vertical framing: `T_(n+2)(K) = K T_(n+1)(K) - T_n(K)` in the skein algebra. -/
theorem chebyshevThread_verticalBand_add_two [T2Space F] {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (m : ℝ) {r : ℝ} (hr : 0 < r) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (m - r) (m + r)) (n : ℕ) :
    (chebyshevThread (thickenedOrientation o) A (n + 2)
        (fun (_ : Fin 1) (q : ℝ × ℝ) => (γ q.1, m + r * q.2)) : SkeinAlgebra o R A) =
      SkeinModule.mk (thickenedOrientation o) R A K *
          chebyshevThread (thickenedOrientation o) A (n + 1)
            (fun (_ : Fin 1) (q : ℝ × ℝ) => (γ q.1, m + r * q.2)) -
        chebyshevThread (thickenedOrientation o) A n
          (fun (_ : Fin 1) (q : ℝ × ℝ) => (γ q.1, m + r * q.2)) := by
  rw [chebyshevThread_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK,
    chebyshevThread_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK,
    chebyshevThread_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK]
  have h := Chebyshev.C_add_two R (n : ℤ)
  have h' : Chebyshev.C R ((n + 2 : ℕ) : ℤ) =
      X * Chebyshev.C R ((n + 1 : ℕ) : ℤ) - Chebyshev.C R (n : ℤ) := by
    push_cast
    exact h
  rw [h', map_sub, map_mul, aeval_X]

end Vertical

/-! ### Stacks in a thickened surface -/

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) {R : Type*} [CommRing R] (A : Rˣ)

/-- **The Chebyshev threading is multiplicative on stacks.**  In a thickened surface, put the
link swept out by `b` above the one swept out by `b'`; the Chebyshev threading of the union is
the product, in the skein algebra, of the Chebyshev threadings of the two links. -/
theorem chebyshevThread_stack [T2Space F] {l l' : ℕ} {b : Fin l → ℝ × ℝ → F × ℝ}
    {b' : Fin l' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') (n : ℕ) :
    chebyshevThread (thickenedOrientation o) A n
        (Fin.append (fun i p => ((b i p).1, Real.exp (b i p).2))
          fun j p => ((b' j p).1, -Real.exp (-(b' j p).2))) =
      (chebyshevThread (thickenedOrientation o) A n b : SkeinAlgebra o R A) *
        chebyshevThread (thickenedOrientation o) A n b' :=
  thread_const_stack o A hb hb' _

end Stack

/-! ### A trivial framed knot in the thickened plane -/

section ThickenedPlane

open CableSanity

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The Chebyshev threading of a trivial framed knot, the round cylinder in the thickened plane,
is `(-A²) ^ n + (-A⁻²) ^ n` times the class of the empty link: the value of `T_n` at the value
`-(A² + A⁻²)` of the trivial framed knot. -/
theorem chebyshevThread_cyl (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (n : ℕ) :
    chebyshevThread (thickenedOrientation oP) A n (cyl 1) =
      ((-(A : R) ^ 2) ^ n + (-((A⁻¹ : Rˣ) : R) ^ 2) ^ n) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ :=
  thread_chebyshev_cyl A oP n

/-- When `A ^ 4` is a primitive `n`-th root of unity, the Chebyshev threading `T_n` of a trivial
framed knot is `-(ε² + ε⁻²)` times the class of the empty link, where `ε = A ^ n ^ 2`: the value
of a trivial framed knot at the parameter `ε`. -/
theorem chebyshevThread_cyl_of_isPrimitiveRoot [IsDomain R]
    (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) {n : ℕ} (hn : n ≠ 0)
    (h : IsPrimitiveRoot ((A : R) ^ 4) n) :
    chebyshevThread (thickenedOrientation oP) A n (cyl 1) =
      (-(((A : R) ^ n ^ 2) ^ 2 + (((A⁻¹ : Rˣ) : R) ^ n ^ 2) ^ 2)) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ :=
  thread_chebyshev_cyl_of_isPrimitiveRoot A oP hn h

/-- Over the integers at `A = -1`, where a trivial framed knot has the value `-2`, the Chebyshev
threading `T_3` of the trivial framed knot is `-2` times the class of the empty link:
`T_3 (-2) = (-2) ^ 3 - 3 (-2) = -2`. -/
theorem chebyshevThread_three_cyl (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    chebyshevThread (thickenedOrientation oP) (-1 : ℤˣ) 3 (cyl 1) =
      (-2 : ℤ) • SkeinModule.mk (thickenedOrientation oP) ℤ (-1) ∅ := by
  rw [chebyshevThread_cyl]
  congr 1

end ThickenedPlane

/-! ### Curves of the torus -/

section Torus

open scoped Real

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- On the torus, the Chebyshev threading `T_n` of the curve of coprime slope `(p, q)` with its
vertical framing is the threaded element `(n p, n q)_T` of Frohman and Gelca. -/
theorem chebyshevThread_torus {p q : ℤ} (h : IsCoprime p q) (n : ℕ) :
    chebyshevThread (thickenedOrientation Surface.torusOrientation) A n
        (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) =
      torusThreaded R A (n * p, n * q) :=
  thread_chebyshev_torus A h n

/-- **Chebyshev threading turns the skein relation at `A ^ n ^ 2` into a relation among threaded
curves.**  Let `p s - q r = 1`, so that the curves of slopes `(p, q)` and `(r, s)` of the torus
meet once and their product is resolved into the curves of slopes `(p + r, q + s)` and
`(p - r, q - s)`.  The Chebyshev threadings `T_n` of these four curves satisfy the same relation
with `A ^ n ^ 2` in the place of `A`. -/
theorem chebyshevThread_torus_mul {p q r s : ℤ} (h : p * s - q * r = 1) (n : ℕ) :
    (chebyshevThread (thickenedOrientation Surface.torusOrientation) A n
          (fun (_ : Fin 1) (x : ℝ × ℝ) =>
            ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) :
          SkeinAlgebra Surface.torusOrientation R A) *
        chebyshevThread (thickenedOrientation Surface.torusOrientation) A n
          (fun (_ : Fin 1) (x : ℝ × ℝ) =>
            ((Circle.exp (2 * π * r * x.1), Circle.exp (2 * π * s * x.1)), x.2)) =
      (A : R) ^ n ^ 2 •
          chebyshevThread (thickenedOrientation Surface.torusOrientation) A n
            (fun (_ : Fin 1) (x : ℝ × ℝ) =>
              ((Circle.exp (2 * π * (p + r : ℤ) * x.1), Circle.exp (2 * π * (q + s : ℤ) * x.1)),
                x.2)) +
        ((A⁻¹ : Rˣ) : R) ^ n ^ 2 •
          chebyshevThread (thickenedOrientation Surface.torusOrientation) A n
            (fun (_ : Fin 1) (x : ℝ × ℝ) =>
              ((Circle.exp (2 * π * (p - r : ℤ) * x.1), Circle.exp (2 * π * (q - s : ℤ) * x.1)),
                x.2)) :=
  thread_chebyshev_torus_mul_thread A h n

/-- **The Chebyshev threading is transparent on the torus.**  If `A ^ (2 n) = 1`, the Chebyshev
threading `T_n` of the curve of slope `(p, q)` commutes with the class of every curve meeting
that curve once. -/
theorem chebyshevThread_torus_commute {p q r s : ℤ} (h : p * s - q * r = 1) {n : ℕ}
    (hA : (A : R) ^ (2 * n) = 1) :
    Commute
      (chebyshevThread (thickenedOrientation Surface.torusOrientation) A n
        (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) :
        SkeinAlgebra Surface.torusOrientation R A)
      (curveClass Surface.torusOrientation R A (torusCurve r s)) :=
  thread_chebyshev_torus_commute A h hA

end Torus

/-! ### A band that is not vertical -/

section PlaneTwist

variable {R : Type*} [CommRing R]

/-- **The Chebyshev threading is not the value of the polynomial when the framing is not
vertical.**  In the skein algebra of the Euclidean plane over a domain, at a primitive twelfth
root of unity `A`, the Chebyshev threading `T_2(K)` of the knot `K` swept out by the band with one
full twist is not `T_1(K) ^ 2 - 2`: the two parallel copies of `K` are linked. -/
theorem chebyshevThread_two_planeTwist_ne [IsDomain R] {A : Rˣ} (hA : IsPrimitiveRoot A 12) :
    (chebyshevThread (thickenedOrientation (Manifold.Orientation.euclidean 2)) A 2
        (fun _ : Fin 1 => planeTwist) : SkeinAlgebra (Manifold.Orientation.euclidean 2) R A) ≠
      chebyshevThread (thickenedOrientation (Manifold.Orientation.euclidean 2)) A 1
          (fun _ : Fin 1 => planeTwist) ^ 2 - 2 := by
  intro h
  refine thread_sq_planeTwist_ne_sq (R := R) hA ?_
  unfold thread
  have h2 := chebyshevThread_two_knot (thickenedOrientation (Manifold.Orientation.euclidean 2))
    A planeTwist
  have h1 : chebyshevThread (thickenedOrientation (Manifold.Orientation.euclidean 2)) A 1
      (fun _ : Fin 1 => planeTwist) =
      threadFamily (thickenedOrientation (Manifold.Orientation.euclidean 2)) A
        (fun _ : Fin 1 => (X : R[X])) (fun _ => planeTwist) := by
    unfold chebyshevThread thread
    rw [Nat.cast_one, Chebyshev.C_one]
  have h3 := thread_X_pow (thickenedOrientation (Manifold.Orientation.euclidean 2)) A
    (fun _ : Fin 1 => 2) (fun _ : Fin 1 => planeTwist)
  rw [h3, ← h1]
  have h4 : (2 : R) • SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2))
      R A ∅ = (2 : SkeinAlgebra (Manifold.Orientation.euclidean 2) R A) := by
    rw [← SkeinAlgebra.one_def, ofNat_smul_eq_nsmul, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [h2, h4] at h
  exact sub_left_injective h

end PlaneTwist

end Skein.ChebyshevThreadingSanity
