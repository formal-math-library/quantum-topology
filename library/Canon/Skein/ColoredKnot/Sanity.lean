/-
Tests for a framed knot coloured by a natural number.
-/
import Canon.Skein.ColoredKnot
import Canon.Skein.Threading.Sanity
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for `Skein.coloredKnot`

The tests give the first values: coloured `0` a framed knot is the class of the empty link,
coloured `1` it is the class of the knot, coloured `2` the class of two parallel copies minus the
class of the empty link, and coloured `3` the class of three parallel copies minus twice the
class of the knot.  They write the coloured knot as a sum over the monomials of the polynomial
`e_i`, show that it depends only on the framed knot and not on the parametrisation of its band,
give the value along a map which is not a band, and evaluate two linear functionals on it.

For a simple closed curve `K` of a surface with its vertical framing, where the thickened annulus
around `K` is the solid torus of the source with core `z = K`, the knot coloured `i` is the value
of `e_i` at the class of `K` in the skein algebra, so that the recursion
`e_(i+2) = z e_(i+1) - e_i` holds there; the same holds for the curves of the torus.  Along a
trivial framed knot of the thickened plane the knot coloured `i` is `(-1) ^ i` times the quantum
integer `[i + 1]` times the class of the empty link: it is `(-1) ^ i (i + 1)` over the integers
at `A = -1`, and `A⁴ + 1 + A⁻⁴` for `i = 2` over the field of rational functions in `A`.  Along a
band with a full twist in the thickened plane the knot coloured `2` is not the square of the
class of the knot minus one.
-/

namespace Skein.ColoredKnotSanity

open scoped Manifold ContDiff
open Polynomial Set ThreadingSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-! ### First values -/

/-- `e_0 = ∅`: a framed knot coloured `0` is the class of the empty link. -/
theorem coloredKnot_zero [T2Space M] (β : ℝ × ℝ → M) : coloredKnot o A 0 β = SkeinModule.mk o R A ∅
    := by
  unfold coloredKnot thread
  rw [Nat.cast_zero, Chebyshev.S_zero]
  exact thread_one o A _

/-- `e_1 = z`: a framed knot coloured `1` is the class of the knot. -/
theorem coloredKnot_one [T2Space M] {β : ℝ × ℝ → M} (hb : IsBandFamily I fun _ : Fin 1 => β)
    (K : FramedLink I M) (hK : (K : Set M) = bandSet fun _ : Fin 1 => β) :
    coloredKnot o A 1 β = SkeinModule.mk o R A K := by
  rw [← thread_X o A hb K hK]
  unfold coloredKnot thread
  rw [Nat.cast_one, Chebyshev.S_one]

/-- The knot coloured `i` as a sum: each monomial `c z ^ j` of the polynomial `e_i` is replaced
by `c` times the class of `j` parallel copies of the knot. -/
theorem coloredKnot_eq_sum [T2Space M] (i : ℕ) (β : ℝ × ℝ → M) :
    coloredKnot o A i β =
      (Chebyshev.S R i).sum fun j c =>
        c • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j) :=
  thread_knot o A _ β

/-- `e_2 = z ^ 2 - 1`: a framed knot coloured `2` is the class of two parallel copies of the
knot minus the class of the empty link. -/
theorem coloredKnot_two [T2Space M] (β : ℝ × ℝ → M) :
    coloredKnot o A 2 β =
      SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => 2) -
        SkeinModule.mk o R A ∅ := by
  have h : Chebyshev.S R ((2 : ℕ) : ℤ) = monomial 2 1 + C (-1) := by
    rw [Nat.cast_ofNat, Chebyshev.S_two, ← X_pow_eq_monomial, C_neg, C_1, sub_eq_add_neg]
  rw [coloredKnot_eq_sum, h, sum_add_index (monomial 2 1) (C (-1))
      (fun j a => a • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j))
      (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _),
    sum_monomial_index _ _ (zero_smul R _), sum_C_index (zero_smul R _), one_smul, neg_smul,
    one_smul, cable_zero, ← sub_eq_add_neg]

/-- `e_3 = z ^ 3 - 2 z`: a framed knot coloured `3` is the class of three parallel copies of the
knot minus twice the class of one copy. -/
theorem coloredKnot_three [T2Space M] (β : ℝ × ℝ → M) :
    coloredKnot o A 3 β =
      SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => 3) -
        (2 : R) • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => 1) := by
  have h : Chebyshev.S R ((3 : ℕ) : ℤ) = monomial 3 1 + monomial 1 (-2) := by
    have h3 : ((3 : ℕ) : ℤ) = 1 + 2 := by norm_num
    rw [h3, Chebyshev.S_add_two, show (1 : ℤ) + 1 = 2 by norm_num, Chebyshev.S_two,
      Chebyshev.S_one, ← X_pow_eq_monomial, ← C_mul_X_eq_monomial, C_neg]
    have h2 : (C (2 : R) : R[X]) = 2 := by rw [← Nat.cast_ofNat, C_eq_natCast, Nat.cast_ofNat]
    rw [h2]
    ring
  rw [coloredKnot_eq_sum, h, sum_add_index (monomial 3 1) (monomial 1 (-2))
      (fun j a => a • SkeinModule.mk o R A (cable I (fun _ : Fin 1 => β) fun _ => j))
      (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _),
    sum_monomial_index _ _ (zero_smul R _), sum_monomial_index _ _ (zero_smul R _), one_smul,
    neg_smul, ← sub_eq_add_neg]

/-! ### Independence of the parametrisation, and maps which are not bands -/

/-- **The coloured knot depends only on the framed knot.**  Two parametrisations of the band of
one framed knot of a Hausdorff manifold give the same element for every colour. -/
theorem coloredKnot_eq_of_bandSet_eq [T2Space M] {β β' : ℝ × ℝ → M}
    (hb : IsBandFamily I fun _ : Fin 1 => β) (hb' : IsBandFamily I fun _ : Fin 1 => β')
    (h : (bandSet fun _ : Fin 1 => β) = bandSet fun _ : Fin 1 => β') (i : ℕ) :
    coloredKnot o A i β' = coloredKnot o A i β :=
  thread_eq_of_bandSet_eq o A hb hb' h _

/-- A map that does not parametrise a band: along a constant map every parallel copy is empty,
and the value is the sum of the coefficients of `e_i` times the class of the empty link. -/
theorem coloredKnot_const [T2Space M] (i : ℕ) (x : M) :
    coloredKnot o A i (fun _ => x) = (Chebyshev.S R i).eval 1 • SkeinModule.mk o R A ∅ := by
  have h := thread_const o A (fun _ : Fin 1 => Chebyshev.S R i) fun _ => x
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h

/-! ### Two linear functionals -/

/-- For `A ^ 3 = -1` the augmentation, which sends the class of a link with `k` components to
`(A + A⁻¹) ^ k`, takes a framed knot coloured `i` to the quantum integer
`(A ^ (i + 1) - A⁻¹ ^ (i + 1)) / (A - A⁻¹)`; the denominator is cleared here. -/
theorem augmentation_coloredKnot [T2Space M] (hA : (A : R) ^ 3 = -1) {β : ℝ × ℝ → M}
    (hb : IsBandFamily I fun _ : Fin 1 => β) (i : ℕ) :
    SkeinModule.augmentation o R A hA (coloredKnot o A i β) * ((A : R) - ((A⁻¹ : Rˣ) : R)) =
      (A : R) ^ (i + 1) - ((A⁻¹ : Rˣ) : R) ^ (i + 1) := by
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h := augmentation_thread o A hA hb fun _ : Fin 1 => Chebyshev.S R i
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h
  unfold coloredKnot thread
  rw [h, RootOfUnity.eval_S_add_mul_sub hab]

/-- For `A ^ 4 = -1` the coefficient of the empty link in a framed knot coloured `i` is the
constant term of `e_i`. -/
theorem emptyIndicator_coloredKnot [T2Space M] (hA : (A : R) ^ 4 = -1) {β : ℝ × ℝ → M}
    (hb : IsBandFamily I fun _ : Fin 1 => β) (i : ℕ) :
    SkeinModule.emptyIndicator o R A hA (coloredKnot o A i β) = (Chebyshev.S R i).coeff 0 := by
  have h := emptyIndicator_thread o A hA hb fun _ : Fin 1 => Chebyshev.S R i
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h

/-- For `A ^ 4 = -1` over a nontrivial ring a framed knot coloured `1` is not the knot coloured
`0`: the class of the knot is not the class of the empty link. -/
theorem coloredKnot_one_ne_coloredKnot_zero [T2Space M] [Nontrivial R] (hA : (A : R) ^ 4 = -1)
    {β : ℝ × ℝ → M} (hb : IsBandFamily I fun _ : Fin 1 => β) :
    coloredKnot o A 1 β ≠ coloredKnot o A 0 β := by
  intro h
  have h1 := congrArg (SkeinModule.emptyIndicator o R A hA) h
  rw [emptyIndicator_coloredKnot o A hA hb, emptyIndicator_coloredKnot o A hA hb, Nat.cast_one,
    Nat.cast_zero, Chebyshev.S_one, Chebyshev.S_zero, coeff_X_zero, coeff_one_zero] at h1
  exact zero_ne_one h1

end General

/-! ### Simple closed curves of a surface with their vertical framing -/

section Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {R : Type*} [CommRing R] (o : Manifold.Orientation I F) (A : Rˣ)

/-- For a simple closed curve `K` of an oriented surface with its vertical framing, the `j`
parallel copies are the power `K ^ j` in the skein algebra, and the knot coloured `i` is the
value of the polynomial `e_i` at the class of `K`. -/
theorem coloredKnot_verticalBand_eq_aeval [T2Space F] {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (m : ℝ) {r : ℝ} (hr : 0 < r) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (m - r) (m + r)) (i : ℕ) :
    coloredKnot (thickenedOrientation o) A i (fun q : ℝ × ℝ => (γ q.1, m + r * q.2)) =
      aeval (SkeinModule.mk (thickenedOrientation o) R A K) (Chebyshev.S R i) :=
  thread_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK _

/-- **The recursion of the source.**  For a simple closed curve `K` of a surface with its
vertical framing, `e_(i+2) = z e_(i+1) - e_i` in the skein algebra, with `z` the class of `K`:
the knot coloured `i + 2` is the class of `K` times the knot coloured `i + 1`, minus the knot
coloured `i`. -/
theorem coloredKnot_verticalBand_add_two [T2Space F] {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (m : ℝ) {r : ℝ} (hr : 0 < r) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (m - r) (m + r)) (i : ℕ) :
    (coloredKnot (thickenedOrientation o) A (i + 2) (fun q : ℝ × ℝ => (γ q.1, m + r * q.2)) :
        SkeinAlgebra o R A) =
      SkeinModule.mk (thickenedOrientation o) R A K *
          coloredKnot (thickenedOrientation o) A (i + 1)
            (fun q : ℝ × ℝ => (γ q.1, m + r * q.2)) -
        coloredKnot (thickenedOrientation o) A i (fun q : ℝ × ℝ => (γ q.1, m + r * q.2)) := by
  rw [coloredKnot_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK,
    coloredKnot_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK,
    coloredKnot_verticalBand_eq_aeval o A hγ hγp himm hinj hint m hr hK]
  have h := Chebyshev.S_add_two R (i : ℤ)
  have h' : Chebyshev.S R ((i + 2 : ℕ) : ℤ) =
      X * Chebyshev.S R ((i + 1 : ℕ) : ℤ) - Chebyshev.S R (i : ℤ) := by
    push_cast
    exact h
  rw [h', map_sub, map_mul, aeval_X]

end Vertical

/-! ### A trivial framed knot in the thickened plane -/

section ThickenedPlane

open CableSanity

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- A trivial framed knot, the round cylinder in the thickened plane, coloured `i` is the value
of `e_i` at the value `-(A² + A⁻²)` of the trivial framed knot, times the class of the empty
link. -/
theorem coloredKnot_cyl_eq_eval (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (i : ℕ) :
    coloredKnot (thickenedOrientation oP) A i (cyl 1 0) =
      (Chebyshev.S R i).eval (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ := by
  have hcyl : (fun _ : Fin 1 => cyl 1 0) = cyl 1 := by
    funext j
    rw [Subsingleton.elim j 0]
  unfold coloredKnot thread
  rw [hcyl]
  exact thread_cyl_eq_eval A oP _

/-- **The coloured unknot.**  The trivial framed knot coloured `i` is `(-1) ^ i` times the
quantum integer `[i + 1] = (A ^ (2 (i + 1)) - A⁻¹ ^ (2 (i + 1))) / (A ^ 2 - A⁻¹ ^ 2)` times the
class of the empty link; the denominator is cleared here. -/
theorem coloredKnot_cyl (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (i : ℕ) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • coloredKnot (thickenedOrientation oP) A i (cyl 1 0) =
      ((-1) ^ i * ((A : R) ^ (2 * (i + 1)) - ((A⁻¹ : Rˣ) : R) ^ (2 * (i + 1)))) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ := by
  have hcyl : (fun _ : Fin 1 => cyl 1 0) = cyl 1 := by
    funext j
    rw [Subsingleton.elim j 0]
  unfold coloredKnot thread
  rw [hcyl]
  exact thread_chebyshev_S_cyl A oP i

/-- Over the integers at `A = -1`, where a trivial framed knot has the value `-2`, the trivial
framed knot coloured `i` is `(-1) ^ i (i + 1)` times the class of the empty link. -/
theorem coloredKnot_cyl_neg_one (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (i : ℕ) :
    coloredKnot (thickenedOrientation oP) (-1 : ℤˣ) i (cyl 1 0) =
      ((-1) ^ i * ((i : ℤ) + 1)) • SkeinModule.mk (thickenedOrientation oP) ℤ (-1) ∅ := by
  rw [coloredKnot_cyl_eq_eval]
  congr 1
  have h : (-(((-1 : ℤˣ) : ℤ) ^ 2 + (((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) ^ 2)) = -2 := by
    rw [inv_neg_one]
    norm_num
  rw [h, Chebyshev.S_eval_neg_two, Int.cast_natCast, Int.negOnePow]
  simp [Units.val_pow_eq_pow_val]

/-- The trivial framed knot coloured `2` is `A⁴ + 1 + A⁻⁴` times the class of the empty link. -/
theorem coloredKnot_two_cyl (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    coloredKnot (thickenedOrientation oP) A 2 (cyl 1 0) =
      ((A : R) ^ 4 + 1 + ((A⁻¹ : Rˣ) : R) ^ 4) •
        SkeinModule.mk (thickenedOrientation oP) R A ∅ := by
  rw [coloredKnot_cyl_eq_eval]
  congr 1
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  rw [Nat.cast_ofNat, Chebyshev.S_two, eval_sub, eval_pow, eval_X, eval_one]
  linear_combination (2 * (A : R) * ((A⁻¹ : Rˣ) : R) + 2) * hab

/-- The source's coefficients: over the field of rational functions in `A`, the trivial framed
knot coloured `2` is `A⁴ + 1 + A⁻⁴` times the class of the empty link. -/
theorem coloredKnot_two_cyl_ratFunc (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :
    coloredKnot (thickenedOrientation oP)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) 2 (cyl 1 0) =
      ((RatFunc.X : RatFunc ℚ) ^ 4 + 1 + (RatFunc.X : RatFunc ℚ)⁻¹ ^ 4) •
        SkeinModule.mk (thickenedOrientation oP) (RatFunc ℚ)
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ∅ := by
  rw [coloredKnot_two_cyl]
  rfl

end ThickenedPlane

/-! ### Curves of the torus -/

section Torus

open scoped Real

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- On the torus, the curve of coprime slope `(p, q)` with its vertical framing, coloured `i`, is
the value of `e_i` at the class of the curve in the skein algebra of the torus. -/
theorem coloredKnot_torus {p q : ℤ} (h : IsCoprime p q) (i : ℕ) :
    coloredKnot (thickenedOrientation Surface.torusOrientation) A i
        (fun x : ℝ × ℝ => ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) =
      aeval (curveClass Surface.torusOrientation R A (torusCurve p q)) (Chebyshev.S R i) :=
  thread_torus_eq_aeval A h _

end Torus

/-! ### A band that is not vertical -/

section PlaneTwist

variable {R : Type*} [CommRing R]

/-- **Colouring is not evaluation of `e_i` when the framing is not vertical.**  In the skein
algebra of the Euclidean plane over a domain, at a primitive twelfth root of unity `A`, the knot
swept out by the band with one full twist, coloured `2`, is not the square of the knot coloured
`1` minus one: the two parallel copies of the knot are linked. -/
theorem coloredKnot_two_planeTwist_ne [IsDomain R] {A : Rˣ} (hA : IsPrimitiveRoot A 12) :
    (coloredKnot (thickenedOrientation (Manifold.Orientation.euclidean 2)) A 2 planeTwist :
        SkeinAlgebra (Manifold.Orientation.euclidean 2) R A) ≠
      coloredKnot (thickenedOrientation (Manifold.Orientation.euclidean 2)) A 1 planeTwist ^ 2 -
        1 := by
  intro h
  refine thread_sq_planeTwist_ne_sq (R := R) hA ?_
  unfold thread
  have h2 := coloredKnot_two (thickenedOrientation (Manifold.Orientation.euclidean 2)) A
    planeTwist
  have h1 : coloredKnot (thickenedOrientation (Manifold.Orientation.euclidean 2)) A 1
      planeTwist =
      threadFamily (thickenedOrientation (Manifold.Orientation.euclidean 2)) A
        (fun _ : Fin 1 => (X : R[X])) (fun _ => planeTwist) := by
    unfold coloredKnot thread
    rw [Nat.cast_one, Chebyshev.S_one]
  have h3 := thread_X_pow (thickenedOrientation (Manifold.Orientation.euclidean 2)) A
    (fun _ : Fin 1 => 2) (fun _ : Fin 1 => planeTwist)
  rw [h3, ← h1]
  rw [h2, ← SkeinAlgebra.one_def] at h
  exact sub_left_injective h

end PlaneTwist

end Skein.ColoredKnotSanity
