/-
Tests for the unified invariant as a coloured Jones polynomial of a surgery link.
-/
import Canon.WRT.UnifiedSurgery
import Canon.ColoredJones.LinkFunction.Sanity
import Canon.ColoredJones.MultilinearExtension.Sanity
import Canon.HabiroRing.Taylor
import Canon.Kirby.Admissible.Sanity
import Canon.Kirby.Surgery.Sanity
import Canon.Knot.SelfLinking.Sanity
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.Braid.FramedMarkov
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.FramedNormalized
import Canon.Lemmas.ColoredJones.TrefoilCyclotomic
import Canon.Lemmas.HabiroRing.Injective
import Canon.Lemmas.HabiroRing.SeriesSum
import Canon.Lemmas.HabiroRing.ShiftedPochhammer
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.QuantumSl2.HabiroPChebyshev
import Canon.Lemmas.WRT.CompletedColour
import Canon.Manifold3.HomologySphere.Sanity

/-!
# Tests for `WRT.IsUnifiedSurgeryValue` and its helpers

Classes of Laurent polynomials (`WRT.IsLaurentClass`):

* a polynomial in `q = A⁴` has the class of the corresponding element of the Habiro ring, the
  element `q⁻¹ = A⁻⁴` has the class of the inverse of `q`, and the class modulo `(q)_n` is
  unique; sums, products and powers have the sums, products and powers of the classes; the
  element `A⁴` does not have the class of the inverse `∑ₙ qⁿ (q)_n` of `q`;
* modulo `(q)_0 = 1` there is only the condition of being a Laurent polynomial;
* the elements `A` and `1 / 2` of `ℚ(A)` have no class.

The coloured Jones polynomial with colours in `ℚ(A)[V₁]` (`WRT.coloredJonesAt`):

* on the classes `V_n = S_n(V₁)` it is the coloured Jones function of the framed link at
  `T = A⁻¹`; it is linear over `ℚ(A)` in each colour, and it depends only on the isotopy class
  of the framed link; with all colours `1` it is `1`;
* the unknot with framing `0` has the value `y(v + v⁻¹)` on a colour `y`, with `v = A²`;
* framing: a kink multiplies the value on `V_n` by `A^(±(n² + 2n)) = v^{±n(n+2)/2}`;
* chirality: the right-handed trefoil with framing `0` has the value `[2] (q⁻¹ + q⁻³ - q⁻⁴)` on
  `V_1`, with `q = A⁴`.

Coloured Jones polynomials with colours in the completion (`WRT.IsCompletedJonesValue`):

* a framed link has at most one value for given colours, and isotopic framed links have the
  same values; the link without components has the value `1`;
* the unknot with framing `0` has the value `k` for the natural number `k` as colour, the value
  `q^k` for the scalar `q^k` of `P̂`, and the value `1`, neither `0` nor `q`, for a twist element;
* Habiro's series (10.3): if the coloured Jones polynomials of a framed knot `K` have the
  cyclotomic expansion `J_K(V_n) = ∑ₖ {n+k+1}{n+k}⋯{n-k+1} c_k / {1}` with Laurent polynomials
  `c_k` in `q`, then the value of `K` with the twist element `ω_s` as colour is the sum
  `∑ₖ (-s)^k q^{-e_k} c_k (q^{k+1}; q)_{k+1} / (1 - q)`, with `e_k = k(k+1)/2` for `s = 1` and
  `e_k = k(k+2)` for `s = -1`; every coefficient of the twist element occurs in it;
* the unknot, with `c = (1, 0, 0, …)`, gets the sum `1` of this series, the value of the direct
  computation; the figure-eight knot, with `c_k = 1`, gets
  `∑ₖ (-s)^k q^{-e_k} (q^{k+1}; q)_{k+1} / (1 - q)`, whose expansion at `q = 1` is
  `1 + 6 s (q - 1) + ⋯`; so the two twist elements give different values on the figure-eight
  knot, and not the value of the unknot.

Links prepared for the twist colours (`WRT.IsTwistLink`):

* the closed braid of a word with exponent sum `0` whose closure is a knot, with the vertical
  field and the sign `s`, is its knot with framing `-s` prepared for the twist colours; so is
  the round circle for the unknot with framing `-s`, and not for the unknot with framing `s`;
* the signs are minus the framings, and every component has framing `0`; the unknot with one
  kink is not a link prepared for the twist colours;
* a framed link has one preparation up to isotopy of framed links.

The formula for the unified invariant (`WRT.IsUnifiedSurgeryValue`):

* the 3-sphere has the value `1`, computed on the unknot with framing `1` or `-1`, step by
  step, and on the link without components, in the variables `q = A⁴` and `T = A⁻¹`;
* formula (10.3) for a knot: surgery with framing `-s = ∓1` on a knot with the cyclotomic
  coefficients `c_k` gives an integral homology sphere with the value
  `∑ₖ (-s)^k q^{-e_k} c_k (q^{k+1}; q)_{k+1} / (1 - q)`, and on this framed knot the formula has
  no other value, whatever framed knot of `ℝ³` prepares it;
* surgery with framing `-s = ∓1` on the figure-eight knot gives an integral homology sphere
  with the value `∑ₖ (-s)^k q^{-e_k} (q^{k+1}; q)_{k+1} / (1 - q)`; such manifolds exist; the
  coefficient of `q - 1` of the value at `q = 1` is `6 s`;
* the Poincaré sphere: the left-handed trefoil has `c_k = (-1)^k q^{k(k+3)/2}`, and surgery
  with framing `-1` on it gives an integral homology sphere with the value
  `∑ₖ q^k (q^{k+1}; q)_{k+1} / (1 - q)`, whose expansion at `q = 1` is `1 - 6 (q - 1) + ⋯`;
  surgery with framing `1` on it has the value of the surgery with framing `-1` on the
  figure-eight knot;
* the orientation: the same manifold with the opposite orientation is obtained by surgery with
  framing `1` on the mirror image, a right-handed trefoil, with `c_k = (-1)^k q^{-k(k+3)/2}`, and
  has the value `∑ₖ (-1)^k q^{-k(3k+7)/2} (q^{k+1}; q)_{k+1} / (1 - q)`, whose expansion at
  `q = 1` is `1 + 6 (q - 1) + ⋯`: another value than for the given orientation;
* the formula on a link: the coloured Jones polynomial, with the twist colours, of a
  preparation of an admissible framed link is a value for the integral homology sphere obtained
  by surgery on the link; it does not depend on the preparation, so that on a given framed
  link the formula has at most one value;
* a manifold with a value is an integral homology sphere obtained by surgery on an admissible
  framed link: Euclidean space and real projective space have none;
* a value of `(M, o)` is a value of every oriented manifold related to it by an
  orientation-preserving diffeomorphism.
-/

namespace WRT

open Polynomial Metric ColoredJones
open scoped Manifold ContDiff LaurentPolynomial

/-! ### Classes of Laurent polynomials -/

section LaurentClass

/-- A polynomial `g(q)` in `q = A⁴` with integer coefficients has, modulo every `(q)_n`, the
class of the element `g` of the Habiro ring. -/
theorem isLaurentClass_aeval (n : ℕ) (g : ℤ[X]) :
    IsLaurentClass n (aeval ((bracketVariable : RatFunc ℚ) ^ 4) g)
      (HabiroRingB.ofPolynomial g) :=
  ⟨0, g, by simp, by simp⟩

/-- The element `1` of `ℚ(A)` has the class of `1`. -/
theorem isLaurentClass_one (n : ℕ) : IsLaurentClass n 1 1 :=
  ⟨0, 1, by simp, by simp⟩

/-- The element `0` of `ℚ(A)` has the class of `0`. -/
theorem isLaurentClass_zero_zero (n : ℕ) : IsLaurentClass n 0 0 :=
  ⟨0, 0, by simp, by simp⟩

/-- An integer has the class of that integer. -/
theorem isLaurentClass_intCast (n : ℕ) (z : ℤ) :
    IsLaurentClass n (z : RatFunc ℚ) (z : HabiroRingB) := by
  have h := isLaurentClass_aeval n (z : ℤ[X])
  rwa [map_intCast, map_intCast] at h

/-- The element `q⁻¹ = A⁻⁴` of `ℚ(A)` has the class of the inverse of `q` in the Habiro ring. -/
theorem isLaurentClass_inv {J : HabiroRingB} (hJ : HabiroRingB.ofPolynomial X * J = 1) (n : ℕ) :
    IsLaurentClass n ((bracketVariable : RatFunc ℚ) ^ 4)⁻¹ J := by
  refine ⟨1, 1, ?_, ?_⟩
  · rw [mul_one, inv_mul_cancel₀ (pow_ne_zero _ bracketVariable.ne_zero), map_one]
  · rw [pow_one, hJ, map_one, map_one]

/-- The class modulo `(q)_n` of an element of `ℚ(A)` is unique. -/
theorem IsLaurentClass.proj_eq {n : ℕ} {x : RatFunc ℚ} {J J' : HabiroRingB}
    (h : IsLaurentClass n x J) (h' : IsLaurentClass n x J') :
    HabiroRingB.proj n J = HabiroRingB.proj n J' := by
  obtain ⟨e, g, h1, h2⟩ := h
  obtain ⟨e', g', h1', h2'⟩ := h'
  exact proj_eq_of_mul_pow_eq_aeval h1 h2 h1' h2'

/-- The condition sees the element of the Habiro ring only modulo `(q)_n`. -/
theorem IsLaurentClass.of_proj_eq {n : ℕ} {x : RatFunc ℚ} {J J' : HabiroRingB}
    (h : IsLaurentClass n x J) (hJ : HabiroRingB.proj n J = HabiroRingB.proj n J') :
    IsLaurentClass n x J' := by
  obtain ⟨e, g, h1, h2⟩ := h
  exact ⟨e, g, h1, by rw [map_mul, ← hJ, ← map_mul, h2]⟩

/-- Modulo `(q)_0 = 1` every element of the Habiro ring is a class of every polynomial in `q`:
the condition is only that of being a Laurent polynomial in `q`. -/
theorem isLaurentClass_zero (g : ℤ[X]) (J : HabiroRingB) :
    IsLaurentClass 0 (aeval ((bracketVariable : RatFunc ℚ) ^ 4) g) J := by
  refine ⟨0, g, by simp, ?_⟩
  have h1 : HabiroRingB.qPochhammer 0 = 1 := by simp [HabiroRingB.qPochhammer]
  have hs : Subsingleton (ℤ[X] ⧸ Ideal.span {HabiroRingB.qPochhammer 0}) := by
    rw [h1, Ideal.span_singleton_one]
    exact Ideal.Quotient.subsingleton_iff.2 rfl
  exact Subsingleton.elim _ _

/-- The variable `A` itself is not a Laurent polynomial in `q = A⁴`: it has no class. -/
theorem not_isLaurentClass_bracketVariable (n : ℕ) (J : HabiroRingB) :
    ¬IsLaurentClass n (bracketVariable : RatFunc ℚ) J := by
  rintro ⟨e, g, h1, -⟩
  rw [← pow_succ'] at h1
  have := four_dvd_of_pow_eq_aeval h1
  omega

/-- The element `1 / 2` of `ℚ(A)` has no class: its coefficient is not an integer. -/
theorem not_isLaurentClass_half (n : ℕ) (J : HabiroRingB) :
    ¬IsLaurentClass n (2⁻¹ : RatFunc ℚ) J := by
  rintro ⟨e, g, h1, -⟩
  have h2 : (X : ℤ[X]) ^ e = 2 * g := by
    refine aeval_bracketVariable_pow_injective (k := 4) (by norm_num) ?_
    simp only [map_mul, map_pow, aeval_X, map_ofNat]
    rw [← h1, pow_mul]
    ring
  have h3 := congrArg (fun f : ℤ[X] => f.coeff e) h2
  simp only [coeff_X_pow, if_true] at h3
  rw [show (2 : ℤ[X]) = C 2 from rfl, coeff_C_mul] at h3
  omega

/-- The element `q = A⁴` of `ℚ(A)` does not have the class of the inverse `∑ₙ qⁿ (q)_n` of `q`
modulo `(q)_2`: the variable of the Habiro ring is `A⁴`, not `A⁻⁴`. -/
theorem not_isLaurentClass_ofSeries :
    ¬IsLaurentClass 2 ((bracketVariable : RatFunc ℚ) ^ 4)
      (HabiroRingB.ofSeries fun n => X ^ n) := by
  intro h
  have h' := isLaurentClass_aeval 2 X
  rw [aeval_X] at h'
  have h1 := congrArg (fun z => HabiroRingB.proj 2 (HabiroRingB.ofPolynomial X) * z) (h.proj_eq h')
  simp only [← map_mul] at h1
  rw [HabiroRingB.ofPolynomial_X_mul_ofSeries_X_pow, map_one, HabiroRingB.proj_ofPolynomial,
    ← map_one (Ideal.Quotient.mk _), eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
  refine not_qPochhammer_two_dvd (a := 2) (b := 0) two_ne_zero ?_
  rw [pow_zero, pow_two]
  exact h1

/-- The class of a sum is the sum of the classes. -/
theorem IsLaurentClass.add {n : ℕ} {x y : RatFunc ℚ} {J J' : HabiroRingB}
    (h : IsLaurentClass n x J) (h' : IsLaurentClass n y J') :
    IsLaurentClass n (x + y) (J + J') := by
  obtain ⟨e, g, h1, h2⟩ := h
  obtain ⟨e', g', h1', h2'⟩ := h'
  refine ⟨e + e', X ^ e' * g + X ^ e * g', ?_, ?_⟩
  · simp only [map_add, map_mul, map_pow, aeval_X]
    rw [← h1, ← h1']
    ring
  · have e1 : HabiroRingB.ofPolynomial X ^ (e + e') * (J + J') =
        HabiroRingB.ofPolynomial X ^ e' * (HabiroRingB.ofPolynomial X ^ e * J) +
          HabiroRingB.ofPolynomial X ^ e * (HabiroRingB.ofPolynomial X ^ e' * J') := by
      ring
    rw [e1, map_add, map_mul _ (HabiroRingB.ofPolynomial X ^ e'),
      map_mul _ (HabiroRingB.ofPolynomial X ^ e) (HabiroRingB.ofPolynomial X ^ e' * J'), h2, h2',
      ← map_pow, ← map_pow, HabiroRingB.proj_ofPolynomial, HabiroRingB.proj_ofPolynomial,
      ← map_mul, ← map_mul, ← map_add]

/-- The class of a product is the product of the classes. -/
theorem IsLaurentClass.mul {n : ℕ} {x y : RatFunc ℚ} {J J' : HabiroRingB}
    (h : IsLaurentClass n x J) (h' : IsLaurentClass n y J') :
    IsLaurentClass n (x * y) (J * J') := by
  obtain ⟨e, g, h1, h2⟩ := h
  obtain ⟨e', g', h1', h2'⟩ := h'
  refine ⟨e + e', g * g', ?_, ?_⟩
  · rw [map_mul, ← h1, ← h1']
    ring
  · have e1 : HabiroRingB.ofPolynomial X ^ (e + e') * (J * J') =
        HabiroRingB.ofPolynomial X ^ e * J * (HabiroRingB.ofPolynomial X ^ e' * J') := by
      ring
    rw [e1, map_mul, h2, h2', ← map_mul]

/-- The class of a power is the power of the class. -/
theorem IsLaurentClass.pow {n : ℕ} {x : RatFunc ℚ} {J : HabiroRingB}
    (h : IsLaurentClass n x J) (k : ℕ) : IsLaurentClass n (x ^ k) (J ^ k) := by
  induction k with
  | zero => simpa using isLaurentClass_one n
  | succ k ih => simpa [pow_succ] using ih.mul h

/-- The class of a finite sum is the sum of the classes. -/
theorem isLaurentClass_sum {n : ℕ} {ι : Type*} (s : Finset ι) {x : ι → RatFunc ℚ}
    {J : ι → HabiroRingB} (h : ∀ i ∈ s, IsLaurentClass n (x i) (J i)) :
    IsLaurentClass n (∑ i ∈ s, x i) (∑ i ∈ s, J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurentClass_zero_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Every element of the ring `ℤ[q, q⁻¹]` of scalars of Habiro's ring `P`, with `q = A⁴`, has a
class in the Habiro ring, modulo every `(q)_n`. -/
theorem exists_isLaurentClass_of_mem_qLaurentSubalgebra {c : RatFunc ℚ}
    (hc : c ∈ QuantumSl2.qLaurentSubalgebra (bracketVariable ^ 2 : (RatFunc ℚ)ˣ)) :
    ∃ Λ : HabiroRingB, ∀ n, IsLaurentClass n c Λ := by
  have hq : ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 =
      (bracketVariable : RatFunc ℚ) ^ 4 := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]
  unfold QuantumSl2.qLaurentSubalgebra at hc
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · refine ⟨HabiroRingB.ofPolynomial X, fun n => ?_⟩
      have h := isLaurentClass_aeval n X
      rwa [aeval_X, ← hq] at h
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨HabiroRingB.ofSeries fun n => X ^ n, fun n => ?_⟩
      rw [hq]
      exact isLaurentClass_inv HabiroRingB.ofPolynomial_X_mul_ofSeries_X_pow n
  | algebraMap z =>
    exact ⟨(z : HabiroRingB), fun n => by simpa using isLaurentClass_intCast n z⟩
  | add x y _ _ hx hy =>
    obtain ⟨Λ, hΛ⟩ := hx
    obtain ⟨Λ', hΛ'⟩ := hy
    exact ⟨Λ + Λ', fun n => (hΛ n).add (hΛ' n)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Λ, hΛ⟩ := hx
    obtain ⟨Λ', hΛ'⟩ := hy
    exact ⟨Λ * Λ', fun n => (hΛ n).mul (hΛ' n)⟩

end LaurentClass

/-! ### The coloured Jones polynomial in `ℚ(A)` -/

section ColoredJonesAt

variable {m : ℕ}

/-- On the classes `V_{n_1}, …, V_{n_m}`, the Chebyshev polynomials `S_{n_i}(V₁)`, the value is
the coloured Jones function of the framed link at the dimensions `n_i + 1`, at `T = A⁻¹`. -/
theorem coloredJonesAt_classes (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (n : Fin m → ℕ) :
    coloredJonesAt K (fun i => Chebyshev.S (RatFunc ℚ) (n i)) =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
        (linkFunction K fun i => n i + 1) := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹).toAlgebra
  exact MultilinearExtensionSanity.multilinearExtension_classes
    (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)) K n

/-- The value is additive in each colour. -/
theorem coloredJonesAt_update_add (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (y : Fin m → (RatFunc ℚ)[X]) (i : Fin m) (x x' : (RatFunc ℚ)[X]) :
    coloredJonesAt K (Function.update y i (x + x')) =
      coloredJonesAt K (Function.update y i x) + coloredJonesAt K (Function.update y i x') := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹).toAlgebra
  exact MultilinearExtensionSanity.multilinearExtension_update_add
    (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)) K y i x x'

/-- The value is homogeneous over `ℚ(A)` in each colour. -/
theorem coloredJonesAt_update_smul (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (y : Fin m → (RatFunc ℚ)[X]) (i : Fin m) (c : RatFunc ℚ) (x : (RatFunc ℚ)[X]) :
    coloredJonesAt K (Function.update y i (C c * x)) =
      c * coloredJonesAt K (Function.update y i x) := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹).toAlgebra
  have h := MultilinearExtensionSanity.multilinearExtension_update_smul (B := RatFunc ℚ)
    (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)) K y i
    (⟨c, Subring.mem_top c⟩ : (⊤ : Subring (RatFunc ℚ))) x
  have e : (⟨c, Subring.mem_top c⟩ : (⊤ : Subring (RatFunc ℚ))) • x = C c * x := by
    rw [Subring.smul_def, smul_eq_C_mul]
  rw [e] at h
  exact h

/-- Isotopic framed links have the same values. -/
theorem coloredJonesAt_eq_of_isotopic {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (h : K.IsotopicB K') (y : Fin m → (RatFunc ℚ)[X]) :
    coloredJonesAt K y = coloredJonesAt K' y := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹).toAlgebra
  exact MultilinearExtensionSanity.multilinearExtension_eq_of_isotopic
    (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)) h y

end ColoredJonesAt

/-! ### Framed knots: the linear form and Habiro's basis -/

section KnotForm

/-- The coloured Jones polynomial of a framed knot as a linear form on `ℚ(A)[V₁]`. -/
noncomputable def knotForm (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    (RatFunc ℚ)[X] →ₗ[RatFunc ℚ] RatFunc ℚ where
  toFun y := coloredJonesAt K fun _ => y
  map_add' x x' := by
    have e : ∀ z : (RatFunc ℚ)[X],
        Function.update (fun _ : Fin 1 => (0 : (RatFunc ℚ)[X])) 0 z = fun _ => z := fun z => by
      funext j
      rw [Subsingleton.elim j 0, Function.update_self]
    have h := coloredJonesAt_update_add K (fun _ => 0) 0 x x'
    rwa [e, e, e] at h
  map_smul' c x := by
    have e : ∀ z : (RatFunc ℚ)[X],
        Function.update (fun _ : Fin 1 => (0 : (RatFunc ℚ)[X])) 0 z = fun _ => z := fun z => by
      funext j
      rw [Subsingleton.elim j 0, Function.update_self]
    have h := coloredJonesAt_update_smul K (fun _ => 0) 0 c x
    rw [e, e] at h
    rw [smul_eq_C_mul, RingHom.id_apply, smul_eq_mul]
    exact h

theorem knotForm_apply (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (y : (RatFunc ℚ)[X]) :
    knotForm K y = coloredJonesAt K fun _ => y :=
  rfl

/-- On the class `V_n` the form is the coloured Jones function of the knot at the dimension
`n + 1`, at `T = A⁻¹`. -/
theorem knotForm_chebyshev {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {J : (Fin 1 → ℕ) → ℤ[T;T⁻¹]} (hJ : IsColoredJonesFunction K J) (n : ℕ) :
    knotForm K (Chebyshev.S (RatFunc ℚ) n) =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
        (J fun _ => n + 1) := by
  have h := coloredJonesAt_classes K fun _ => n
  rw [MultilinearExtensionSanity.linkFunction_eq hJ] at h
  exact h

/-- A knot that is the closed braid of a word whose permutation is a single cycle has, with the
vertical field, the quantum trace of the word as its coloured Jones function. -/
theorem isColoredJonesFunction_of_isClosedBraid_knot
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hK : Braid.IsClosedBraid w K.toLink) (hb : K.IsBlackboard)
    (hw : ∀ k k', (Braid.strandPerm w).SameCycle k k') :
    IsColoredJonesFunction K fun n => quantumTraceB w fun _ => n 0 := by
  obtain ⟨f, hf⟩ := id hK
  exact isColoredJonesFunction_of_isClosedBraid hK hb (fun _ => 0)
    (fun k k' => iff_of_true rfl (hw k k'))
    (fun k => exists_apply_eq_of_isClosedBraidFrom hf (hw (f 0) k))

/-- At `T = A⁻¹` the element `{j} = T^{2j} - T^{-2j}` of the coloured Jones function is minus
the element `{j} = v^j - v^{-j}` for `v = A²`. -/
theorem eval₂_brace (j : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹ (brace j) =
      -balancedNum (bracketVariable ^ 2) j := by
  have e1 : (bracketVariable⁻¹ : (RatFunc ℚ)ˣ) ^ (2 * j) = (bracketVariable ^ 2) ^ (-j) := by
    rw [inv_zpow', ← zpow_natCast bracketVariable 2, ← zpow_mul]
    congr 1
    push_cast
    ring
  have e2 : (bracketVariable⁻¹ : (RatFunc ℚ)ˣ) ^ (-(2 * j)) = (bracketVariable ^ 2) ^ j := by
    rw [inv_zpow', ← zpow_natCast bracketVariable 2, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [brace, map_sub, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T, e1, e2, balancedNum]
  ring

/-- The element `{1} = v - v⁻¹`, `v = A²`, is not `0`. -/
theorem balancedNum_one_ne_zero : balancedNum (bracketVariable ^ 2 : (RatFunc ℚ)ˣ) 1 ≠ 0 :=
  QuantumSl2.balancedNum_ne_zero _ not_isOfFinOrder_bracketVariable_sq one_ne_zero

/-- At `T = A⁻¹` the quantum integer `[N]` of the coloured Jones function becomes
`{N} / {1}` for `v = A²`. -/
theorem eval₂_qInt (N : ℤ) :
    LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
        (QuantumGroup.qInt v N) =
      (balancedNum (bracketVariable ^ 2) 1)⁻¹ * balancedNum (bracketVariable ^ 2) N := by
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹)
    (brace_eq_qInt N)
  have h1 : (LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) = brace 1 := by
    rw [brace]
    norm_num
  rw [map_mul, h1, eval₂_brace, eval₂_brace] at h
  have hne := balancedNum_one_ne_zero
  field_simp
  linear_combination h

/-- The two algebra structures of `ℚ(A)` over the integers give the same values of polynomials
with integer coefficients. -/
theorem aeval_toIntAlgebra (x : RatFunc ℚ) (g : ℤ[X]) :
    @aeval ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra (RatFunc ℚ)) x g = aeval x g := by
  have h : Ring.toIntAlgebra (RatFunc ℚ) = RatFunc.instAlgebraOfPolynomial ℚ ℤ :=
    Subsingleton.elim _ _
  rw [h]

/-- The hypothesis on a framed knot `K` that its coloured Jones polynomials have the cyclotomic
expansion with the coefficients `c_k`: for every `n`,
`J_K(V_n) = ∑_{k ≤ n} {n+k+1}{n+k}⋯{n-k+1} c_k / {1}`, with `{j} = v^j - v^{-j}` and `v = A²`.
For the unknot `c_0 = 1` and `c_k = 0` for `k ≥ 1`; for the figure-eight knot `c_k = 1`. -/
def HasCyclotomicCoefficients (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (c : ℕ → RatFunc ℚ) : Prop :=
  ∀ n : ℕ, knotForm K (Chebyshev.S (RatFunc ℚ) n) = ∑ k ∈ Finset.range (n + 1),
    balancedFallingProd (bracketVariable ^ 2) ((n + k + 1 : ℕ) : ℤ) (2 * k + 1) *
      ((balancedNum (bracketVariable ^ 2) 1)⁻¹ * c k)

theorem two_mul_mul_three_mul_add_five_div_two (k : ℕ) :
    2 * (k * (3 * k + 5) / 2) = k * (3 * k + 5) := by
  refine Nat.mul_div_cancel' (even_iff_two_dvd.1 ?_)
  rcases Nat.even_or_odd k with h | h
  · exact h.mul_right _
  · exact Even.mul_left (by
      rcases h with ⟨m, rfl⟩
      exact ⟨3 * m + 4, by ring⟩) _

theorem two_mul_mul_add_three_div_two (k : ℕ) : 2 * (k * (k + 3) / 2) = k * (k + 3) := by
  refine Nat.mul_div_cancel' (even_iff_two_dvd.1 ?_)
  rcases Nat.even_or_odd k with h | h
  · exact h.mul_right _
  · exact Even.mul_left (by
      rcases h with ⟨m, rfl⟩
      exact ⟨m + 2, by ring⟩) _

theorem two_mul_mul_succ_div_two (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.1 (Nat.even_mul_succ_self k))

theorem two_mul_mul_pred_div_two (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.1 (Nat.even_mul_pred_self k))

/-- **The values on Habiro's basis.**  For a framed knot with the cyclotomic coefficients `c_k`,
`J_K(P_k') = {2k+1}{2k}⋯{k+1} c_k / {1} = (-1)^k v^{-k(3k+5)/2} c_k (q^{k+1}; q)_{k+1} / (1 - q)`,
with `v = A²` and `q = A⁴`. -/
theorem HasCyclotomicCoefficients.knotForm_habiroPPrime
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {c : ℕ → RatFunc ℚ}
    (hK : HasCyclotomicCoefficients K c) (k : ℕ) :
    knotForm K (QuantumSl2.habiroPPrime (bracketVariable ^ 2) k) *
        (bracketVariable : RatFunc ℚ) ^ (k * (3 * k + 5)) =
      (-1) ^ k * aeval ((bracketVariable : RatFunc ℚ) ^ 4) (HabiroRingB.shiftedPochhammer k) *
        c k := by
  have h1 := QuantumSl2.map_habiroPPrime_of_map_chebyshev_S (bracketVariable ^ 2)
    not_isOfFinOrder_bracketVariable_sq (knotForm K)
    (fun k => (balancedNum (bracketVariable ^ 2 : (RatFunc ℚ)ˣ) 1)⁻¹ * c k)
    (fun n => by simpa only [smul_eq_mul] using hK n) k
  have h2 := HabiroRingB.balancedFallingProd_mul_pow_eq (bracketVariable ^ 2 : (RatFunc ℚ)ˣ) k
  rw [Units.val_pow_eq_pow_val, ← pow_mul, two_mul_mul_three_mul_add_five_div_two, ← pow_mul,
    show (2 * 2 : ℕ) = 4 from rfl, aeval_toIntAlgebra] at h2
  have hne := balancedNum_one_ne_zero
  rw [h1, smul_eq_mul]
  calc balancedFallingProd (bracketVariable ^ 2) ((2 * k + 1 : ℕ) : ℤ) (k + 1) *
        ((balancedNum (bracketVariable ^ 2) 1)⁻¹ * c k) *
        (bracketVariable : RatFunc ℚ) ^ (k * (3 * k + 5))
      = balancedFallingProd (bracketVariable ^ 2) ((2 * k + 1 : ℕ) : ℤ) (k + 1) *
          (bracketVariable : RatFunc ℚ) ^ (k * (3 * k + 5)) *
          ((balancedNum (bracketVariable ^ 2) 1)⁻¹ * c k) := by ring
    _ = _ := by
        rw [h2]
        field_simp

/-! ### The terms of Habiro's series for a knot -/

/-- The `k`-th term `(-s)^k q^{-e} (q^{k+1}; q)_{k+1} / (1 - q)` of Habiro's series (10.3) for
the twist element `ω_s` on a knot, an element of the Habiro ring: `e = k(k+1)/2` for `s = 1` and
`e = k(k+2)` for `s = -1`, and `q⁻¹ = ∑ₙ qⁿ (q)_n`.  In the field `ℚ(A)` this is the element
`s^k v^{s k(k+3)/2} {2k+1}{2k}⋯{k+1} / {1}` of the source. -/
noncomputable def twistTerm (s : ℤˣ) (k : ℕ) : HabiroRingB :=
  ((-(s : ℤ) : ℤ) : HabiroRingB) ^ k *
    (HabiroRingB.ofSeries fun n => X ^ n) ^ (if s = 1 then k * (k + 1) / 2 else k * (k + 2)) *
      HabiroRingB.ofPolynomial (HabiroRingB.shiftedPochhammer k)

/-- The `k`-th term vanishes modulo `(q)_n` for `n ≤ k`, so that the series has a sum. -/
theorem proj_twistTerm_mul (s : ℤˣ) (Cc : ℕ → HabiroRingB) (k n : ℕ) (h : n ≤ k) :
    HabiroRingB.proj n (twistTerm s k * Cc k) = 0 := by
  have h0 : HabiroRingB.proj n (HabiroRingB.ofPolynomial (HabiroRingB.shiftedPochhammer k)) =
      0 := by
    rw [HabiroRingB.proj_ofPolynomial, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact HabiroRingB.qPochhammer_dvd_shiftedPochhammer h
  rw [twistTerm, map_mul, map_mul, h0, mul_zero, zero_mul]

/-- Habiro's series (10.3) for a knot with the twist element `ω_s`:
`∑ₖ (-s)^k q^{-e_k} C_k (q^{k+1}; q)_{k+1} / (1 - q)` in the Habiro ring, for coefficients `C_k`
in the Habiro ring, with `e_k = k(k+1)/2` for `s = 1` and `e_k = k(k+2)` for `s = -1`. -/
noncomputable def twistSeries (s : ℤˣ) (Cc : ℕ → HabiroRingB) : HabiroRingB :=
  HabiroRingB.seriesSum (fun k => twistTerm s k * Cc k) (proj_twistTerm_mul s Cc)

/-- **The value of a term of the twist element.**  For a framed knot with the cyclotomic
coefficients `c_k`, whose classes in the Habiro ring are `C_k`, the coloured Jones polynomial of
the `k`-th term `s^k v^{s k(k+3)/2} P_k'` of the twist element `ω_s` has, modulo every `(q)_n`,
the class of the `k`-th term of Habiro's series times `C_k`. -/
theorem HasCyclotomicCoefficients.isLaurentClass_twist
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {c : ℕ → RatFunc ℚ}
    (hK : HasCyclotomicCoefficients K c) {Cc : ℕ → HabiroRingB}
    (hc : ∀ k n, IsLaurentClass n (c k) (Cc k)) (s : ℤˣ) (k n : ℕ) :
    IsLaurentClass n
      (knotForm K (C (((s : ℤ) : RatFunc ℚ) ^ k *
          ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
            ((s : ℤ) * ((k * (k + 3) / 2 : ℕ) : ℤ))) *
        QuantumSl2.habiroPPrime (bracketVariable ^ 2) k))
      (twistTerm s k * Cc k) := by
  have h1 := hK.knotForm_habiroPPrime k
  have hA : (bracketVariable : RatFunc ℚ) ≠ 0 := bracketVariable.ne_zero
  have key : knotForm K (C (((s : ℤ) : RatFunc ℚ) ^ k *
          ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
            ((s : ℤ) * ((k * (k + 3) / 2 : ℕ) : ℤ))) *
        QuantumSl2.habiroPPrime (bracketVariable ^ 2) k) =
      ((-(s : ℤ) : ℤ) : RatFunc ℚ) ^ k *
        (((bracketVariable : RatFunc ℚ) ^ 4)⁻¹) ^
          (if s = 1 then k * (k + 1) / 2 else k * (k + 2)) *
        aeval ((bracketVariable : RatFunc ℚ) ^ 4) (HabiroRingB.shiftedPochhammer k) * c k := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul, Units.val_pow_eq_pow_val]
    have h2 : knotForm K (QuantumSl2.habiroPPrime (bracketVariable ^ 2) k) =
        (-1) ^ k * aeval ((bracketVariable : RatFunc ℚ) ^ 4) (HabiroRingB.shiftedPochhammer k) *
          c k * ((bracketVariable : RatFunc ℚ) ^ (k * (3 * k + 5)))⁻¹ := by
      rw [← h1]
      field_simp
    rw [h2]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [if_pos rfl, Units.val_one, one_mul, zpow_natCast, ← pow_mul, two_mul_mul_add_three_div_two,
        inv_pow, ← pow_mul]
      have e1 : 4 * (k * (k + 1) / 2) = 2 * (k * (k + 1)) := by
        have h := two_mul_mul_succ_div_two k
        omega
      have e2 : k * (3 * k + 5) = k * (k + 3) + 2 * (k * (k + 1)) := by ring
      rw [e1, e2, pow_add]
      push_cast
      field_simp
      ring
    · rw [if_neg (by decide), Units.val_neg, Units.val_one, neg_mul, one_mul, zpow_neg,
        zpow_natCast, ← pow_mul, two_mul_mul_add_three_div_two, inv_pow, ← pow_mul]
      have e2 : 4 * (k * (k + 2)) = k * (k + 3) + k * (3 * k + 5) := by ring
      have e3 : (-1 : RatFunc ℚ) ^ k * (-1) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      rw [e2, pow_add]
      push_cast
      rw [one_pow, one_mul, mul_inv]
      linear_combination (((bracketVariable : RatFunc ℚ) ^ (k * (k + 3)))⁻¹ *
        ((bracketVariable : RatFunc ℚ) ^ (k * (3 * k + 5)))⁻¹ *
        aeval ((bracketVariable : RatFunc ℚ) ^ 4) (HabiroRingB.shiftedPochhammer k) * c k) * e3
  rw [key, twistTerm]
  exact ((((isLaurentClass_intCast n _).pow k).mul
    ((isLaurentClass_inv HabiroRingB.ofPolynomial_X_mul_ofSeries_X_pow n).pow _)).mul
    (isLaurentClass_aeval n _)).mul (hc k n)

end KnotForm

section CyclotomicSeries

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {c : ℕ → RatFunc ℚ}
  {Cc : ℕ → HabiroRingB}

/-- For a framed knot with cyclotomic coefficients whose classes lie in the Habiro ring, the
coloured Jones polynomial of `P̃_m'` is a Laurent polynomial in `q` that vanishes modulo `(q)_n`
for `n ≤ m`: it is `(-1)^m q^{-m(m+1)} c_m (q^{m+1}; q)_{m+1} / (1 - q)`. -/
theorem HasCyclotomicCoefficients.isLaurentClass_habiroPTilde
    (hK : HasCyclotomicCoefficients K c) (hc : ∀ k n, IsLaurentClass n (c k) (Cc k))
    {n m : ℕ} (hn : n ≤ m) :
    IsLaurentClass n (knotForm K (QuantumSl2.habiroPTilde (bracketVariable ^ 2) m)) 0 := by
  have h1 := hK.knotForm_habiroPPrime m
  have hA : (bracketVariable : RatFunc ℚ) ≠ 0 := bracketVariable.ne_zero
  have key : knotForm K (QuantumSl2.habiroPTilde (bracketVariable ^ 2) m) =
      ((-1 : ℤ) : RatFunc ℚ) ^ m * (((bracketVariable : RatFunc ℚ) ^ 4)⁻¹) ^ (m * (m + 1)) *
        aeval ((bracketVariable : RatFunc ℚ) ^ 4) (HabiroRingB.shiftedPochhammer m) * c m := by
    rw [QuantumSl2.habiroPTilde, ← smul_eq_C_mul, map_smul, smul_eq_mul,
      Units.val_pow_eq_pow_val, ← pow_mul, two_mul_mul_pred_div_two]
    have h2 : knotForm K (QuantumSl2.habiroPPrime (bracketVariable ^ 2) m) =
        (-1) ^ m * aeval ((bracketVariable : RatFunc ℚ) ^ 4) (HabiroRingB.shiftedPochhammer m) *
          c m * ((bracketVariable : RatFunc ℚ) ^ (m * (3 * m + 5)))⁻¹ := by
      rw [← h1]
      field_simp
    have e2 : 4 * (m * (m + 1)) = m * (m - 1) + m * (3 * m + 5) := by
      rcases m with _ | m
      · rfl
      · rw [Nat.add_sub_cancel]
        ring
    rw [h2, inv_pow, ← pow_mul, e2, pow_add, mul_inv]
    push_cast
    ring
  rw [key]
  have h3 := (((isLaurentClass_intCast n (-1)).pow m).mul
    ((isLaurentClass_inv HabiroRingB.ofPolynomial_X_mul_ofSeries_X_pow n).pow (m * (m + 1)))).mul
    (isLaurentClass_aeval n (HabiroRingB.shiftedPochhammer m)) |>.mul (hc m n)
  refine h3.of_proj_eq ?_
  have h0 : HabiroRingB.proj n (HabiroRingB.ofPolynomial (HabiroRingB.shiftedPochhammer m)) =
      0 := by
    rw [HabiroRingB.proj_ofPolynomial, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact HabiroRingB.qPochhammer_dvd_shiftedPochhammer hn
  rw [map_mul, map_mul, h0, mul_zero, zero_mul, map_zero]

/-- For such a knot the coloured Jones polynomial of an element of `P_N` is a Laurent polynomial
in `q` that vanishes modulo `(q)_n` for `n ≤ N`. -/
theorem HasCyclotomicCoefficients.isLaurentClass_of_mem_pFiltration
    (hK : HasCyclotomicCoefficients K c) (hc : ∀ k n, IsLaurentClass n (c k) (Cc k))
    {n N : ℕ} (hn : n ≤ N) {r : (RatFunc ℚ)[X]}
    (hr : r ∈ QuantumSl2.pFiltration (bracketVariable ^ 2 : (RatFunc ℚ)ˣ) N) :
    IsLaurentClass n (knotForm K r) 0 := by
  unfold QuantumSl2.pFiltration at hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    exact hK.isLaurentClass_habiroPTilde hc (hn.trans hm)
  | zero =>
    rw [map_zero]
    exact isLaurentClass_zero_zero n
  | add x y _ _ hx hy =>
    rw [map_add]
    simpa using hx.add hy
  | smul a x _ hx =>
    obtain ⟨Λ, hΛ⟩ := exists_isLaurentClass_of_mem_qLaurentSubalgebra a.2
    have e : a • x = (a : RatFunc ℚ) • x := rfl
    rw [e, map_smul, smul_eq_mul]
    simpa using (hΛ n).mul hx

/-- **Habiro's series for a knot.**  Let the framed knot `K` have the cyclotomic coefficients
`c_k`, Laurent polynomials in `q` with classes `C_k` in the Habiro ring.  Then the coloured
Jones polynomial of `K` with the twist element `ω_s` as colour is the sum `twistSeries s C` of
the series `∑ₖ (-s)^k q^{-e_k} C_k (q^{k+1}; q)_{k+1} / (1 - q)`, with `e_k = k(k+1)/2` for
`s = 1` and `e_k = k(k+2)` for `s = -1`: the series (10.3) of the source,
`∑ₖ s^k v^{s k(k+3)/2} ({2k+1}{2k}⋯{k+1} / {1}) c_k`. -/
theorem HasCyclotomicCoefficients.isCompletedJonesValue_twistSeries
    (hK : HasCyclotomicCoefficients K c) (hc : ∀ k n, IsLaurentClass n (c k) (Cc k)) (s : ℤˣ) :
    IsCompletedJonesValue K
      (fun _ => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq s) (twistSeries s Cc) := by
  intro n
  refine ⟨n, fun p hp => ?_⟩
  have hfil : (p 0 : (RatFunc ℚ)[X]) - ∑ k ∈ Finset.range n,
      C ((((s : ℤ) : RatFunc ℚ)) ^ k * ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          ((s : ℤ) * ((k * (k + 3) / 2 : ℕ) : ℤ))) *
        QuantumSl2.habiroPPrime (bracketVariable ^ 2) k ∈
      QuantumSl2.pFiltration (bracketVariable ^ 2) n := Ideal.Quotient.eq.1 (hp 0)
  have e : (fun i => (p i : (RatFunc ℚ)[X])) = fun _ => (p 0 : (RatFunc ℚ)[X]) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [e, ← knotForm_apply]
  have hsplit : knotForm K (p 0 : (RatFunc ℚ)[X]) =
      ∑ k ∈ Finset.range n, knotForm K
        (C ((((s : ℤ) : RatFunc ℚ)) ^ k * ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          ((s : ℤ) * ((k * (k + 3) / 2 : ℕ) : ℤ))) *
        QuantumSl2.habiroPPrime (bracketVariable ^ 2) k) +
      knotForm K ((p 0 : (RatFunc ℚ)[X]) - ∑ k ∈ Finset.range n,
        C ((((s : ℤ) : RatFunc ℚ)) ^ k * ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          ((s : ℤ) * ((k * (k + 3) / 2 : ℕ) : ℤ))) *
        QuantumSl2.habiroPPrime (bracketVariable ^ 2) k) := by
    rw [map_sub, map_sum]
    ring
  rw [hsplit]
  have h1 := (isLaurentClass_sum (Finset.range n) fun k _ =>
    hK.isLaurentClass_twist hc s k n).add (hK.isLaurentClass_of_mem_pFiltration hc le_rfl hfil)
  refine h1.of_proj_eq ?_
  rw [add_zero, twistSeries, HabiroRingB.proj_seriesSum]

end CyclotomicSeries

section Examples

/-- The product `{a+k}{a+k-1}⋯{a-k}` of `2k + 1` factors around `{a}` is `{a}` times the product
of the `{a+j}{a-j}` for `1 ≤ j ≤ k`. -/
theorem balancedFallingProd_centered {R : Type*} [CommRing R] (v : Rˣ) (a : ℤ) (k : ℕ) :
    balancedFallingProd v (a + k) (2 * k + 1) =
      balancedNum v a * ∏ j ∈ Finset.range k,
        (balancedNum v (a + ((j : ℤ) + 1)) * balancedNum v (a - ((j : ℤ) + 1))) := by
  induction k with
  | zero => simp [balancedFallingProd]
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    rw [balancedFallingProd, e, Finset.prod_range_succ, Finset.prod_range_succ',
      Finset.prod_range_succ (fun j => balancedNum v (a + ((j : ℤ) + 1)) *
        balancedNum v (a - ((j : ℤ) + 1))), ← mul_assoc (balancedNum v a), ← ih,
      balancedFallingProd]
    have e1 : ∀ t : ℕ, a + ((k + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = a + (k : ℤ) - (t : ℤ) :=
      fun t => by push_cast; ring
    have e2 : a + ((k + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = a + ((k : ℤ) + 1) := by push_cast; ring
    have e3 : a + (k : ℤ) - ((2 * k + 1 : ℕ) : ℤ) = a - ((k : ℤ) + 1) := by
      push_cast; ring
    simp only [e1, e2, e3]
    ring

/-- **The unknot.**  The round circle with the vertical field, the unknot with framing `0`, has
the cyclotomic coefficients `c_0 = 1` and `c_k = 0` for `k ≥ 1`: `J_U(V_n) = {n+1} / {1}`. -/
theorem hasCyclotomicCoefficients_unknot :
    HasCyclotomicCoefficients (Braid.upright Knot.unknot Braid.isBraided_unknot)
      fun k => if k = 0 then 1 else 0 := by
  intro n
  rw [knotForm_chebyshev isColoredJonesFunction_upright_unknot n, eval₂_qInt,
    Finset.sum_eq_single 0 (fun k _ hk => by simp [hk])
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos n)) h)]
  have e : balancedFallingProd (bracketVariable ^ 2 : (RatFunc ℚ)ˣ) ((n + 0 + 1 : ℕ) : ℤ)
      (2 * 0 + 1) = balancedNum (bracketVariable ^ 2) (((n + 1 : ℕ) : ℤ)) := by
    simp [balancedFallingProd]
  rw [e]
  beta_reduce
  rw [if_pos rfl, mul_one, mul_comm]

/-- **The figure-eight knot.**  A framed knot whose coloured Jones function is the quantum trace
of the braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, such as the closed braid of this word with
the vertical field, has the cyclotomic coefficients `c_k = 1`:
`J_K(V_n) = [n + 1] ∑_{k ≤ n} ∏_{j = 1}^{k} {n + 1 + j} {n + 1 - j}`. -/
theorem hasCyclotomicCoefficients_figureEight
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hJ : IsColoredJonesFunction K fun n => quantumTraceB
      ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))
      fun _ => n 0) :
    HasCyclotomicCoefficients K fun _ => 1 := by
  intro n
  have hu : unnormalized (n + 1) 3
      ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool)) =
      framed (n + 1) 3 [(0, true), (1, false), (0, true), (1, false)] := by
    have h0 : wordExponent
        ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool)) = 0 := by
      decide
    rw [unnormalized, h0, mul_zero, LaurentPolynomial.T_zero, one_mul]
  have hq : quantumTraceB
      ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))
      (fun _ : Fin 3 => n + 1) =
      QuantumGroup.qInt v ((n + 1 : ℕ) : ℤ) * ∑ k ∈ Finset.range (n + 1),
        ∏ j ∈ Finset.range k, brace (((n + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
          brace (((n + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) := by
    rw [quantumTrace_const_eq_framed, ← hu,
      unnormalized_succ (n + 1) 2 [(0, true), (1, false), (0, true), (1, false)],
      normalized_figureEight_eq_sum_brace]
  rw [knotForm_chebyshev hJ n]
  change LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
    (quantumTraceB ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))
      (fun _ : Fin 3 => n + 1)) = _
  rw [hq, map_mul, eval₂_qInt, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ((n + k + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + (k : ℤ) := by push_cast; ring
  rw [e, balancedFallingProd_centered, map_prod]
  simp only [map_mul, eval₂_brace, neg_mul_neg]
  ring

end Examples

/-! ### The unknot with framing `0` -/

section Unknot

/-- The Chebyshev polynomial `S_n` at `v + v⁻¹` is the quantum integer `{n+1} / {1}`. -/
theorem balancedNum_one_mul_eval_chebyshev {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ) :
    balancedNum v 1 * (Chebyshev.S 𝕜 n).eval ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜)) =
      balancedNum v ((n : ℤ) + 1) := by
  have hv0 : (v : 𝕜) ≠ 0 := v.ne_zero
  have hb : ∀ i : ℤ, balancedNum v i = (v : 𝕜) ^ i - ((v : 𝕜) ^ i)⁻¹ := fun i => by
    rw [balancedNum, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, zpow_neg]
  have key : ∀ m : ℕ,
      balancedNum v 1 * (Chebyshev.S 𝕜 (m : ℤ)).eval ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜)) =
          balancedNum v ((m : ℤ) + 1) ∧
        balancedNum v 1 * (Chebyshev.S 𝕜 ((m : ℤ) + 1)).eval ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜)) =
          balancedNum v ((m : ℤ) + 2) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [Nat.cast_zero, zero_add, Chebyshev.S_one, eval_X, hb, zpow_one,
        Units.val_inv_eq_inv_val]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      field_simp
      ring
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [e]
      refine ⟨ih.2, ?_⟩
      have hm : (v : 𝕜) ^ (m : ℤ) ≠ 0 := zpow_ne_zero _ hv0
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by ring, Chebyshev.S_add_two, eval_sub, eval_mul,
        eval_X, mul_sub, mul_left_comm, ih.2, ih.1]
      have h2 : (v : 𝕜) ^ (2 : ℤ) = (v : 𝕜) ^ 2 := zpow_ofNat _ 2
      simp only [hb, zpow_add₀ hv0, zpow_one, h2, Units.val_inv_eq_inv_val]
      generalize (v : 𝕜) ^ (m : ℤ) = a at hm
      field_simp
      ring
  exact (key n).1

/-- **The unknot.**  On the round circle with the vertical field, the unknot with framing `0`,
the coloured Jones polynomial of a colour `y` of `ℚ(A)[V₁]` is the value `y(v + v⁻¹)` at the
quantum dimension `V₁ = v + v⁻¹` of the representation of rank two, with `v = A²`. -/
theorem coloredJonesAt_unknot (y : (RatFunc ℚ)[X]) :
    coloredJonesAt (Braid.upright Knot.unknot Braid.isBraided_unknot) (fun _ => y) =
      y.eval ((bracketVariable : RatFunc ℚ) ^ 2 + ((bracketVariable : RatFunc ℚ) ^ 2)⁻¹) := by
  have hne := balancedNum_one_ne_zero
  have hval : ((bracketVariable : RatFunc ℚ) ^ 2 + ((bracketVariable : RatFunc ℚ) ^ 2)⁻¹) =
      ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) +
        (((bracketVariable ^ 2)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have h : knotForm (Braid.upright Knot.unknot Braid.isBraided_unknot) =
      leval ((bracketVariable : RatFunc ℚ) ^ 2 + ((bracketVariable : RatFunc ℚ) ^ 2)⁻¹) := by
    refine LinearMap.ext_on_range (Chebyshev.span_range_S (RatFunc ℚ)) fun n => ?_
    have h1 := balancedNum_one_mul_eval_chebyshev (bracketVariable ^ 2 : (RatFunc ℚ)ˣ) n
    rw [knotForm_chebyshev isColoredJonesFunction_upright_unknot n, eval₂_qInt]
    change _ = (Chebyshev.S (RatFunc ℚ) (n : ℤ)).eval _
    rw [hval, inv_mul_eq_iff_eq_mul₀ hne, h1]
    push_cast
    rfl
  rw [← knotForm_apply, h]
  rfl

/-- On the unknot with framing `0` the class `V_n` has the value
`[n + 1] = A^{2n} + A^{2n-4} + ⋯ + A^{-2n}`, its quantum dimension. -/
theorem coloredJonesAt_unknot_chebyshev (n : ℕ) :
    coloredJonesAt (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun _ => Chebyshev.S (RatFunc ℚ) n) =
      (balancedNum (bracketVariable ^ 2) 1)⁻¹ *
        balancedNum (bracketVariable ^ 2) ((n : ℤ) + 1) := by
  have h := knotForm_chebyshev isColoredJonesFunction_upright_unknot n
  rw [eval₂_qInt] at h
  rw [← knotForm_apply, h]
  push_cast
  rfl

end Unknot

/-! ### Values in `ℚ(A)`: all colours trivial, framing and chirality -/

section Values

/-- When every component has the colour `1 = V_0`, the value is `1`, for every framed link. -/
theorem coloredJonesAt_one {m : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    coloredJonesAt K (fun _ => 1) = 1 := by
  let _ : Algebra ℤ[T;T⁻¹] (RatFunc ℚ) :=
    (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹).toAlgebra
  exact MultilinearExtensionSanity.multilinearExtension_one
    (QuantumSl2.IsRepresentationRing.chebyshev_top (RatFunc ℚ)) K

/-- **Framing.**  A closed braid of one crossing of two strands, with the vertical field, is an
unknot with one kink, whose framing is `1` for the generator and `-1` for its inverse.  On the
class `V_n` it has the value `[n + 1]` of the unknot times `A^(n² + 2n) = v^{n(n+2)/2}` for the
generator and `A^(-(n² + 2n))` for its inverse: the factor of the source for a twist of the
framing.  So the variable `T` of the coloured Jones function is `A⁻¹ = v^{-1/2}`. -/
theorem coloredJonesAt_kink {b : Bool} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid [((0 : Fin (2 - 1)), b)] K.toLink) (hb : K.IsBlackboard) (n : ℕ) :
    coloredJonesAt K (fun _ => Chebyshev.S (RatFunc ℚ) n) =
      (bracketVariable : RatFunc ℚ) ^ ((((n : ℤ) ^ 2 + 2 * n)) * (bif b then 1 else -1)) *
        ((balancedNum (bracketVariable ^ 2) 1)⁻¹ *
          balancedNum (bracketVariable ^ 2) ((n : ℤ) + 1)) := by
  have hJ := isColoredJonesFunction_of_isClosedBraid_knot hK hb (by cases b <;> decide)
  have h := knotForm_chebyshev hJ n
  rw [← knotForm_apply, h]
  change LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
    (quantumTraceB (m := 2) [(0, b)] (fun _ => n + 1)) = _
  rw [quantumTrace_kink, map_mul, eval₂_qInt, LaurentPolynomial.eval₂_T]
  congr 1
  rw [inv_zpow', neg_neg, Units.val_zpow_eq_zpow_val]
  congr 1
  push_cast
  ring

/-- **Chirality.**  A closed braid of `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands, with the vertical
field, is a right-handed trefoil with framing `0`.  On the class `V_1 = V₁` it has the value
`[2] (q⁻¹ + q⁻³ - q⁻⁴)` with `q = A⁴`: in the variable `q` of the source the right-handed
trefoil has the negative powers, and the left-handed one `q + q³ - q⁴`. -/
theorem coloredJonesAt_rightTrefoil {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid [((0 : Fin (5 - 1)), true), (0, true), (0, true), (1, false),
      (2, false), (3, false)] K.toLink) (hb : K.IsBlackboard) :
    coloredJonesAt K (fun _ => X) =
      ((bracketVariable : RatFunc ℚ) ^ 2 + ((bracketVariable : RatFunc ℚ) ^ 2)⁻¹) *
        ((((bracketVariable : RatFunc ℚ) ^ 4)⁻¹) + (((bracketVariable : RatFunc ℚ) ^ 4)⁻¹) ^ 3 -
          (((bracketVariable : RatFunc ℚ) ^ 4)⁻¹) ^ 4) := by
  have hJ := isColoredJonesFunction_of_isClosedBraid_knot hK hb (by decide)
  have h := knotForm_chebyshev hJ 1
  rw [Nat.cast_one, Chebyshev.S_one] at h
  rw [← knotForm_apply, h]
  change LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
    (quantumTraceB (m := 5)
      [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] (fun _ => 2)) = _
  rw [quantumTrace_trefoil_framing_zero]
  simp only [map_mul, map_add, map_sub, LaurentPolynomial.eval₂_T, inv_zpow', neg_neg,
    Units.val_zpow_eq_zpow_val]
  have hA : (bracketVariable : RatFunc ℚ) ≠ 0 := bracketVariable.ne_zero
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    show (-4 : ℤ) = -((4 : ℕ) : ℤ) from rfl, show (-12 : ℤ) = -((12 : ℕ) : ℤ) from rfl,
    show (-16 : ℤ) = -((16 : ℕ) : ℤ) from rfl]
  simp only [zpow_neg, zpow_natCast]
  field_simp
  ring

end Values

/-! ### Coloured Jones polynomials with colours in the completion -/

section Completed

variable {m : ℕ}

/-- A framed link has at most one coloured Jones polynomial for given colours in `P̂`. -/
theorem IsCompletedJonesValue.eq {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {x : Fin m →
      QuantumSl2.pCompletion (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq}
    {J J' : HabiroRingB} (h : IsCompletedJonesValue K x J) (h' : IsCompletedJonesValue K x J') :
    J = J' := by
  refine HabiroRingB.ext fun n => ?_
  obtain ⟨N, hN⟩ := h n
  obtain ⟨N', hN'⟩ := h' n
  obtain ⟨p, hp, hp'⟩ := exists_forall_mk_eq _ _ x N N'
  exact (hN p hp).proj_eq (hN' p hp')

/-- Isotopic framed links have the same coloured Jones polynomials with colours in `P̂`. -/
theorem IsCompletedJonesValue.of_isotopic {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (hK : K.IsotopicB K')
    {x : Fin m →
      QuantumSl2.pCompletion (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq}
    {J : HabiroRingB} (h : IsCompletedJonesValue K x J) : IsCompletedJonesValue K' x J := by
  intro n
  obtain ⟨N, hN⟩ := h n
  refine ⟨N, fun p hp => ?_⟩
  rw [← coloredJonesAt_eq_of_isotopic hK]
  exact hN p hp

/-- The link without components has the coloured Jones polynomial `1`. -/
theorem isCompletedJonesValue_fin_zero (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0)
    (x : Fin 0 →
      QuantumSl2.pCompletion (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq) :
    IsCompletedJonesValue K x 1 := by
  intro n
  refine ⟨0, fun p _ => ?_⟩
  have e : (fun i => (p i : (RatFunc ℚ)[X])) = fun _ => 1 := funext fun i => i.elim0
  rw [e, coloredJonesAt_one]
  exact isLaurentClass_one n

/-- The point `V₁ = v + v⁻¹`, `v = A²`, in the two forms in which it occurs. -/
theorem sq_add_inv_eq :
    (bracketVariable : RatFunc ℚ) ^ 2 + ((bracketVariable : RatFunc ℚ) ^ 2)⁻¹ =
      ((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * 0 + 1) +
        (((bracketVariable ^ 2)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (2 * 0 + 1) := by
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  ring

/-- On the unknot with framing `0`, colours in `P` that agree modulo `P_N`, `N ≥ 1`, have the
same coloured Jones polynomial. -/
theorem coloredJonesAt_unknot_eq_of_sub_mem {N : ℕ} (hN : 0 < N)
    (p : Fin 1 →
      QuantumSl2.pSubalgebra (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq)
    {r : (RatFunc ℚ)[X]}
    (h : (p 0 : (RatFunc ℚ)[X]) - r ∈ QuantumSl2.pFiltration (bracketVariable ^ 2) N) :
    coloredJonesAt (Braid.upright Knot.unknot Braid.isBraided_unknot)
        (fun i => (p i : (RatFunc ℚ)[X])) =
      r.eval ((bracketVariable : RatFunc ℚ) ^ 2 + ((bracketVariable : RatFunc ℚ) ^ 2)⁻¹) := by
  have e : (fun i => (p i : (RatFunc ℚ)[X])) = fun _ => (p 0 : (RatFunc ℚ)[X]) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [e, coloredJonesAt_unknot, sq_add_inv_eq]
  exact eval_eq_eval_of_sub_mem_pFiltration hN h

/-- The unknot with framing `0` with the natural number `k` of `P̂` as colour has the coloured
Jones polynomial `k`. -/
theorem isCompletedJonesValue_unknot_natCast (k : ℕ) :
    IsCompletedJonesValue (Braid.upright Knot.unknot Braid.isBraided_unknot)
      (fun _ => (k : ↥(QuantumSl2.pCompletion (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq))) (k : HabiroRingB) := by
  intro n
  refine ⟨1, fun p hp => ⟨0, C (k : ℤ), ?_, by simp⟩⟩
  have hfil : ((p 0 : (RatFunc ℚ)[X])) - C (k : RatFunc ℚ) ∈
      QuantumSl2.pFiltration (bracketVariable ^ 2) 1 := by
    have h2 : ((p 0 : (RatFunc ℚ)[X])) - ((k : QuantumSl2.pSubalgebra (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq) : (RatFunc ℚ)[X]) ∈
        QuantumSl2.pFiltration (bracketVariable ^ 2) 1 := Ideal.Quotient.eq.1 (hp 0)
    simpa using h2
  rw [coloredJonesAt_unknot_eq_of_sub_mem one_pos p hfil]
  simp

/-- The unknot with framing `0` with the scalar `q^k` of `P̂` as colour, where `q = v² = A⁴` in
the ring `ℤ[q, q⁻¹]` of scalars of `P̂`, has the coloured Jones polynomial `q^k`: the scalar `q`
of `P̂` is the variable `q` of the Habiro ring. -/
theorem isCompletedJonesValue_unknot_algebraMap_pow (k : ℕ) :
    IsCompletedJonesValue (Braid.upright Knot.unknot Braid.isBraided_unknot)
      (fun _ => algebraMap (QuantumSl2.qLaurentSubalgebra (bracketVariable ^ 2 : (RatFunc ℚ)ˣ))
        (QuantumSl2.pCompletion (bracketVariable ^ 2) not_isOfFinOrder_bracketVariable_sq)
        (⟨((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2,
          sq_sq_mem_qLaurentSubalgebra⟩ ^ k))
      (HabiroRingB.ofPolynomial (X ^ k)) := by
  intro n
  refine ⟨1, fun p hp => ?_⟩
  have hval : (((⟨((bracketVariable ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2,
      sq_sq_mem_qLaurentSubalgebra⟩ : QuantumSl2.qLaurentSubalgebra
        (bracketVariable ^ 2 : (RatFunc ℚ)ˣ)) ^ k : QuantumSl2.qLaurentSubalgebra
        (bracketVariable ^ 2 : (RatFunc ℚ)ˣ)) : RatFunc ℚ) =
      aeval ((bracketVariable : RatFunc ℚ) ^ 4) (X ^ k : ℤ[X]) := by
    simp [← pow_mul]
  have hfil : ((p 0 : (RatFunc ℚ)[X])) -
      C (aeval ((bracketVariable : RatFunc ℚ) ^ 4) (X ^ k : ℤ[X])) ∈
      QuantumSl2.pFiltration (bracketVariable ^ 2) 1 := by
    rw [← hval]
    exact Ideal.Quotient.eq.1 (hp 0)
  rw [coloredJonesAt_unknot_eq_of_sub_mem one_pos p hfil, eval_C]
  exact isLaurentClass_aeval n (X ^ k)

/-- **The unknot hides the twist.**  On the unknot with framing `0` the coloured Jones
polynomial with a twist element `ω_±` as colour is `1`. -/
theorem isCompletedJonesValue_unknot_twistElement (s : ℤˣ) :
    IsCompletedJonesValue (Braid.upright Knot.unknot Braid.isBraided_unknot)
      (fun _ => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq s) 1 := by
  intro n
  refine ⟨1, fun p hp => ?_⟩
  have e : (fun i => (p i : (RatFunc ℚ)[X])) = fun _ => (p 0 : (RatFunc ℚ)[X]) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [e, coloredJonesAt_unknot, sq_add_inv_eq, eval_eq_one_of_mk_eq_twistElement one_pos s (p 0)
    (hp 0)]
  exact isLaurentClass_one n

/-- On the unknot the coloured Jones polynomial with a twist element as colour is not `0`. -/
theorem not_isCompletedJonesValue_unknot_twistElement_zero (s : ℤˣ) :
    ¬IsCompletedJonesValue (Braid.upright Knot.unknot Braid.isBraided_unknot)
      (fun _ => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq s) 0 := fun h0 =>
  zero_ne_one (h0.eq (isCompletedJonesValue_unknot_twistElement s))

/-- On the unknot the coloured Jones polynomial with a twist element as colour is not `q`. -/
theorem not_isCompletedJonesValue_unknot_twistElement_X (s : ℤˣ) :
    ¬IsCompletedJonesValue (Braid.upright Knot.unknot Braid.isBraided_unknot)
      (fun _ => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq s) (HabiroRingB.ofPolynomial X) := fun h0 => by
  have h1 := h0.eq (isCompletedJonesValue_unknot_twistElement s)
  rw [← map_one HabiroRingB.ofPolynomial] at h1
  have h2 := congrArg natDegree (HabiroRingB.ofPolynomial_injective h1)
  rw [natDegree_X, natDegree_one] at h2
  exact one_ne_zero h2

end Completed

/-! ### Values of Habiro's series: the unknot and the figure-eight knot -/

section Series

/-- The term of index `0` of the series is `1`. -/
theorem twistTerm_zero (s : ℤˣ) : twistTerm s 0 = 1 := by
  have h : HabiroRingB.shiftedPochhammer 0 = 1 := by simp [HabiroRingB.shiftedPochhammer]
  rw [twistTerm, h]
  simp

/-- The term of index `1` of the series is `-s q^{-e} (1 + q) (1 - q³)`, with `e = 1` for
`s = 1` and `e = 3` for `s = -1`. -/
theorem twistTerm_one (s : ℤˣ) :
    twistTerm s 1 = ((-(s : ℤ) : ℤ) : HabiroRingB) *
      (HabiroRingB.ofSeries fun n => X ^ n) ^ (if s = 1 then 1 else 3) *
        HabiroRingB.ofPolynomial ((1 + X) * (1 - X ^ 3)) := by
  have h : HabiroRingB.shiftedPochhammer 1 = (1 + X) * (1 - X ^ 3) := by
    simp [HabiroRingB.shiftedPochhammer, Finset.sum_range_succ]
  rw [twistTerm, h, pow_one]

/-- **The unknot.**  With the cyclotomic coefficients `1, 0, 0, …` of the unknot the series has
the sum `1`. -/
theorem twistSeries_unknot (s : ℤˣ) : twistSeries s (fun k => if k = 0 then 1 else 0) = 1 := by
  rw [twistSeries, HabiroRingB.seriesSum_eq_sum _ _ 1 (fun k hk => by
    rw [if_neg (by omega), mul_zero]), Finset.sum_range_one, if_pos rfl, mul_one, twistTerm_zero]

/-- The value `1` of the unknot with a twist element as colour, by Habiro's series. -/
theorem isCompletedJonesValue_unknot_twistSeries (s : ℤˣ) :
    IsCompletedJonesValue (Braid.upright Knot.unknot Braid.isBraided_unknot)
      (fun _ => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq s)
      (twistSeries s fun k => if k = 0 then 1 else 0) :=
  hasCyclotomicCoefficients_unknot.isCompletedJonesValue_twistSeries (fun k n => by
    by_cases hk : k = 0
    · simpa [hk] using isLaurentClass_one n
    · simpa [hk] using isLaurentClass_zero_zero n) s

/-- **The figure-eight knot with the twist colours.**  Every knot `K` that is the closed braid
of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands, a figure-eight knot, with the vertical field,
which gives it the framing `0`, has with the twist element `ω_s` as colour the coloured Jones
polynomial `∑ₖ (-s)^k q^{-e_k} (q^{k+1}; q)_{k+1} / (1 - q)`, where `e_k = k(k+1)/2` for `s = 1`
and `e_k = k(k+2)` for `s = -1`. -/
theorem isCompletedJonesValue_figureEight {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid
      ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool)) K.toLink)
    (hb : K.IsBlackboard) (s : ℤˣ) :
    IsCompletedJonesValue K
      (fun _ => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq s) (twistSeries s fun _ => 1) :=
  (hasCyclotomicCoefficients_figureEight
    (isColoredJonesFunction_of_isClosedBraid_knot hK hb (by decide))).isCompletedJonesValue_twistSeries
      (fun _ n => isLaurentClass_one n) s

/-- The value at `q = 1` of the term of index `1` of the series is `0`. -/
theorem eval_one_twistTerm_one (s : ℤˣ) :
    HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (twistTerm s 1) = 0 := by
  rw [twistTerm_one, map_mul, HabiroRingB.eval_ofPolynomial]
  simp

/-- The value at `q = 1` of the series is that of its coefficient `C_0`. -/
theorem eval_one_twistSeries (s : ℤˣ) (Cc : ℕ → HabiroRingB) :
    HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (twistSeries s Cc) =
      HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (Cc 0) := by
  have h1 : HabiroRingB.proj 1 (twistSeries s Cc) = HabiroRingB.proj 1 (Cc 0) := by
    rw [twistSeries, HabiroRingB.proj_seriesSum, Finset.sum_range_one, twistTerm_zero, one_mul]
  rw [← HabiroRingB.constantCoeff_taylor, ← HabiroRingB.constantCoeff_taylor,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    HabiroRingB.coeff_taylor_congr IsOfFinOrder.one (by simp) h1]

/-- **The coefficient of `q - 1`.**  In the expansion at `q = 1` of the sum of the series, the
coefficient of `q - 1` is that of `C_0` plus `6 s C_1(1)`: only the terms of index `0` and `1`
count, and the term of index `1` is `-s q^{-e} (1 + q) (1 - q³) C_1`. -/
theorem coeff_one_taylor_twistSeries (s : ℤˣ) (Cc : ℕ → HabiroRingB) :
    PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one (twistSeries s Cc)) =
      PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one (Cc 0)) +
        6 * (s : ℤ) * HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (Cc 1) := by
  have h2 : HabiroRingB.proj 2 (twistSeries s Cc) =
      HabiroRingB.proj 2 (Cc 0 + twistTerm s 1 * Cc 1) := by
    rw [twistSeries, HabiroRingB.proj_seriesSum, Finset.sum_range_succ, Finset.sum_range_one,
      twistTerm_zero, one_mul]
  have hq : HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (HabiroRingB.ofSeries fun n => X ^ n) =
      1 := by
    have h := HabiroRingB.mul_eval_ofSeries_X_pow (ζ := (1 : ℤ)) IsOfFinOrder.one
    rwa [one_mul] at h
  have hd : PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
      (HabiroRingB.ofPolynomial ((1 + X) * (1 - X ^ 3)))) = -6 := by
    rw [HabiroRingB.coeff_taylor_ofPolynomial, hasseDeriv_one]
    simp [derivative_mul]
  have h1 : PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one (twistTerm s 1)) =
      6 * (s : ℤ) := by
    have e0 : aeval (1 : ℤ) ((1 + X) * (1 - X ^ 3) : ℤ[X]) = 0 := by simp
    have e1 : HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (((-(s : ℤ) : ℤ) : HabiroRingB) *
        (HabiroRingB.ofSeries fun n => X ^ n) ^ (if s = 1 then 1 else 3)) = -(s : ℤ) := by
      rw [map_mul, map_pow, hq, one_pow, mul_one, map_intCast]
      rfl
    rw [twistTerm_one, map_mul, PowerSeries.coeff_one_mul, hd, HabiroRingB.constantCoeff_taylor,
      HabiroRingB.constantCoeff_taylor, HabiroRingB.eval_ofPolynomial, e0, e1]
    ring
  rw [HabiroRingB.coeff_taylor_congr IsOfFinOrder.one (by simp) h2, map_add, map_add, map_mul,
    PowerSeries.coeff_one_mul, h1, HabiroRingB.constantCoeff_taylor,
    HabiroRingB.constantCoeff_taylor, eval_one_twistTerm_one, mul_zero, add_zero]

/-- **The figure-eight series.**  The sum of the series with the coefficients `C_k = 1` of the
figure-eight knot has the value `1` at `q = 1`, and the coefficient of `q - 1` in its expansion
at `q = 1` is `6 s`: six times the Casson invariant `s` of the manifold obtained by surgery
with framing `-s` on the figure-eight knot. -/
theorem coeff_one_taylor_twistSeries_one (s : ℤˣ) :
    HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (twistSeries s fun _ => 1) = 1 ∧
      PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
        (twistSeries s fun _ => 1)) = 6 * (s : ℤ) := by
  refine ⟨by rw [eval_one_twistSeries, map_one], ?_⟩
  rw [coeff_one_taylor_twistSeries]
  simp

/-- The sums of the series with the coefficients `C_k = 1` for the two signs are different, and
neither is `1`: the twist elements `ω_+` and `ω_-` give different values on the figure-eight
knot, and not the value of the unknot. -/
theorem twistSeries_one_ne :
    (twistSeries 1 fun _ => 1) ≠ twistSeries (-1) (fun _ => 1) ∧
      ∀ s : ℤˣ, (twistSeries s fun _ => 1) ≠ 1 := by
  refine ⟨fun h => ?_, fun s h => ?_⟩
  · have h1 := (coeff_one_taylor_twistSeries_one 1).2
    rw [h, (coeff_one_taylor_twistSeries_one (-1)).2] at h1
    simp at h1
  · have h1 := (coeff_one_taylor_twistSeries_one s).2
    rw [h, map_one, PowerSeries.coeff_one, if_neg one_ne_zero] at h1
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h1

end Series

/-! ### Links prepared for the twist colours -/

section TwistLink

/-- The closed braid of a word with the vertical field, a knot with its blackboard framing, has
the exponent sum of the word as its self-linking number. -/
theorem isSelfLinkingNumber_of_isClosedBraid {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : Braid.IsClosedBraid w K.toLink)
    (hb : K.IsBlackboard) : K.IsSelfLinkingNumber (wordExponent w) := by
  obtain ⟨f, hf⟩ := id hK
  have h := Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_writhe hb hf.isProjectionOf_planeDiagram
  rwa [hK.writhe_eq_exponentSum hf.isProjectionOf_planeDiagram,
    ← wordExponent_eq_exponentSum] at h

/-- A knot that is the closed braid of a word with exponent sum `0`, with the vertical field
and the sign `s`, is the knot with framing `-s` prepared for the twist colours: the closed braid
draws the knot with framing `0`. -/
theorem isTwistLink_of_isClosedBraid {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hK : Braid.IsClosedBraid w K.toLink)
    (hb : K.IsBlackboard) (he : wordExponent w = 0) (s : ℤˣ) :
    IsTwistLink K (fun _ => s) ⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ := by
  refine ⟨Knot.Link.IsotopicB.refl _, fun i => ?_, fun _ => rfl⟩
  rw [Fin.fin_one_eq_zero i, Knot.FramedLink.component_zero, ← he]
  exact isSelfLinkingNumber_of_isClosedBraid hK hb

/-- The round circle with the vertical field and the sign `s` is the unknot with framing `-s`
prepared for the twist colours: the unknot with framing `1` gets the colour `ω_-`, the unknot
with framing `-1` the colour `ω_+`. -/
theorem isTwistLink_unknot (s : ℤˣ) :
    IsTwistLink (Braid.upright Knot.unknot Braid.isBraided_unknot) (fun _ => s)
      ⟨Knot.unknot.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :=
  isTwistLink_of_isClosedBraid (K := Braid.upright Knot.unknot Braid.isBraided_unknot)
    Braid.ClosedBraid.isClosedBraid_nil_unknot (Braid.isBlackboard_upright _ _) rfl s

/-- The signs are minus the framings: they are determined by the framed link. -/
theorem IsTwistLink.framing_eq {m : ℕ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {s : Fin m → ℤˣ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsTwistLink K s L) (i : Fin m) : L.framing i = -((s i : ℤˣ) : ℤ) :=
  h.2.2 i

/-- Two preparations of one framed link have the same signs. -/
theorem IsTwistLink.sign_eq {m : ℕ} {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {s s' : Fin m → ℤˣ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsTwistLink K s L) (h' : IsTwistLink K' s' L) : s = s' := by
  funext i
  have e := (h.framing_eq i).symm.trans (h'.framing_eq i)
  exact Units.ext (neg_injective e)

/-- The round circle with the sign `-s` is not the unknot with framing `-s` prepared for the
twist colours: the exponent of the twist element is minus the framing. -/
theorem not_isTwistLink_unknot_neg (s : ℤˣ) :
    ¬IsTwistLink (Braid.upright Knot.unknot Braid.isBraided_unknot) (fun _ => -s)
      ⟨Knot.unknot.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ := by
  intro h
  have h1 := congrFun (h.sign_eq (isTwistLink_unknot s)) 0
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h1

/-- In a link prepared for the twist colours every component has framing `0`. -/
theorem IsTwistLink.isSelfLinkingNumber {m : ℕ}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {s : Fin m → ℤˣ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsTwistLink K s L) (i : Fin m) : (K.component i).IsSelfLinkingNumber 0 :=
  h.2.1 i

/-- The closed braid of one crossing of two strands with the vertical field, an unknot with
framing `1` or `-1`, is not a link prepared for the twist colours, for any sign and any framed
link: its framing is not `0`. -/
theorem not_isTwistLink_kink {b : Bool} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid [((0 : Fin (2 - 1)), b)] K.toLink) (hb : K.IsBlackboard)
    (s : Fin 1 → ℤˣ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ¬IsTwistLink K s L := by
  intro h
  have h0 := h.isSelfLinkingNumber 0
  rw [Knot.FramedLink.component_zero] at h0
  have h1 := Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_unique h0
    (isSelfLinkingNumber_of_isClosedBraid hK hb)
  cases b <;> simp [wordExponent] at h1

/-- **A framed link has one preparation up to isotopy.**  Two framed links in `ℝ³` that both
are the framed link `L` of the 3-sphere prepared for the twist colours are isotopic framed
links, with the same signs. -/
theorem IsTwistLink.isotopic {m : ℕ} {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {s s' : Fin m → ℤˣ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsTwistLink K s L) (h' : IsTwistLink K' s' L) : K.IsotopicB K' ∧ s = s' := by
  have key : ∀ K₀ : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m,
      (∀ i, (K₀.component i).IsSelfLinkingNumber 0) →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin m,
          Knot.linkingIntegral (K₀.toFun i) (K₀.pushoff i ε) = 0 := by
    intro K₀ h0
    choose ε hε hval using fun i =>
      Knot.FramedLink.SelfLinkingSanity.isSelfLinkingNumber_iff_linkingIntegral.1 (h0 i)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, one_pos, fun _ _ _ i => i.elim0⟩
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).2 fun i _ => hε i,
        fun δ h1 h2 i => ?_⟩
      have h3 := hval i δ h1 (h2.trans (Finset.inf'_le ε (Finset.mem_univ i)))
      rw [Int.cast_zero, mul_zero] at h3
      exact h3
  obtain ⟨ε₁, h1, hε₁⟩ := key K h.isSelfLinkingNumber
  obtain ⟨ε₂, h2, hε₂⟩ := key K' h'.isSelfLinkingNumber
  exact ⟨Knot.FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq.2
    ⟨Knot.Link.isotopic_toSphere_iff.1 (h.1.symm.trans h'.1), min ε₁ ε₂, lt_min h1 h2,
      fun δ h0 hle i => (hε₁ δ h0 (hle.trans (min_le_left _ _)) i).trans
        (hε₂ δ h0 (hle.trans (min_le_right _ _)) i).symm⟩, h.sign_eq h'⟩

end TwistLink

/-! ### The formula for the unified invariant -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {J : HabiroRingB}

/-- **The formula on a link.**  Let surgery on the admissible framed link `L` give the integral
homology sphere `(M, o)`, and let the framed link `K` of `ℝ³` with the signs `s` be the link `L`
prepared for the twist colours.  Then the coloured Jones polynomial of `K` with the twist
elements `ω^{s i}` as colours is a value of the formula for `(M, o)`. -/
theorem IsTwistLink.isUnifiedSurgeryValue {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {s : Fin m → ℤˣ} (hK : IsTwistLink K s L)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hL : DehnSurgery.IsAdmissible L)
    (hs : Kirby.IsSurgery L M o)
    (hJ : IsCompletedJonesValue K (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
      not_isOfFinOrder_bracketVariable_sq (s i)) J) : IsUnifiedSurgeryValue M o J :=
  ⟨hM, m, L, hL, hs, K, s, hK, hJ⟩

/-- A manifold with a value of the formula is an integral homology sphere. -/
theorem IsUnifiedSurgeryValue.isIntegralHomologySphere (h : IsUnifiedSurgeryValue M o J) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M :=
  h.1

/-- A manifold with a value of the formula is the result of surgery on an admissible framed
link in the 3-sphere. -/
theorem IsUnifiedSurgeryValue.exists_isSurgery (h : IsUnifiedSurgeryValue M o J) :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      DehnSurgery.IsAdmissible L ∧ Kirby.IsSurgery L M o := by
  obtain ⟨-, m, L, hL, hs, -⟩ := h
  exact ⟨m, L, hL, hs⟩

/-- A value of `(M, o)` is a value of every oriented manifold related to `(M, o)` by an
orientation-preserving diffeomorphism. -/
theorem IsUnifiedSurgeryValue.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsUnifiedSurgeryValue M o J)
    (hd : o.Diffeomorphic o') : IsUnifiedSurgeryValue M' o' J := by
  obtain ⟨f, -⟩ := id hd
  obtain ⟨hM, m, L, hL, hs, rest⟩ := h
  exact ⟨hM.of_homeomorph f.toHomeomorph (by simp), m, L, hL, hs.of_diffeomorphic hd, rest⟩

end Manifold

/-- **On a framed link the formula has at most one value.**  If the framed links `K` and `K'` of
`ℝ³` with the signs `s` and `s'` both are the framed link `L` of the 3-sphere prepared for the
twist colours, their coloured Jones polynomials with the twist colours are the same: the
right-hand side of the formula depends only on `L`. -/
theorem IsTwistLink.isCompletedJonesValue_iff {m : ℕ}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m} {s s' : Fin m → ℤˣ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsTwistLink K s L) (h' : IsTwistLink K' s' L) (J : HabiroRingB) :
    IsCompletedJonesValue K (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq (s i)) J ↔
      IsCompletedJonesValue K' (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq (s' i)) J := by
  obtain ⟨hiso, rfl⟩ := h.isotopic h'
  exact ⟨fun hJ => hJ.of_isotopic hiso, fun hJ => hJ.of_isotopic hiso.symm⟩

/-- Euclidean space `ℝ³` with its standard orientation has no value: it is not compact. -/
theorem not_isUnifiedSurgeryValue_euclidean (J : HabiroRingB) :
    ¬IsUnifiedSurgeryValue (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) J :=
  fun h => by
    obtain ⟨m, L, -, hs⟩ := h.exists_isSurgery
    exact Kirby.not_isSurgery_of_noncompactSpace hs

/-- Real projective 3-space, with any orientation, has no value: its first homology group has
order two. -/
theorem not_isUnifiedSurgeryValue_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
    (J : HabiroRingB) :
    ¬IsUnifiedSurgeryValue (Manifold3.SphereQuotient Quaternion.signSubgroup) o J := fun h =>
  Manifold3.not_isIntegralHomologySphere_projectiveSpace h.1

/-! ### The 3-sphere -/

/-- **The value through the unknot, step by step.**  Let `s = ±1`.  The unknot with framing `-s`
is an admissible framed link, and surgery on it gives the 3-sphere.  The round circle with the
vertical field and the sign `s` is this framed knot prepared for the twist colours, and with the
sign `-s` it is not: the unknot with framing `1` gets the colour `ω_-`, the unknot with framing
`-1` the colour `ω_+`.  The coloured Jones polynomial of the round circle with the colour `ω^s`
is `1`, and no other element of the Habiro ring.  So `1` is the value of the formula for the
3-sphere computed on this link. -/
theorem isUnifiedSurgeryValue_sphere_unknot (s : ℤˣ) :
    DehnSurgery.IsAdmissible (⟨Knot.unknot.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∧
      Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      IsTwistLink (Braid.upright Knot.unknot Braid.isBraided_unknot) (fun _ => s)
        ⟨Knot.unknot.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ ∧
      ¬IsTwistLink (Braid.upright Knot.unknot Braid.isBraided_unknot) (fun _ => -s)
        ⟨Knot.unknot.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ ∧
      (∀ J : HabiroRingB,
        IsCompletedJonesValue (Braid.upright Knot.unknot Braid.isBraided_unknot)
          (fun _ => QuantumSl2.twistElement (bracketVariable ^ 2)
            not_isOfFinOrder_bracketVariable_sq s) J ↔ J = 1) ∧
      IsUnifiedSurgeryValue (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 := by
  have hε : -((s : ℤˣ) : ℤ) = 1 ∨ -((s : ℤˣ) : ℤ) = -1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h1 := isCompletedJonesValue_unknot_twistElement s
  have hadm : DehnSurgery.IsAdmissible (⟨Knot.unknot.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :=
    (DehnSurgery.isAdmissible_knot_iff _).2 hε
  have hsur : Kirby.IsSurgery (⟨Knot.unknot.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
    have h := Kirby.isSurgery_sphere_of_isotopic_unknot Knot.unknot.toSphere
      (Knot.Link.IsotopicB.refl _) (-s)
    rwa [Units.val_neg] at h
  exact ⟨hadm, hsur, isTwistLink_unknot s, not_isTwistLink_unknot_neg s,
    fun J => ⟨fun h => h.eq h1, fun h => h ▸ h1⟩,
    (isTwistLink_unknot s).isUnifiedSurgeryValue Manifold3.isIntegralHomologySphere_sphere hadm
      hsur h1⟩

/-- The 3-sphere has the value `1`. -/
theorem isUnifiedSurgeryValue_sphere_one :
    IsUnifiedSurgeryValue (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
  (isUnifiedSurgeryValue_sphere_unknot 1).2.2.2.2.2

/-- **The variables of the value.**  The value `1` of the 3-sphere is taken with `q = A⁴`: a
polynomial `g(q)` stands for the element `g` of the Habiro ring, and an element of `ℚ(A)` stands
for one class modulo `(q)_n` only.  The framings enter it with `T = A⁻¹`: a positive kink
multiplies the colour `V_n` of the unknot by `v^{n(n+2)/2}`. -/
theorem isUnifiedSurgeryValue_sphere_one_variables :
    IsUnifiedSurgeryValue (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 ∧
      (∀ (n : ℕ) (g : ℤ[X]),
        IsLaurentClass n (aeval ((bracketVariable : RatFunc ℚ) ^ 4) g)
          (HabiroRingB.ofPolynomial g)) ∧
      (∀ (n : ℕ) (x : RatFunc ℚ) (J J' : HabiroRingB),
        IsLaurentClass n x J → IsLaurentClass n x J' →
          HabiroRingB.proj n J = HabiroRingB.proj n J') ∧
      ∀ (b : Bool) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
        Braid.IsClosedBraid [((0 : Fin (2 - 1)), b)] K.toLink → K.IsBlackboard → ∀ n : ℕ,
          coloredJonesAt K (fun _ => Chebyshev.S (RatFunc ℚ) n) =
            (bracketVariable : RatFunc ℚ) ^
                ((((n : ℤ) ^ 2 + 2 * n)) * (bif b then 1 else -1)) *
              ((balancedNum (bracketVariable ^ 2) 1)⁻¹ *
                balancedNum (bracketVariable ^ 2) ((n : ℤ) + 1)) :=
  ⟨isUnifiedSurgeryValue_sphere_one, isLaurentClass_aeval, fun _ _ _ _ h h' => h.proj_eq h',
    fun _ _ hK hb n => coloredJonesAt_kink hK hb n⟩

/-- The framed link of `ℝ³` without components. -/
noncomputable def emptyFramed : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0
  framing i := i.elim0
  contDiff_framing' i := i.elim0
  periodic_framing' i := i.elim0
  not_tangent' i := i.elim0

/-- **The value through the empty link.**  The framed link without components is admissible,
surgery on it gives the 3-sphere, and its coloured Jones polynomial is `1`: the formula gives
the value `1` of the 3-sphere on the empty link as well. -/
theorem isUnifiedSurgeryValue_sphere_fin_zero :
    DehnSurgery.IsAdmissible (⟨emptyFramed.toLink.toSphere, fun i => i.elim0⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) ∧
      Kirby.IsSurgery (⟨emptyFramed.toLink.toSphere, fun i => i.elim0⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      IsTwistLink emptyFramed (fun i => i.elim0)
        ⟨emptyFramed.toLink.toSphere, fun i => i.elim0⟩ ∧
      IsCompletedJonesValue emptyFramed
        (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
          not_isOfFinOrder_bracketVariable_sq (i.elim0 : ℤˣ)) 1 ∧
      IsUnifiedSurgeryValue (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 := by
  have hadm : DehnSurgery.IsAdmissible (⟨emptyFramed.toLink.toSphere, fun i => i.elim0⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :=
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hsur := Kirby.isSurgery_sphere_of_fin_zero
    (⟨emptyFramed.toLink.toSphere, fun i => i.elim0⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
  have htw : IsTwistLink emptyFramed (fun i => i.elim0)
      ⟨emptyFramed.toLink.toSphere, fun i => i.elim0⟩ :=
    ⟨Knot.Link.IsotopicB.refl _, fun i => i.elim0, fun i => i.elim0⟩
  have hval := isCompletedJonesValue_fin_zero emptyFramed
    (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
      not_isOfFinOrder_bracketVariable_sq (i.elim0 : ℤˣ))
  exact ⟨hadm, hsur, htw, hval,
    htw.isUnifiedSurgeryValue Manifold3.isIntegralHomologySphere_sphere hadm hsur hval⟩

/-! ### Surgery on a knot: the series (10.3) -/

section KnotSurgery

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {c : ℕ → RatFunc ℚ}
  {Cc : ℕ → HabiroRingB} {m : ℕ} {w : List (Fin (m - 1) × Bool)}

/-- **On a framed knot the formula has exactly one value.**  Let the knot `K`, the closed braid
of a word with exponent sum `0` with the vertical field, have the cyclotomic coefficients `c_k`
with classes `C_k` in the Habiro ring.  Whatever framed knot `K'` of `ℝ³` and sign `s'` prepare
the knot of `K` with framing `-s` for the twist colours, the coloured Jones polynomial with the
twist colour is the sum of Habiro's series for the sign `s`. -/
theorem HasCyclotomicCoefficients.isCompletedJonesValue_iff_of_isTwistLink
    (hc : HasCyclotomicCoefficients K c) (hcl : ∀ k n, IsLaurentClass n (c k) (Cc k))
    (hK : Braid.IsClosedBraid w K.toLink) (hb : K.IsBlackboard) (he : wordExponent w = 0)
    (s : ℤˣ) {K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {s' : Fin 1 → ℤˣ}
    (h' : IsTwistLink K' s' ⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩) (J : HabiroRingB) :
    IsCompletedJonesValue K' (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq (s' i)) J ↔ J = twistSeries s Cc := by
  have h := isTwistLink_of_isClosedBraid hK hb he s
  have h1 := hc.isCompletedJonesValue_twistSeries hcl s
  rw [← h.isCompletedJonesValue_iff h' J]
  exact ⟨fun hJ => hJ.eq h1, fun hJ => hJ ▸ h1⟩

/-- **Formula (10.3): surgery on a knot.**  Let the knot `K`, the closed braid of a word with
exponent sum `0` with the vertical field, have the cyclotomic coefficients `c_k` with classes
`C_k` in the Habiro ring.  If surgery on this knot with framing `-s`, `s = ±1`, gives the
oriented manifold `(M, o)`, then `M` is an integral homology sphere and the sum
`∑ₖ (-s)^k q^{-e_k} C_k (q^{k+1}; q)_{k+1} / (1 - q)` of Habiro's series is a value of the
formula for `(M, o)`. -/
theorem HasCyclotomicCoefficients.isUnifiedSurgeryValue
    (hc : HasCyclotomicCoefficients K c) (hcl : ∀ k n, IsLaurentClass n (c k) (Cc k))
    (hK : Braid.IsClosedBraid w K.toLink) (hb : K.IsBlackboard) (he : wordExponent w = 0)
    (s : ℤˣ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsUnifiedSurgeryValue M o (twistSeries s Cc) := by
  have hε : -((s : ℤˣ) : ℤ) = 1 ∨ -((s : ℤˣ) : ℤ) = -1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (isTwistLink_of_isClosedBraid hK hb he s).isUnifiedSurgeryValue
    (Kirby.SurgerySanity.isIntegralHomologySphere_of_framing _ M o hs hε)
    ((DehnSurgery.isAdmissible_knot_iff _).2 hε) hs (hc.isCompletedJonesValue_twistSeries hcl s)

/-- A braid word whose permutation is a single cycle has a closed braid `K` that is a knot, and
for every integer `f` there is an oriented 3-manifold obtained by surgery on this knot with
framing `f`. -/
theorem exists_isSurgery_of_word (w : List (Fin (m + 1 - 1) × Bool))
    (hw : ∀ k, (Braid.strandPerm w).SameCycle 0 k) (f : ℤ) :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid w K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => f⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o := by
  obtain ⟨K, hK, hb, -⟩ := exists_isColoredJonesFunction_knot w 0 hw
  obtain ⟨M, _, _, _, o, -, -, -, hs⟩ := Kirby.SurgerySanity.exists_isSurgery_framedLink
    (⟨K.toLink.toSphere, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  exact ⟨K, M, ‹_›, ‹_›, ‹_›, o, hK, hb, hs⟩

end KnotSurgery

/-! ### Surgery on the figure-eight knot -/

section FigureEight

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}

/-- **On the figure-eight knot with framing `-s` the formula has exactly one value.**  Whatever
framed knot `K'` of `ℝ³` and sign `s'` prepare this framed knot for the twist colours, the
coloured Jones polynomial with the twist colour is the sum of the series for the sign `s`. -/
theorem isCompletedJonesValue_figureEight_iff
    (hK : Braid.IsClosedBraid
      ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool)) K.toLink)
    (hb : K.IsBlackboard) (s : ℤˣ) {K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {s' : Fin 1 → ℤˣ}
    (h' : IsTwistLink K' s' ⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩) (J : HabiroRingB) :
    IsCompletedJonesValue K' (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq (s' i)) J ↔ J = twistSeries s fun _ => 1 := by
  exact (hasCyclotomicCoefficients_figureEight (isColoredJonesFunction_of_isClosedBraid_knot hK hb
    (by decide))).isCompletedJonesValue_iff_of_isTwistLink (fun _ n => isLaurentClass_one n) hK hb
      (by decide) s h' J

/-- **Surgery on the figure-eight knot.**  If surgery on the figure-eight knot with framing `-s`,
`s = ±1`, gives the oriented manifold `(M, o)`, then `M` is an integral homology sphere and
`∑ₖ (-s)^k q^{-e_k} (q^{k+1}; q)_{k+1} / (1 - q)` is a value of the formula for `(M, o)`: the
series (10.3) of the source for the figure-eight knot, in which every coefficient of the twist
element `ω_s` occurs. -/
theorem isUnifiedSurgeryValue_figureEight
    (hK : Braid.IsClosedBraid
      ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool)) K.toLink)
    (hb : K.IsBlackboard) (s : ℤˣ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsUnifiedSurgeryValue M o (twistSeries s fun _ => 1) :=
  (hasCyclotomicCoefficients_figureEight (isColoredJonesFunction_of_isClosedBraid_knot hK hb
    (by decide))).isUnifiedSurgeryValue (fun _ n => isLaurentClass_one n) hK hb (by decide) s hs

/-- **The two surgeries on the figure-eight knot exist and have these values.**  For `s = ±1`
there are a figure-eight knot `K`, the closed braid of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` with the vertical field,
and an oriented 3-manifold `(M, o)` obtained by surgery on `K` with framing `-s`; the sum `J` of
the series `∑ₖ (-s)^k q^{-e_k} (q^{k+1}; q)_{k+1} / (1 - q)` is a value of the formula for
`(M, o)`; it has the value `1` at `q = 1`, and the coefficient of `q - 1` in its expansion at
`q = 1` is `6 s`, six times the Casson invariant of `M`. -/
theorem exists_isUnifiedSurgeryValue_figureEight (s : ℤˣ) :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))
          K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsUnifiedSurgeryValue M o (twistSeries s fun _ => 1) ∧
        HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (twistSeries s fun _ => 1) = 1 ∧
        PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
          (twistSeries s fun _ => 1)) = 6 * (s : ℤ) := by
  obtain ⟨K, M, _, _, _, o, hK, hb, hs⟩ := exists_isSurgery_of_word (m := 2)
    ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (2 + 1 - 1) × Bool)) (by decide)
    (-((s : ℤˣ) : ℤ))
  exact ⟨K, M, ‹_›, ‹_›, ‹_›, o, hK, hb, hs, isUnifiedSurgeryValue_figureEight hK hb s hs,
    coeff_one_taylor_twistSeries_one s⟩

end FigureEight

/-! ### The left-handed trefoil and the Poincaré sphere -/

section Trefoil

/-- **The left-handed trefoil.**  A framed knot whose coloured Jones function is the quantum
trace of the braid word `σ₀⁻³ σ₁ σ₂ σ₃` on five strands, such as the closed braid of this word
with the vertical field, a left-handed trefoil with framing `0`, has the cyclotomic
coefficients `c_k = (-1)^k q^{k(k+3)/2}`, `q = A⁴`:
`J_K(V_n) = [n + 1] ∑_{k ≤ n} (-1)^k q^{k(k+3)/2} ∏_{j = 1}^{k} {n + 1 + j} {n + 1 - j}`. -/
theorem hasCyclotomicCoefficients_leftTrefoil
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hJ : IsColoredJonesFunction K fun n => quantumTraceB
      ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) fun _ => n 0) :
    HasCyclotomicCoefficients K fun k =>
      (-1) ^ k * ((bracketVariable : RatFunc ℚ) ^ 4) ^ (k * (k + 3) / 2) := by
  intro n
  have hu : unnormalized (n + 1) 5
      ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) =
      framed (n + 1) 5 [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] := by
    have h0 : wordExponent
        ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
          List (Fin (5 - 1) × Bool)) = 0 := by
      decide
    rw [unnormalized, h0, mul_zero, LaurentPolynomial.T_zero, one_mul]
  have hq : quantumTraceB
      ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool))
      (fun _ : Fin 5 => n + 1) =
      QuantumGroup.qInt v ((n + 1 : ℕ) : ℤ) * ∑ k ∈ Finset.range (n + 1),
        (-1) ^ k * LaurentPolynomial.T (-(2 * ((k : ℤ) * ((k : ℤ) + 3)))) *
          ∏ j ∈ Finset.range k, brace (((n + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
            brace (((n + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) := by
    rw [quantumTrace_const_eq_framed, ← hu,
      unnormalized_succ (n + 1) 4
        [(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)],
      normalized_leftTrefoil_zero_writhe_eq_sum_brace]
  rw [knotForm_chebyshev hJ n]
  change LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
    (quantumTraceB ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
      List (Fin (5 - 1) × Bool)) (fun _ : Fin 5 => n + 1)) = _
  rw [hq, map_mul, eval₂_qInt, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ((n + k + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + (k : ℤ) := by push_cast; ring
  have hT : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
      (LaurentPolynomial.T (-(2 * ((k : ℤ) * ((k : ℤ) + 3))))) =
      ((bracketVariable : RatFunc ℚ) ^ 4) ^ (k * (k + 3) / 2) := by
    have h2 : ((4 * (k * (k + 3) / 2) : ℕ) : ℤ) = 2 * ((k : ℤ) * ((k : ℤ) + 3)) := by
      have h := two_mul_mul_add_three_div_two k
      have h' : 4 * (k * (k + 3) / 2) = 2 * (k * (k + 3)) := by omega
      rw [h']
      push_cast
      ring
    rw [LaurentPolynomial.eval₂_T, inv_zpow', neg_neg, Units.val_zpow_eq_zpow_val, ← pow_mul,
      ← zpow_natCast, h2]
  rw [e, balancedFallingProd_centered, map_mul, map_mul, map_pow, map_neg, map_one, hT,
    map_prod]
  simp only [map_mul, eval₂_brace, neg_mul_neg]
  ring

/-- The classes in the Habiro ring of the cyclotomic coefficients of the left-handed trefoil:
`C_k = (-1)^k q^{k(k+3)/2}`. -/
noncomputable def trefoilClass (k : ℕ) : HabiroRingB :=
  ((-1 : ℤ) : HabiroRingB) ^ k * HabiroRingB.ofPolynomial X ^ (k * (k + 3) / 2)

/-- The cyclotomic coefficients of the left-handed trefoil are Laurent polynomials in `q` with
the classes `trefoilClass k`. -/
theorem isLaurentClass_trefoilClass (k n : ℕ) :
    IsLaurentClass n ((-1) ^ k * ((bracketVariable : RatFunc ℚ) ^ 4) ^ (k * (k + 3) / 2))
      (trefoilClass k) := by
  have h1 := (isLaurentClass_intCast n (-1)).pow k
  have h2 := (isLaurentClass_aeval n X).pow (k * (k + 3) / 2)
  rw [aeval_X] at h2
  rw [Int.cast_neg, Int.cast_one] at h1
  exact h1.mul h2

/-- **The series of the Poincaré sphere**: the sum `∑ₖ q^k (q^{k+1}; q)_{k+1} / (1 - q)` in the
Habiro ring, the value of the unified invariant on the Poincaré homology sphere in the
source. -/
noncomputable def poincareSeries : HabiroRingB :=
  HabiroRingB.seriesSum
    (fun k => HabiroRingB.ofPolynomial (X ^ k * HabiroRingB.shiftedPochhammer k)) fun k n h => by
      rw [HabiroRingB.proj_ofPolynomial, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact Dvd.dvd.mul_left (HabiroRingB.qPochhammer_dvd_shiftedPochhammer h) _

/-- **Framing `-1` on the left-handed trefoil.**  With the cyclotomic coefficients
`(-1)^k q^{k(k+3)/2}` of the left-handed trefoil and the twist element `ω_+`, Habiro's series is
`∑ₖ q^k (q^{k+1}; q)_{k+1} / (1 - q)`: the powers `(-1)^k q^{-k(k+1)/2}` of the twist element
and the coefficients of the knot combine to `q^k`. -/
theorem twistSeries_one_trefoilClass : twistSeries 1 trefoilClass = poincareSeries := by
  have hx : HabiroRingB.ofPolynomial X * HabiroRingB.ofSeries (fun n => X ^ n) = 1 :=
    HabiroRingB.ofPolynomial_X_mul_ofSeries_X_pow
  have hterm : ∀ k, twistTerm 1 k * trefoilClass k =
      HabiroRingB.ofPolynomial (X ^ k * HabiroRingB.shiftedPochhammer k) := by
    intro k
    have e : k * (k + 3) / 2 = k * (k + 1) / 2 + k := by
      have h1 := two_mul_mul_add_three_div_two k
      have h2 := two_mul_mul_succ_div_two k
      have h3 : k * (k + 3) = k * (k + 1) + 2 * k := by ring
      omega
    have h4 : (HabiroRingB.ofSeries fun n => X ^ n) ^ (k * (k + 1) / 2) *
        HabiroRingB.ofPolynomial X ^ (k * (k + 1) / 2) = 1 := by
      rw [← mul_pow, mul_comm, hx, one_pow]
    have h5 : ((-1 : ℤ) : HabiroRingB) ^ k * ((-1 : ℤ) : HabiroRingB) ^ k = 1 := by
      rw [← mul_pow, ← Int.cast_mul]
      norm_num
    rw [twistTerm, trefoilClass, if_pos rfl, e, pow_add, map_mul, map_pow, Units.val_one]
    linear_combination (((-1 : ℤ) : HabiroRingB) ^ k * ((-1 : ℤ) : HabiroRingB) ^ k *
      HabiroRingB.ofPolynomial X ^ k *
      HabiroRingB.ofPolynomial (HabiroRingB.shiftedPochhammer k)) * h4 +
      (HabiroRingB.ofPolynomial X ^ k *
        HabiroRingB.ofPolynomial (HabiroRingB.shiftedPochhammer k)) * h5
  refine HabiroRingB.ext fun n => ?_
  rw [twistSeries, poincareSeries, HabiroRingB.proj_seriesSum, HabiroRingB.proj_seriesSum]
  simp only [hterm]

/-- **Framing `1` on the left-handed trefoil and framing `-1` on the figure-eight knot.**  With
the cyclotomic coefficients of the left-handed trefoil and the twist element `ω_-`, Habiro's
series is the series of the figure-eight knot for the twist element `ω_+`,
`∑ₖ (-1)^k q^{-k(k+1)/2} (q^{k+1}; q)_{k+1} / (1 - q)`: the two surgeries are known to give the
same manifold, and the formula gives the same value on the two knots. -/
theorem twistSeries_neg_one_trefoilClass :
    twistSeries (-1) trefoilClass = twistSeries 1 fun _ => 1 := by
  have hx : HabiroRingB.ofPolynomial X * HabiroRingB.ofSeries (fun n => X ^ n) = 1 :=
    HabiroRingB.ofPolynomial_X_mul_ofSeries_X_pow
  have hterm : ∀ k, twistTerm (-1) k * trefoilClass k = twistTerm 1 k * 1 := by
    intro k
    have e : k * (k + 2) = k * (k + 1) / 2 + k * (k + 3) / 2 := by
      have h1 := two_mul_mul_add_three_div_two k
      have h2 := two_mul_mul_succ_div_two k
      have h3 : k * (k + 3) = k * (k + 1) + 2 * k := by ring
      have h6 : k * (k + 2) = k * (k + 1) + k := by ring
      omega
    have h4 : (HabiroRingB.ofSeries fun n => X ^ n) ^ (k * (k + 3) / 2) *
        HabiroRingB.ofPolynomial X ^ (k * (k + 3) / 2) = 1 := by
      rw [← mul_pow, mul_comm, hx, one_pow]
    rw [twistTerm, twistTerm, trefoilClass, if_pos rfl, if_neg (by decide), e, pow_add,
      Units.val_neg, Units.val_one, neg_neg, Int.cast_one, one_pow]
    linear_combination (((-1 : ℤ) : HabiroRingB) ^ k *
      (HabiroRingB.ofSeries fun n => X ^ n) ^ (k * (k + 1) / 2) *
      HabiroRingB.ofPolynomial (HabiroRingB.shiftedPochhammer k)) * h4
  refine HabiroRingB.ext fun n => ?_
  rw [twistSeries, twistSeries, HabiroRingB.proj_seriesSum, HabiroRingB.proj_seriesSum]
  simp only [hterm]

/-- **The expansion of the series of the Poincaré sphere at `q = 1`**: the value at `q = 1` is
`1`, and the coefficient of `q - 1` is `-6`, six times the Casson invariant `-1` of the manifold
obtained by surgery with framing `-1` on the left-handed trefoil. -/
theorem coeff_one_taylor_poincareSeries :
    HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one poincareSeries = 1 ∧
      PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one poincareSeries) = -6 := by
  have h0 : trefoilClass 0 = 1 := by simp [trefoilClass]
  have h1 : HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (trefoilClass 1) = -1 := by
    rw [trefoilClass, map_mul, map_pow, map_pow, HabiroRingB.eval_ofPolynomial, map_intCast]
    simp
  rw [← twistSeries_one_trefoilClass]
  refine ⟨by rw [eval_one_twistSeries, h0, map_one], ?_⟩
  rw [coeff_one_taylor_twistSeries, h0, h1]
  simp

/-- **The left-handed trefoil with the twist colours.**  Every knot `K` that is the closed braid
of the word `σ₀⁻³ σ₁ σ₂ σ₃` on five strands with the vertical field, a left-handed trefoil with
framing `0`, has the cyclotomic coefficients `(-1)^k q^{k(k+3)/2}`. -/
theorem hasCyclotomicCoefficients_leftTrefoil_of_isClosedBraid
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid
      ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) K.toLink) (hb : K.IsBlackboard) :
    HasCyclotomicCoefficients K fun k =>
      (-1) ^ k * ((bracketVariable : RatFunc ℚ) ^ 4) ^ (k * (k + 3) / 2) :=
  hasCyclotomicCoefficients_leftTrefoil
    (isColoredJonesFunction_of_isClosedBraid_knot hK hb (by decide))

/-- **The Poincaré sphere.**  If surgery with framing `-1` on the left-handed trefoil gives the
oriented manifold `(M, o)`, then `M` is an integral homology sphere and
`∑ₖ q^k (q^{k+1}; q)_{k+1} / (1 - q)` is a value of the formula for `(M, o)`: the value of the
source for the Poincaré homology sphere. -/
theorem isUnifiedSurgeryValue_poincareSeries {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid
      ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) K.toLink) (hb : K.IsBlackboard)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsUnifiedSurgeryValue M o poincareSeries := by
  rw [← twistSeries_one_trefoilClass]
  exact (hasCyclotomicCoefficients_leftTrefoil_of_isClosedBraid hK hb).isUnifiedSurgeryValue
    isLaurentClass_trefoilClass hK hb (by decide) 1 hs

/-- **On the left-handed trefoil with framing `-1` the formula has exactly one value**, the
series of the Poincaré sphere, whatever framed knot of `ℝ³` and sign prepare it for the twist
colours. -/
theorem isCompletedJonesValue_leftTrefoil_iff {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid
      ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) K.toLink) (hb : K.IsBlackboard)
    {K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {s' : Fin 1 → ℤˣ}
    (h' : IsTwistLink K' s' ⟨K.toLink.toSphere, fun _ => -1⟩) (J : HabiroRingB) :
    IsCompletedJonesValue K' (fun i => QuantumSl2.twistElement (bracketVariable ^ 2)
        not_isOfFinOrder_bracketVariable_sq (s' i)) J ↔ J = poincareSeries := by
  rw [← twistSeries_one_trefoilClass]
  exact (hasCyclotomicCoefficients_leftTrefoil_of_isClosedBraid
    hK hb).isCompletedJonesValue_iff_of_isTwistLink isLaurentClass_trefoilClass hK hb (by decide)
      1 h' J

/-- **Framing `1` on the left-handed trefoil.**  If surgery with framing `1` on the left-handed
trefoil gives the oriented manifold `(M, o)`, the series
`∑ₖ (-1)^k q^{-k(k+1)/2} (q^{k+1}; q)_{k+1} / (1 - q)` of the surgery with framing `-1` on the
figure-eight knot is a value of the formula for `(M, o)`. -/
theorem isUnifiedSurgeryValue_leftTrefoil_one {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid
      ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) K.toLink) (hb : K.IsBlackboard)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => 1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsUnifiedSurgeryValue M o (twistSeries 1 fun _ => 1) := by
  rw [← twistSeries_neg_one_trefoilClass]
  exact (hasCyclotomicCoefficients_leftTrefoil_of_isClosedBraid hK hb).isUnifiedSurgeryValue
    isLaurentClass_trefoilClass hK hb (by decide) (-1) hs

/-- **The Poincaré sphere exists and has this value.**  There are a left-handed trefoil `K`, the
closed braid of `σ₀⁻³ σ₁ σ₂ σ₃` with the vertical field, and an oriented 3-manifold `(M, o)`
obtained by surgery on `K` with framing `-1`; the sum `∑ₖ q^k (q^{k+1}; q)_{k+1} / (1 - q)` is a
value of the formula for `(M, o)`; it has the value `1` at `q = 1`, and the coefficient of
`q - 1` in its expansion at `q = 1` is `-6`. -/
theorem exists_isUnifiedSurgeryValue_poincareSeries :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
            List (Fin (5 - 1) × Bool)) K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsUnifiedSurgeryValue M o poincareSeries ∧
        HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one poincareSeries = 1 ∧
        PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one poincareSeries) = -6 := by
  obtain ⟨K, M, _, _, _, o, hK, hb, hs⟩ := exists_isSurgery_of_word (m := 4)
    ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
      List (Fin (4 + 1 - 1) × Bool)) (by decide) (-1)
  exact ⟨K, M, _, _, _, o, hK, hb, hs, isUnifiedSurgeryValue_poincareSeries hK hb hs,
    coeff_one_taylor_poincareSeries⟩

end Trefoil

/-! ### The right-handed trefoil and the opposite orientation -/

section Mirror

/-- **The right-handed trefoil.**  A framed knot whose coloured Jones function is the quantum
trace of the braid word `σ₀³ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands, such as the closed braid of this
word with the vertical field, a right-handed trefoil with framing `0`, has the cyclotomic
coefficients `c_k = (-1)^k q^{-k(k+3)/2}`, `q = A⁴`: those of the left-handed trefoil with `q⁻¹`
in the place of `q`. -/
theorem hasCyclotomicCoefficients_rightTrefoil
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hJ : IsColoredJonesFunction K fun n => quantumTraceB
      ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool)) fun _ => n 0) :
    HasCyclotomicCoefficients K fun k =>
      (-1) ^ k * (((bracketVariable : RatFunc ℚ) ^ 4)⁻¹) ^ (k * (k + 3) / 2) := by
  intro n
  have hu : unnormalized (n + 1) 5
      ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool)) =
      framed (n + 1) 5 [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] := by
    have h0 : wordExponent
        ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
          List (Fin (5 - 1) × Bool)) = 0 := by
      decide
    rw [unnormalized, h0, mul_zero, LaurentPolynomial.T_zero, one_mul]
  have hq : quantumTraceB
      ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool))
      (fun _ : Fin 5 => n + 1) =
      QuantumGroup.qInt v ((n + 1 : ℕ) : ℤ) * ∑ k ∈ Finset.range (n + 1),
        (-1) ^ k * LaurentPolynomial.T (2 * ((k : ℤ) * ((k : ℤ) + 3))) *
          ∏ j ∈ Finset.range k, brace (((n + 1 : ℕ) : ℤ) + ((j : ℤ) + 1)) *
            brace (((n + 1 : ℕ) : ℤ) - ((j : ℤ) + 1)) := by
    rw [quantumTrace_const_eq_framed, ← hu,
      unnormalized_succ (n + 1) 4
        [(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)],
      normalized_rightTrefoil_zero_writhe_eq_sum_brace]
  rw [knotForm_chebyshev hJ n]
  change LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
    (quantumTraceB ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
      List (Fin (5 - 1) × Bool)) (fun _ : Fin 5 => n + 1)) = _
  rw [hq, map_mul, eval₂_qInt, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ((n + k + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + (k : ℤ) := by push_cast; ring
  have hT : LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) bracketVariable⁻¹
      (LaurentPolynomial.T (2 * ((k : ℤ) * ((k : ℤ) + 3)))) =
      (((bracketVariable : RatFunc ℚ) ^ 4)⁻¹) ^ (k * (k + 3) / 2) := by
    have h2 : ((4 * (k * (k + 3) / 2) : ℕ) : ℤ) = 2 * ((k : ℤ) * ((k : ℤ) + 3)) := by
      have h := two_mul_mul_add_three_div_two k
      have h' : 4 * (k * (k + 3) / 2) = 2 * (k * (k + 3)) := by omega
      rw [h']
      push_cast
      ring
    rw [LaurentPolynomial.eval₂_T, inv_zpow', Units.val_zpow_eq_zpow_val, ← h2, zpow_neg,
      zpow_natCast, inv_pow, pow_mul]
  rw [e, balancedFallingProd_centered, map_mul, map_mul, map_pow, map_neg, map_one, hT,
    map_prod]
  simp only [map_mul, eval₂_brace, neg_mul_neg]
  ring

/-- The classes in the Habiro ring of the cyclotomic coefficients of the right-handed trefoil:
`C_k = (-1)^k q^{-k(k+3)/2}`, with `q⁻¹ = ∑ₙ qⁿ (q)_n`. -/
noncomputable def rightTrefoilClass (k : ℕ) : HabiroRingB :=
  ((-1 : ℤ) : HabiroRingB) ^ k * (HabiroRingB.ofSeries fun n => X ^ n) ^ (k * (k + 3) / 2)

/-- The cyclotomic coefficients of the right-handed trefoil are Laurent polynomials in `q` with
the classes `rightTrefoilClass k`. -/
theorem isLaurentClass_rightTrefoilClass (k n : ℕ) :
    IsLaurentClass n ((-1) ^ k * (((bracketVariable : RatFunc ℚ) ^ 4)⁻¹) ^ (k * (k + 3) / 2))
      (rightTrefoilClass k) := by
  have h1 := (isLaurentClass_intCast n (-1)).pow k
  have h2 := (isLaurentClass_inv HabiroRingB.ofPolynomial_X_mul_ofSeries_X_pow n).pow
    (k * (k + 3) / 2)
  rw [Int.cast_neg, Int.cast_one] at h1
  exact h1.mul h2

/-- **The expansion at `q = 1` of the series of the right-handed trefoil** for the twist element
`ω_-`, the sum `∑ₖ (-1)^k q^{-k(3k+7)/2} (q^{k+1}; q)_{k+1} / (1 - q)`: the value at `q = 1` is
`1`, and the coefficient of `q - 1` is `6`, the opposite of the coefficient `-6` of the series
of the Poincaré sphere. -/
theorem coeff_one_taylor_twistSeries_rightTrefoilClass :
    HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (twistSeries (-1) rightTrefoilClass) = 1 ∧
      PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
        (twistSeries (-1) rightTrefoilClass)) = 6 := by
  have hq : HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (HabiroRingB.ofSeries fun n => X ^ n) =
      1 := by
    have h := HabiroRingB.mul_eval_ofSeries_X_pow (ζ := (1 : ℤ)) IsOfFinOrder.one
    rwa [one_mul] at h
  have h0 : rightTrefoilClass 0 = 1 := by simp [rightTrefoilClass]
  have h1 : HabiroRingB.eval (1 : ℤ) IsOfFinOrder.one (rightTrefoilClass 1) = -1 := by
    rw [rightTrefoilClass, map_mul, map_pow, map_pow, hq, map_intCast]
    simp
  refine ⟨by rw [eval_one_twistSeries, h0, map_one], ?_⟩
  rw [coeff_one_taylor_twistSeries, h0, h1]
  simp

/-- **Framing `1` on the right-handed trefoil.**  If surgery with framing `1` on the
right-handed trefoil gives the oriented manifold `(M, o)`, then `M` is an integral homology
sphere and the sum `∑ₖ (-1)^k q^{-k(3k+7)/2} (q^{k+1}; q)_{k+1} / (1 - q)` of Habiro's series is a
value of the formula for `(M, o)`. -/
theorem isUnifiedSurgeryValue_rightTrefoil_one
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid
      ([(0, true), (0, true), (0, true), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool)) K.toLink) (hb : K.IsBlackboard)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => 1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsUnifiedSurgeryValue M o (twistSeries (-1) rightTrefoilClass) :=
  (hasCyclotomicCoefficients_rightTrefoil
    (isColoredJonesFunction_of_isClosedBraid_knot hK hb (by decide))).isUnifiedSurgeryValue
      isLaurentClass_rightTrefoilClass hK hb (by decide) (-1) hs

/-- The mirror image, under the reflection `(x, y, z) ↦ (x, y, -z)`, of a framed link of `ℝ³`
with the vertical field, again with the vertical field: the reflection maps the vertical field
to its opposite, which is nowhere tangent to the mirror image. -/
noncomputable def mirrorBlackboard {m : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
    (hb : K.IsBlackboard) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m where
  toLink := K.toLink.mirror
  framing _ _ := EuclideanSpace.single 2 1
  contDiff_framing' _ := contDiff_const
  periodic_framing' _ _ := rfl
  not_tangent' i t c h := by
    have hd : HasDerivAt (K.toLink i) (deriv (K.toLink i) t) t :=
      ((K.toLink.contDiff i).differentiable (by simp) t).hasDerivAt
    have hm : deriv (K.toLink.mirror i) t = Knot.mirrorMap (deriv (K.toLink i) t) :=
      ((Knot.mirrorMap : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).deriv
    refine K.not_tangent i t (-c) ?_
    rw [hb i t, neg_smul, ← neg_eq_iff_eq_neg]
    have h' := congrArg Knot.mirrorMap h
    rw [hm, map_smul] at h'
    have e1 : Knot.mirrorMap (EuclideanSpace.single 2 (1 : ℝ)) =
        -EuclideanSpace.single 2 (1 : ℝ) := by
      ext j
      fin_cases j <;> simp [Knot.mirrorMap_apply]
    have e2 : Knot.mirrorMap (Knot.mirrorMap (deriv (K.toLink i) t)) = deriv (K.toLink i) t := by
      ext j
      fin_cases j <;> simp [Knot.mirrorMap_apply]
    rw [e1, e2] at h'
    exact h'

/-- **The opposite orientation.**  If surgery with framing `-1` on the left-handed trefoil gives
the oriented manifold `(M, o)`, then `M` with the opposite orientation is obtained by surgery
with framing `1` on the mirror image of the knot, a right-handed trefoil, and the series of the
right-handed trefoil is a value of the formula for `(M, -o)`. -/
theorem isUnifiedSurgeryValue_neg_of_leftTrefoil
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : Braid.IsClosedBraid
      ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) K.toLink) (hb : K.IsBlackboard)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    IsUnifiedSurgeryValue M (-o) (twistSeries (-1) rightTrefoilClass) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hs' := hs.mapDiffeo_of_reverses Braid.reflectDiffeomorph Braid.reflectDiffeomorph_reverses
  have e : (mirrorBlackboard K hb).toLink.toSphere =
      K.toLink.toSphere.mapDiffeo Braid.reflectDiffeomorph :=
    Braid.mirror_toSphere_eq_mapDiffeo K.toLink
  refine isUnifiedSurgeryValue_rightTrefoil_one (K := mirrorBlackboard K hb) hK.mirror
    (fun _ _ => rfl) ?_
  rw [e]
  simpa using hs'

/-- **Reversing the orientation changes the value.**  There are a left-handed trefoil `K` and an
oriented 3-manifold `(M, o)` obtained by surgery on `K` with framing `-1`, such that the series
of the Poincaré sphere is a value of the formula for `(M, o)` and the series of the right-handed
trefoil is a value of the formula for `M` with the opposite orientation; the coefficients of
`q - 1` in their expansions at `q = 1` are `-6` and `6`, so the two series are different. -/
theorem exists_isUnifiedSurgeryValue_poincareSeries_neg :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
            List (Fin (5 - 1) × Bool)) K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsUnifiedSurgeryValue M o poincareSeries ∧
        IsUnifiedSurgeryValue M (-o) (twistSeries (-1) rightTrefoilClass) ∧
        PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one poincareSeries) = -6 ∧
        PowerSeries.coeff 1 (HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one
          (twistSeries (-1) rightTrefoilClass)) = 6 ∧
        poincareSeries ≠ twistSeries (-1) rightTrefoilClass := by
  obtain ⟨K, M, _, _, _, o, hK, hb, hs⟩ := exists_isSurgery_of_word (m := 4)
    ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
      List (Fin (4 + 1 - 1) × Bool)) (by decide) (-1)
  refine ⟨K, M, _, _, _, o, hK, hb, hs, isUnifiedSurgeryValue_poincareSeries hK hb hs,
    isUnifiedSurgeryValue_neg_of_leftTrefoil hK hb hs, coeff_one_taylor_poincareSeries.2,
    coeff_one_taylor_twistSeries_rightTrefoilClass.2, fun h => ?_⟩
  have h1 := coeff_one_taylor_poincareSeries.2
  rw [h, coeff_one_taylor_twistSeries_rightTrefoilClass.2] at h1
  norm_num at h1

end Mirror

end WRT
