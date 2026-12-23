/-
Tests for the unified invariant of Witten, Reshetikhin and Turaev.
-/
import Canon.WRT.Unified
import Canon.Lemmas.HabiroRing.Basic
import Canon.Lemmas.HabiroRing.Injective
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.WRT.FourthRoot
import Canon.Lemmas.WRT.FramedKnotSum
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.WRT.PoincareElement
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold3.HomologySphere.Sanity
import Canon.WRT.Bracket.Sanity
import Canon.WRT.Witnesses.PoincareSphere
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `WRT.IsUnifiedInvariant.Interpolates` and `WRT.IsUnifiedInvariant`

Interpolation of a family of values by an element of the Habiro ring:

* a polynomial in `q` interpolates its own values, the element `∑ qⁿ (q)_n` interpolates
  `ζ ↦ ζ⁻¹`, products of interpolated families are interpolated by products;
* the interpolated values lie in `ℤ[ζ]`; a family with at most one value at each root of unity
  is interpolated by at most one element, and for such a family to be interpolated by `J` is to
  have the value `ev_ζ(J)` and no other; the family with the two values `1` and `ζ` is
  interpolated by `1` and by `q`;
* families that are not interpolated: a family with no value, the constant family `1 / 2`, a
  family whose value depends on the fourth root, a family without a value at the roots of one
  order, a family without a value at one fourth root of `1`;
* only the pairs of a root of unity of order `r` and a fourth root of it of order `4r` matter.

Unified invariants of oriented 3-manifolds:

* the element `1` is a unified invariant of the 3-sphere, and the only one if the surgery
  formula gives `1` on every framed link on which surgery gives the sphere;
* for a manifold on which `τ` has at most one value at each root of unity, the condition says
  that the evaluations of the element are the values of `τ`, as in the source; the unified
  invariant is then unique, and two such manifolds whose values of `τ` agree on a set of roots
  of unity with a limit point have the same one;
* a unified invariant has the value `1` at `q = 1` and at `q = -1`, where `τ` is proved to have
  this value and no other, so neither `0` nor `q` is ever one; its manifold is the result of
  surgery on a framed link, so Euclidean space has none, and real projective space has none; it is
  one of every oriented manifold diffeomorphic to its manifold; the values of `τ` that it gives
  lie in `ℤ[ζ]` and are carried to each other by the ring homomorphisms of `ℂ`; the condition may
  be stated with the fourth root `-A` of the source;
* the Poincaré homology sphere, given by surgery on the left-handed trefoil with framing `-1`:
  the surgery formula of level `5` on this diagram is `ζ + ζ² - ζ⁴` with `ζ = A⁴`, a value of
  `τ`; so a unified invariant has at `ζ` the value of the series (16.1) of the source, as soon
  as `τ` has only one value there; on the right-handed trefoil with framing `1`, the mirror
  image, the value is that of the series at `ζ⁻¹`; the two values differ, so the two manifolds
  then have different unified invariants;
* the Poincaré homology sphere is built: an integral homology sphere with that surgery diagram
  exists, and the value of level `5` is a value of `τ` on it; with nothing assumed, a unified
  invariant of it has this value at `ζ` and not that of the mirror image, or else `τ` has a
  second value of level `5` on it; the surgery with framing `0` on the same knot is a built
  closed manifold without a unified invariant;
* the series (16.1) of the source is an element of the Habiro ring that interpolates `τ` of the
  built Poincaré homology sphere at the levels `1`, `2` and `5`, with nothing assumed.
-/

namespace WRT

open Polynomial Diagram
open scoped Manifold ContDiff

/-! ### Fourth roots -/

/-- The imaginary unit, as a unit of `ℂ`: a primitive fourth root of unity whose fourth power
is the root of unity `1`, of order `1`. -/
theorem exists_pow_four_eq_one_and_isPrimitiveRoot :
    ∃ A : ℂˣ, (A : ℂ) = Complex.I ∧ (A : ℂ) ^ 4 = 1 ∧
      IsPrimitiveRoot (A : ℂ) (4 * orderOf (1 : ℂ)) :=
  ⟨Units.mk0 Complex.I Complex.I_ne_zero, rfl, Complex.I_pow_four, by
    rw [orderOf_one, mul_one]; exact Complex.isPrimitiveRoot_I⟩

/-- Every positive integer `n` is the order of a complex root of unity that has a fourth root
of order `4n`. -/
theorem exists_orderOf_eq_and_isPrimitiveRoot {n : ℕ} (hn : 0 < n) :
    ∃ (ζ : ℂ) (_ : IsOfFinOrder ζ) (A : ℂˣ), orderOf ζ = n ∧ (A : ℂ) ^ 4 = ζ ∧
      IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) := by
  have hprim := Complex.isPrimitiveRoot_exp n hn.ne'
  have hζ : IsOfFinOrder (Complex.exp (2 * Real.pi * Complex.I / n)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hprim.pow_eq_one⟩
  obtain ⟨A, hA, hA'⟩ := exists_isPrimitiveRoot_pow_four_eq hζ
  exact ⟨_, hζ, A, hprim.eq_orderOf.symm, hA, hA'⟩

/-! ### Interpolation of a family of values -/

/-- A polynomial `P` in `q` interpolates the family of its values `ζ ↦ P(ζ)`. -/
theorem IsUnifiedInvariant.interpolates_ofPolynomial (P : ℤ[X]) :
    IsUnifiedInvariant.Interpolates (fun _ A t => t = aeval ((A : ℂ) ^ 4) P)
      (HabiroRingB.ofPolynomial P) := by
  intro ζ hζ A hA _
  rw [HabiroRingB.eval_ofPolynomial, hA]

/-- The element `1` interpolates the constant family `1`. -/
theorem IsUnifiedInvariant.interpolates_one :
    IsUnifiedInvariant.Interpolates (fun _ _ t => t = 1) 1 := by
  intro ζ hζ A _ _
  exact map_one _

/-- The element `q` interpolates the family `ζ ↦ ζ`, and no other element does. -/
theorem IsUnifiedInvariant.interpolates_id_iff (J : HabiroRingB) :
    IsUnifiedInvariant.Interpolates (fun _ A t => t = (A : ℂ) ^ 4) J ↔
      J = HabiroRingB.ofPolynomial X := by
  constructor
  · intro h
    refine HabiroRingB.eq_of_forall_eval_eq fun ζ hζ => ?_
    obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hζ
    rw [h ζ hζ A hA hprim, HabiroRingB.eval_ofPolynomial, aeval_X, hA]
  · rintro rfl ζ hζ A hA _
    rw [HabiroRingB.eval_ofPolynomial, aeval_X, hA]

/-- The element `∑ qⁿ (q)_n`, which is not a polynomial, interpolates the family `ζ ↦ ζ⁻¹`. -/
theorem IsUnifiedInvariant.interpolates_inv :
    IsUnifiedInvariant.Interpolates (fun _ A t => t = ((A : ℂ) ^ 4)⁻¹)
      (HabiroRingB.ofSeries fun n => (X : ℤ[X]) ^ n) := by
  intro ζ hζ A hA _
  rw [hA]
  exact eq_inv_of_mul_eq_one_right (HabiroRingB.mul_eval_ofSeries_X_pow hζ)

/-- Products of interpolated families are interpolated by products. -/
theorem IsUnifiedInvariant.Interpolates.mul {V W : ℕ → ℂˣ → ℂ → Prop} {J K : HabiroRingB}
    (hJ : IsUnifiedInvariant.Interpolates V J) (hK : IsUnifiedInvariant.Interpolates W K) :
    IsUnifiedInvariant.Interpolates (fun r A t => ∃ s u, V r A s ∧ W r A u ∧ t = s * u)
      (J * K) := by
  intro ζ hζ A hA hprim
  exact ⟨_, _, hJ ζ hζ A hA hprim, hK ζ hζ A hA hprim, map_mul _ _ _⟩

/-- The interpolated values lie in the ring `ℤ[ζ]`: at every root of unity `ζ` and every
admissible fourth root there is a value in `ℤ[ζ]`. -/
theorem IsUnifiedInvariant.Interpolates.exists_mem_adjoin {V : ℕ → ℂˣ → ℂ → Prop}
    {J : HabiroRingB} (hJ : IsUnifiedInvariant.Interpolates V J) {ζ : ℂ} (hζ : IsOfFinOrder ζ)
    (A : ℂˣ) (hA : (A : ℂ) ^ 4 = ζ)
    (hprim : IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ)) :
    ∃ t ∈ Algebra.adjoin ℤ {ζ}, V (orderOf ζ) A t :=
  ⟨_, HabiroRingB.eval_mem_adjoin hζ J, hJ ζ hζ A hA hprim⟩

/-- A family with at most one value at each level and root is interpolated by at most one
element of the Habiro ring. -/
theorem IsUnifiedInvariant.Interpolates.eq {V : ℕ → ℂˣ → ℂ → Prop} {J K : HabiroRingB}
    (hJ : IsUnifiedInvariant.Interpolates V J) (hK : IsUnifiedInvariant.Interpolates V K)
    (hV : ∀ r A s t, V r A s → V r A t → s = t) : J = K := by
  refine HabiroRingB.eq_of_forall_eval_eq fun ζ hζ => ?_
  obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hζ
  exact hV _ A _ _ (hJ ζ hζ A hA hprim) (hK ζ hζ A hA hprim)

/-- For a family with at most one value at each level and root, to be interpolated by `J` is to
have the value `ev_ζ(J)` and no other, at every root of unity `ζ` and every admissible fourth
root: the form `ev_ζ(J) = τ_ζ` of the source. -/
theorem IsUnifiedInvariant.interpolates_iff_forall_iff {V : ℕ → ℂˣ → ℂ → Prop}
    (hV : ∀ r A s t, V r A s → V r A t → s = t) (J : HabiroRingB) :
    IsUnifiedInvariant.Interpolates V J ↔
      ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
        IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
          ∀ t : ℂ, V (orderOf ζ) A t ↔ t = HabiroRingB.eval ζ hζ J :=
  ⟨fun h ζ hζ A hA hprim _ => ⟨fun ht => hV _ A _ _ ht (h ζ hζ A hA hprim), fun ht =>
    ht ▸ h ζ hζ A hA hprim⟩, fun h ζ hζ A hA hprim => (h ζ hζ A hA hprim _).2 rfl⟩

/-- A family with two values may be interpolated by two elements: the family with the values
`1` and `ζ` at every root of unity `ζ` is interpolated by `1` and by `q`, which are different
elements of the Habiro ring. -/
theorem IsUnifiedInvariant.interpolates_one_and_X :
    IsUnifiedInvariant.Interpolates (fun _ A t => t = 1 ∨ t = (A : ℂ) ^ 4) 1 ∧
      IsUnifiedInvariant.Interpolates (fun _ A t => t = 1 ∨ t = (A : ℂ) ^ 4)
        (HabiroRingB.ofPolynomial X) ∧
      (1 : HabiroRingB) ≠ HabiroRingB.ofPolynomial X := by
  refine ⟨fun ζ hζ A _ _ => Or.inl (map_one _), fun ζ hζ A hA _ => Or.inr ?_, fun h => ?_⟩
  · rw [HabiroRingB.eval_ofPolynomial, aeval_X, hA]
  · have hζ : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by norm_num⟩
    have h1 := congrArg (HabiroRingB.eval (-1 : ℂ) hζ) h
    rw [map_one, HabiroRingB.eval_ofPolynomial, aeval_X] at h1
    norm_num at h1

/-- A family with no value is interpolated by no element. -/
theorem IsUnifiedInvariant.not_interpolates_false (J : HabiroRingB) :
    ¬IsUnifiedInvariant.Interpolates (fun _ _ _ => False) J := by
  intro h
  obtain ⟨A, -, hA, hprim⟩ := exists_pow_four_eq_one_and_isPrimitiveRoot
  exact h 1 IsOfFinOrder.one A hA hprim

/-- The constant family `1 / 2` is interpolated by no element: the value at `ζ = 1` is not an
integer. -/
theorem IsUnifiedInvariant.not_interpolates_half (J : HabiroRingB) :
    ¬IsUnifiedInvariant.Interpolates (fun _ _ t => t = 1 / 2) J := by
  intro h
  obtain ⟨A, -, hA, hprim⟩ := exists_pow_four_eq_one_and_isPrimitiveRoot
  have hmem := HabiroRingB.eval_mem_adjoin (IsOfFinOrder.one (G := ℂ)) J
  rw [h 1 IsOfFinOrder.one A hA hprim, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hp' : ((p.eval 1 : ℤ) : ℂ) = 1 / 2 := by
    rw [← hp]
    simp [Polynomial.aeval_def, Polynomial.eval₂_at_one]
  have h2 : ((2 * p.eval 1 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [hp']
    norm_num
  have h3 : 2 * p.eval 1 = 1 := by exact_mod_cast h2
  omega

/-- A family whose value depends on the choice of the fourth root is interpolated by no
element: at `ζ = 1` both `i` and `-i` are admissible fourth roots. -/
theorem IsUnifiedInvariant.not_interpolates_root (J : HabiroRingB) :
    ¬IsUnifiedInvariant.Interpolates (fun _ A t => t = (A : ℂ)) J := by
  intro h
  have h1 := h 1 IsOfFinOrder.one (Units.mk0 Complex.I Complex.I_ne_zero) Complex.I_pow_four
    (by rw [orderOf_one, mul_one]; exact Complex.isPrimitiveRoot_I)
  have h2 := h 1 IsOfFinOrder.one (Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))
    (by rw [Units.val_mk0, neg_pow, Complex.I_pow_four]; norm_num)
    (by rw [orderOf_one, mul_one]; exact Complex.isPrimitiveRoot_neg_I)
  rw [h1, Units.val_mk0, Units.val_mk0] at h2
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination h2
  simp [Complex.I_ne_zero] at h3

/-- The roots of unity of every order count: a family that has the value `1` at all levels but
one, and no value at that level `n ≥ 1`, is interpolated by no element. -/
theorem IsUnifiedInvariant.not_interpolates_of_no_value_at {n : ℕ} (hn : 0 < n)
    (J : HabiroRingB) : ¬IsUnifiedInvariant.Interpolates (fun r _ t => r ≠ n ∧ t = 1) J := by
  intro h
  obtain ⟨ζ, hζ, A, hord, hA, hprim⟩ := exists_orderOf_eq_and_isPrimitiveRoot hn
  exact (h ζ hζ A hA hprim).1 hord

/-- Every admissible fourth root counts: a family that has the value `1` except at the fourth
root `-i` of `1`, where it has none, is interpolated by no element. -/
theorem IsUnifiedInvariant.not_interpolates_of_no_value_at_neg_I (J : HabiroRingB) :
    ¬IsUnifiedInvariant.Interpolates (fun _ A t => (A : ℂ) ≠ -Complex.I ∧ t = 1) J := by
  intro h
  exact (h 1 IsOfFinOrder.one (Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero))
    (by rw [Units.val_mk0, neg_pow, Complex.I_pow_four]; norm_num)
    (by rw [orderOf_one, mul_one]; exact Complex.isPrimitiveRoot_neg_I)).1 rfl

/-- Only the admissible pairs count, and the level is the order of the root of unity: a family
that has the value `1` at the pairs `(r, A)` with `A` a primitive `4r`-th root of unity whose
fourth power has order `r`, and no value at any other pair, is interpolated by `1`. -/
theorem IsUnifiedInvariant.interpolates_of_value_at_admissible :
    IsUnifiedInvariant.Interpolates
      (fun r A t => IsPrimitiveRoot (A : ℂ) (4 * r) ∧ orderOf ((A : ℂ) ^ 4) = r ∧ t = 1) 1 := by
  intro ζ hζ A hA hprim
  exact ⟨hprim, by rw [hA], map_one _⟩

/-! ### Unified invariants of homology spheres -/

/-- The element `1` is a unified invariant of the 3-sphere with its standard orientation. -/
theorem isUnifiedInvariant_sphere_one :
    IsUnifiedInvariant (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 :=
  ⟨Manifold3.isIntegralHomologySphere_sphere, fun ζ hζ A _ _ => by
    rw [map_one]
    exact isValue_sphere_one _ A (orderOf_pos_iff.mpr hζ)⟩

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {J K : HabiroRingB}

/-- The form of the source.  On a manifold on which `τ` has at most one value at each level and
root, `J` is a unified invariant exactly when the manifold is an integral homology sphere and
`ev_ζ(J) = τ_ζ(M)` at every root of unity: the evaluation is a value of `τ`, and the only
one. -/
theorem isUnifiedInvariant_iff_forall_isValue_iff
    (hV : ∀ (r : ℕ) (A : ℂˣ) (s t : ℂ), IsValue r A M o s → IsValue r A M o t → s = t) :
    IsUnifiedInvariant M o J ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
      ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (A : ℂˣ), (A : ℂ) ^ 4 = ζ →
        IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ) →
          ∀ t : ℂ, IsValue (orderOf ζ) A M o t ↔ t = HabiroRingB.eval ζ hζ J :=
  and_congr_right fun _ => IsUnifiedInvariant.interpolates_iff_forall_iff hV J

/-- A unified invariant has the value `1` at `q = 1`, as `τ₁(M) = 1`. -/
theorem IsUnifiedInvariant.eval_one (h : IsUnifiedInvariant M o J) :
    HabiroRingB.eval (1 : ℂ) IsOfFinOrder.one J = 1 := by
  obtain ⟨A, -, hA, hprim⟩ := exists_pow_four_eq_one_and_isPrimitiveRoot
  have h1 := h.2 1 IsOfFinOrder.one A hA hprim
  rw [orderOf_one] at h1
  exact (isValue_one_iff.mp h1).1

/-- A unified invariant has the value `1` at `q = -1`: the invariant of level `2` is `1`. -/
theorem IsUnifiedInvariant.eval_neg_one (h : IsUnifiedInvariant M o J)
    (hζ : IsOfFinOrder (-1 : ℂ)) : HabiroRingB.eval (-1 : ℂ) hζ J = 1 := by
  have hord : orderOf (-1 : ℂ) = 2 := by
    rw [orderOf_neg_one, if_neg (by rw [ringChar.eq_zero]; norm_num)]
  have hB := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have hB0 := hB.ne_zero (by norm_num)
  have hB4 : Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) ^ 4 = -1 :=
    (hB.pow (by norm_num) (by norm_num : 8 = 4 * 2)).eq_neg_one_of_two_right
  have h2 := h.2 (-1) hζ (Units.mk0 _ hB0) hB4 (by rw [hord]; exact hB)
  rw [hord] at h2
  exact (isValue_two_iff.mp h2).1

/-- The element `0` of the Habiro ring is not a unified invariant of any oriented manifold. -/
theorem not_isUnifiedInvariant_zero : ¬IsUnifiedInvariant M o 0 := fun h => by
  simpa using h.eval_one

/-- The element `q` of the Habiro ring, which has the value `1` at `q = 1`, is not a unified
invariant of any oriented manifold: its value at `q = -1` is `-1`. -/
theorem not_isUnifiedInvariant_X : ¬IsUnifiedInvariant M o (HabiroRingB.ofPolynomial X) :=
  fun h => by
    have hζ : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by norm_num⟩
    have h1 := h.eval_neg_one hζ
    rw [HabiroRingB.eval_ofPolynomial, aeval_X] at h1
    norm_num at h1

/-- A manifold with a unified invariant is the result of surgery on a framed link in the
3-sphere. -/
theorem IsUnifiedInvariant.exists_isSurgery (h : IsUnifiedInvariant M o J) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n), Kirby.IsSurgery L M o := by
  obtain ⟨A, -, hA, hprim⟩ := exists_pow_four_eq_one_and_isPrimitiveRoot
  exact (h.2 1 IsOfFinOrder.one A hA hprim).exists_isSurgery

/-- Euclidean space `ℝ³` with its standard orientation has no unified invariant. -/
theorem not_isUnifiedInvariant_euclidean (J : HabiroRingB) :
    ¬IsUnifiedInvariant (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) J :=
  fun h => by
    obtain ⟨n, L, hL⟩ := h.exists_isSurgery
    exact Kirby.not_isSurgery_of_noncompactSpace hL

/-- Real projective 3-space, with any orientation, has no unified invariant: its first homology
group has order two. -/
theorem not_isUnifiedInvariant_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
    (J : HabiroRingB) :
    ¬IsUnifiedInvariant (Manifold3.SphereQuotient Quaternion.signSubgroup) o J := fun h =>
  Manifold3.not_isIntegralHomologySphere_projectiveSpace h.1

/-- A unified invariant of `(M, o)` is a unified invariant of every oriented manifold related to
`(M, o)` by an orientation-preserving diffeomorphism. -/
theorem IsUnifiedInvariant.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : IsUnifiedInvariant M o J)
    (hd : o.Diffeomorphic o') : IsUnifiedInvariant M' o' J := by
  obtain ⟨f, -⟩ := id hd
  exact ⟨h.1.of_homeomorph f.toHomeomorph (by simp), fun ζ hζ A hA hprim =>
    (h.2 ζ hζ A hA hprim).of_diffeomorphic hd⟩

/-- Integrality: if `(M, o)` has a unified invariant, then at every root of unity `ζ` and every
admissible fourth root the invariant `τ` has a value in `ℤ[ζ]`. -/
theorem IsUnifiedInvariant.exists_isValue_mem_adjoin (h : IsUnifiedInvariant M o J) {ζ : ℂ}
    (hζ : IsOfFinOrder ζ) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = ζ)
    (hprim : IsPrimitiveRoot (A : ℂ) (4 * orderOf ζ)) :
    ∃ t ∈ Algebra.adjoin ℤ {ζ}, IsValue (orderOf ζ) A M o t :=
  ⟨_, HabiroRingB.eval_mem_adjoin hζ J, h.2 ζ hζ A hA hprim⟩

/-- Galois equivariance: if `(M, o)` has the unified invariant `J`, then for every ring
homomorphism `α` of `ℂ` the number `α(ev_ζ(J))` is a value of `τ` at the root of unity `α(ζ)`. -/
theorem IsUnifiedInvariant.isValue_map_eval (h : IsUnifiedInvariant M o J) (α : ℂ →+* ℂ) {ζ : ℂ}
    (hζ : IsOfFinOrder ζ) (A : ℂˣ) (hA : (A : ℂ) ^ 4 = α ζ)
    (hprim : IsPrimitiveRoot (A : ℂ) (4 * orderOf (α ζ))) :
    IsValue (orderOf (α ζ)) A M o (α (HabiroRingB.eval ζ hζ J)) := by
  have hαζ : IsOfFinOrder (α ζ) := α.toMonoidHom.isOfFinOrder hζ
  rw [HabiroRingB.map_eval α hζ hαζ]
  exact h.2 (α ζ) hαζ A hA hprim

/-- If `τ` has at most one value at each level and root, then `(M, o)` has at most one unified
invariant: an element of the Habiro ring is determined by its values at the roots of unity. -/
theorem IsUnifiedInvariant.eq (hJ : IsUnifiedInvariant M o J) (hK : IsUnifiedInvariant M o K)
    (hV : ∀ r A s t, IsValue r A M o s → IsValue r A M o t → s = t) : J = K :=
  IsUnifiedInvariant.Interpolates.eq hJ.2 hK.2 hV

/-- Two oriented manifolds with unified invariants `J` and `K` whose invariants `τ` agree on a
set `Z'` of roots of unity with a limit point `ξ` have `J = K`.  Here `Z'` contains infinitely
many roots of unity `ζ` adjacent to `ξ`, that is with `ζ ξ⁻¹` of prime power order, and
agreement at `ζ` means that a value of the one manifold and a value of the other, for the same
fourth root, are equal. -/
theorem IsUnifiedInvariant.eq_of_forall_mem {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (hJ : IsUnifiedInvariant M o J)
    (hK : IsUnifiedInvariant M' o' K) {Z' : Set ℂ} {ξ : ℂ} (hξ : IsOfFinOrder ξ)
    (hlim : {ζ | ζ ∈ Z' ∧ IsOfFinOrder ζ ∧
      ∃ p e : ℕ, p.Prime ∧ orderOf (ζ * ξ⁻¹) = p ^ e}.Infinite)
    (hV : ∀ ζ ∈ Z', ∀ (A : ℂˣ) (s t : ℂ), (A : ℂ) ^ 4 = ζ →
      IsValue (orderOf ζ) A M o s → IsValue (orderOf ζ) A M' o' t → s = t) : J = K := by
  refine sub_eq_zero.mp (HabiroRingB.eq_zero_of_forall_eval_eq_zero hξ hlim fun ζ hζZ hζ => ?_)
  obtain ⟨A, hA, hprim⟩ := exists_isPrimitiveRoot_pow_four_eq hζ
  rw [map_sub, sub_eq_zero]
  exact hV ζ hζZ A _ _ hA (hJ.2 ζ hζ A hA hprim) (hK.2 ζ hζ A hA hprim)

/-- The condition may be stated with the fourth root `a = -A` of the source in place of the
Kauffman variable `A`: the negative of a primitive `4r`-th root of unity is one, with the same
fourth power. -/
theorem isUnifiedInvariant_iff_forall_neg :
    IsUnifiedInvariant M o J ↔ Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
      ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ) (a : ℂˣ), (a : ℂ) ^ 4 = ζ →
        IsPrimitiveRoot (a : ℂ) (4 * orderOf ζ) →
          IsValue (orderOf ζ) (-a) M o (HabiroRingB.eval ζ hζ J) := by
  have key : ∀ (ζ : ℂ), IsOfFinOrder ζ → ∀ a : ℂˣ, (a : ℂ) ^ 4 = ζ →
      IsPrimitiveRoot (a : ℂ) (4 * orderOf ζ) →
        ((-a : ℂˣ) : ℂ) ^ 4 = ζ ∧ IsPrimitiveRoot ((-a : ℂˣ) : ℂ) (4 * orderOf ζ) := by
    intro ζ hζ a ha hprim
    have hr : 0 < orderOf ζ := orderOf_pos_iff.mpr hζ
    refine ⟨by rw [Units.val_neg, neg_pow, ha]; norm_num, ?_⟩
    have h2 : (a : ℂ) ^ (2 * orderOf ζ) = -1 :=
      (hprim.pow (by omega) (by ring : 4 * orderOf ζ = 2 * orderOf ζ * 2)).eq_neg_one_of_two_right
    have hneg : ((-a : ℂˣ) : ℂ) = (a : ℂ) ^ (1 + 2 * orderOf ζ) := by
      rw [Units.val_neg, pow_add, pow_one, h2]
      ring
    rw [hneg]
    refine hprim.pow_of_coprime _ (Nat.Coprime.mul_right ?_ ?_)
    · exact (Nat.coprime_two_right.mpr ⟨orderOf ζ, by ring⟩).pow_right 2
    · simp
  constructor
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ζ hζ a ha hprim => ?_⟩
    obtain ⟨h1, h2⟩ := key ζ hζ a ha hprim
    exact h ζ hζ (-a) h1 h2
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ζ hζ A hA hprim => ?_⟩
    obtain ⟨h1, h2⟩ := key ζ hζ A hA hprim
    simpa using h ζ hζ (-A) h1 h2

end Manifold

/-! ### The 3-sphere -/

/-- If the surgery formula gives `1` on every framed link on which surgery gives the 3-sphere,
then `1` is the only unified invariant of the 3-sphere. -/
theorem isUnifiedInvariant_sphere_iff
    (hV : ∀ (r : ℕ) (A : ℂˣ) (t : ℂ), IsValue r A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) t → t = 1) (J : HabiroRingB) :
    IsUnifiedInvariant (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) J ↔ J = 1 :=
  ⟨fun h => h.eq isUnifiedInvariant_sphere_one fun r A s t hs ht =>
    (hV r A s hs).trans (hV r A t ht).symm, fun h => h ▸ isUnifiedInvariant_sphere_one⟩

/-! ### The Poincaré homology sphere at the fifth roots of unity -/

/-- Powers of a primitive twentieth root of unity `A` of a field: the relation
`A⁸ - A⁶ + A⁴ - A² + 1 = 0`, and every integer power of `A` is the power whose exponent is
reduced modulo `20`. -/
theorem twentieth_root_powers (K : Type) [Field K] (A : Kˣ) (hA : IsPrimitiveRoot (A : K) 20) :
    (A : K) ^ 8 - (A : K) ^ 6 + (A : K) ^ 4 - (A : K) ^ 2 + 1 = 0 ∧
      ∀ k : ℤ, ((A ^ k : Kˣ) : K) = (A : K) ^ (k % 20).toNat := by
  have hA' : IsPrimitiveRoot (A : K) (4 * 5) := hA
  have h10 : (A : K) ^ 10 = -1 := pow_two_mul_eq_neg_one hA' (by norm_num)
  have h4 : (A : K) ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : (A : K) ^ 2 + 1 ≠ 0 := fun h => h4 (by linear_combination ((A : K) ^ 2 - 1) * h)
  have hord : orderOf A = 20 := (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf.symm
  refine ⟨(mul_eq_zero.1 ?_).resolve_left h2, fun k => ?_⟩
  · linear_combination h10
  · have h := zpow_mod_orderOf A k
    rw [hord] at h
    rw [← h, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    rfl

/-- The Chebyshev polynomial `e₃ = S₃` is `x³ - 2x`. -/
theorem chebyshev_S_three (K : Type) [Field K] : Chebyshev.S K 3 = X ^ 3 - 2 * X := by
  have h3 : (3 : ℤ) = 1 + 2 := by norm_num
  rw [h3, Chebyshev.S_add_two, show (1 : ℤ) + 1 = 2 by norm_num, Chebyshev.S_two,
    Chebyshev.S_one]
  ring

/-- Value. On the left-handed trefoil with framing `-1`, the surgery formula of level `5`
at a primitive twentieth root of unity `A` gives `ζ + ζ² - ζ⁴` with `ζ = A⁴`. -/
theorem diagramInvariant_five_trefoilLeft (K : Type) [Field K] (A : Kˣ)
    (hA : IsPrimitiveRoot (A : K) 20) (o : Example.trefoilLeft.Orientation) :
    diagramInvariant A 5 Example.trefoilLeft o (fun _ => -1) =
      (A : K) ^ 4 + (A : K) ^ 8 - (A : K) ^ 16 := by
  have hcard : Fintype.card Example.trefoilLeft.Component = 1 :=
    LinkPoly.CableWitness.card_component_values.2.2.2.1
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  obtain ⟨hΦ, hz⟩ := twentieth_root_powers K A hA
  have hst := (BracketSanity.colouredStabilizer_mul K A 5 (by norm_num) hA).2.2.2
  have hμ : ∀ i : ℕ, ((twistFactor A i ^ (-1 : ℤ) : Kˣ) : K)
      = (-1) ^ i * (A : K) ^ ((-((i : ℤ) * (i + 2))) % 20).toNat := by
    intro i
    rw [← hz]
    unfold twistFactor
    rw [zpow_neg_one, mul_inv, ← inv_pow, inv_neg_one, ← zpow_natCast A, ← zpow_neg, Units.val_mul]
    push_cast
    rfl
  have hJ : ∀ n, LinkPoly.coloredJonesAt A Example.trefoilLeft o n
      = LaurentPolynomial.eval₂ (Int.castRingHom K) A
        (LinkPoly.coloredJones Example.trefoilLeft Example.trefoilLeftOrientation n) := by
    intro n
    rw [← LinkPoly.eval₂_coloredJones,
      LinkPoly.ColoredJonesSanity.coloredJones_eq_of_card_component_eq_one _ o
        Example.trefoilLeftOrientation hcard n]
  have hx : -((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ) = -(A : K) ^ 2 - (A : K) ^ 18 := by
    have h := hz (-2)
    rw [zpow_neg, zpow_ofNat] at h
    rw [h, Units.val_pow_eq_pow_val]
    rfl
  have h5 : (5 - 1 : ℕ) = 4 := rfl
  rw [(BracketSanity.diagramInvariant_knot K A 5 Example.trefoilLeft o (fun _ => -1)
    (by norm_num) hcard default).2.1 (by norm_num), div_eq_iff hst,
    colouredSum_eq_sum_coloredJonesAt, colouredStabilizer_eq_sum, h5, hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hJ, hμ, Nat.reduceAdd,
    LinkPoly.ColoredJonesSanity.coloredJones_one,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilLeft_two,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilLeft_three,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilLeft_four, map_mul, map_add, map_sub,
    map_one, LaurentPolynomial.eval₂_T, hz, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Chebyshev.S_zero, Chebyshev.S_one, Chebyshev.S_two, chebyshev_S_three, eval_one, eval_X,
    eval_sub, eval_pow, eval_mul, eval_ofNat]
  norm_num
  simp only [Int.reduceToNat]
  generalize (A : K) = a at hΦ ⊢
  linear_combination
    (-a ^ 121 - a ^ 119 + a ^ 113 + 2 * a ^ 111 + 2 * a ^ 109 + a ^ 107 - 6 * a ^ 105 -
      7 * a ^ 103 - 2 * a ^ 101 - 2 * a ^ 99 + 5 * a ^ 97 + 12 * a ^ 95 + 13 * a ^ 93 +
      a ^ 92 + 8 * a ^ 91 + a ^ 90 - 13 * a ^ 89 - 20 * a ^ 87 - 8 * a ^ 85 - a ^ 84 -
      9 * a ^ 83 - 2 * a ^ 82 + 7 * a ^ 81 - 2 * a ^ 80 + 28 * a ^ 79 - a ^ 78 + 31 * a ^ 77 +
      4 * a ^ 76 + 19 * a ^ 75 + 5 * a ^ 74 - 15 * a ^ 73 + a ^ 72 - 31 * a ^ 71 + a ^ 70 -
      13 * a ^ 69 - 2 * a ^ 68 - 16 * a ^ 67 - 7 * a ^ 66 - 9 * a ^ 64 + 34 * a ^ 63 -
      5 * a ^ 62 + 35 * a ^ 61 + 5 * a ^ 60 + 17 * a ^ 59 + 8 * a ^ 58 - 17 * a ^ 57 +
      3 * a ^ 56 - 33 * a ^ 55 + 5 * a ^ 54 - 13 * a ^ 53 + 2 * a ^ 52 - 14 * a ^ 51 -
      8 * a ^ 50 - 9 * a ^ 49 - 11 * a ^ 48 + 25 * a ^ 47 - 6 * a ^ 46 + 24 * a ^ 45 +
      2 * a ^ 44 + 4 * a ^ 43 + 5 * a ^ 42 - 17 * a ^ 41 + 3 * a ^ 40 - 22 * a ^ 39 +
      6 * a ^ 38 - 9 * a ^ 37 + 6 * a ^ 36 - 8 * a ^ 35 - 2 * a ^ 34 - 7 * a ^ 33 -
      4 * a ^ 32 + 14 * a ^ 31 - 2 * a ^ 30 + 14 * a ^ 29 + a ^ 28 + a ^ 27 + a ^ 26 -
      5 * a ^ 25 - 6 * a ^ 23 + 2 * a ^ 22 - 3 * a ^ 21 + 3 * a ^ 20 - 3 * a ^ 19 - a ^ 17 +
      5 * a ^ 15 + a ^ 14 + 5 * a ^ 13 - a ^ 12 + 2 * a ^ 11 - 2 * a ^ 10 + 2 * a ^ 9 - a ^ 8 -
      a ^ 6 - a ^ 4 + a ^ 2 + 1) * hΦ

/-- Value. On the right-handed trefoil with framing `1`, the surgery formula of level `5`
at a primitive twentieth root of unity `A` gives `ζ⁴ + ζ³ - ζ` with `ζ = A⁴`. -/
theorem diagramInvariant_five_trefoilRight (K : Type) [Field K] (A : Kˣ)
    (hA : IsPrimitiveRoot (A : K) 20) (o : Example.trefoilRight.Orientation) :
    diagramInvariant A 5 Example.trefoilRight o (fun _ => 1) =
      (A : K) ^ 16 + (A : K) ^ 12 - (A : K) ^ 4 := by
  have hcard : Fintype.card Example.trefoilRight.Component = 1 :=
    LinkPoly.CableWitness.card_component_values.2.2.2.2
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  obtain ⟨hΦ, hz⟩ := twentieth_root_powers K A hA
  have hst := (BracketSanity.colouredStabilizer_mul K A 5 (by norm_num) hA).2.2.1
  have hμ : ∀ i : ℕ, ((twistFactor A i ^ (1 : ℤ) : Kˣ) : K)
      = (-1) ^ i * (A : K) ^ (((i : ℤ) * (i + 2)) % 20).toNat := by
    intro i
    rw [← hz]
    unfold twistFactor
    rw [zpow_one, ← zpow_natCast A, Units.val_mul]
    push_cast
    rfl
  have hJ : ∀ n, LinkPoly.coloredJonesAt A Example.trefoilRight o n
      = LaurentPolynomial.eval₂ (Int.castRingHom K) A
        (LinkPoly.coloredJones Example.trefoilRight Example.trefoilRightOrientation n) := by
    intro n
    rw [← LinkPoly.eval₂_coloredJones,
      LinkPoly.ColoredJonesSanity.coloredJones_eq_of_card_component_eq_one _ o
        Example.trefoilRightOrientation hcard n]
  have hx : -((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ) = -(A : K) ^ 2 - (A : K) ^ 18 := by
    have h := hz (-2)
    rw [zpow_neg, zpow_ofNat] at h
    rw [h, Units.val_pow_eq_pow_val]
    rfl
  have h5 : (5 - 1 : ℕ) = 4 := rfl
  rw [(BracketSanity.diagramInvariant_knot K A 5 Example.trefoilRight o (fun _ => 1)
    (by norm_num) hcard default).1 (by norm_num), div_eq_iff hst,
    colouredSum_eq_sum_coloredJonesAt, colouredStabilizer_eq_sum, h5, hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hJ, hμ, Nat.reduceAdd,
    LinkPoly.ColoredJonesSanity.coloredJones_one,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilRight_two,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilRight_three,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilRight_four, map_mul, map_add, map_sub,
    map_one, LaurentPolynomial.eval₂_T, hz, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Chebyshev.S_zero, Chebyshev.S_one, Chebyshev.S_two, chebyshev_S_three, eval_one, eval_X,
    eval_sub, eval_pow, eval_mul, eval_ofNat]
  norm_num
  simp only [Int.reduceToNat]
  generalize (A : K) = a at hΦ ⊢
  linear_combination
    (a ^ 131 + a ^ 129 + a ^ 127 + a ^ 125 - a ^ 121 - 2 * a ^ 119 - 2 * a ^ 117 +
      5 * a ^ 115 + 6 * a ^ 113 + 7 * a ^ 111 + 8 * a ^ 109 + 2 * a ^ 107 - 5 * a ^ 105 -
      12 * a ^ 103 - 13 * a ^ 101 + 7 * a ^ 99 + 13 * a ^ 97 + 16 * a ^ 95 + 23 * a ^ 93 +
      9 * a ^ 91 - 11 * a ^ 89 - a ^ 88 - 28 * a ^ 87 - a ^ 86 - 31 * a ^ 85 - a ^ 84 +
      a ^ 83 - a ^ 82 + 15 * a ^ 81 + 14 * a ^ 79 + a ^ 78 + 31 * a ^ 77 + 2 * a ^ 76 +
      14 * a ^ 75 + 2 * a ^ 74 - 18 * a ^ 73 - 3 * a ^ 72 - 35 * a ^ 71 - 4 * a ^ 70 -
      34 * a ^ 69 - 4 * a ^ 68 - a ^ 67 - 5 * a ^ 66 + 16 * a ^ 65 - 2 * a ^ 64 + 5 * a ^ 63 +
      3 * a ^ 62 + 22 * a ^ 61 + 9 * a ^ 60 + 11 * a ^ 59 + 9 * a ^ 58 - 22 * a ^ 57 - a ^ 56 -
      27 * a ^ 55 - 4 * a ^ 54 - 16 * a ^ 53 - 4 * a ^ 52 + 5 * a ^ 51 - 10 * a ^ 50 +
      16 * a ^ 49 - 6 * a ^ 48 + 2 * a ^ 47 + 4 * a ^ 46 + 7 * a ^ 45 + 12 * a ^ 44 +
      8 * a ^ 43 + 12 * a ^ 42 - 13 * a ^ 41 + 3 * a ^ 40 - 13 * a ^ 39 - a ^ 38 + a ^ 37 -
      a ^ 36 + 7 * a ^ 35 - 9 * a ^ 34 + 6 * a ^ 33 - 7 * a ^ 32 + 2 * a ^ 30 + 6 * a ^ 28 +
      4 * a ^ 27 + 6 * a ^ 26 - 2 * a ^ 25 + a ^ 24 - 3 * a ^ 23 - a ^ 22 + 3 * a ^ 21 +
      3 * a ^ 19 - 4 * a ^ 18 - a ^ 17 - 5 * a ^ 16 - a ^ 15 - a ^ 10 + a ^ 6 + a ^ 4 + a ^ 2 +
      1) * hΦ

section Poincare

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {J : HabiroRingB}

/-- Value.  A manifold obtained by surgery on the left-handed trefoil with framing `-1`, as the
Poincaré homology sphere is, has at the level `5`, for a primitive twentieth root of unity `A`
and `ζ = A⁴`, the value `1 + ζ (1 + ζ) (1 - ζ³)` of `τ`. -/
theorem isValue_five_of_isSurgeryDiagram_trefoilLeft (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20) :
    IsValue 5 A M o (1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3)) := by
  have h := (isValue_iff_isSurgeryDiagram (r := 5) (A := A) (by norm_num)).2
    ⟨_, _, _, hD, rfl⟩
  rw [diagramInvariant_five_trefoilLeft ℂ A hA oD] at h
  have he : 1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3) =
      (A : ℂ) ^ 4 + (A : ℂ) ^ 8 - (A : ℂ) ^ 16 := by
    linear_combination (-1 : ℂ) * hA.pow_eq_one
  rw [he]
  exact h

/-- Value: the opposite orientation.  A manifold obtained by surgery on the right-handed trefoil
with framing `1`, as the Poincaré homology sphere with the opposite orientation is, has at the
level `5`, for a primitive twentieth root of unity `A` and `ζ = A⁴`, the value
`1 + ζ⁴ (1 + ζ⁴) (1 - ζ²)` of `τ`. -/
theorem isValue_five_of_isSurgeryDiagram_trefoilRight (oD : Example.trefoilRight.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilRight oD (fun _ => 1) M o) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20) :
    IsValue 5 A M o
      (1 + ((A : ℂ) ^ 4) ^ 4 * (1 + ((A : ℂ) ^ 4) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 2)) := by
  have h := (isValue_iff_isSurgeryDiagram (r := 5) (A := A) (by norm_num)).2
    ⟨_, _, _, hD, rfl⟩
  rw [diagramInvariant_five_trefoilRight ℂ A hA oD] at h
  have he : 1 + ((A : ℂ) ^ 4) ^ 4 * (1 + ((A : ℂ) ^ 4) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 2) =
      (A : ℂ) ^ 16 + (A : ℂ) ^ 12 - (A : ℂ) ^ 4 := by
    linear_combination ((A : ℂ) ^ 12 - (A : ℂ) ^ 4 - (A : ℂ) ^ 20 - 1) * hA.pow_eq_one
  rw [he]
  exact h

/-- At a root of unity `ζ` of order `5` the numbers `1 + ζ (1 + ζ) (1 - ζ³)` and
`1 + ζ⁴ (1 + ζ⁴) (1 - ζ²)`, the values at `ζ` and at `ζ⁻¹` of the series (16.1) of the source,
are different. -/
theorem one_add_mul_ne_of_orderOf_eq_five {ζ : ℂ} (h5 : orderOf ζ = 5) :
    1 + ζ * (1 + ζ) * (1 - ζ ^ 3) ≠ 1 + ζ ^ 4 * (1 + ζ ^ 4) * (1 - ζ ^ 2) := by
  have hpow : ζ ^ 5 = 1 := by rw [← h5]; exact pow_orderOf_eq_one ζ
  have hne : ζ ≠ 1 := fun h => by rw [h, orderOf_one] at h5; norm_num at h5
  have hΦ : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne)
    linear_combination hpow
  intro h
  have : (5 : ℂ) = 0 := by
    linear_combination (-7 * ζ ^ 3 + ζ ^ 2 - 6 * ζ - 3) * h -
      (-7 * ζ ^ 9 + 8 * ζ ^ 8 - 5 * ζ ^ 6 + 3 * ζ ^ 5 + 5 * ζ ^ 4 + 4 * ζ ^ 3 - 6 * ζ ^ 2 +
        2 * ζ - 5) * hΦ
  norm_num at this

/-- Value, formula (16.1) of the source at the fifth roots of unity.  Let `(M, o)` be obtained
by surgery on the left-handed trefoil with framing `-1`, as the Poincaré homology sphere is, and
let `ζ` be a root of unity of order `5` with a fourth root `A` of order `20`.  If `τ` has only
one value on `(M, o)` at the level `5` for `A`, then every unified invariant `J` of `(M, o)` has
`ev_ζ(J) = 1 + ζ (1 + ζ) (1 - ζ³)`.  This is the value at `ζ` of the series
`∑ₙ qⁿ (1 - qⁿ⁺¹) ⋯ (1 - q²ⁿ⁺¹) / (1 - q)`, whose terms with `n ≥ 2` vanish at `ζ`, and it is
not the value `1 + ζ⁴ (1 + ζ⁴) (1 - ζ²)` of that series at `ζ⁻¹ = ζ⁴`. -/
theorem IsUnifiedInvariant.eval_of_isSurgeryDiagram_trefoilLeft (hJ : IsUnifiedInvariant M o J)
    (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o) {ζ : ℂ}
    (hζ : IsOfFinOrder ζ) (h5 : orderOf ζ = 5) {A : ℂˣ} (hA4 : (A : ℂ) ^ 4 = ζ)
    (hA : IsPrimitiveRoot (A : ℂ) 20)
    (huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t) :
    HabiroRingB.eval ζ hζ J = 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) ∧
      HabiroRingB.eval ζ hζ J ≠ 1 + ζ ^ 4 * (1 + ζ ^ 4) * (1 - ζ ^ 2) := by
  have h1 := hJ.2 ζ hζ A hA4 (by rw [h5]; exact hA)
  have h2 := isValue_five_of_isSurgeryDiagram_trefoilLeft oD hD hA
  rw [h5] at h1
  rw [hA4] at h2
  have hv := huniq _ _ h1 h2
  exact ⟨hv, hv ▸ one_add_mul_ne_of_orderOf_eq_five h5⟩

/-- Value: the opposite orientation.  Let `(M, o)` be obtained by surgery on the right-handed
trefoil with framing `1`, as the Poincaré homology sphere with the opposite orientation is, and
let `ζ`, `A` be as before.  If `τ` has only one value on `(M, o)` at the level `5` for `A`, then
every unified invariant `J` of `(M, o)` has `ev_ζ(J) = 1 + ζ⁴ (1 + ζ⁴) (1 - ζ²)`, the value of
the series of the Poincaré homology sphere at `ζ⁻¹ = ζ⁴`, and not its value at `ζ`. -/
theorem IsUnifiedInvariant.eval_of_isSurgeryDiagram_trefoilRight (hJ : IsUnifiedInvariant M o J)
    (oD : Example.trefoilRight.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilRight oD (fun _ => 1) M o) {ζ : ℂ}
    (hζ : IsOfFinOrder ζ) (h5 : orderOf ζ = 5) {A : ℂˣ} (hA4 : (A : ℂ) ^ 4 = ζ)
    (hA : IsPrimitiveRoot (A : ℂ) 20)
    (huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t) :
    HabiroRingB.eval ζ hζ J = 1 + ζ ^ 4 * (1 + ζ ^ 4) * (1 - ζ ^ 2) ∧
      HabiroRingB.eval ζ hζ J ≠ 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) := by
  have h1 := hJ.2 ζ hζ A hA4 (by rw [h5]; exact hA)
  have h2 := isValue_five_of_isSurgeryDiagram_trefoilRight oD hD hA
  rw [h5] at h1
  rw [hA4] at h2
  have hv := huniq _ _ h1 h2
  exact ⟨hv, hv ▸ (one_add_mul_ne_of_orderOf_eq_five h5).symm⟩

/-- The unified invariant tells the Poincaré homology sphere from its mirror image.  Let
`(M, o)` be obtained by surgery on the left-handed trefoil with framing `-1` and `(M', o')` by
surgery on the right-handed trefoil with framing `1`.  If `τ` has only one value on each of
them at the level `5` for some primitive twentieth root of unity `A`, then no element of the
Habiro ring is a unified invariant of both. -/
theorem IsUnifiedInvariant.ne_of_isSurgeryDiagram_trefoil {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {J' : HabiroRingB} (hJ : IsUnifiedInvariant M o J)
    (hJ' : IsUnifiedInvariant M' o' J') (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o)
    (oD' : Example.trefoilRight.Orientation)
    (hD' : IsSurgeryDiagram Example.trefoilRight oD' (fun _ => 1) M' o') {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20)
    (huniq : ∀ s t : ℂ, IsValue 5 A M o s → IsValue 5 A M o t → s = t)
    (huniq' : ∀ s t : ℂ, IsValue 5 A M' o' s → IsValue 5 A M' o' t → s = t) : J ≠ J' := by
  rintro rfl
  have h5prim : IsPrimitiveRoot ((A : ℂ) ^ 4) 5 := hA.pow (by norm_num) (by norm_num)
  have hζ : IsOfFinOrder ((A : ℂ) ^ 4) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by norm_num, h5prim.pow_eq_one⟩
  have h5 : orderOf ((A : ℂ) ^ 4) = 5 := h5prim.eq_orderOf.symm
  exact (hJ.eval_of_isSurgeryDiagram_trefoilLeft oD hD hζ h5 rfl hA huniq).2
    (hJ'.eval_of_isSurgeryDiagram_trefoilRight oD' hD' hζ h5 rfl hA huniq').1

/-- Example: the Poincaré homology sphere, built, with nothing assumed.  There is an oriented
integral homology sphere `(M, o)` of which the standard diagram of the left-handed trefoil,
framed by `-1`, is a surgery diagram.  For every primitive twentieth root of unity `A` and
`ζ = A⁴`, the number `1 + ζ (1 + ζ) (1 - ζ³)` is a value of `τ` of level `5` on it; and a unified
invariant of `(M, o)` takes this value at `ζ`, not the value `1 + ζ⁴ (1 + ζ⁴) (1 - ζ²)` of the
mirror image, unless `τ` has a second value of level `5` for `A` on `(M, o)`.  That it has none
is the invariance theorem of Reshetikhin and Turaev, which is not proved here. -/
theorem exists_isIntegralHomologySphere_forall_isUnifiedInvariant_eval :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M o ∧
        ∀ (A : ℂˣ) (ζ : ℂ), IsPrimitiveRoot (A : ℂ) 20 → (A : ℂ) ^ 4 = ζ →
          IsValue 5 A M o (1 + ζ * (1 + ζ) * (1 - ζ ^ 3)) ∧
            ∀ (J : HabiroRingB) (hζ : IsOfFinOrder ζ), IsUnifiedInvariant M o J →
              HabiroRingB.eval ζ hζ J = 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) ∧
                  HabiroRingB.eval ζ hζ J ≠ 1 + ζ ^ 4 * (1 + ζ ^ 4) * (1 - ζ ^ 2) ∨
                ∃ t : ℂ, IsValue 5 A M o t ∧ t ≠ 1 + ζ * (1 + ζ) * (1 - ζ ^ 3) := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hD, hM⟩ := PoincareSphere.exists_isSurgeryDiagram_trefoilLeft
  refine ⟨M, i₁, i₂, i₃, o, hM, hD, ?_⟩
  rintro A _ hA rfl
  refine ⟨isValue_five_of_isSurgeryDiagram_trefoilLeft _ hD hA, fun J hζ hJ => ?_⟩
  have h5 : IsPrimitiveRoot ((A : ℂ) ^ 4) 5 := hA.pow (by norm_num) (by norm_num)
  have h1 := hJ.2 ((A : ℂ) ^ 4) hζ A rfl (by rw [← h5.eq_orderOf]; exact hA)
  rw [← h5.eq_orderOf] at h1
  by_cases hv : HabiroRingB.eval ((A : ℂ) ^ 4) hζ J =
      1 + (A : ℂ) ^ 4 * (1 + (A : ℂ) ^ 4) * (1 - ((A : ℂ) ^ 4) ^ 3)
  · exact Or.inl ⟨hv, hv ▸ one_add_mul_ne_of_orderOf_eq_five h5.eq_orderOf.symm⟩
  · exact Or.inr ⟨_, h1, hv⟩

/-- Example: the series (16.1) of the source on the built Poincaré homology sphere, with
nothing assumed.  Let `J` be the element `∑ₖ qᵏ (1 - qᵏ⁺¹) ⋯ (1 - q²ᵏ⁺¹) / (1 - q)` of the Habiro
ring: modulo `(q)_n` it is the class of the sum of the polynomials
`qᵏ (1 + q + ⋯ + qᵏ) (1 - qᵏ⁺²) ⋯ (1 - q²ᵏ⁺¹)` with `k < n`.  There is an oriented integral
homology sphere `(M, o)`, with the standard diagram of the left-handed trefoil framed by `-1`
as a surgery diagram, on which `J` interpolates `τ` at the levels `1`, `2` and `5`: at every
root of unity `ζ` of one of these orders the evaluation `ev_ζ(J)` is a value of `τ` on
`(M, o)`. -/
theorem exists_isIntegralHomologySphere_interpolates_series :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (J : HabiroRingB),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M o ∧
        (∀ n : ℕ, HabiroRingB.proj n J = Ideal.Quotient.mk _ (∑ k ∈ Finset.range n,
          X ^ k * (∑ i ∈ Finset.range (k + 1), X ^ i) *
            ∏ j ∈ Finset.range k, (1 - X ^ (k + 1 + j + 1)))) ∧
        IsUnifiedInvariant.Interpolates
          (fun r A t => r = 1 ∨ r = 2 ∨ r = 5 → IsValue r A M o t) J := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hs, hM⟩ := PoincareSphere.exists_isSurgery_leftTrefoil
  have hD := TrefoilSurgeryWitness.isSurgeryDiagram_trefoilLeft hs
  refine ⟨M, i₁, i₂, i₃, o, HabiroRingB.poincareSphereSeries, hM, hD, fun n => rfl,
    fun ζ hζ A hA4 hA hr => ?_⟩
  rcases hr with h | h | h
  · rw [h]
    obtain rfl : ζ = 1 := orderOf_eq_one_iff.1 h
    rw [HabiroRingB.eval_one_poincareSphereSeries]
    exact isValue_one_iff.2 ⟨rfl, _, _, hs⟩
  · rw [h]
    have h2 := (orderOf_eq_prime_iff (p := 2)).1 h
    obtain rfl : ζ = -1 := by
      have h0 : (ζ - 1) * (ζ + 1) = 0 := by linear_combination h2.1
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h2.2))
    rw [HabiroRingB.eval_neg_one_poincareSphereSeries]
    exact isValue_two_iff.2 ⟨rfl, _, _, hs⟩
  · rw [h] at hA ⊢
    rw [HabiroRingB.eval_poincareSphereSeries_of_orderOf_eq_five hζ h, ← hA4]
    exact isValue_five_of_isSurgeryDiagram_trefoilLeft _ hD hA

/-- Non-example, built.  Surgery on the left-handed trefoil with framing `0` gives a closed
oriented 3-manifold that is not an integral homology sphere: it has no unified invariant. -/
theorem exists_isSurgery_forall_not_isUnifiedInvariant :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery (⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        ∀ J : HabiroRingB, ¬IsUnifiedInvariant M o J := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hs, hiff⟩ :=
    Kirby.exists_isSurgery_isIntegralHomologySphere_iff ⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩
  refine ⟨M, i₁, i₂, i₃, o, hs, fun J hJ => ?_⟩
  have h := hiff.1 hJ.1
  simp at h

end Poincare

end WRT
