/-
Tests of the Ohtsuki series as a power series.
-/
import Canon.WRT.OhtsukiSeriesValue
import Canon.WRT.OhtsukiSeries.Sanity

/-!
# Tests of `WRT.ohtsukiSeries`

* The series of a family of values is characterised: it is the one series that converges at the
  roots of unity of odd prime power order to the only value of the family, and `0` if there is
  none.  For a family with at most one value at each root it is the series that interpolates the
  family in the sense of `WRT.IsOhtsukiSeries.Interpolates`.
* Values: the values `P(ζ)` of a polynomial give its Taylor expansion at `1`, the values `ζ`
  give `1 + (q - 1)`, the values `ζ⁻¹` give `∑ (-1)ᵏ (q - 1)ᵏ`, the evaluations of an element of
  the Habiro ring give its Taylor series; families without a value, with two values, or without
  a value at the order `9` give `0`; the orders `2ᵏ` play no role, and the level is the order of
  the root of unity.
* `WRT.ohtsukiSeries M o`, when it is not `0`, is an Ohtsuki series of `(M, o)` in the sense of
  `WRT.IsOhtsukiSeries`, and `τ` has only one value at each root of unity of odd prime power
  order; on a manifold on which `τ` has at most one value there, every Ohtsuki series is
  `WRT.ohtsukiSeries M o`.  It is `0` for `ℝ³` and for real projective space.
* For a manifold with a unified invariant `J` on which `τ` has at most one value, it is the
  Taylor series `ι_1(J)`, and it begins with `1`.
* The 3-sphere: the series is `1` exactly when the surgery formula gives `1` on every framed
  link on which surgery gives the sphere, at the roots of unity of odd prime power order.  The
  Poincaré homology sphere: the coefficients of `1` and `q - 1` modulo `5`, for both
  orientations; an integral homology sphere with its surgery diagram is built, and so is a
  closed manifold, the surgery with framing `0` on the trefoil, whose series is `0`.
-/

namespace WRT

open scoped Manifold ContDiff

namespace ohtsukiSeries

open IsOhtsukiSeries Polynomial

/-- The defining property determines the series (Lemma 12.7 of Habiro's paper): a power series
that converges to the only value of the family at every root of unity `ζ = A ^ 4` of odd prime
power order is the series of the family. -/
theorem ofValues_eq_of_forall {V : ℕ → ℂˣ → ℂ → Prop} {x : PowerSeries ℤ}
    (h : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∃ t, (∀ s, V (p ^ e) A s ↔ s = t) ∧ HasAdicValue x ((A : ℂ) ^ 4) t) :
    ofValues V = x := by
  have hex : ∃ y : PowerSeries ℤ, ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 →
      IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, (∀ s, V (p ^ e) A s ↔ s = t) ∧ HasAdicValue y ((A : ℂ) ^ 4) t := ⟨x, h⟩
  rw [ofValues, dif_pos hex]
  exact interpolates_unique (V := fun r A t => ∀ s, V r A s ↔ s = t)
    (fun _ _ _ _ _ _ _ t _ ht ht' => (ht' t).1 ((ht t).2 rfl)) hex.choose_spec h

/-- The series of a family of values is `0` if no power series has the defining property. -/
theorem ofValues_eq_zero_of_forall_not {V : ℕ → ℂˣ → ℂ → Prop}
    (h : ∀ x : PowerSeries ℤ, ¬ ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 →
      IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, (∀ s, V (p ^ e) A s ↔ s = t) ∧ HasAdicValue x ((A : ℂ) ^ 4) t) :
    ofValues V = 0 := by
  rw [ofValues, dif_neg fun ⟨x, hx⟩ => h x hx]

/-- A series of a family of values that is not `0` has the defining property: at every root of
unity `ζ = A ^ 4` of odd prime power order the family has exactly one value, and the series
converges to it. -/
theorem exists_forall_iff_and_hasAdicValue_ofValues {V : ℕ → ℂˣ → ℂ → Prop}
    (h : ofValues V ≠ 0) {p e : ℕ} {A : ℂˣ} (hp : p.Prime) (hodd : Odd p) (he : e ≠ 0)
    (hA : IsPrimitiveRoot (A : ℂ) (4 * p ^ e)) :
    ∃ t, (∀ s, V (p ^ e) A s ↔ s = t) ∧ HasAdicValue (ofValues V) ((A : ℂ) ^ 4) t := by
  by_cases hex : ∃ y : PowerSeries ℤ, ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 →
      IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, (∀ s, V (p ^ e) A s ↔ s = t) ∧ HasAdicValue y ((A : ℂ) ^ 4) t
  · obtain ⟨y, hy⟩ := hex
    rw [ofValues_eq_of_forall hy]
    exact hy p e A hp hodd he hA
  · exact absurd (ofValues_eq_zero_of_forall_not fun x hx => hex ⟨x, hx⟩) h

/-- The link with `WRT.IsOhtsukiSeries.Interpolates`: for a family with at most one value at
each root of unity of odd prime power order, the series of the family is the series that
interpolates it. -/
theorem ofValues_eq_of_interpolates {V : ℕ → ℂˣ → ℂ → Prop}
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', V (p ^ e) A t → V (p ^ e) A t' → t = t') {x : PowerSeries ℤ}
    (h : Interpolates V x) : ofValues V = x :=
  ofValues_eq_of_forall ((interpolates_iff_forall_unique hV x).1 h)

/-- Value. The constant value `1` gives the series `1`. -/
theorem ofValues_one : ofValues (fun _ _ t => t = 1) = 1 :=
  ofValues_eq_of_interpolates (fun _ _ _ _ _ _ _ _ _ ht ht' => ht.trans ht'.symm)
    interpolates_one

/-- Value. The values `P(ζ)` of an integer polynomial `P` at `ζ = A ^ 4` give the Taylor
expansion of `P` at `1`. -/
theorem ofValues_polynomial (P : ℤ[X]) :
    ofValues (fun _ A t => t = aeval ((A : ℂ) ^ 4) P) = ((taylor 1 P : ℤ[X]) : PowerSeries ℤ) :=
  ofValues_eq_of_interpolates (fun _ _ _ _ _ _ _ _ _ ht ht' => ht.trans ht'.symm)
    (interpolates_polynomial P)

/-- Value. The values `ζ` at `ζ = A ^ 4` give the series `1 + (q - 1)`. -/
theorem ofValues_pow_four : ofValues (fun _ A t => t = (A : ℂ) ^ 4) = 1 + PowerSeries.X := by
  have h := ofValues_polynomial X
  simp only [aeval_X, taylor_X, map_one, Polynomial.coe_add, Polynomial.coe_X,
    Polynomial.coe_one] at h
  rw [h, add_comm]

/-- Value. The values `ζ⁻¹` at `ζ = A ^ 4` give the series `∑ (-1)ᵏ (q - 1)ᵏ`, which is not
the series of the values `ζ`. -/
theorem ofValues_inv :
    ofValues (fun _ A t => t = ((A : ℂ) ^ 4)⁻¹) = PowerSeries.mk fun k => (-1 : ℤ) ^ k :=
  ofValues_eq_of_interpolates (fun _ _ _ _ _ _ _ _ _ ht ht' => ht.trans ht'.symm)
    interpolates_inv

/-- Value. The evaluations `ev_ζ(J)`, `ζ = A ^ 4`, of an element `J` of the Habiro ring give
the Taylor series `ι_1(J)`. -/
theorem ofValues_habiro (J : HabiroRingB) :
    ofValues (fun _ A t => ∃ hζ : IsOfFinOrder ((A : ℂ) ^ 4), t = HabiroRingB.eval _ hζ J) =
      HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J :=
  ofValues_eq_of_interpolates (fun _ _ _ _ _ _ _ _ _ ⟨_, ht⟩ ⟨_, ht'⟩ => ht.trans ht'.symm)
    (interpolates_habiro J)

/-- A family without values gives the series `0`. -/
theorem ofValues_false : ofValues (fun _ _ _ => False) = 0 :=
  ofValues_eq_zero_of_forall_not fun _ h => by
    obtain ⟨t, ht, -⟩ := h 3 1 _ Nat.prime_three (by decide) one_ne_zero
      (isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_three.ne_zero))
    exact (ht t).2 rfl

/-- A family with the two values `1` and `2` everywhere gives the series `0`: the value has to
be the only one. -/
theorem ofValues_two_values : ofValues (fun _ _ t => t = 1 ∨ t = 2) = 0 :=
  ofValues_eq_zero_of_forall_not fun _ h => by
    obtain ⟨t, ht, -⟩ := h 3 1 _ Nat.prime_three (by decide) one_ne_zero
      (isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_three.ne_zero))
    have h12 : (1 : ℂ) = 2 := ((ht 1).1 (Or.inl rfl)).trans ((ht 2).1 (Or.inr rfl)).symm
    norm_num at h12

/-- Prime powers count: a family with the value `1` except at the order `9`, where it has none,
gives the series `0`, not the series `1`. -/
theorem ofValues_of_no_value_at_nine : ofValues (fun r _ t => r ≠ 9 ∧ t = 1) = 0 :=
  ofValues_eq_zero_of_forall_not fun _ h => by
    obtain ⟨t, ht, -⟩ := h 3 2 _ Nat.prime_three (by decide) two_ne_zero
      (isPrimitiveRoot_expUnit (pow_ne_zero 2 Nat.prime_three.ne_zero))
    exact ((ht t).2 rfl).1 (by norm_num)

/-- The roots of unity of order a power of `2` play no role: a family with the value `1` except
at these orders, where it has none, gives the series `1`. -/
theorem ofValues_of_no_value_at_two_power :
    ofValues (fun r _ t => (∀ k : ℕ, r ≠ 2 ^ k) ∧ t = 1) = 1 :=
  ofValues_eq_of_interpolates (fun _ _ _ _ _ _ _ _ _ ht ht' => ht.2.trans ht'.2.symm)
    interpolates_of_no_value_at_two_power

/-- The level is the order of the root of unity, and only its fourth roots of four times that
order count: a family that has the value `1` at the pairs `(r, A)` with `A` a primitive `4r`-th
root of unity whose fourth power has order `r`, and no value at any other pair, gives the
series `1`. -/
theorem ofValues_of_value_at_admissible :
    ofValues (fun r A t => IsPrimitiveRoot (A : ℂ) (4 * r) ∧ orderOf ((A : ℂ) ^ 4) = r ∧ t = 1) =
      1 :=
  ofValues_eq_of_interpolates (fun _ _ _ _ _ _ _ _ _ ht ht' => ht.2.2.trans ht'.2.2.symm)
    interpolates_of_value_at_admissible

end ohtsukiSeries

/-! ### The Ohtsuki series of an oriented 3-manifold -/

section Manifold

open IsOhtsukiSeries ohtsukiSeries

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The defining property determines the series: a power series that converges, at every root
of unity `ζ = A ^ 4` of odd prime power order, to the only value of `τ` of the integral homology
sphere `(M, o)` is the Ohtsuki series of `(M, o)`. -/
theorem ohtsukiSeries_eq_of_forall (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {x : PowerSeries ℤ}
    (h : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∃ t, (∀ s, IsValue (p ^ e) A M o s ↔ s = t) ∧ HasAdicValue x ((A : ℂ) ^ 4) t) :
    ohtsukiSeries M o = x := by
  rw [ohtsukiSeries, if_pos hM]
  exact ofValues_eq_of_forall h

/-- The series of a manifold that is not an integral homology sphere is `0`. -/
theorem ohtsukiSeries_eq_zero_of_not_isIntegralHomologySphere
    (h : ¬ Manifold3.IsIntegralHomologySphere (𝓡 3) M) : ohtsukiSeries M o = 0 := by
  rw [ohtsukiSeries, if_neg h]

/-- An Ohtsuki series other than `0` belongs to an integral homology sphere on which `τ` has
exactly one value at every root of unity `ζ = A ^ 4` of odd prime power order, and it converges
to that value. -/
theorem exists_forall_iff_and_hasAdicValue_ohtsukiSeries (h : ohtsukiSeries M o ≠ 0) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
      ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∃ t, (∀ s, IsValue (p ^ e) A M o s ↔ s = t) ∧
          HasAdicValue (ohtsukiSeries M o) ((A : ℂ) ^ 4) t := by
  have hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
    by_contra hM
    exact h (ohtsukiSeries_eq_zero_of_not_isIntegralHomologySphere hM)
  refine ⟨hM, fun p e A hp hodd he hA => ?_⟩
  rw [ohtsukiSeries, if_pos hM] at h ⊢
  exact exists_forall_iff_and_hasAdicValue_ofValues h hp hodd he hA

/-- The link with `WRT.IsOhtsukiSeries`: an Ohtsuki series other than `0` is an Ohtsuki series
in the sense of that relation. -/
theorem isOhtsukiSeries_ohtsukiSeries_of_ne_zero (h : ohtsukiSeries M o ≠ 0) :
    IsOhtsukiSeries M o (ohtsukiSeries M o) := by
  obtain ⟨hM, hx⟩ := exists_forall_iff_and_hasAdicValue_ohtsukiSeries h
  refine ⟨hM, fun p e A hp hodd he hA => ?_⟩
  obtain ⟨t, ht, hxt⟩ := hx p e A hp hodd he hA
  exact ⟨t, (ht t).2 rfl, hxt⟩

/-- The link with `WRT.IsOhtsukiSeries`, second part: on a manifold on which `τ` has at most
one value at each root of unity of odd prime power order, a power series that is an Ohtsuki
series in the sense of that relation is the Ohtsuki series. -/
theorem IsOhtsukiSeries.ohtsukiSeries_eq
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {x : PowerSeries ℤ} (h : IsOhtsukiSeries M o x) : ohtsukiSeries M o = x :=
  ohtsukiSeries_eq_of_forall h.1 ((isOhtsukiSeries_iff_forall_unique hV x).1 h).2

/-- Value. The series of Euclidean space `ℝ³`, which is not compact, is `0`. -/
theorem ohtsukiSeries_euclidean :
    ohtsukiSeries (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) = 0 :=
  ohtsukiSeries_eq_zero_of_not_isIntegralHomologySphere fun h =>
    not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3)))
      h.2.2.1

/-- Value. The series of real projective 3-space, whose first homology group has order two, is
`0` for every orientation. -/
theorem ohtsukiSeries_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup)) :
    ohtsukiSeries (Manifold3.SphereQuotient Quaternion.signSubgroup) o = 0 :=
  ohtsukiSeries_eq_zero_of_not_isIntegralHomologySphere
    Manifold3.not_isIntegralHomologySphere_projectiveSpace

/-- Theorem 12.6 of Habiro's paper: on a manifold on which `τ` has at most one value at each
root of unity of odd prime power order, the Ohtsuki series of a manifold with the unified
invariant `J` is the Taylor series `ι_1(J)`, the expansion of `J` in powers of `q - 1`. -/
theorem ohtsukiSeries_eq_taylor_of_isUnifiedInvariant
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {J : HabiroRingB} (hJ : IsUnifiedInvariant M o J) :
    ohtsukiSeries M o = HabiroRingB.taylor (1 : ℤ) IsOfFinOrder.one J :=
  (isOhtsukiSeries_taylor_of_isUnifiedInvariant hJ.1 hJ).ohtsukiSeries_eq hV

/-- Under the same hypothesis the Ohtsuki series of a manifold with a unified invariant has the
constant term `1`: it is of the form `1 + ∑_{n ≥ 1} λₙ (q - 1)ⁿ`. -/
theorem constantCoeff_ohtsukiSeries_of_isUnifiedInvariant
    (hV : ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
      ∀ t t', IsValue (p ^ e) A M o t → IsValue (p ^ e) A M o t' → t = t')
    {J : HabiroRingB} (hJ : IsUnifiedInvariant M o J) :
    PowerSeries.constantCoeff (ohtsukiSeries M o) = 1 := by
  have hx := isOhtsukiSeries_taylor_of_isUnifiedInvariant hJ.1 hJ
  rw [hx.ohtsukiSeries_eq hV]
  exact isOhtsukiSeries_constantCoeff_of_isUnifiedInvariant hV hJ hx

/-- An Ohtsuki series other than `0` is carried along orientation-preserving diffeomorphisms. -/
theorem ohtsukiSeries_eq_of_diffeomorphic_of_ne_zero {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (hd : o.Diffeomorphic o')
    (hne : ohtsukiSeries M o ≠ 0) : ohtsukiSeries M' o' = ohtsukiSeries M o := by
  obtain ⟨hM, hx⟩ := exists_forall_iff_and_hasAdicValue_ohtsukiSeries hne
  obtain ⟨f, -⟩ := id hd
  have hd' : o'.Diffeomorphic o := hd.elim fun g hg => ⟨g.symm, hg.diffeomorph_symm⟩
  refine ohtsukiSeries_eq_of_forall (hM.of_homeomorph f.toHomeomorph (by simp))
    fun p e A hp hodd he hA => ?_
  obtain ⟨t, ht, hxt⟩ := hx p e A hp hodd he hA
  refine ⟨t, fun s => ?_, hxt⟩
  rw [← ht s]
  exact ⟨fun hs => hs.of_diffeomorphic hd', fun hs => hs.of_diffeomorphic hd⟩

/-- The Ohtsuki series is an invariant of oriented manifolds: two oriented 3-manifolds related
by an orientation-preserving diffeomorphism have the same series. -/
theorem ohtsukiSeries_eq_of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (hd : o.Diffeomorphic o') :
    ohtsukiSeries M o = ohtsukiSeries M' o' := by
  have hd' : o'.Diffeomorphic o := hd.elim fun g hg => ⟨g.symm, hg.diffeomorph_symm⟩
  by_cases h : ohtsukiSeries M o = 0
  · by_cases h' : ohtsukiSeries M' o' = 0
    · rw [h, h']
    · exact ohtsukiSeries_eq_of_diffeomorphic_of_ne_zero hd' h'
  · exact (ohtsukiSeries_eq_of_diffeomorphic_of_ne_zero hd h).symm

end Manifold

/-! ### The 3-sphere -/

section Sphere

open IsOhtsukiSeries

/-- Value. The Ohtsuki series of the 3-sphere is `1` exactly when surgery on every framed link
that gives the sphere gives the value `1` at the roots of unity of odd prime power order. -/
theorem ohtsukiSeries_sphere_eq_one_iff :
    ohtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) = 1 ↔
      ∀ (p e : ℕ) (A : ℂˣ), p.Prime → Odd p → e ≠ 0 → IsPrimitiveRoot (A : ℂ) (4 * p ^ e) →
        ∀ t, IsValue (p ^ e) A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) t → t = 1 := by
  constructor
  · intro h p e A hp hodd he hA t ht
    obtain ⟨-, hx⟩ := exists_forall_iff_and_hasAdicValue_ohtsukiSeries (h ▸ one_ne_zero)
    obtain ⟨t', ht', -⟩ := hx p e A hp hodd he hA
    rw [(ht' t).1 ht, ← (ht' 1).1 (isValue_sphere_one (p ^ e) A (pow_pos hp.pos e))]
  · intro h
    exact ohtsukiSeries_eq_of_forall Manifold3.isIntegralHomologySphere_sphere
      fun p e A hp hodd he hA => ⟨1, fun s => ⟨h p e A hp hodd he hA s, fun hs =>
        hs ▸ isValue_sphere_one (p ^ e) A (pow_pos hp.pos e)⟩, hasAdicValue_one _⟩

/-- Value. The Ohtsuki series of the 3-sphere is `1` or, if `τ` has a second value on the
sphere, the series `0`. -/
theorem ohtsukiSeries_sphere_eq_one_or_eq_zero :
    ohtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) = 1 ∨
      ohtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) = 0 := by
  by_cases h : ohtsukiSeries (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) = 0
  · exact Or.inr h
  · refine Or.inl (ohtsukiSeries_sphere_eq_one_iff.2 fun p e A hp hodd he hA t ht => ?_)
    obtain ⟨-, hx⟩ := exists_forall_iff_and_hasAdicValue_ohtsukiSeries h
    obtain ⟨t', ht', -⟩ := hx p e A hp hodd he hA
    rw [(ht' t).1 ht, ← (ht' 1).1 (isValue_sphere_one (p ^ e) A (pow_pos hp.pos e))]

end Sphere

/-! ### The Poincaré homology sphere -/

section Poincare

open Diagram IsOhtsukiSeries

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- On a manifold with an Ohtsuki series other than `0` the invariant `τ` has at most one value
at the level `5`, for a primitive twentieth root of unity. -/
theorem eq_of_isValue_five_of_ohtsukiSeries_ne_zero (h : ohtsukiSeries M o ≠ 0) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) 20) (s t : ℂ) (hs : IsValue 5 A M o s)
    (ht : IsValue 5 A M o t) : s = t := by
  obtain ⟨u, hu, -⟩ := (exists_forall_iff_and_hasAdicValue_ohtsukiSeries h).2 5 1 A
    Nat.prime_five (by decide) one_ne_zero (by simpa using hA)
  rw [pow_one] at hu
  rw [(hu s).1 hs, (hu t).1 ht]

/-- Value. Let `(M, o)` be obtained by surgery on the left-handed trefoil with framing `-1`, as
the Poincaré homology sphere is.  Then its Ohtsuki series, if it is not `0`, begins with
`1 - 6 (q - 1)` modulo `5`: `λ₁(M)` is congruent to `-6`. -/
theorem coeff_ohtsukiSeries_of_isSurgeryDiagram_trefoilLeft (h : ohtsukiSeries M o ≠ 0)
    (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o) :
    PowerSeries.coeff 0 (ohtsukiSeries M o) ≡ 1 [ZMOD 5] ∧
      PowerSeries.coeff 1 (ohtsukiSeries M o) ≡ -6 [ZMOD 5] := by
  have hA := isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_five.ne_zero)
  rw [pow_one] at hA
  exact isOhtsukiSeries_coeff_of_isSurgeryDiagram_trefoilLeft
    (isOhtsukiSeries_ohtsukiSeries_of_ne_zero h) oD hD hA
    (eq_of_isValue_five_of_ohtsukiSeries_ne_zero h hA)

/-- Value: the opposite orientation.  Let `(M, o)` be obtained by surgery on the right-handed
trefoil with framing `1`.  Then its Ohtsuki series, if it is not `0`, begins with
`1 + 6 (q - 1)` modulo `5`. -/
theorem coeff_ohtsukiSeries_of_isSurgeryDiagram_trefoilRight (h : ohtsukiSeries M o ≠ 0)
    (oD : Example.trefoilRight.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilRight oD (fun _ => 1) M o) :
    PowerSeries.coeff 0 (ohtsukiSeries M o) ≡ 1 [ZMOD 5] ∧
      PowerSeries.coeff 1 (ohtsukiSeries M o) ≡ 6 [ZMOD 5] := by
  have hA := isPrimitiveRoot_expUnit (pow_ne_zero 1 Nat.prime_five.ne_zero)
  rw [pow_one] at hA
  exact isOhtsukiSeries_coeff_of_isSurgeryDiagram_trefoilRight
    (isOhtsukiSeries_ohtsukiSeries_of_ne_zero h) oD hD hA
    (eq_of_isValue_five_of_ohtsukiSeries_ne_zero h hA)

/-- The Ohtsuki series tells the Poincaré homology sphere from its mirror image: the series of
an oriented manifold obtained by surgery on the left-handed trefoil with framing `-1` is not the
series of one obtained by surgery on the right-handed trefoil with framing `1`, unless both are
`0`. -/
theorem ohtsukiSeries_ne_of_isSurgeryDiagram_trefoil {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : ohtsukiSeries M o ≠ 0)
    (oD : Example.trefoilLeft.Orientation)
    (hD : IsSurgeryDiagram Example.trefoilLeft oD (fun _ => -1) M o)
    (oD' : Example.trefoilRight.Orientation)
    (hD' : IsSurgeryDiagram Example.trefoilRight oD' (fun _ => 1) M' o') :
    ohtsukiSeries M o ≠ ohtsukiSeries M' o' := by
  intro heq
  have h1 := (coeff_ohtsukiSeries_of_isSurgeryDiagram_trefoilLeft h oD hD).2
  have h2 := (coeff_ohtsukiSeries_of_isSurgeryDiagram_trefoilRight (heq ▸ h) oD' hD').2
  rw [heq] at h1
  exact absurd (h1.symm.trans h2) (by decide)

/-- Example: the Poincaré homology sphere, built.  There is an oriented integral homology sphere
`(M, o)` of which the standard diagram of the left-handed trefoil, framed by `-1`, is a surgery
diagram.  Its Ohtsuki series, if it is not `0`, is an Ohtsuki series of `(M, o)` in the sense
of `WRT.IsOhtsukiSeries`, and it begins with `1 - 6 (q - 1)` modulo `5`. -/
theorem exists_isIntegralHomologySphere_coeff_ohtsukiSeries :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M o ∧
        (ohtsukiSeries M o ≠ 0 →
          IsOhtsukiSeries M o (ohtsukiSeries M o) ∧
            PowerSeries.coeff 0 (ohtsukiSeries M o) ≡ 1 [ZMOD 5] ∧
            PowerSeries.coeff 1 (ohtsukiSeries M o) ≡ -6 [ZMOD 5]) := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hD, hM⟩ := PoincareSphere.exists_isSurgeryDiagram_trefoilLeft
  exact ⟨M, i₁, i₂, i₃, o, hM, hD, fun h => ⟨isOhtsukiSeries_ohtsukiSeries_of_ne_zero h,
    coeff_ohtsukiSeries_of_isSurgeryDiagram_trefoilLeft h _ hD⟩⟩

/-- Value, on a built manifold.  Surgery on the left-handed trefoil with framing `0` gives a
closed oriented 3-manifold that is not an integral homology sphere: its series is `0`. -/
theorem exists_isSurgery_ohtsukiSeries_eq_zero :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery (⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        ohtsukiSeries M o = 0 := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hs, hiff⟩ :=
    Kirby.exists_isSurgery_isIntegralHomologySphere_iff ⟨Knot.leftTrefoil.toSphere, fun _ => 0⟩
  have hM : ¬Manifold3.IsIntegralHomologySphere (𝓡 3) M := fun h => by simpa using hiff.1 h
  exact ⟨M, i₁, i₂, i₃, o, hs, ohtsukiSeries_eq_zero_of_not_isIntegralHomologySphere hM⟩

end Poincare

end WRT
