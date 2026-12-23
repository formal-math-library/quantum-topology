/-
Tests for the parallel copies of the framed core of a solid torus.
-/
import Canon.Lemmas.Links2.LensCoresClass
import Canon.Lemmas.Skein.SolidTorusCopies
import Canon.Published2.LensCores
import Canon.Published2.SolidTorusCores
import Canon.Skein.SolidTorusPolynomial
import Canon.Skein.SolidTorusStacking

/-!
# Tests for the parallel copies of the core of a solid torus

* The underlying sets: no junk value is taken, no copies are the empty link, one copy with framing
  `0` is the annulus `S¹ × 0 × [-1/2, 1/2]`, and `k` copies have `k` components.
* The skein classes: the copies with framing `0` have the class of the power `αᵏ` of the core `α`,
  and a framing `n` multiplies the class of the core by `(-A³) ^ n`.
* The copies of the core of a solid torus of a lens space are their images.
-/

namespace Published2.SolidTorusCoresTest

open SolidTorusCores LensCores Skein Real Set Polynomial
open scoped Manifold

/-- Value.  The underlying set of the parallel copies. -/
theorem coe_parallelCores (n : ℤ) (k : ℕ) : (parallelCores n k : Set ((Circle × ℝ) × ℝ)) =
    {x | ∃ s t, t ∈ parallelStrip k ∧ x = ((Circle.exp (2 * π * s),
      -(t / 2 * sin (2 * π * n * s))), t / 2 * cos (2 * π * n * s))} := by
  refine (coe_cable (isBandFamily_turning n) fun _ => k).trans ?_
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    exact ⟨s, t, ht, rfl⟩
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨0, s, t, ht, rfl⟩

/-- Value.  No copies of the core are the empty link. -/
theorem parallelCores_zero (n : ℤ) : parallelCores n 0 = ∅ :=
  cable_zero _

/-- Value.  The core with framing `0` is the annulus `S¹ × 0 × [-1/2, 1/2]`. -/
theorem coe_parallelCores_zero_one :
    (parallelCores 0 1 : Set ((Circle × ℝ) × ℝ)) = {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2} :=
  (coe_cable_one (isBandFamily_turning 0)).trans bandSet_turning_zero

/-- Value.  The framing `1` is a right-handed turn: after an eighth of a turn along the core the
band contains the point of the plane with coordinates `-1/4` and `1/4`. -/
theorem mem_parallelCores_one :
    ((Circle.exp (π / 4), -(1 / 4)), 1 / 4) ∈ (parallelCores 1 1 : Set ((Circle × ℝ) × ℝ)) := by
  rw [coe_parallelCores, parallelStrip_one]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨1 / 8, 1 / √2, ?_, ?_⟩
  · change |1 / √2| ≤ 1
    rw [abs_of_pos (by positivity), div_le_one h2]
    nlinarith
  · have e1 : 2 * π * (1 / 8) = π / 4 := by ring
    have e2 : 2 * π * ((1 : ℤ) : ℝ) * (1 / 8) = π / 4 := by push_cast; ring
    have e3 : 1 / √2 / 2 * (√2 / 2) = 1 / 4 := by
      field_simp
      norm_num
    rw [e1, e2, sin_pi_div_four, cos_pi_div_four, e3]

/-- Value.  There are `k` components. -/
theorem numComponents_parallelCores (n : ℤ) (k : ℕ) : (parallelCores n k).numComponentsB = k := by
  refine (FramedLink.numComponents_eq ((isBandFamily_turning n).cableBands fun _ => k)
    (coe_cable_eq_bandSet_cableBands (isBandFamily_turning n) fun _ => k)).trans ?_
  simp

/-! ### The skein classes -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The copies with framing `0`, as the copies of the annulus `S¹ × 0 × [-1, 1]` made thinner. -/
theorem coe_parallelCores_zero (k : ℕ) : (parallelCores 0 k : Set ((Circle × ℝ) × ℝ)) =
    (range fun a : Circle => (a, (0 : ℝ))) ×ˢ ((fun t => t / 2) '' parallelStrip k) := by
  rw [coe_parallelCores]
  ext ⟨⟨l, x⟩, y⟩
  simp only [Int.cast_zero, mul_zero, zero_mul, sin_zero, neg_zero, cos_zero, mul_one,
    mem_ofPred_eq, Prod.mk.injEq, mem_prod, mem_range, mem_image]
  constructor
  · rintro ⟨s, t, ht, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨⟨_, rfl, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨l', rfl, rfl⟩, t, ht, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective l'
    exact ⟨θ / (2 * π), t, ht, ⟨by rw [mul_div_cancel₀ _ two_pi_pos.ne'], rfl⟩, rfl⟩

/-- Property.  With framing `0` the parallel copies have the class of the power `αᵏ` of the core
`α`. -/
theorem mk_parallelCores_zero (k : ℕ) :
    SkeinModule.mk (thickenedOrientation annulusOrientation) R A (parallelCores 0 k) =
      annulusCoreClass R A ^ k :=
  mk_eq_annulus_core_pow_of_coe_eq R A (h := fun t => t / 2) (by fun_prop) (fun t => by
    have d : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
    rw [d.deriv]
    norm_num) k (coe_parallelCores_zero k)

/-- Property.  The identification of the skein module of the solid torus with the polynomials takes
the class of `k` copies with framing `0` to `Xᵏ`. -/
theorem solidTorusPolynomialEquiv_mk_parallelCores {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    solidTorusPolynomialEquiv R A hε
      (SkeinModule.mk (thickenedOrientation annulusOrientation) R A (parallelCores 0 k)) =
        X ^ k := by
  have h : SkeinModule.mk (thickenedOrientation annulusOrientation) R A (parallelCores 0 k) =
      SkeinModule.mk (thickenedOrientation annulusOrientation) R A (solidTorusCoreCopies hε k) :=
    (mk_parallelCores_zero R A k).trans (mk_eq_annulus_core_pow_of_coe_eq R A
      (contDiff_heightScale ε) (deriv_heightScale_pos hε) k rfl).symm
  rw [h]
  exact (existsUnique_linearEquiv_mk_solidTorus_copies R A hε fun _ => rfl).exists.choose_spec k

/-- Property.  The effect of the framing: the combination of the classes of the parallel copies with
the coefficients of the Chebyshev polynomial `S_e`, for the framing `n`, is
`((-1) ^ e A ^ (e (e + 2))) ^ n` times the same combination for the framing `0`. -/
theorem sum_mk_parallelCores (n : ℤ) (e : ℕ) :
    ((Chebyshev.S R e).sum fun k c =>
      c • SkeinModule.mk (thickenedOrientation annulusOrientation) R A (parallelCores n k)) =
      ((((-1) ^ e * A ^ (e * (e + 2))) ^ n : Rˣ) : R) • (Chebyshev.S R e).sum fun k c =>
        c • SkeinModule.mk (thickenedOrientation annulusOrientation) R A (parallelCores 0 k) := by
  have key : ∀ m : ℤ, ((Chebyshev.S R e).sum fun k c =>
      c • SkeinModule.mk (thickenedOrientation annulusOrientation) R A (parallelCores m k)) =
        threadFamily (thickenedOrientation annulusOrientation) A
          (fun _ : Fin 1 => Chebyshev.S R e) fun _ => turning m := fun m =>
    (thread_knot (thickenedOrientation annulusOrientation) A (Chebyshev.S R e) (turning m)).symm
  rw [key, key, thread_turning_chebyshevS]

/-- Value.  The framing `n` multiplies the class of the core by `(-A³) ^ n`. -/
theorem mk_parallelCores_one (n : ℤ) :
    SkeinModule.mk (thickenedOrientation annulusOrientation) R A (parallelCores n 1) =
      (((-A ^ 3) ^ n : Rˣ) : R) • annulusCoreClass R A := by
  have key := sum_mk_parallelCores R A n 1
  rw [Nat.cast_one, Chebyshev.S_one, sum_X_index (by simp), sum_X_index (by simp),
    mk_parallelCores_zero, pow_one] at key
  simpa using key

/-! ### The solid tori of a lens space -/

/-- Link.  The copies of the core of the first solid torus of a lens space are the images of the
copies of the core of the solid torus. -/
theorem coe_firstCores {a b p q : ℤ} (h : a * q - b * p = -1) (n : ℤ) (k : ℕ) :
    (firstCores h n k : Set (FurtherNotions.GluedLensSpace h)) =
      FurtherNotions.GluedLensSpace.first h '' parallelCores n k := by
  have hi := FurtherNotions.GluedLensSpace.isTorusGluing h
  have hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun (_ : Fin 1) x =>
      FurtherNotions.GluedLensSpace.first h (turning n x) :=
    (isBandFamily_turning n).comp_of_preserves hi.contMDiff₁ hi.injective₁ hi.preserves₁
  refine (coe_cable hb fun _ => k).trans ?_
  rw [parallelCores, coe_cable (isBandFamily_turning n)]
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    exact ⟨i, s, t, ht, rfl⟩

end Published2.SolidTorusCoresTest
