import Canon.Lemmas.Links2.LensCoresClass
import Canon.Lemmas.Skein.SolidTorusCopies
import Canon.Published2.LensCores
import Canon.Skein.SolidTorusStacking

/-!
# Tests for the cores of the two solid tori of a lens space

* The underlying sets: no junk value is taken, no copies are the empty link, one copy with framing
  `0` is the annulus `S¹ × 0 × [-1/2, 1/2]`, and `k` copies have `k` components.
* The skein classes: the `k` parallel copies with framing `0` have the class of `αᵏ`, where `α` is
  the core of the solid torus, and a framing `n` multiplies the class of the core by `(-A³) ^ n`.
* The cores of the two solid tori are disjoint, together they are a link with two components, and
  its class is a product of two curves of the torus between the solid tori.
-/

namespace Published2.LensCoresTest

open LensCores FurtherNotions FurtherNotions.GluedLensSpace Skein Real Set Polynomial
open scoped Manifold

variable {a b p q : ℤ} (h : a * q - b * p = -1)

/-- The band of the first solid torus in the lens space. -/
theorem isBandFamily_first (n : ℤ) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) fun (_ : Fin 1) x => first h (turning n x) :=
  (isBandFamily_turning n).comp_of_preserves (isTorusGluing h).contMDiff₁
    (isTorusGluing h).injective₁ (isTorusGluing h).preserves₁

/-- Value.  The underlying set of the parallel copies of the core with framing `n`. -/
theorem coe_firstCores (n : ℤ) (k : ℕ) :
    (firstCores h n k : Set (GluedLensSpace h)) = first h '' {x | ∃ s t, t ∈ parallelStrip k ∧
      x = ((Circle.exp (2 * π * s), -(t / 2 * sin (2 * π * n * s))),
        t / 2 * cos (2 * π * n * s))} := by
  refine (coe_cable (isBandFamily_first h n) fun _ => k).trans ?_
  ext x
  constructor
  · rintro ⟨-, s, t, ht, rfl⟩
    exact ⟨_, ⟨s, t, ht, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, t, ht, rfl⟩, rfl⟩
    exact ⟨0, s, t, ht, rfl⟩

/-- Value.  No copies of the core are the empty link. -/
theorem firstCores_zero (n : ℤ) : firstCores h n 0 = ∅ :=
  cable_zero _

/-- Value.  The core with framing `0` is the annulus `S¹ × 0 × [-1/2, 1/2]`. -/
theorem coe_firstCores_zero_one :
    (firstCores h 0 1 : Set (GluedLensSpace h)) = first h '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2} := by
  refine (coe_cable_one (isBandFamily_first h 0)).trans ?_
  rw [← bandSet_turning_zero]
  exact bandSet_comp (first h) _

/-- Value.  The framing `1` is a right-handed turn: after an eighth of a turn along the core the
band contains a point with second coordinate `-1/4` and third coordinate `1/4`. -/
theorem mem_firstCores_one :
    first h ((Circle.exp (π / 4), -(1 / 4)), 1 / 4) ∈ (firstCores h 1 1 : Set (GluedLensSpace h)) := by
  rw [coe_firstCores, parallelStrip_one]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨_, ⟨1 / 8, 1 / √2, ?_, rfl⟩, ?_⟩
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
theorem numComponents_firstCores (n : ℤ) (k : ℕ) : (firstCores h n k).numComponentsB = k := by
  refine (FramedLink.numComponents_eq ((isBandFamily_first h n).cableBands fun _ => k)
    (coe_cable_eq_bandSet_cableBands (isBandFamily_first h n) fun _ => k)).trans ?_
  simp

/-! ### The skein classes -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- Property.  With framing `0` the parallel copies of the core have the class of the power `αᵏ` of
the core `α` of the solid torus. -/
theorem mk_firstCores_zero (k : ℕ) :
    SkeinModule.mk (orientation h) R A (firstCores h 0 k) =
      SkeinModule.map (thickenedOrientation annulusOrientation) (orientation h) R A (first h)
        (annulusCoreClass R A ^ k) := by
  have hi := isTorusGluing h
  obtain ⟨S, hS, -⟩ := exists_framedLink_annulus_core_heightChange (h := fun t => t / 2)
    (by fun_prop) (fun t => by
      have d : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      rw [d.deriv]
      norm_num) k
  have hmk := mk_eq_annulus_core_pow_of_coe_eq R A (h := fun t => t / 2) (by fun_prop) (fun t => by
      have d : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      rw [d.deriv]
      norm_num) k hS
  rw [annulusCoreClass, ← hmk]
  refine (SkeinModule.map_mk_of_coe_eq hi.contMDiff₁ hi.injective₁ hi.preserves₁ ?_).symm
  rw [coe_firstCores, hS]
  congr 1
  ext ⟨⟨l, x⟩, y⟩
  simp only [Int.cast_zero, mul_zero, zero_mul, sin_zero, neg_zero, cos_zero, mul_one,
    mem_ofPred_eq, Prod.mk.injEq, mem_prod, mem_range, mem_image]
  constructor
  · rintro ⟨s, t, ht, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨⟨_, rfl, rfl⟩, t, ht, rfl⟩
  · rintro ⟨⟨l', rfl, rfl⟩, t, ht, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective l'
    exact ⟨θ / (2 * π), t, ht, ⟨by rw [mul_div_cancel₀ _ two_pi_pos.ne'], rfl⟩, rfl⟩

/-- Property.  The effect of the framing on the parallel copies: the combination of their classes
with the coefficients of the Chebyshev polynomial `S_e`, for the framing `n`, is
`((-1) ^ e A ^ (e (e + 2))) ^ n` times the same combination for the framing `0`. -/
theorem sum_mk_firstCores (n : ℤ) (e : ℕ) :
    ((Chebyshev.S R e).sum fun k c => c • SkeinModule.mk (orientation h) R A (firstCores h n k)) =
      ((((-1) ^ e * A ^ (e * (e + 2))) ^ n : Rˣ) : R) • (Chebyshev.S R e).sum fun k c =>
        c • SkeinModule.mk (orientation h) R A (firstCores h 0 k) := by
  have hi := isTorusGluing h
  have key : ∀ m : ℤ, ((Chebyshev.S R e).sum fun k c =>
      c • SkeinModule.mk (orientation h) R A (firstCores h m k)) =
        SkeinModule.map (thickenedOrientation annulusOrientation) (orientation h) R A (first h)
          (threadFamily (thickenedOrientation annulusOrientation) A
            (fun _ : Fin 1 => Chebyshev.S R e) fun _ => turning m) := fun m => by
    rw [SkeinModule.map_thread_comp hi.contMDiff₁ hi.injective₁ hi.preserves₁ _
      (isBandFamily_turning m)]
    exact (thread_knot (orientation h) A (Chebyshev.S R e) fun x => first h (turning m x)).symm
  rw [key, key, thread_turning_chebyshevS, map_smul]

/-- Value.  The framing `n` multiplies the class of the core by `(-A³) ^ n`. -/
theorem mk_firstCores_one (n : ℤ) :
    SkeinModule.mk (orientation h) R A (firstCores h n 1) =
      (((-A ^ 3) ^ n : Rˣ) : R) • SkeinModule.mk (orientation h) R A (firstCores h 0 1) := by
  have key := sum_mk_firstCores h R A n 1
  rw [Nat.cast_one, Chebyshev.S_one, sum_X_index (by simp), sum_X_index (by simp)] at key
  simpa using key

/-! ### Both cores -/

/-- Property.  The cores of the two solid tori are disjoint. -/
theorem disjoint_cores : Disjoint (first h '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2})
    (second h '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨y, ⟨hy, hy'⟩, hxy⟩
  refine ne_of_near_core (isTorusGluing h) (x := x) (y := y) ?_ ?_ hxy.symm
  · rw [hx, ← sq_abs x.2]
    nlinarith [abs_nonneg x.2]
  · rw [hy, ← sq_abs y.2]
    nlinarith [abs_nonneg y.2]

/-- Value.  The link of the two cores is the union of the core of the first solid torus with framing
`0` and the core of the second. -/
theorem coe_twoCores : (twoCores h : Set (GluedLensSpace h)) =
    (firstCores h 0 1 : Set (GluedLensSpace h)) ∪
      second h '' {x | x.1.2 = 0 ∧ |x.2| ≤ 1 / 2} := by
  rw [coe_firstCores_zero_one]
  rfl

/-- Property.  The class of the link of the two cores is that of the product, in the skein algebra
of the torus between the two solid tori, of the longitude of the second solid torus, which has slope
`(-q, b)` there, and the longitude of the first. -/
theorem mk_twoCores : SkeinModule.mk (orientation h) R A (twoCores h) =
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) (orientation h) R A
      (first h ∘ Lens.shell) (torusThreaded R A (-q, b) * torusThreaded R A (1, 0)) :=
  mk_cores A (isTorusGluing h) rfl

/-- Value.  The link of the two cores has two components. -/
theorem numComponents_twoCores : (twoCores h).numComponentsB = 2 :=
  FramedLink.numComponents_eq (isBandFamily_cores (isTorusGluing h)).1
    (isBandFamily_cores (isTorusGluing h)).2.symm

end Published2.LensCoresTest
