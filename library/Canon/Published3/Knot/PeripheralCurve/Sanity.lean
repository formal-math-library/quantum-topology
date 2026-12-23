/-
Tests for the curves on the boundary torus of a tube of a knot.
-/
import Canon.Knot.Peripheral.Sanity
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Published3.Knot.PeripheralCurve

/-!
# Tests for peripheral curves

The points of the loop, and the curve of a surgery with the coefficient `a/b`; the meridian and the
longitude as the curves `(1, 0)` and `(0, 1)`; the class of the curve `(a, b)` as a product of
powers, and its additivity; the preferred longitude of a tube in the 3-sphere; twisted tubes; the
peripheral subgroup as the set of these classes; the curves with coprime `a`, `b` are simple; and
the values on the unknot, where the curve `(a, b)` is `a` times the generator.
-/

namespace Published3.PeripheralCurveSanity

open Knot Metric
open scoped unitInterval

variable {M : Type*} [TopologicalSpace M] {K : Set M} {ν : Circle × closedBall (0 : ℂ) 1 → M}

/-- Value. The point of the curve `(a, b)` at the time `t`. -/
theorem coe_peripheralLoop (h : IsTube K ν) (p : Circle × Circle) (a b : ℤ) (t : I) :
    (peripheralLoop h p a b t : M) = ν (torusInclusion
      (p.1 * Circle.exp (2 * Real.pi * t) ^ b, p.2 * Circle.exp (2 * Real.pi * t) ^ a)) := by
  have e : ∀ n : ℤ, Circle.exp (2 * Real.pi * (n * t)) = Circle.exp (2 * Real.pi * t) ^ n :=
    fun n => by
      rw [← Circle.exp_intCast_mul]
      congr 1
      ring
  rw [← e, ← e]
  rfl

/-- Link. In the surgery with the coefficient `a/b` along the solid torus the meridian of the new
solid torus is glued onto the curve `(a, b)`. -/
theorem coe_peripheralLoop_eq_slope (h : IsTube K ν) (a b : ℤ) (t : I) :
    (peripheralLoop h 1 a b t : M) =
      ν (Manifold3.IsDehnSurgeryAlong.slope a b (Circle.exp (2 * Real.pi * t))) := by
  rw [coe_peripheralLoop, Prod.fst_one, Prod.snd_one, one_mul, one_mul]
  rfl

/-- Property. The class of the curve `(a, b)` is the product of the `a`-th power of the meridian and
the `b`-th power of the parallel of the tube. -/
theorem peripheralElement_eq_zpow_mul_zpow (h : IsTube K ν) (p : Circle × Circle) (a b : ℤ) :
    peripheralElement h p a b = h.meridian p ^ a * h.parallel p ^ b := by
  rw [((h.commute_meridian_parallel p).zpow_zpow a b).eq]
  exact h.fromPath_eq_parallel_zpow_mul_meridian_zpow p b a (peripheralLoop h p a b) fun _ => rfl

/-- Value. The curve `(1, 0)` is the meridian. -/
theorem peripheralElement_one_zero (h : IsTube K ν) (p : Circle × Circle) :
    peripheralElement h p 1 0 = h.meridian p := by
  simp [peripheralElement_eq_zpow_mul_zpow]

/-- Value. The curve `(0, 1)` is the parallel of the tube, the longitude of its parametrisation. -/
theorem peripheralElement_zero_one (h : IsTube K ν) (p : Circle × Circle) :
    peripheralElement h p 0 1 = h.parallel p := by
  simp [peripheralElement_eq_zpow_mul_zpow]

/-- Property. The classes of the curves add up: they form a commutative subgroup. -/
theorem peripheralElement_add (h : IsTube K ν) (p : Circle × Circle) (a b a' b' : ℤ) :
    peripheralElement h p (a + a') (b + b') =
      peripheralElement h p a b * peripheralElement h p a' b' := by
  simp only [peripheralElement_eq_zpow_mul_zpow, zpow_add]
  have e := ((h.commute_meridian_parallel p).zpow_zpow a' b).eq
  rw [mul_assoc, mul_assoc, ← mul_assoc (h.meridian p ^ a'), e, mul_assoc]

/-- Property. The curve `(-a, -b)` is the curve `(a, b)` run backwards. -/
theorem peripheralElement_neg (h : IsTube K ν) (p : Circle × Circle) (a b : ℤ) :
    peripheralElement h p (-a) (-b) = (peripheralElement h p a b)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ((peripheralElement_add h p (-a) (-b) a b).symm.trans ?_)
  simp [peripheralElement_eq_zpow_mul_zpow]

/-- Property. In the tube twisted `k` times round the knot the curve `(a, b)` has the class of the
curve `(a + k b, b)` in the tube itself. -/
theorem peripheralElement_twist (h : IsTube K ν) (k a b : ℤ) (p : Circle × Circle) :
    peripheralElement (h.twist k) p a b =
      peripheralElement h (p.1, p.1 ^ k * p.2) (a + k * b) b := by
  have key (y : Circle × Circle) : h.meridian y ^ a * (h.parallel y * h.meridian y ^ k) ^ b =
      peripheralElement h y (a + k * b) b := by
    have e := h.commute_meridian_parallel y
    rw [((e.zpow_left k).symm).mul_zpow, peripheralElement_eq_zpow_mul_zpow, zpow_add, zpow_mul,
      mul_assoc, ((e.zpow_left k).zpow_zpow b b).eq]
  exact (peripheralElement_eq_zpow_mul_zpow _ p a b).trans ((congrArg₂ (fun u v => u ^ a * v ^ b)
    (h.meridian_twist k p) (h.parallel_twist k p)).trans (key _))

/-- Property. The classes of the curves are the elements of the peripheral subgroup, the image of
the fundamental group of the boundary torus. -/
theorem mem_range_map_boundaryTorus_iff (h : IsTube K ν) (p : Circle × Circle)
    (g : FundamentalGroup ↥Kᶜ (h.boundaryTorus p)) :
    g ∈ (FundamentalGroup.map h.boundaryTorus p).range ↔
      ∃ a b : ℤ, peripheralElement h p a b = g := by
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨b, a, e⟩ := h.exists_map_boundaryTorus_eq_parallel_zpow_mul_meridian_zpow p α
    refine ⟨a, b, ?_⟩
    rw [e, peripheralElement_eq_zpow_mul_zpow, ((h.commute_meridian_parallel p).zpow_zpow a b).eq]
  · rintro ⟨a, b, rfl⟩
    rw [h.range_map_boundaryTorus, peripheralElement_eq_zpow_mul_zpow]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) a)
      (zpow_mem (Subgroup.subset_closure (by simp)) b)

/-- Property. If the curve `(n, 1)` is the only one of the curves `(m, 1)` that is trivial in the
abelianised knot group, it is the preferred longitude of the knot. -/
theorem longitude_eq_peripheralElement (h : IsTube K ν) (p : Circle × Circle) (n : ℤ)
    (hn : ∀ m : ℤ, Abelianization.of (peripheralElement h p m 1) = 1 ↔ m = n) :
    h.longitude p = peripheralElement h p n 1 := by
  have e : ∀ m : ℤ, peripheralElement h p m 1 = h.parallel p * h.meridian p ^ m := fun m => by
    rw [peripheralElement_eq_zpow_mul_zpow, zpow_one,
      ((h.commute_meridian_parallel p).zpow_left m).eq]
  rw [e]
  refine h.longitude_eq_of_unique p n ?_ fun m hm => ?_
  · rw [← e]
    exact (hn n).2 rfl
  · rw [← e] at hm
    exact (hn m).1 hm

/-- Property. For a tube in the 3-sphere the preferred longitude `λ` of the knot is a curve
`(n, 1)`, and `μ ^ a * λ ^ b` is the class of the curve `(a + n b, b)`. -/
theorem exists_meridian_zpow_mul_longitude_zpow
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTube K ν) (p : Circle × Circle) :
    ∃ n : ℤ, Abelianization.of (peripheralElement h p n 1) = 1 ∧ ∀ a b : ℤ,
      h.meridian p ^ a * h.longitude p ^ b = peripheralElement h p (a + n * b) b := by
  obtain ⟨n, hn, -⟩ := h.existsUnique_abelianization_parallel_mul_meridian_zpow p
  have e := h.commute_meridian_parallel p
  refine ⟨n, ?_, fun a b => ?_⟩
  · rw [peripheralElement_eq_zpow_mul_zpow, zpow_one, (e.zpow_left n).eq, hn]
  · rw [(h.longitude_eq_parallel_mul_meridian_zpow_iff p n).2 hn,
      ((e.zpow_left n).symm).mul_zpow, peripheralElement_eq_zpow_mul_zpow, zpow_add, zpow_mul,
      mul_assoc, ((e.zpow_left n).zpow_zpow b b).eq]

/-- Property. For coprime `a` and `b` the curve is simple: it meets no point twice before it
closes. -/
theorem injOn_peripheralLoop (h : IsTube K ν) (p : Circle × Circle) (a b : ℤ)
    (hab : IsCoprime a b) : Set.InjOn (peripheralLoop h p a b) {t : I | (t : ℝ) < 1} := by
  intro s hs t ht hst
  have h1 := h.injective_boundaryTorus hst
  simp only [Prod.mk.injEq, mul_right_inj] at h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1.1
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1.2
  have hπ := Real.pi_pos
  have hm' : (b : ℝ) * ((s : ℝ) - t) = m := by
    have h2 : 2 * Real.pi * ((b : ℝ) * ((s : ℝ) - t) - m) = 0 := by linear_combination hm
    have h3 := (mul_eq_zero.1 h2).resolve_left (by positivity)
    linarith
  have hn' : (a : ℝ) * ((s : ℝ) - t) = n := by
    have h2 : 2 * Real.pi * ((a : ℝ) * ((s : ℝ) - t) - n) = 0 := by linear_combination hn
    have h3 := (mul_eq_zero.1 h2).resolve_left (by positivity)
    linarith
  obtain ⟨u, v, huv⟩ := hab
  have huv' : (u : ℝ) * a + v * b = 1 := by exact_mod_cast huv
  have hk : (s : ℝ) - t = ((u * n + v * m : ℤ) : ℝ) := by
    push_cast
    rw [← hn', ← hm']
    linear_combination -((s : ℝ) - t) * huv'
  have hs0 := s.2.1
  have ht0 := t.2.1
  have hs1 : (s : ℝ) < 1 := hs
  have ht1 : (t : ℝ) < 1 := ht
  have hlt : ((u * n + v * m : ℤ) : ℝ) < 1 := by rw [← hk]; linarith
  have hgt : (-1 : ℝ) < ((u * n + v * m : ℤ) : ℝ) := by rw [← hk]; linarith
  have hz : u * n + v * m = 0 := by
    have h5 : u * n + v * m < 1 := by exact_mod_cast hlt
    have h6 : -1 < u * n + v * m := by exact_mod_cast hgt
    omega
  rw [hz, Int.cast_zero, sub_eq_zero] at hk
  exact Subtype.ext hk

/-- Value. In the group of the unknot, which is infinite cyclic, the curve `(a, b)` of the standard
tube is the `a`-th power of the generator. -/
theorem peripheralElement_sphereTube (h : IsTube Sphere3.greatCircle sphereTube)
    (p : Circle × Circle) (a b : ℤ) :
    Sphere3.fundamentalGroupGreatCircleCompl _ (peripheralElement h p a b) =
      Multiplicative.ofAdd a := by
  rw [peripheralElement_eq_zpow_mul_zpow, parallel_sphereTube h p, one_zpow, mul_one, map_zpow,
    meridian_sphereTube h p, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- Non-example. The curve that winds once round the unknot is not trivial in the knot group, and it
differs from the curve that runs once along the unknot, which is trivial. -/
theorem peripheralElement_sphereTube_ne (h : IsTube Sphere3.greatCircle sphereTube)
    (p : Circle × Circle) :
    peripheralElement h p 1 0 ≠ 1 ∧ peripheralElement h p 0 1 = 1 := by
  refine ⟨fun h1 => ?_, (peripheralElement_zero_one h p).trans (parallel_sphereTube h p)⟩
  have h2 := peripheralElement_sphereTube h p 1 0
  rw [h1, map_one] at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

end Published3.PeripheralCurveSanity
