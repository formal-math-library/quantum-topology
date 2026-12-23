/-
Tests for the deck group `⟨q, t⟩` and the Laurent ring `Λ` of the Lawrence–Krammer covering.
-/
import Canon.Topology.Knot.Braid.LawrenceKrammer.Fork
import Canon.Topology.Knot.Braid.LawrenceKrammer.Fork.Widening.Agreement
import Canon.Braid.Homological.DiscRepresentation.Sanity
import Canon.Braid.Homological.HalfTwist.Sanity
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Tests for `Canon.Topology.Knot.Braid.LawrenceKrammer.Fork`

* `LKRingTests`: the group `⟨q, t⟩` is free abelian on `q` and `t`, and `Λ` is the ring of
  integer Laurent polynomials in `q` and `t`.
* `WindingTests`: the identification `2πi ℤ ≃ ℤ` sends `2πi m` to `m`; the loop degree is the
  winding number about `0`: `+1` on the counterclockwise circle `s ↦ w e^{2πis}`, `-1` on the
  clockwise one, `m` on the circle run `m` times, and `(1/2πi) ∮ dz/z` on piecewise `C¹` loops;
  `φ`, for any subset `D` of the plane, sends a point circling one puncture to `q` and a half
  turn of the two points about each other to `t`, and its exponents are the two integrals of the
  source; in the closed unit disc punctured at its centre, the loop in which one point runs round
  the circle of radius `1/2` and the other stays at `1` is sent to `q`.
* `CoverTests`: in every `C̃` the fibre over the base point is one orbit; the closed unit disc
  with any non-empty set of interior punctures has a `C̃` at every base configuration, among
  them `n` real punctures and two boundary points in the lower half plane; with one puncture a
  loop with `φ = q` moves the base point by `q`, and the projection is not injective, so `C`
  itself is none; `H₂` of every `C̃` is a `Λ`-module through the covering translations in exactly
  one way.
-/

namespace ForkSanity

section LKRingTests

open BraidGroup MonoidAlgebra

/-- The two generators commute. -/
theorem lkMonomial_q_mul_t : LKMonomial.q * LKMonomial.t = LKMonomial.t * LKMonomial.q :=
  mul_comm _ _

/-- Every monomial is `q ^ a * t ^ b` for the exponents `(a, b)` that it stands for. -/
theorem lkMonomial_eq_zpow (m : LKMonomial) :
    m = LKMonomial.q ^ (Multiplicative.toAdd m).1 * LKMonomial.t ^ (Multiplicative.toAdd m).2 := by
  obtain ⟨a, b⟩ := m
  show Multiplicative.ofAdd (a, b) =
    Multiplicative.ofAdd (1, 0) ^ a * Multiplicative.ofAdd (0, 1) ^ b
  rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  simp

/-- The group is free abelian on `q` and `t`: the monomials `q ^ a * t ^ b` are pairwise
distinct. -/
theorem lkMonomial_zpow_injective (a b a' b' : ℤ)
    (h : LKMonomial.q ^ a * LKMonomial.t ^ b = LKMonomial.q ^ a' * LKMonomial.t ^ b') :
    a = a' ∧ b = b' := by
  have h' : Multiplicative.ofAdd ((a, b) : ℤ × ℤ) = Multiplicative.ofAdd ((a', b') : ℤ × ℤ) := by
    have e : ∀ x y : ℤ,
        LKMonomial.q ^ x * LKMonomial.t ^ y = Multiplicative.ofAdd ((x, y) : ℤ × ℤ) := by
      intro x y
      show Multiplicative.ofAdd (1, 0) ^ x * Multiplicative.ofAdd (0, 1) ^ y = _
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      simp
    rw [← e, ← e, h]
  exact Prod.mk.inj (Multiplicative.ofAdd.injective h')

/-- In particular `q` and `t` are different, neither is the unit, and no power of one is a power
of the other. -/
theorem lkMonomial_q_ne_t :
    LKMonomial.q ≠ LKMonomial.t ∧ LKMonomial.q ≠ 1 ∧ LKMonomial.t ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Multiplicative.toAdd h <;> revert this <;>
    decide

/-- The exponent map is an isomorphism onto `ℤ × ℤ` written additively: the source's
`⟨q, t⟩` is the free abelian group of rank two, with `q ↦ (1, 0)` and `t ↦ (0, 1)`. -/
theorem lkMonomial_toAdd :
    Multiplicative.toAdd LKMonomial.q = ((1, 0) : ℤ × ℤ) ∧
      Multiplicative.toAdd LKMonomial.t = ((0, 1) : ℤ × ℤ) ∧
      ∀ a b : ℤ, Multiplicative.toAdd (LKMonomial.q ^ a * LKMonomial.t ^ b) = (a, b) := by
  refine ⟨rfl, rfl, fun a b => ?_⟩
  show Multiplicative.toAdd (Multiplicative.ofAdd (1, 0) ^ a * Multiplicative.ofAdd (0, 1) ^ b) = _
  rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
  simp

/-- In the ring `Λ` the variables `q` and `t` are units and commute. -/
theorem lkRing_units :
    (of ℤ LKMonomial LKMonomial.q * of ℤ LKMonomial LKMonomial.q⁻¹ : LKRing) = 1 ∧
      (of ℤ LKMonomial LKMonomial.t * of ℤ LKMonomial LKMonomial.t⁻¹ : LKRing) = 1 ∧
      (of ℤ LKMonomial LKMonomial.q * of ℤ LKMonomial LKMonomial.t : LKRing) =
        of ℤ LKMonomial LKMonomial.t * of ℤ LKMonomial LKMonomial.q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [← map_mul, ← map_mul, mul_comm]

/-- The monomials `q ^ a * t ^ b` form a basis of `Λ` over `ℤ`: an element of `Λ` is an integer
Laurent polynomial in `q` and `t`, determined by its coefficients. -/
theorem lkRing_ext (x y : LKRing)
    (h : ∀ a b : ℤ, x.coeff (LKMonomial.q ^ a * LKMonomial.t ^ b) =
      y.coeff (LKMonomial.q ^ a * LKMonomial.t ^ b)) : x = y := by
  ext m
  rw [lkMonomial_eq_zpow m]
  exact h _ _

/-- The coefficient of `q ^ a * t ^ b` in the monomial `q ^ a' * t ^ b'` of `Λ`. -/
theorem lkRing_coeff_of (a b a' b' : ℤ) :
    (of ℤ LKMonomial (LKMonomial.q ^ a' * LKMonomial.t ^ b') : LKRing).coeff
      (LKMonomial.q ^ a * LKMonomial.t ^ b) = if a = a' ∧ b = b' then 1 else 0 := by
  rw [of_apply, coeff_single]
  by_cases hab : a = a' ∧ b = b'
  · rw [if_pos hab, hab.1, hab.2]
    simp
  · rw [if_neg hab]
    simp only [Finsupp.single_apply]
    rw [if_neg]
    intro h
    exact hab ((lkMonomial_zpow_injective _ _ _ _ h).imp Eq.symm Eq.symm)

/-- A value in `Λ`: `(q + t) * (q - t) = q² - t²`. -/
theorem lkRing_value :
    ((of ℤ LKMonomial LKMonomial.q + of ℤ LKMonomial LKMonomial.t) *
      (of ℤ LKMonomial LKMonomial.q - of ℤ LKMonomial LKMonomial.t) : LKRing) =
      of ℤ LKMonomial (LKMonomial.q ^ 2) - of ℤ LKMonomial (LKMonomial.t ^ 2) := by
  rw [map_pow, map_pow]
  ring

/-- `Λ` is not the zero ring and `q - t` is not zero in it. -/
theorem lkRing_q_sub_t_ne_zero :
    (of ℤ LKMonomial LKMonomial.q - of ℤ LKMonomial LKMonomial.t : LKRing) ≠ 0 := by
  intro h
  have h1 := of_injective (R := ℤ) (M := LKMonomial) (sub_eq_zero.1 h)
  exact lkMonomial_q_ne_t.1 h1

end LKRingTests

section WindingTests

open BraidGroup unitInterval MeasureTheory Set

/-- The identification `2πi ℤ ≃ ℤ` sends `2πi m` to `m`. -/
theorem twoPiIMultiplesEquiv_mul (m : ℤ)
    (h : 2 * Real.pi * Complex.I * m ∈ AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) :
    twoPiIMultiplesEquiv ⟨2 * Real.pi * Complex.I * m, h⟩ = m := by
  rw [twoPiIMultiplesEquiv, AddEquiv.symm_apply_eq]
  ext
  exact (zsmul_eq_mul _ _).trans (mul_comm _ _) |>.symm

/-- The integer `m` comes from the period `2πi m`. -/
theorem coe_twoPiIMultiplesEquiv_symm (m : ℤ) :
    ((twoPiIMultiplesEquiv.symm m : AddSubgroup.zmultiples (2 * Real.pi * Complex.I)) : ℂ) =
      2 * Real.pi * Complex.I * m := by
  have h : 2 * Real.pi * Complex.I * m ∈ AddSubgroup.zmultiples (2 * Real.pi * Complex.I) :=
    AddSubgroup.mem_zmultiples_iff.2 ⟨m, by rw [zsmul_eq_mul, mul_comm]⟩
  have h1 : twoPiIMultiplesEquiv.symm m = ⟨2 * Real.pi * Complex.I * m, h⟩ :=
    (AddEquiv.symm_apply_eq _).2 (twoPiIMultiplesEquiv_mul m h).symm
  rw [h1]

/-- In particular the generator `2πi` is sent to `1`, not to `-1`. -/
theorem twoPiIMultiplesEquiv_generator :
    twoPiIMultiplesEquiv ⟨2 * Real.pi * Complex.I, AddSubgroup.mem_zmultiples _⟩ = 1 := by
  have h := twoPiIMultiplesEquiv_mul 1 (by simp)
  simpa using h

/-- A loop `γ` at `w` in `ℂ ∖ {0}` that lifts through `exp` to a path from `Γ 0` to
`Γ 0 + 2πi m` has loop degree `m`. -/
theorem loopDegree_of_exp_lift {w : {z : ℂ // z ≠ 0}} (γ : Path w w) (Γ : C(I, ℂ))
    (hΓ : ∀ s, Complex.exp (Γ s) = γ s) (m : ℤ) (h : Γ 1 = Γ 0 + 2 * Real.pi * Complex.I * m) :
    loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd m :=
  loopDegree_eq_ofAdd_of_exp_lift γ Γ hΓ m h

/-- The counterclockwise circle `s ↦ w e^{2πis}` through `w` has loop degree `+1`. -/
theorem loopDegree_circle (w : {z : ℂ // z ≠ 0}) (γ : Path w w)
    (hγ : ∀ s : I, (γ s : ℂ) = w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))) :
    loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd 1 :=
  loopDegree_eq_ofAdd_one_of_circle w γ hγ

/-- The circle `s ↦ w e^{2πims}`, run `m` times (clockwise for `m < 0`), has loop degree `m`; the
constant loop (`m = 0`) has degree `0`. -/
theorem loopDegree_circle_zpow (w : {z : ℂ // z ≠ 0}) (m : ℤ) (γ : Path w w)
    (hγ : ∀ s : I, (γ s : ℂ) = w * Complex.exp (2 * Real.pi * Complex.I * m * (s : ℝ))) :
    loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd m := by
  refine loopDegree_eq_ofAdd_of_exp_lift γ
    ⟨fun s => Complex.log w + 2 * Real.pi * Complex.I * m * (s : ℝ), by fun_prop⟩ ?_ m ?_
  · intro s
    simp only [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log w.2, hγ s]
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, Complex.ofReal_one,
      Complex.ofReal_zero, mul_zero, add_zero, mul_one]

/-- The loop degree is a homomorphism: the class of the constant loop has degree `0`, and the
reverse of a loop has the opposite degree. -/
theorem loopDegree_one_inv (w : {z : ℂ // z ≠ 0}) (x : FundamentalGroup {z : ℂ // z ≠ 0} w) :
    loopDegree w 1 = Multiplicative.ofAdd 0 ∧
      Multiplicative.toAdd (loopDegree w x⁻¹) = -Multiplicative.toAdd (loopDegree w x) :=
  ⟨map_one _, by rw [map_inv]; rfl⟩

/-- The loop degree is `(1/2πi) ∮ dz/z` on piecewise `C¹` loops. -/
theorem loopDegree_integral {w : {z : ℂ // z ≠ 0}} (γ : Path w w) (S : Set ℝ) (hS : S.Finite)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1 \ S, DifferentiableAt ℝ (fun t => (γ.extend t : ℂ)) t ∧
      ContinuousAt (deriv fun t => (γ.extend t : ℂ)) t)
    (hi : IntervalIntegrable (deriv fun t => (γ.extend t : ℂ)) volume 0 1) :
    ((Multiplicative.toAdd
        (loopDegree w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) : ℤ) : ℂ) =
      1 / (2 * Real.pi * Complex.I) *
        ∫ t in (0 : ℝ)..1, deriv (fun t => (γ.extend t : ℂ)) t / (γ.extend t : ℂ) :=
  loopDegree_toAdd_eq_integral γ S hS hd hi

/-- `φ` on a generator of the first kind, in any `D`: the loop of `C` in which one point runs
once counterclockwise round a circle about the puncture `p`, with no other puncture and not the
other point inside, while the other point stands still, is sent to `q`. -/
theorem windingHom_circle_puncture {D : Set ℂ} (P : Finset ℂ) (p : ℂ) (hp : p ∈ P) (r : ℝ)
    (hr : 0 < r) (hP : ∀ p' ∈ P, p' ≠ p → r < ‖p - p'‖) (x : C(I, ↥(D \ (P : Set ℂ))))
    (y : ↥(D \ (P : Set ℂ)))
    (hx : ∀ s : I, (x s : ℂ) = p + r * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))
    (hy : r < ‖p - (y : ℂ)‖) (h : ∀ s, x s ≠ y) (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ)))
    (γ : Path c₀ c₀) (hγ : ∀ s, γ s = pairPathPoint x y h s) :
    windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = LKMonomial.q :=
  windingHom_eq_q_of_circle_puncture P p hp r hr hP x y hx hy h c₀ γ hγ

/-- `φ` on a generator of the second kind, in any `D`: the loop of `C` in which the two points
`m ± r e^{πis}` change places by a counterclockwise half turn, about a disc with no puncture in
it, is sent to `t`. -/
theorem windingHom_half_twist {D : Set ℂ} (P : Finset ℂ) (m : ℂ) (r : ℝ) (hr : 0 < r)
    (hP : ∀ p ∈ P, r < ‖m - p‖) (x y : C(I, ↥(D \ (P : Set ℂ))))
    (hx : ∀ s : I, (x s : ℂ) = m + r * Complex.exp (Real.pi * Complex.I * (s : ℝ)))
    (hy : ∀ s : I, (y s : ℂ) = m - r * Complex.exp (Real.pi * Complex.I * (s : ℝ)))
    (h : ∀ s, x s ≠ y s) (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) (γ : Path c₀ c₀)
    (hγ : ∀ s, γ s = pairPath x y h s) :
    windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = LKMonomial.t :=
  windingHom_eq_t_of_half_twist P m r hr hP x y hx hy h c₀ γ hγ

/-- The exponents of `φ` are the two integrals of the source, in any `D`: for a loop `{x, y}` of
`C` with piecewise `C¹` arcs `x`, `y`, the exponent of `q` is
`(1/2πi) Σ_p (∫_x dz/(z - p) + ∫_y dz/(z - p))` and the exponent of `t` is
`(1/πi) ∫_{x - y} dz/z`. -/
theorem windingHom_integrals {D : Set ℂ} (P : Finset ℂ)
    (c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))) (γ : Path c₀ c₀)
    (x y : C(I, ↥(D \ (P : Set ℂ)))) (h : ∀ s, x s ≠ y s)
    (hγ : ∀ s, γ s = pairPath x y h s) (S : Set ℝ) (hS : S.Finite)
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1 \ S,
      DifferentiableAt ℝ (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t ∧
      ContinuousAt (deriv fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t)
    (hy : ∀ t ∈ Ioo (0 : ℝ) 1 \ S,
      DifferentiableAt ℝ (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t ∧
      ContinuousAt (deriv fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t)
    (hxi : IntervalIntegrable (deriv fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ))
      volume 0 1)
    (hyi : IntervalIntegrable (deriv fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ))
      volume 0 1) :
    (((Multiplicative.toAdd (windingHom P c₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).1 : ℤ) : ℂ) =
      1 / (2 * Real.pi * Complex.I) * ∑ p ∈ P,
        ((∫ t in (0 : ℝ)..1, deriv (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t /
            ((x (Set.projIcc 0 1 zero_le_one t) : ℂ) - p)) +
          ∫ t in (0 : ℝ)..1, deriv (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t /
            ((y (Set.projIcc 0 1 zero_le_one t) : ℂ) - p)) ∧
    (((Multiplicative.toAdd (windingHom P c₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).2 : ℤ) : ℂ) =
      1 / (Real.pi * Complex.I) * ∫ t in (0 : ℝ)..1,
        (deriv (fun t => (x (Set.projIcc 0 1 zero_le_one t) : ℂ)) t -
            deriv (fun t => (y (Set.projIcc 0 1 zero_le_one t) : ℂ)) t) /
          ((x (Set.projIcc 0 1 zero_le_one t) : ℂ) - y (Set.projIcc 0 1 zero_le_one t)) :=
  windingHom_toAdd_eq_integrals P c₀ γ x y h hγ S hS hx hy hxi hyi

/-- The circle of radius `1/2` about the puncture `0`, in the closed unit disc punctured at its
centre. -/
noncomputable def halfCircle :
    C(I, ↥(Metric.closedBall (0 : ℂ) 1 \ ((({0} : Finset ℂ)) : Set ℂ))) where
  toFun s := ⟨((1 / 2 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)), by
    have hn : ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ) =
          ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hn, Complex.norm_real]
      norm_num
    · simp [Complex.exp_ne_zero]⟩
  continuous_toFun := by fun_prop

/-- The boundary point `1` of the closed unit disc punctured at its centre. -/
def onePoint : ↥(Metric.closedBall (0 : ℂ) 1 \ ((({0} : Finset ℂ)) : Set ℂ)) :=
  ⟨1, by simp⟩

/-- The circle of radius `1/2` does not pass through `1`. -/
theorem halfCircle_ne (s : I) : halfCircle s ≠ onePoint := by
  intro h
  have h1 := congrArg
    (fun z : ↥(Metric.closedBall (0 : ℂ) 1 \ ((({0} : Finset ℂ)) : Set ℂ)) => ‖(z : ℂ)‖) h
  have hn : ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))‖ = 1 := by
    have : 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ) =
        ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  simp only [halfCircle, onePoint, ContinuousMap.coe_mk, norm_mul, hn, Complex.norm_real,
    norm_one] at h1
  norm_num at h1

/-- The loop of pairs in which one point runs once counterclockwise round the circle of radius
`1/2` and the other stays at `1`. -/
noncomputable def halfCircleLoop :
    Path (pairPathPoint halfCircle onePoint halfCircle_ne 0)
      (pairPathPoint halfCircle onePoint halfCircle_ne 0) where
  toContinuousMap := pairPathPoint halfCircle onePoint halfCircle_ne
  source' := rfl
  target' := by
    have h : halfCircle 1 = halfCircle 0 :=
      Subtype.ext (by simp [halfCircle, Complex.exp_two_pi_mul_I])
    show UnorderedConfigTwo.mk (halfCircle 1) onePoint (halfCircle_ne 1) =
      UnorderedConfigTwo.mk (halfCircle 0) onePoint (halfCircle_ne 0)
    simp only [h]

/-- An example in the source's setting, the closed unit disc with the single puncture `0`: the
loop of pairs in which one point runs once counterclockwise round the circle of radius `1/2`
while the other stays at the boundary point `1` is sent to `q`, and so is not trivial. -/
theorem windingHom_halfCircleLoop :
    windingHom {0} _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk halfCircleLoop)) =
        LKMonomial.q ∧
      windingHom {0} _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk halfCircleLoop)) ≠
        1 := by
  have h := windingHom_circle_puncture {0} 0 (Finset.mem_singleton_self 0) (1 / 2) (by norm_num)
    (fun p' hp' hne => absurd (Finset.mem_singleton.1 hp') hne) halfCircle onePoint
    (fun s => by simp [halfCircle]) (by simp [onePoint]; norm_num) halfCircle_ne _
    halfCircleLoop (fun s => rfl)
  refine ⟨h, ?_⟩
  rw [h]
  intro e
  have := congrArg (fun x : LKMonomial => (Multiplicative.toAdd x).1) e
  simp [LKMonomial.q] at this

end WindingTests

section CoverTests

open BraidGroup unitInterval

/-- The fibre over the base point is the orbit of the fixed lift: `C̃` is connected. -/
theorem exists_smul_basepoint_eq {D : Set ℂ} {P : Finset ℂ}
    {c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))} (X : LKCover P c₀) (x : X.Space)
    (hx : X.proj x = c₀) : ∃ g : LKMonomial, g • X.basepoint = x := by
  have := X.pathConnectedSpace
  let Γ := PathConnectedSpace.somePath X.basepoint x
  let γ : Path c₀ c₀ := (Γ.map X.isCoveringMap.continuous).cast X.proj_basepoint.symm hx.symm
  refine ⟨windingHom P c₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)), ?_⟩
  rw [← X.monodromy_basepoint]
  have h := X.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨X.basepoint, X.proj_basepoint⟩)
    (ey := ⟨x, hx⟩) (γ := Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk Γ) rfl
  exact congrArg Subtype.val h

open Braid.MarkedDiscSanity in
/-- Every non-empty finite set of punctures in the open unit disc has a `C̃` at every base
configuration, and on it no translation other than `1` fixes the base point. -/
theorem exists_lkCover_of_nonempty (P : Finset (Metric.ball (0 : ℂ) 1)) (hP : P.Nonempty)
    (c₀ : (ofUnitDisc P).Config) :
    ∃ X : LKCover (D := Metric.closedBall (0 : ℂ) 1) (ofUnitDisc P).marks c₀,
      ∀ g : LKMonomial, g • X.basepoint = X.basepoint → g = 1 := by
  let act : MulAction LKMonomial (ofUnitDisc P).Cover :=
    { smul := fun g x => (ofUnitDisc P).deck g x
      one_smul := fun x => by
        show (ofUnitDisc P).deck 1 x = x
        rw [map_one]
        rfl
      mul_smul := fun g g' x => by
        show (ofUnitDisc P).deck (g * g') x =
          (ofUnitDisc P).deck g
            ((ofUnitDisc P).deck g' x)
        rw [map_mul]
        rfl }
  have hcov : IsCoveringMap (ofUnitDisc P).proj := by
    have h : IsCoveringMap (configHomeo P ∘
        Braid.LKCover.proj P ∘ (coverHomeo P).symm) :=
      IsCoveringMap.homeomorph_comp ((Braid.LKCover.isCoveringMap_proj P).comp_homeomorph _) _
    convert h using 1
    funext y
    exact ((configHomeo P).apply_symm_apply y.1.1).symm
  let e₀ : (ofUnitDisc P).Cover := Complex.LogPairCover.point _ _ c₀
  have he₀ : (ofUnitDisc P).proj e₀ = c₀ := rfl
  have hfree : ∀ g : LKMonomial, g • e₀ = e₀ → g = 1 := fun g h =>
    Complex.LogPairCover.eq_one_of_deck_eq _ _ h
  have hmono : ∀ γ : FundamentalGroup _ c₀,
      (hcov.monodromyPerm c₀ γ ⟨e₀, he₀⟩ : (ofUnitDisc P).Cover) =
        windingHom (ofUnitDisc P).marks c₀ γ • e₀ := by
    intro γ
    induction γ using Path.Homotopic.Quotient.ind with
    | mk γ =>
      obtain ⟨Γ, hΓ0, hΓ⟩ : ∃ Γ : C(I, (ofUnitDisc P).Cover), Γ 0 = e₀ ∧
          ∀ s, (ofUnitDisc P).proj (Γ s) = γ s :=
        Complex.LogPairCover.exists_path_lift _ _ γ.toContinuousMap e₀ γ.source.symm
      obtain ⟨g, hg⟩ := Complex.LogPairCover.exists_deck_eq _ _ (Γ 0) (Γ 1) (((hΓ 0).trans
        (γ.source.trans γ.target.symm)).trans (hΓ 1).symm)
      have hend : (hcov.monodromyPerm c₀ (Path.Homotopic.Quotient.mk γ) ⟨e₀, he₀⟩ :
          (ofUnitDisc P).Cover) = Γ 1 :=
        congrArg (fun f : C(I, (ofUnitDisc P).Cover) => f 1) (((hcov.eq_liftPath_iff' _).2
          ⟨funext hΓ, hΓ0⟩).symm)
      refine hend.trans (hg.symm.trans ?_)
      rw [hΓ0]
      refine congrArg (fun a : LKMonomial => (ofUnitDisc P).deck a e₀) ?_
      have hU : Continuous fun s => (Γ s).1.2.1 :=
        continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous))
      have hV : Continuous fun s => (Γ s).1.2.2 :=
        continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp Γ.continuous))
      have ha := loopDegree_eq_ofAdd_of_exp_lift
        (γ.map (punctureProduct (D := (ofUnitDisc P).carrier) (ofUnitDisc P).marks).continuous)
        ⟨_, hU⟩
        (fun s => (Γ s).2.1.trans (congrArg (fun c =>
          (((ofUnitDisc P).turnsAboutMarks c : {z : ℂ // z ≠ 0}) : ℂ)) (hΓ s)))
        (Multiplicative.toAdd g).1 (by
          simp only [ContinuousMap.coe_mk]
          rw [← hg]
          show (Γ 0).1.2.1 + _ = _
          ring)
      have hb := loopDegree_eq_ofAdd_of_exp_lift
        (γ.map (discriminant (D := (ofUnitDisc P).carrier) (ofUnitDisc P).marks).continuous) ⟨_, hV⟩
        (fun s => (Γ s).2.2.trans (congrArg (fun c =>
          (((ofUnitDisc P).turnsAboutEachOther c : {z : ℂ // z ≠ 0}) : ℂ)) (hΓ s)))
        (Multiplicative.toAdd g).2 (by
          simp only [ContinuousMap.coe_mk]
          rw [← hg]
          show (Γ 0).1.2.2 + _ = _
          ring)
      refine (Multiplicative.toAdd.injective (Prod.ext ?_ ?_)).symm
      · exact congrArg Multiplicative.toAdd ha
      · exact congrArg Multiplicative.toAdd hb
  let X : LKCover (D := Metric.closedBall (0 : ℂ) 1) (ofUnitDisc P).marks c₀ :=
    { Space := (ofUnitDisc P).Cover
      proj := (ofUnitDisc P).proj
      isCoveringMap := hcov
      pathConnectedSpace := pathConnectedSpace_cover
        P hP
      basepoint := e₀
      proj_basepoint := he₀
      continuous_smul := fun g => ((ofUnitDisc P).deck g).continuous
      proj_smul := fun g x => Complex.LogPairCover.proj_deck _ _ g x
      monodromy_basepoint := hmono
      monodromy_eq_basepoint_iff := fun γ =>
        ⟨fun h => hfree _ ((hmono γ).symm.trans h), fun h => (hmono γ).trans
          ((congrArg (fun g : LKMonomial => g • e₀) h).trans (one_smul _ _))⟩ }
  exact ⟨X, hfree⟩

open Braid.MarkedDiscSanity in
/-- The configuration of the source's §3.3: for every `n ≥ 1` there are `n` punctures on the real
interval `(-1, 1)` and two points `d₁`, `d₂` of the unit circle in the lower half plane, the first
to the left of the second, with a `C̃` based at `{d₁, d₂}`. -/
theorem exists_lkCover_realPunctures (n : ℕ) (hn : 0 < n) :
    ∃ (P : Finset ℂ) (d₁ d₂ : ↥(Metric.closedBall (0 : ℂ) 1 \ (P : Set ℂ))) (h : d₁ ≠ d₂),
      P.card = n ∧ (∀ p ∈ P, p.im = 0 ∧ |p.re| < 1) ∧
      ‖(d₁ : ℂ)‖ = 1 ∧ ‖(d₂ : ℂ)‖ = 1 ∧ (d₁ : ℂ).im < 0 ∧ (d₂ : ℂ).im < 0 ∧
      (d₁ : ℂ).re < (d₂ : ℂ).re ∧
      ∃ X : LKCover P (UnorderedConfigTwo.mk d₁ d₂ h),
        ∀ g : LKMonomial, g • X.basepoint = X.basepoint → g = 1 := by
  have hcard := Braid.HalfTwistSanity.card_standardPunctures n
  set S := ofUnitDisc (Braid.standardPunctures n) with hS
  obtain ⟨X, hX⟩ := exists_lkCover_of_nonempty (Braid.standardPunctures n)
    (Finset.card_pos.1 (by omega)) S.configBase
  refine ⟨S.marks, _, _, _, by simp [hS, hcard], fun p hp => ?_, Braid.norm_baseWest,
    Braid.norm_baseEast, ?_, ?_, ?_, X, hX⟩
  · obtain ⟨j, hj⟩ := Braid.mem_punctures_standardPunctures.1
      ((mem_marks _ p).1 hp)
    subst hj
    exact ⟨Complex.ofReal_im _, by simpa using Braid.abs_standardCoord_lt j.isLt⟩
  all_goals norm_num [hS, Braid.baseWest, Braid.baseEast]

/-- The cover of the pairs of points of the unit disc punctured at its centre: on it the loop of
`windingHom_halfCircleLoop` moves the base point to `q` times it. -/
theorem exists_lkCover_unitDisc :
    ∃ (c₀ : UnorderedConfigTwo ↥(Metric.closedBall (0 : ℂ) 1 \ ((({0} : Finset ℂ)) : Set ℂ)))
      (γ : FundamentalGroup _ c₀) (X : LKCover {0} c₀),
      windingHom {0} c₀ γ = LKMonomial.q ∧
        (X.isCoveringMap.monodromyPerm c₀ γ ⟨X.basepoint, X.proj_basepoint⟩ : X.Space) =
          LKMonomial.q • X.basepoint ∧
        ∀ g : LKMonomial, g • X.basepoint = X.basepoint → g = 1 := by
  let c₀ := pairPathPoint halfCircle onePoint halfCircle_ne 0
  obtain ⟨X, hfree⟩ := exists_lkCover_of_nonempty Braid.LKCoverSanity.originPuncture
    (Finset.singleton_nonempty _) c₀
  refine ⟨c₀, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk halfCircleLoop), X,
    windingHom_halfCircleLoop.1, ?_, hfree⟩
  exact (X.monodromy_basepoint _).trans
    (congrArg (fun a : LKMonomial => X.mulAction.smul a X.basepoint) windingHom_halfCircleLoop.1)

/-- A translation of a `C̃` as a map of spaces. -/
noncomputable def translationHom {D : Set ℂ} {P : Finset ℂ}
    {c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))} (X : LKCover P c₀) (g : LKMonomial) :
    TopCat.of X.Space ⟶ TopCat.of X.Space :=
  TopCat.ofHom ⟨fun x => g • x, X.continuous_smul g⟩

open CategoryTheory AlgebraicTopology in
/-- The source's `H₂(C̃)` is a module over `Λ` in exactly one way in which each monomial acts by
the map that its covering translation induces. -/
theorem existsUnique_secondHomology_module {D : Set ℂ} {P : Finset ℂ}
    {c₀ : UnorderedConfigTwo ↥(D \ (P : Set ℂ))} (X : LKCover P c₀) :
    ∃! M : Module LKRing
        (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of X.Space)),
      ∀ g v, letI := M; MonoidAlgebra.of ℤ LKMonomial g • v =
        (((singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
          (translationHom X g)).hom v := by
  set F := (singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)
  let ρ : Representation ℤ LKMonomial (F.obj (TopCat.of X.Space)) :=
    { toFun := fun g => (F.map (translationHom X g)).hom
      map_one' := by
        have h : translationHom X 1 = 𝟙 _ :=
          TopCat.hom_ext (ContinuousMap.ext fun x => one_smul LKMonomial x)
        rw [h, F.map_id]
        rfl
      map_mul' := fun g g' => by
        have h : translationHom X (g * g') = translationHom X g' ≫ translationHom X g :=
          TopCat.hom_ext (ContinuousMap.ext fun x => mul_smul g g' x)
        rw [h, F.map_comp]
        rfl }
  refine ⟨Module.compHom _ (RingHomClass.toRingHom ρ.asAlgebraHom), fun g v => ?_, fun M hM => ?_⟩
  · show ρ.asAlgebraHom (MonoidAlgebra.of ℤ LKMonomial g) v = _
    rw [Representation.asAlgebraHom_of]
    rfl
  · refine Module.ext' _ _ fun r v => ?_
    show (letI := M; r • v) = ρ.asAlgebraHom r v
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      rw [Representation.asAlgebraHom_of]
      exact hM g v
    | add x y hx hy =>
      let := M
      rw [add_smul, hx, hy, map_add, LinearMap.add_apply]
    | smul z x hx =>
      let := M
      rw [smul_assoc, hx, map_zsmul]
      rfl

/-- The configuration space itself is no `C̃`: the projection of one is never injective over the
configuration of `halfCircleLoop`. -/
theorem not_injective_proj
    (X : LKCover {0} (pairPathPoint halfCircle onePoint halfCircle_ne 0)) :
    ¬ Function.Injective X.proj := by
  intro h
  refine windingHom_halfCircleLoop.2 ((X.monodromy_eq_basepoint_iff _).1 (h ?_))
  exact (X.isCoveringMap.monodromyPerm _
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk halfCircleLoop))
    ⟨X.basepoint, X.proj_basepoint⟩).2.trans X.proj_basepoint.symm

end CoverTests

end ForkSanity
