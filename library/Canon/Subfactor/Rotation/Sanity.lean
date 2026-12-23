import Mathlib
import Canon.Subfactor.Rotation
import Canon.Subfactor.Extremal.Sanity
import Canon.Subfactor.RenormalizedProjection.Sanity
import Canon.Subfactor.Witnesses.RelativeCommutantFinite
import Canon.Lemmas.Subfactor.TowerRotationExpectation
import Canon.Lemmas.Subfactor.TowerRotationPeriod
import Canon.Lemmas.Subfactor.TowerLimit

/-!
# Tests for the Jones–Ocneanu rotation

The rotation `ρ = rotation h k` of the level `M_k = T (k + 1)` of a Jones tower is defined through
two conditional expectations that preserve the trace. Both exist for every Jones tower: the one
onto a level by the basic construction, the one onto the relative commutant of `M` because that
algebra is finite-dimensional. They are unique on the level where they are used, so `ρ x` is
`δ² • E₁ (v * E₂ (x * v))` for any such `E₁`, `E₂`, and `ρ` is linear. It is not the zero map: the
trace of `ρ 1` in `M` is a positive number for every Jones tower.

The proposition that the source states with the definition is proved: `ρ` maps `M_k` into
`N' ∩ M_k`, and for an extremal inclusion it is `x ↦ E₁ (v * ∑ b * x * v * b^*)` on `N' ∩ M_k`, for
every Pimsner–Popa basis of `M` over `N`. There it is the rotation by two strings of planar
algebras, and `k + 1` applications of it give the identity; on `N' ∩ M` it is the identity.

Values, for an extremal inclusion: `ρ 1 = 1` in `M`, `ρ (e 1) = e 1` in `M_1`, and
`ρ 1 = E 1 * E 2` in `M_2`, which is not `E 2 * E 1` and not `1` unless `N = M`. Taking the
commutant of `N` for that of `M`, or `v * x` for `x * v` under the inner expectation, gives other
values. At index one, where `N = M`, the rotation is `x ↦ tr x • 1`. There is an extremal inclusion
of index `9` with the values above in which the rotation fixes an element of `N' ∩ M` that is not
a scalar.
-/

namespace Subfactor

namespace RotationSanity

open VonNeumannAlgebra Tower

open scoped ENNReal

universe u v

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The two conditional expectations -/

/-- **The expectation onto a level exists.** In a Jones tower the map chosen for the conditional
expectation of `T (k + 2)` onto `T (k + 1)` is one. -/
theorem isTraceExpectation_level (h : IsJonesTower N M T e tr) (k : ℕ) :
    IsTraceExpectation tr (T (k + 1)) (T (k + 2))
      (traceExpectationOnto tr (T (k + 1)) (T (k + 2))) :=
  isTraceExpectation_traceExpectationOnto ⟨_, isTraceExpectation_cexp h.isAlgebraic (k + 1)⟩

/-- **The expectation onto the commutant of `M` exists.** In a Jones tower the map chosen for the
conditional expectation of `T (k + 2)` onto the relative commutant of `T 1` in it is one: that
relative commutant is finite-dimensional. -/
theorem isTraceExpectation_commutant (h : IsJonesTower N M T e tr) (k : ℕ) :
    IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2))
      (traceExpectationOnto tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2))) := by
  have hfin : Module.Finite ℂ (relativeCommutant (T 0) (T (k + 2))) :=
    h.finite_relativeCommutant (k + 2)
  have hle : relativeCommutant (T 1) (T (k + 2)) ≤ relativeCommutant (T 0) (T (k + 2)) :=
    fun x hx => mem_relativeCommutant_of_le (h.level_le_succ 0) le_rfl hx
  have hfin' : Module.Finite ℂ (relativeCommutant (T 1) (T (k + 2))) :=
    Module.Finite.of_injective (StarSubalgebra.inclusion hle).toAlgHom.toLinearMap
      (StarSubalgebra.inclusion_injective hle)
  exact isTraceExpectation_traceExpectationOnto
    (exists_isTraceExpectation_of_finite (fun x hx => mem_of_mem_relativeCommutant hx)
      (h.isAlgebraic.tr_mul_comm (k + 2)) (h.isAlgebraic.tr_star_mul_self_pos (k + 2)))

/-- **The choice does not matter.** For any conditional expectations `E₁` of `T (k + 2)` onto
`T (k + 1)` and `E₂` of `T (k + 2)` onto the relative commutant of `T 1` that preserve the trace,
`ρ x = δ² • E₁ (v * E₂ (x * v))` with `v = v_(k + 1)`: the formula of the source. -/
theorem rotation_eq (h : IsJonesTower N M T e tr) (k : ℕ) (x : T (k + 1)) {E₁ E₂ : B → B}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁)
    (hE₂ : IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) E₂) :
    (rotation h k x : B) = (jonesDelta N M : ℂ) ^ 2 •
      E₁ ((renormalizedProduct h (k + 1) : B) * E₂ ((x : B) * renormalizedProduct h (k + 1))) := by
  have hxv : (x : B) * renormalizedProduct h (k + 1) ∈ T (k + 2) :=
    mul_mem (h.level_le_succ (k + 1) x.2) (renormalizedProduct h (k + 1)).2
  have hv : (renormalizedProduct h (k + 1) : B) * E₂ ((x : B) * renormalizedProduct h (k + 1)) ∈
      T (k + 2) :=
    mul_mem (renormalizedProduct h (k + 1)).2 (mem_of_mem_relativeCommutant (hE₂.apply_mem _ hxv).1)
  change (jonesDelta N M : ℂ) ^ 2 • traceExpectationOnto tr (T (k + 1)) (T (k + 2))
    ((renormalizedProduct h (k + 1) : B) *
      traceExpectationOnto tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2))
        ((x : B) * (renormalizedProduct h (k + 1) : B))) = _
  rw [hE₂.traceExpectationOnto_apply hxv, hE₁.traceExpectationOnto_apply hv]

/-- **Both expectations exist, and they give the rotation.** For every Jones tower and every
level there are conditional expectations `E₁` of `T (k + 2)` onto `T (k + 1)` and `E₂` of
`T (k + 2)` onto the relative commutant of `T 1` in it that preserve the trace, and
`ρ x = δ² • E₁ (v * E₂ (x * v))` with `v = v_(k + 1)` for every `x`: the value `0` that the
definition takes when an expectation is missing does not occur. -/
theorem exists_rotation_eq (h : IsJonesTower N M T e tr) (k : ℕ) :
    ∃ E₁ E₂ : B → B, IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁ ∧
      IsTraceExpectation tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) E₂ ∧
      ∀ x : T (k + 1), (rotation h k x : B) = (jonesDelta N M : ℂ) ^ 2 •
        E₁ ((renormalizedProduct h (k + 1) : B) *
          E₂ ((x : B) * renormalizedProduct h (k + 1))) :=
  ⟨_, _, isTraceExpectation_level h k, isTraceExpectation_commutant h k, fun x =>
    rotation_eq h k x (isTraceExpectation_level h k) (isTraceExpectation_commutant h k)⟩

/-- **The rotation is not the zero map, with or without extremality.** For every Jones tower the
trace of `ρ 1`, for `1` in `M`, is a positive real number: it is `δ² * tr (star w * w)` for the
expectation `w` of `E 1` in the relative commutant of `M` in `M_1`, and `w` is not zero because
its trace is that of `E 1`. -/
theorem tr_rotation_zero_one_pos (h : IsJonesTower N M T e tr) :
    ∃ r : ℝ, 0 < r ∧ tr (rotation h 0 1 : B) = r := by
  have hE₁ := isTraceExpectation_level h 0
  have hE₂ := isTraceExpectation_commutant h 0
  have hvT : (renormalizedProduct h 1 : B) ∈ T 2 := (renormalizedProduct h 1).2
  obtain ⟨hwC, hw⟩ := hE₂.apply_mem _ hvT
  have hwT := mem_of_mem_relativeCommutant hwC
  have hpos := (RenormalizedProjectionSanity.jonesDelta_pos_and_sq_mul_tr_e h).1
  have hv : (renormalizedProduct h 1 : B) = renormalizedProjection h 1 :=
    mul_one (renormalizedProjection h 1 : B)
  have hsv : star (renormalizedProduct h 1 : B) = renormalizedProduct h 1 := by
    rw [hv]
    exact RenormalizedProjectionSanity.star_renormalizedProjection h 0
  have htrv : tr (renormalizedProduct h 1 : B) ≠ 0 := by
    rw [hv, RenormalizedProjectionSanity.tr_renormalizedProjection h 0]
    exact Complex.ofReal_ne_zero.2 (inv_ne_zero hpos.ne')
  have hw0 : traceExpectationOnto tr (relativeCommutant (T 1) (T 2)) (T 2)
      (renormalizedProduct h 1 : B) ≠ 0 := fun h0 => by
    have h1 := hw 1 (one_mem _)
    rw [one_mul, one_mul, h0, map_zero] at h1
    exact htrv h1.symm
  obtain ⟨r, hr, hrw⟩ := hE₂.tr_star_mul_self_pos _ hwT hw0
  have h1 := hw _ (star_mem hwC)
  have h2 := h.isAlgebraic.tr_star (mul_mem (star_mem hwT) hvT)
  rw [star_mul, star_star, hsv, ← h1, hrw, Complex.conj_ofReal] at h2
  have h3 := (hE₁.apply_mem _ (mul_mem hvT hwT)).2 1 (one_mem _)
  rw [one_mul, one_mul, h2] at h3
  refine ⟨jonesDelta N M ^ 2 * r, mul_pos (pow_pos hpos 2) hr, ?_⟩
  rw [rotation_eq h 0 1 hE₁ hE₂, OneMemClass.coe_one, one_mul, map_smul, smul_eq_mul, h3]
  push_cast
  ring

/-- Without an inclusion `S ≤ R` there is no conditional expectation, and the chosen map is the
zero map. -/
theorem traceExpectationOnto_of_not_le {S R : StarSubalgebra ℂ B} (hSR : ¬ S ≤ R) :
    traceExpectationOnto tr S R = 0 :=
  traceExpectationOnto_eq_zero fun ⟨_, hE⟩ => hSR hE.le

/-! ### Linearity -/

/-- **The rotation is additive.** -/
theorem rotation_add (h : IsJonesTower N M T e tr) (k : ℕ) (x y : T (k + 1)) :
    rotation h k (x + y) = rotation h k x + rotation h k y := by
  have hE₁ := isTraceExpectation_level h k
  have hE₂ := isTraceExpectation_commutant h k
  have hv := (renormalizedProduct h (k + 1)).2
  have hxv : (x : B) * renormalizedProduct h (k + 1) ∈ T (k + 2) :=
    mul_mem (h.level_le_succ (k + 1) x.2) hv
  have hyv : (y : B) * renormalizedProduct h (k + 1) ∈ T (k + 2) :=
    mul_mem (h.level_le_succ (k + 1) y.2) hv
  apply Subtype.ext
  rw [rotation_eq h k _ hE₁ hE₂]
  change _ = (rotation h k x : B) + (rotation h k y : B)
  rw [rotation_eq h k x hE₁ hE₂, rotation_eq h k y hE₁ hE₂]
  change (jonesDelta N M : ℂ) ^ 2 • traceExpectationOnto tr (T (k + 1)) (T (k + 2))
    ((renormalizedProduct h (k + 1) : B) *
      traceExpectationOnto tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2))
        (((x : B) + (y : B)) * (renormalizedProduct h (k + 1) : B))) = _
  rw [add_mul, hE₂.apply_add hxv hyv, mul_add,
    hE₁.apply_add (mul_mem hv (mem_of_mem_relativeCommutant (hE₂.apply_mem _ hxv).1))
      (mul_mem hv (mem_of_mem_relativeCommutant (hE₂.apply_mem _ hyv).1)), smul_add]

/-- **The rotation is homogeneous.** -/
theorem rotation_smul (h : IsJonesTower N M T e tr) (k : ℕ) (c : ℂ) (x : T (k + 1)) :
    rotation h k (c • x) = c • rotation h k x := by
  have hE₁ := isTraceExpectation_level h k
  have hE₂ := isTraceExpectation_commutant h k
  have hv := (renormalizedProduct h (k + 1)).2
  have hxv : (x : B) * renormalizedProduct h (k + 1) ∈ T (k + 2) :=
    mul_mem (h.level_le_succ (k + 1) x.2) hv
  apply Subtype.ext
  rw [rotation_eq h k _ hE₁ hE₂]
  change _ = c • (rotation h k x : B)
  rw [rotation_eq h k x hE₁ hE₂]
  change (jonesDelta N M : ℂ) ^ 2 • traceExpectationOnto tr (T (k + 1)) (T (k + 2))
    ((renormalizedProduct h (k + 1) : B) *
      traceExpectationOnto tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2))
        ((c • (x : B)) * (renormalizedProduct h (k + 1) : B))) = _
  rw [smul_mul_assoc, hE₂.apply_smul c hxv, mul_smul_comm,
    hE₁.apply_smul c (mul_mem hv (mem_of_mem_relativeCommutant (hE₂.apply_mem _ hxv).1)),
    smul_comm]

/-! ### The proposition of the source -/

/-- **`ρ (M_k) ⊆ N' ∩ M_k`.** Every value of the rotation lies in the relative commutant of the
level `T 0` in the level `T (k + 1)`. -/
theorem rotation_mem_relativeCommutant (h : IsJonesTower N M T e tr) (k : ℕ) (x : T (k + 1)) :
    (rotation h k x : B) ∈ relativeCommutant (T 0) (T (k + 1)) := by
  rw [rotation_eq h k x (isTraceExpectation_level h k) (isTraceExpectation_commutant h k)]
  exact (relativeCommutant (T 0) (T (k + 1))).smul_mem
    (rotationFormula_mem_relativeCommutant h (isTraceExpectation_level h k)
      (isTraceExpectation_commutant h k) x.2) _

/-- **On `N' ∩ M_k` the rotation is given by a basis.** Let `N ⊆ M` be extremal and let `b` be a
Pimsner–Popa basis of `M` over `N` in the tower: elements of `T 1` with
`∑ i, b i * e 1 * (b i)^* = 1`. Then for `x` in `N' ∩ M_k`
`ρ x = E₁ (v * ∑ i, b i * x * v * (b i)^*)`, where `v = v_(k + 1)` and `E₁` is the conditional
expectation onto `M_k`. -/
theorem rotation_eq_apply_sum (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) {n : ℕ}
    {b : Fin n → B} (hb : ∀ i, b i ∈ T 1) (hbe : ∑ i, b i * e 1 * star (b i) = 1) (k : ℕ)
    (x : T (k + 1)) (hx : (x : B) ∈ relativeCommutant (T 0) (T (k + 1))) {E₁ : B → B}
    (hE₁ : IsTraceExpectation tr (T (k + 1)) (T (k + 2)) E₁) :
    (rotation h k x : B) = E₁ ((renormalizedProduct h (k + 1) : B) *
      ∑ i, b i * x * (renormalizedProduct h (k + 1) : B) * star (b i)) := by
  rw [rotation_eq h k x hE₁ (isTraceExpectation_commutant h k)]
  exact rotationFormula_eq_apply_sum h hext hE₁ (isTraceExpectation_commutant h k)
    (a := b) (b := fun i => star (b i)) ⟨hb, fun i => star_mem (hb i), hbe⟩ hx

/-- **On `N' ∩ M_k` the rotation is the rotation by two strings.** For an extremal inclusion the
rotation agrees on `N' ∩ M_k` with `Tower.rot T e tr (k + 1)`, the map
`x ↦ τ⁻ᵏ⁻² • E (e (k + 1) * ⋯ * e 1 * E' (e (k + 2) * ⋯ * e 2 * shift x))` built from the shift of
the relative commutants by two levels and the conditional expectations onto two levels. -/
theorem rotation_eq_rot (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) (k : ℕ)
    (x : T (k + 1)) (hx : (x : B) ∈ relativeCommutant (T 0) (T (k + 1))) :
    (rotation h k x : B) = rot T e tr (k + 1) x := by
  rw [rotation_eq h k x (isTraceExpectation_level h k) (isTraceExpectation_commutant h k)]
  exact rotationFormula_eq_rot h hext (isTraceExpectation_level h k)
    (isTraceExpectation_commutant h k) hx

/-- **The period.** For an extremal inclusion, `k + 1` applications of the rotation to an element
of `N' ∩ M_k` give the element back. -/
theorem rotation_iterate (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) (k : ℕ)
    (x : T (k + 1)) (hx : (x : B) ∈ relativeCommutant (T 0) (T (k + 1))) :
    (rotation h k)^[k + 1] x = x := by
  have key : ∀ m, (((rotation h k)^[m] x : T (k + 1)) : B) = (rot T e tr (k + 1))^[m] x := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      refine rotation_eq_rot h hext k _ ?_
      rw [ih]
      have hmem : ∀ j, (rot T e tr (k + 1))^[j] x ∈ relativeCommutant (T 0) (T (k + 1)) := by
        intro j
        induction j with
        | zero => exact hx
        | succ j ihj =>
          rw [Function.iterate_succ_apply']
          exact rot_mem h.isAlgebraic ihj
      exact hmem m
  exact Subtype.ext ((key (k + 1)).trans (rot_iterate h.isAlgebraic hx))

/-- **On `N' ∩ M` the rotation is the identity**, for an extremal inclusion. -/
theorem rotation_zero_of_mem (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) (x : T 1)
    (hx : (x : B) ∈ relativeCommutant (T 0) (T 1)) : rotation h 0 x = x :=
  rotation_iterate h hext 0 x hx

/-! ### Values -/

/-- **`ρ 1 = 1` in `M`**, for an extremal inclusion. -/
theorem rotation_zero_one (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) :
    rotation h 0 1 = 1 :=
  Subtype.ext ((rotation_eq h 0 1 (isTraceExpectation_level h 0)
    (isTraceExpectation_commutant h 0)).trans
      (rotationFormula_zero_one h hext (isTraceExpectation_level h 0)
        (isTraceExpectation_commutant h 0)))

/-- **`ρ (e 1) = e 1` in `M_1`**, for an extremal inclusion. -/
theorem rotation_one_e (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) (x : T 2)
    (hx : (x : B) = e 1) : (rotation h 1 x : B) = e 1 := by
  rw [rotation_eq h 1 x (isTraceExpectation_level h 1) (isTraceExpectation_commutant h 1), hx]
  exact rotationFormula_one_e h hext (isTraceExpectation_level h 1)
    (isTraceExpectation_commutant h 1)

/-- **`ρ 1 = E 1 * E 2` in `M_2`**, for an extremal inclusion: `δ²` times `e 1 * e 2`. -/
theorem rotation_two_one (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) :
    (rotation h 2 1 : B) = (jonesDelta N M : ℂ) ^ 2 • (e 1 * e 2) :=
  (rotation_eq h 2 1 (isTraceExpectation_level h 2) (isTraceExpectation_commutant h 2)).trans
    (rotationFormula_two_one h hext (isTraceExpectation_level h 2)
      (isTraceExpectation_commutant h 2))

/-! ### What the rotation is not -/

/-- Unless `N = M`, neither the Markov constant nor `δ²` is `1`. -/
private theorem tau_ne_one (h : IsJonesTower N M T e tr) (hNM : N ≠ M) :
    tr (e 1) ≠ 1 ∧ (jonesDelta N M : ℂ) ^ 2 ≠ 1 := by
  obtain ⟨hpos, h2⟩ := RenormalizedProjectionSanity.jonesDelta_pos_and_sq_mul_tr_e h
  have hd : (jonesDelta N M : ℂ) ^ 2 ≠ 1 := by
    intro h3
    have h4 : jonesDelta N M ^ 2 = 1 := by exact_mod_cast h3
    have h5 : jonesDelta N M = 1 := by nlinarith
    exact hNM ((RenormalizedProjectionSanity.jonesDelta_eq_one_iff h).1 h5)
  refine ⟨fun hτ => hd ?_, hd⟩
  rw [hτ, mul_one] at h2
  exact h2

/-- **The rotation is not unital, and the order of `E 1`, `E 2` matters.** Unless `N = M`, for an
extremal inclusion the value `ρ 1 = E 1 * E 2` in `M_2` is neither `E 2 * E 1` nor `1`. -/
theorem rotation_two_one_ne (h : IsJonesTower N M T e tr) (hext : IsExtremal N M) (hNM : N ≠ M) :
    (rotation h 2 1 : B) ≠ (jonesDelta N M : ℂ) ^ 2 • (e 2 * e 1) ∧ (rotation h 2 1 : B) ≠ 1 := by
  obtain ⟨hτ, -⟩ := tau_ne_one h hNM
  have hA := h.isAlgebraic
  have hd0 : (jonesDelta N M : ℂ) ^ 2 ≠ 0 := fun h0 => by
    have h1 := jonesDelta_sq_mul_tr_e_one h
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  rw [rotation_two_one h hext]
  refine ⟨fun h1 => e_two_mul_e_one_ne hA hτ (smul_right_injective B hd0 h1).symm, fun h1 => ?_⟩
  have h3 : e 1 = 1 := by
    calc e 1 = e 1 * ((jonesDelta N M : ℂ) ^ 2 • (e 1 * e 2)) := by rw [h1, mul_one]
      _ = (jonesDelta N M : ℂ) ^ 2 • (e 1 * e 2) := by
          rw [mul_smul_comm, ← mul_assoc, hA.e_mul_self 0]
      _ = 1 := h1
  exact hτ (by rw [h3, hA.tr_one])

/-- **The commutant of `M`, not of `N`.** Unless `N = M`, for an extremal inclusion the value
`ρ 1 = 1` in `M` is not what the formula gives when the inner conditional expectation is taken
onto the relative commutant of `N` in `M_1`: that would give `δ²`. -/
theorem rotation_zero_one_ne_commutant_zero (h : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    (hNM : N ≠ M) :
    (rotation h 0 1 : B) ≠ (jonesDelta N M : ℂ) ^ 2 • traceExpectationOnto tr (T 1) (T 2)
      ((renormalizedProduct h 1 : B) *
        traceExpectationOnto tr (relativeCommutant (T 0) (T 2)) (T 2)
          (1 * (renormalizedProduct h 1 : B))) := by
  have hfin : Module.Finite ℂ (relativeCommutant (T 0) (T 2)) := h.finite_relativeCommutant 2
  have hE' : IsTraceExpectation tr (relativeCommutant (T 0) (T 2)) (T 2)
      (traceExpectationOnto tr (relativeCommutant (T 0) (T 2)) (T 2)) :=
    isTraceExpectation_traceExpectationOnto
      (exists_isTraceExpectation_of_finite (fun x hx => mem_of_mem_relativeCommutant hx)
        (h.isAlgebraic.tr_mul_comm 2) (h.isAlgebraic.tr_star_mul_self_pos 2))
  have h1 : (jonesDelta N M : ℂ) ^ 2 • traceExpectationOnto tr (T 1) (T 2)
      ((renormalizedProduct h 1 : B) *
        traceExpectationOnto tr (relativeCommutant (T 0) (T 2)) (T 2)
          (1 * (renormalizedProduct h 1 : B))) = (jonesDelta N M : ℂ) ^ 2 • (1 : B) :=
    rotationFormula_commutant_zero h (isTraceExpectation_level h 0) hE'
  rw [h1, rotation_zero_one h hext]
  intro h2
  have h3 : ((jonesDelta N M : ℂ) ^ 2 - 1) • (1 : B) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact h2.symm
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact (tau_ne_one h hNM).2 (sub_eq_zero.1 h4)
  · exact h.isAlgebraic.one_ne_zero h4

/-- **`x * v`, not `v * x`.** Unless `N = M`, for an extremal inclusion the value `ρ (e 1) = e 1`
in `M_1` is not what the formula gives when the inner conditional expectation is applied to
`v * x` in place of `x * v`: that would give `1`. -/
theorem rotation_one_e_ne_swap (h : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    (hNM : N ≠ M) (x : T 2) (hx : (x : B) = e 1) :
    (rotation h 1 x : B) ≠ (jonesDelta N M : ℂ) ^ 2 • traceExpectationOnto tr (T 2) (T 3)
      ((renormalizedProduct h 2 : B) *
        traceExpectationOnto tr (relativeCommutant (T 1) (T 3)) (T 3)
          ((renormalizedProduct h 2 : B) * x)) := by
  have h1 : (jonesDelta N M : ℂ) ^ 2 • traceExpectationOnto tr (T 2) (T 3)
      ((renormalizedProduct h 2 : B) *
        traceExpectationOnto tr (relativeCommutant (T 1) (T 3)) (T 3)
          ((renormalizedProduct h 2 : B) * e 1)) = 1 :=
    rotationFormula_swap h hext (isTraceExpectation_level h 1) (isTraceExpectation_commutant h 1)
  rw [hx, h1, rotation_one_e h hext x hx]
  exact fun he => (tau_ne_one h hNM).1 (by rw [he, h.isAlgebraic.tr_one])

/-! ### Index one -/

/-- **At index one the rotation is the trace.** If `N = M`, the tower is constant, the relative
commutant of `M` in each level is the scalars, and `ρ x = tr x • 1` for every `x`. -/
theorem rotation_of_eq (h : IsJonesTower N M T e tr) (hNM : N = M) (k : ℕ) (x : T (k + 1)) :
    (rotation h k x : B) = tr x • (1 : B) := by
  have hA := h.isAlgebraic
  have h01 : T 0 = T 1 := by
    obtain ⟨ι, hι0, -⟩ := h.exists_equiv
    refine le_antisymm (h.level_le_succ 0) fun y hy => ?_
    have h1 := (hι0 (ι.symm ⟨y, hy⟩)).2 (hNM ▸ (ι.symm ⟨y, hy⟩).2)
    rwa [ι.apply_symm_apply] at h1
  have hconst : ∀ j, T j = T (j + 1) ∧ e (j + 1) = 1 := by
    intro j
    induction j with
    | zero => exact ⟨h01, hA.e_eq_one_of_eq 0 h01⟩
    | succ j ih =>
      have h2 : T (j + 1) = T (j + 2) := by
        rw [← hA.adjoin_eq j, ih.2]
        have hsub := StarAlgebra.subset_adjoin ℂ ((T (j + 1) : Set B) ∪ {1})
        refine le_antisymm (fun y hy => hsub (Or.inl hy)) (StarAlgebra.adjoin_le ?_)
        rintro y (hy | hy)
        · exact hy
        · rw [Set.mem_singleton_iff.1 hy]
          exact one_mem _
      exact ⟨h2, hA.e_eq_one_of_eq (j + 1) h2⟩
  have hlev : ∀ j, T (j + 1) = T 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [← (hconst (j + 1)).1, ih]
  have hdown : ∀ n, down e 1 n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [down_succ_right, ih, mul_one, Nat.add_comm 1 n, (hconst n).2]
  have hδ : (jonesDelta N M : ℂ) = 1 := by
    rw [(RenormalizedProjectionSanity.jonesDelta_eq_one_iff h).2 hNM, Complex.ofReal_one]
  have hv : (renormalizedProduct h (k + 1) : B) = 1 := by
    rw [coe_renormalizedProduct, hdown, hδ, one_pow, one_smul]
  have hE₁ := isTraceExpectation_level h k
  have hE₂ := isTraceExpectation_commutant h k
  have h2 : traceExpectationOnto tr (relativeCommutant (T 1) (T (k + 2))) (T (k + 2)) (x : B) =
      tr x • (1 : B) := by
    refine hE₂.apply_eq_of_forall_tr_mul (h.level_le_succ (k + 1) x.2)
      ((relativeCommutant (T 1) (T (k + 2))).smul_mem (one_mem _) _) fun z hz => ?_
    have hz1 : z ∈ relativeCommutant (T 1) (T 1) := by
      rw [hlev (k + 1)] at hz
      exact hz
    obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_mem_relativeCommutant_one h z hz1
    rw [smul_mul_smul_comm, mul_one, map_smul, hA.tr_one, smul_mul_assoc, one_mul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have h3 : traceExpectationOnto tr (T (k + 1)) (T (k + 2)) (tr x • (1 : B)) = tr x • (1 : B) :=
    hE₁.apply_eq_of_forall_tr_mul ((T (k + 2)).smul_mem (one_mem _) _)
      ((T (k + 1)).smul_mem (one_mem _) _) fun _ _ => rfl
  rw [rotation_eq h k x hE₁ hE₂, hv, mul_one, one_mul, h2, h3, hδ, one_pow, one_smul]

/-! ### An instance -/

/-- An extremal inclusion of index `9` that is not irreducible: a factor of type II₁ inside the
matrices of size three over it. -/
private theorem exists_isExtremal_jonesIndex_eq_nine :
    ∃ N M : VonNeumannAlgebra (PiLp 2 fun _ : Fin 3 => GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)),
      IsExtremal N M ∧ jonesIndex N M = 9 ∧ ¬ IsIrreducible N M := by
  have hR := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  have hH : Nontrivial (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)) := by
    by_contra hH
    rw [not_nontrivial_iff_subsingleton] at hH
    obtain ⟨τ, hτ⟩ := hR.2.2
    have h1 : (1 : GroupVonNeumann.GroupL2 (Equiv.Perm ℕ) →L[ℂ]
        GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)) = 0 := Subsingleton.elim _ _
    have h2 := hτ.map_one
    rw [h1, hτ.map_zero] at h2
    exact zero_ne_one h2
  refine ⟨MatrixAmplification.diagonalAlgebra (Fin 3) _,
    MatrixAmplification.matrixAlgebra (Fin 3) _,
    isExtremal_diagonalAlgebra_matrixAlgebra (Fin 3) hR, ?_,
    not_isIrreducible_diagonalAlgebra_matrixAlgebra (Fin 3) _⟩
  rw [MatrixAmplification.jonesIndex_diagonalAlgebra_matrixAlgebra (Fin 3) hR.2.2,
    Fintype.card_fin]
  norm_num

/-- **At index `9`.** There is an extremal inclusion of index `9` with a Jones tower in which
`ρ 1 = 1` in `M`, the rotation fixes an element of `N' ∩ M` that is not a scalar, `ρ (e 1) = e 1`
in `M_1`, and `ρ 1 = 9 • (e 1 * e 2)` in `M_2`. -/
theorem exists_rotation_index_nine :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (h : IsJonesTower N M T e tr),
      IsExtremal N M ∧ jonesIndex N M = 9 ∧ rotation h 0 1 = 1 ∧
        (∃ x : T 1, (x : B) ∈ relativeCommutant (T 0) (T 1) ∧ (∀ c : ℂ, (x : B) ≠ c • (1 : B)) ∧
          rotation h 0 x = x) ∧
        (∀ x : T 2, (x : B) = e 1 → (rotation h 1 x : B) = e 1) ∧
        (rotation h 2 1 : B) = (9 : ℂ) • (e 1 * e 2) := by
  obtain ⟨N, M, hext, hidx, hirr⟩ := exists_isExtremal_jonesIndex_eq_nine
  obtain ⟨B, j1, j2, j3, j4, T, e, tr, h⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hext.1 hext.2.1 hext.2.2.1 hext.2.2.2.1
  refine ⟨_, inferInstance, inferInstance, inferInstance, N, M, B, j1, j2, j3, j4, T, e, tr, h,
    hext, hidx, rotation_zero_one h hext, ?_, fun x hx => rotation_one_e h hext x hx, ?_⟩
  · -- an element of `N' ∩ M` that is not a scalar, carried into the tower
    have hirr' : ∃ x ∈ M, x ∈ N.commutant ∧ ∀ c : ℂ, x ≠ c • 1 := by
      by_contra hcon
      refine hirr ⟨h.le, fun x hxM hxN => ?_⟩
      by_contra hx
      exact hcon ⟨x, hxM, hxN, fun c hc => hx ⟨c, hc⟩⟩
    obtain ⟨x, hxM, hxN, hxc⟩ := hirr'
    obtain ⟨ι, hι0, -⟩ := h.exists_equiv
    have hy : ((ι ⟨x, hxM⟩ : T 1) : B) ∈ relativeCommutant (T 0) (T 1) := by
      refine mem_relativeCommutant_iff.2 ⟨(ι ⟨x, hxM⟩).2, fun s hs => ?_⟩
      have hs1 : s ∈ T 1 := h.level_le_succ 0 hs
      have hn : (ι.symm ⟨s, hs1⟩).1 ∈ N := by
        refine (hι0 _).1 ?_
        rw [ι.apply_symm_apply]
        exact hs
      have h1 : ι.symm ⟨s, hs1⟩ * ⟨x, hxM⟩ = ⟨x, hxM⟩ * ι.symm ⟨s, hs1⟩ :=
        Subtype.ext ((VonNeumannAlgebra.mem_commutant_iff.1 hxN) _ hn)
      have h2 := congrArg (fun z : T 1 => (z : B)) (congrArg ι h1)
      simp only [map_mul, ι.apply_symm_apply] at h2
      exact h2
    refine ⟨ι ⟨x, hxM⟩, hy, fun c hc => hxc c ?_, rotation_zero_of_mem h hext _ hy⟩
    have h3 : ι ⟨x, hxM⟩ = ι (c • 1) := by
      apply Subtype.ext
      rw [hc, map_smul, map_one]
      rfl
    exact congrArg Subtype.val (ι.injective h3)
  · rw [rotation_two_one h hext, jonesDelta_of_jonesIndex_eq_nine hidx]
    norm_num

end RotationSanity

end Subfactor
