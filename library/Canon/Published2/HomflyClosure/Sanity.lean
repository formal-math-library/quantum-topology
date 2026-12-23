import Canon.Homfly.SkeinHecke
import Canon.Homfly.SkeinTower
import Canon.Published2.HomflyClosure

/-!
# Tests for the values of closed braids in the framed HOMFLY skein

The value of the circle, the map to the Hecke algebra, which is the standard isomorphism, and the
properties of the value of a closed braid: the trace property, the factors for a further circle and
for a kink of either sign, and the value of the Hopf link.
-/

namespace Published2.HomflyClosure.Sanity

variable {K : Type*} [Field K]

/-- The factor of the circle satisfies the skein relation of the two kinks. -/
theorem circleValue_mul (v s : Kˣ) (hs : (s : K) - (s : K)⁻¹ ≠ 0) :
    circleValue v s * ((s : K) - (s : K)⁻¹) = (v : K)⁻¹ - v :=
  div_mul_cancel₀ _ hs

/-- For `v = s⁻¹` the circle has the value `1`. -/
theorem circleValue_inv_self (s : Kˣ) (hs : (s : K) - (s : K)⁻¹ ≠ 0) : circleValue s⁻¹ s = 1 := by
  rw [circleValue, Units.val_inv_eq_inv_val, inv_inv, div_self hs]

/-- For `v = s⁻²`, the parameters of the Jones polynomial, the circle has the value `s + s⁻¹`. -/
theorem circleValue_inv_sq (s : Kˣ) (hs : (s : K) - (s : K)⁻¹ ≠ 0) :
    circleValue (s⁻¹ ^ 2) s = (s : K) + (s : K)⁻¹ := by
  rw [circleValue, div_eq_iff hs, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow,
    inv_inv, ← inv_pow, sq_sub_sq]

/-- The homomorphism sends the class of `σ i` to `x s⁻¹ T i`. -/
theorem toHecke_σ (x s : Kˣ) {n : ℕ} (i : Fin (n - 1)) :
    toHecke x s n (Homfly.SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) =
      ((x : K) * (s : K)⁻¹) • HeckeAlgebraB.T _ _ i := by
  rw [toHecke, Homfly.SkeinAlgebra.lift_ofBraid, MonoidHom.comp_apply, HeckeA.crossingHom,
    Braid.BraidGroup.lift_σ, ← Units.val_inv_eq_inv_val]
  rfl

/-- The homomorphism to the Hecke algebra is the standard isomorphism. -/
theorem exists_isStandardIso (x s : Kˣ) (n : ℕ) :
    ∃ φ, Homfly.IsStandardIso (k := n) (x : K)⁻¹ (s : K) φ ∧ ∀ u, φ u = toHecke x s n u := by
  have hx := x.ne_zero
  have hs := s.ne_zero
  have ha : ((s : K) ^ 2 - 1) * (x : K)⁻¹ = (x : K)⁻¹ * s * ((s : K) - (s : K)⁻¹) := by
    field_simp
  have hb : (s : K) ^ 2 * ((x : K)⁻¹ * (x : K)⁻¹) = (x : K)⁻¹ * s * ((x : K)⁻¹ * s) := by ring
  have hc : (x : K)⁻¹ * s ≠ 0 := mul_ne_zero (inv_ne_zero hx) hs
  have h (i : Fin (n - 1)) := Homfly.SkeinAlgebra.heckeEquiv_symm_ofBraid_σ (x : K)⁻¹
    ((s : K) - (s : K)⁻¹) (inv_ne_zero hx) _ hc _ _ ha hb i
  let φ := (Homfly.SkeinAlgebra.heckeEquiv _ _ (inv_ne_zero hx) _ hc _ _ ha hb n).symm
  refine ⟨φ, ⟨rfl, rfl, fun i => (h i).trans (by rw [mul_inv])⟩, fun u => ?_⟩
  have e : φ.toAlgHom = toHecke x s n := Homfly.SkeinAlgebra.algHom_ext _ _ fun i => by
    rw [toHecke_σ]
    exact (h i).trans (by rw [mul_inv, inv_inv])
  exact DFunLike.congr_fun e u

private theorem isOcneanuTrace (v s : Kˣ) :
    HeckeAlgebraB.IsOcneanuTrace ((s : K) ^ 2 - 1) ((s : K) ^ 2)
      (s * (v : K)⁻¹ / circleValue v s)
      (HeckeAlgebraB.ocneanuTrace _ _ (s * (v : K)⁻¹ / circleValue v s)) :=
  Classical.choose_spec (HeckeAlgebraB.exists_isOcneanuTrace _ _ _)

private theorem closureValue_apply (x v s : Kˣ) (n : ℕ)
    (u : Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) :
    closureValue x v s n u = circleValue v s ^ n *
      HeckeAlgebraB.ocneanuTrace _ _ (s * (v : K)⁻¹ / circleValue v s) n (toHecke x s n u) :=
  rfl

/-- The trivial braid on `n` strands closes to `n` circles. -/
theorem closureValue_one (x v s : Kˣ) (n : ℕ) : closureValue x v s n 1 = circleValue v s ^ n := by
  rw [closureValue_apply, map_one, (isOcneanuTrace v s).map_one, mul_one]

/-- Conjugate braids have closures with the same value. -/
theorem closureValue_mul_comm (x v s : Kˣ) (n : ℕ)
    (u w : Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) :
    closureValue x v s n (u * w) = closureValue x v s n (w * u) := by
  rw [closureValue_apply, closureValue_apply, map_mul (toHecke x s n), map_mul (toHecke x s n),
    (isOcneanuTrace v s).map_mul_comm]

private theorem toHecke_incl (x s : Kˣ) (n : ℕ)
    (u : Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) :
    toHecke x s (n + 1) (Homfly.SkeinAlgebra.incl _ _ n.le_succ u) =
      HeckeAlgebraB.incl _ _ n.le_succ (toHecke x s n u) := by
  have e : (toHecke x s (n + 1)).comp (Homfly.SkeinAlgebra.incl _ _ n.le_succ) =
      (HeckeAlgebraB.incl _ _ n.le_succ).comp (toHecke x s n) :=
    Homfly.SkeinAlgebra.algHom_ext _ _ fun i => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, toHecke_σ, map_smul, HeckeAlgebraB.incl_T,
        Homfly.SkeinAlgebra.incl, Homfly.SkeinAlgebra.lift_ofBraid, MonoidHom.comp_apply,
        Braid.BraidGroup.lift_σ, toHecke_σ]
  exact DFunLike.congr_fun e u

/-- A further strand without crossings multiplies the value by `δ`. -/
theorem closureValue_incl (x v s : Kˣ) (n : ℕ)
    (u : Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) :
    closureValue x v s (n + 1) (Homfly.SkeinAlgebra.incl _ _ n.le_succ u) =
      circleValue v s * closureValue x v s n u := by
  rw [closureValue_apply, closureValue_apply, toHecke_incl, (isOcneanuTrace v s).map_incl,
    pow_succ', mul_assoc]

/-- A positive kink multiplies the value by `x v⁻¹`. -/
theorem closureValue_kink (x v s : Kˣ) (n : ℕ)
    (u : Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) (n + 1)) :
    closureValue x v s (n + 2) (Homfly.SkeinAlgebra.incl _ _ (n + 1).le_succ u *
        Homfly.SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := n + 2) (Fin.last n))) =
      x * (v : K)⁻¹ * closureValue x v s (n + 1) u := by
  have hs := s.ne_zero
  rw [closureValue_apply, closureValue_apply, map_mul (toHecke x s (n + 2)), toHecke_σ,
    toHecke_incl, mul_smul_comm, map_smul, (isOcneanuTrace v s).markov_right, smul_eq_mul]
  by_cases hd : circleValue v s = 0
  · rw [hd, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _), zero_mul, zero_mul,
      mul_zero]
  · field_simp
    ring

/-- A negative kink multiplies the value by `x⁻¹ v`. -/
theorem closureValue_kink_inv (x v s : Kˣ) (hs : (s : K) - (s : K)⁻¹ ≠ 0) (n : ℕ)
    (u : Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) (n + 1)) :
    closureValue x v s (n + 2) (Homfly.SkeinAlgebra.incl _ _ (n + 1).le_succ u *
        Homfly.SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹) =
      (x : K)⁻¹ * v * closureValue x v s (n + 1) u := by
  have h := congrArg (fun w => closureValue x v s (n + 2)
    (Homfly.SkeinAlgebra.incl _ _ (n + 1).le_succ u * w))
    (Homfly.SkeinAlgebra.ofBraid_skein (x : K)⁻¹ ((s : K) - (s : K)⁻¹) (k := n + 2) (Fin.last n))
  simp only [mul_sub, mul_smul_comm, map_sub, map_smul, mul_one, closureValue_kink,
    closureValue_incl, smul_eq_mul, inv_inv, mul_assoc, inv_mul_cancel_left₀ x.ne_zero] at h
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ x.ne_zero]
  linear_combination -h - closureValue x v s (n + 1) u * circleValue_mul v s hs

/-- The value of the Hopf link with two positive crossings. -/
theorem closureValue_hopf (x v s : Kˣ) :
    closureValue x v s 2 (Homfly.SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ 0 ^ 2)) =
      x ^ 2 * circleValue v s * (circleValue v s + ((s : K) - (s : K)⁻¹) * (v : K)⁻¹) := by
  have h := closureValue_kink x v s 0 1
  rw [map_one, one_mul, closureValue_one, pow_one] at h
  rw [map_pow, sq, Homfly.SkeinAlgebra.ofBraid_σ_mul_self _ _ (inv_ne_zero x.ne_zero), map_add,
    map_smul, map_smul, closureValue_one, inv_inv, smul_eq_mul, smul_eq_mul]
  refine (congrArg (fun y => _ * y + _) h).trans ?_
  ring

end Published2.HomflyClosure.Sanity
