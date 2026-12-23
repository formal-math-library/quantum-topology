import Canon.RingTheory.NoncommutativeTorus.Basic.Sanity

namespace RotationAlgebra.FurtherChecks

open scoped lp
open RotationAlgebra RotationAlgebra.Sanity

section QuantumTorus

variable {k : Type*} [CommRing k] (t : kˣ)

/-- In `C_t[l^{±1}, m^{±1}]`, `m l = (t²)⁻¹ l m`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem m_mul_l :
    ((QuantumTorus.m t : (QuantumTorus k t)ˣ) : QuantumTorus k t) * QuantumTorus.l t =
      (((QuantumTorus.commScalar t)⁻¹ : kˣ) : k) •
        ((QuantumTorus.l t : QuantumTorus k t) * QuantumTorus.m t) := by
  rw [QuantumTorus.Sanity.l_mul_m, smul_smul, QuantumTorus.commScalar,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul (t ^ 2)⁻¹, inv_mul_cancel, Units.val_one,
    one_smul]

/-- In `C_t[l^{±1}, m^{±1}]`, `m l^p = (t²)^{-p} l^p m` for every integer `p`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem m_mul_l_zpow (p : ℤ) :
    ((QuantumTorus.m t : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
        ((QuantumTorus.l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
      ((QuantumTorus.commScalar t ^ (-p) : kˣ) : k) •
        (((QuantumTorus.l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
          QuantumTorus.m t) := by
  have hlm : ((QuantumTorus.l t : (QuantumTorus k t)ˣ) : QuantumTorus k t) * QuantumTorus.m t =
      ((QuantumTorus.commScalar t : kˣ) : k) •
        ((QuantumTorus.m t : QuantumTorus k t) * QuantumTorus.l t) := by
    rw [QuantumTorus.Sanity.l_mul_m, QuantumTorus.commScalar, Units.val_pow_eq_pow_val]
  have hml' : ((QuantumTorus.m t : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
      (((QuantumTorus.l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
        ((QuantumTorus.commScalar t : kˣ) : k) •
          ((((QuantumTorus.l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
            QuantumTorus.m t) := by
    calc ((QuantumTorus.m t : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
          (((QuantumTorus.l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t)
        = (((QuantumTorus.l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
            ((QuantumTorus.l t : QuantumTorus k t) * QuantumTorus.m t) *
              (((QuantumTorus.l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) := by
          rw [Units.inv_mul_cancel_left]
      _ = _ := by
          rw [hlm, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_assoc,
            Units.mul_inv_cancel_right]
  induction p using Int.induction_on with
  | zero => rw [zpow_zero, neg_zero, zpow_zero, Units.val_one, Units.val_one, one_smul, mul_one,
      one_mul]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ← mul_assoc, ih, Algebra.smul_mul_assoc, mul_assoc,
      m_mul_l, Algebra.mul_smul_comm, smul_smul, ← Units.val_mul, ← mul_assoc, ← zpow_neg_one,
      ← zpow_add]
    congr 3
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ← mul_assoc, ih, Algebra.smul_mul_assoc, mul_assoc,
      hml', Algebra.mul_smul_comm, smul_smul, ← Units.val_mul, ← mul_assoc]
    congr 2
    · rw [← zpow_add_one]
      congr 1
      ring

/-- In `C_t[l^{±1}, m^{±1}]`, `m⁻¹ l^p = (t²)^p l^p m⁻¹` for every integer `p`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem m_inv_mul_l_zpow (p : ℤ) :
    (((QuantumTorus.m t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
        ((QuantumTorus.l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
      ((QuantumTorus.commScalar t ^ p : kˣ) : k) •
        (((QuantumTorus.l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
          (((QuantumTorus.m t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t)) := by
  have h1 : ((QuantumTorus.l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
      (QuantumTorus.m t : QuantumTorus k t) =
        ((QuantumTorus.commScalar t ^ p : kˣ) : k) •
          ((QuantumTorus.m t : QuantumTorus k t) *
            ((QuantumTorus.l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t)) := by
    rw [m_mul_l_zpow, smul_smul, ← Units.val_mul (QuantumTorus.commScalar t ^ p), ← zpow_add,
      add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  calc (((QuantumTorus.m t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
        ((QuantumTorus.l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t)
      = (((QuantumTorus.m t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
          (((QuantumTorus.l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t) *
            QuantumTorus.m t) *
              (((QuantumTorus.m t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) := by
        rw [mul_assoc, Units.mul_inv_cancel_right]
    _ = _ := by
        rw [h1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Units.inv_mul_cancel_left]

/-- Left multiplication by `a` keeps the span of the monomials `l^p m^q` once it sends each
monomial into it.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem mul_mem_span_of_forall (a : QuantumTorus k t)
    (h : ∀ pq : ℤ × ℤ, a * ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 :
      (QuantumTorus k t)ˣ) : QuantumTorus k t) ∈ Submodule.span k (Set.range fun pq : ℤ × ℤ =>
        ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 : (QuantumTorus k t)ˣ) :
          QuantumTorus k t)))
    (v : QuantumTorus k t) (hv : v ∈ Submodule.span k (Set.range fun pq : ℤ × ℤ =>
        ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 : (QuantumTorus k t)ˣ) :
          QuantumTorus k t))) :
    a * v ∈ Submodule.span k (Set.range fun pq : ℤ × ℤ =>
        ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 : (QuantumTorus k t)ˣ) :
          QuantumTorus k t)) := by
  have hle : Submodule.span k (Set.range fun pq : ℤ × ℤ =>
      ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 : (QuantumTorus k t)ˣ) :
        QuantumTorus k t)) ≤
      (Submodule.span k (Set.range fun pq : ℤ × ℤ =>
        ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 : (QuantumTorus k t)ˣ) :
          QuantumTorus k t))).comap (LinearMap.mulLeft k a) := by
    rw [Submodule.span_le]
    rintro _ ⟨pq, rfl⟩
    exact h pq
  exact hle hv

/-- The monomials `l^p m^q` span `C_t[l^{±1}, m^{±1}]` over `k`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem mem_span_l_zpow_mul_m_zpow (x : QuantumTorus k t) :
    x ∈ Submodule.span k (Set.range fun pq : ℤ × ℤ =>
      ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 : (QuantumTorus k t)ˣ) :
        QuantumTorus k t)) := by
  set V := Submodule.span k (Set.range fun pq : ℤ × ℤ =>
      ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 : (QuantumTorus k t)ˣ) :
        QuantumTorus k t)) with hV
  have mem : ∀ pq : ℤ × ℤ, ((QuantumTorus.l t ^ pq.1 * QuantumTorus.m t ^ pq.2 :
      (QuantumTorus k t)ˣ) : QuantumTorus k t) ∈ V :=
    fun pq => Submodule.subset_span ⟨pq, rfl⟩
  let S : Subalgebra k (QuantumTorus k t) :=
    { carrier := {a | ∀ v ∈ V, a * v ∈ V}
      mul_mem' := fun {a b} ha hb v hv => by
        rw [mul_assoc]
        exact ha _ (hb v hv)
      add_mem' := fun {a b} ha hb v hv => by
        rw [add_mul]
        exact V.add_mem (ha v hv) (hb v hv)
      algebraMap_mem' := fun r v hv => by
        rw [← Algebra.smul_def]
        exact V.smul_mem r hv }
  have hS : ∀ a : QuantumTorus k t, a ∈ S ↔ ∀ v ∈ V, a * v ∈ V := fun _ => Iff.rfl
  have hl : (QuantumTorus.l t : QuantumTorus k t) ∈ S := by
    rw [hS]
    refine mul_mem_span_of_forall t _ (fun pq => ?_)
    rw [← Units.val_mul, ← mul_assoc, ← zpow_one_add]
    exact mem (1 + pq.1, pq.2)
  have hl' : (((QuantumTorus.l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) ∈ S := by
    rw [hS]
    refine mul_mem_span_of_forall t _ (fun pq => ?_)
    rw [← Units.val_mul, ← mul_assoc, ← zpow_neg_one, ← zpow_add]
    exact mem (-1 + pq.1, pq.2)
  have hm : (QuantumTorus.m t : QuantumTorus k t) ∈ S := by
    rw [hS]
    refine mul_mem_span_of_forall t _ (fun pq => ?_)
    rw [Units.val_mul, ← mul_assoc, m_mul_l_zpow, Algebra.smul_mul_assoc, mul_assoc,
      ← Units.val_mul, ← Units.val_mul, ← zpow_one_add]
    exact V.smul_mem _ (mem (pq.1, 1 + pq.2))
  have hm' : (((QuantumTorus.m t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) ∈ S := by
    rw [hS]
    refine mul_mem_span_of_forall t _ (fun pq => ?_)
    rw [Units.val_mul, ← mul_assoc, m_inv_mul_l_zpow, Algebra.smul_mul_assoc, mul_assoc,
      ← Units.val_mul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    exact V.smul_mem _ (mem (pq.1, -1 + pq.2))
  have hx := QuantumTorus.Sanity.mem_of_gens t S hl hl' hm hm' x
  have h1 : (1 : QuantumTorus k t) ∈ V := by
    have := mem (0, 0)
    rwa [zpow_zero, zpow_zero, mul_one, Units.val_one] at this
  simpa only [mul_one] using hx 1 h1

end QuantumTorus

/-- Rieffel's product law in `A_θ`, `t = e^{πiθ}`: `e_{p,q} e_{r,s} = t^{ps-qr} e_{p+r,q+s}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_mul (θ : ℝ) (p q r s : ℤ) :
    regularUnitary θ p q * regularUnitary θ r s =
      ((Circle.exp (Real.pi * θ) ^ (p * s - q * r) : Circle) : ℂ) •
        regularUnitary θ (p + r) (q + s) := by
  rw [regularUnitary, regularUnitary, regularUnitary, phaseShift_mul, smul_phaseShift]
  congr 1
  funext x
  rw [← zpow_add, ← zpow_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- `e_{0,0}` is the identity operator.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_zero_zero (θ : ℝ) : regularUnitary θ 0 0 = 1 := by
  ext f x
  simp [regularUnitary, phaseShift_apply, Prod.mk_zero_zero, sub_zero]

/-- `e_{p,0} e_{1,0} = e_{p+1,0}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_mul_10 (θ : ℝ) (n : ℤ) :
    regularUnitary θ n 0 * regularUnitary θ 1 0 = regularUnitary θ (n + 1) 0 := by
  rw [regularUnitary_mul, mul_zero, zero_mul, sub_self, zpow_zero, Circle.coe_one, one_smul, add_zero]

/-- `e_{p,0} e_{-1,0} = e_{p-1,0}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_mul_neg10 (θ : ℝ) (n : ℤ) :
    regularUnitary θ n 0 * regularUnitary θ (-1) 0 = regularUnitary θ (n - 1) 0 := by
  rw [regularUnitary_mul, mul_zero, zero_mul, sub_self, zpow_zero, Circle.coe_one, one_smul, add_zero,
    ← sub_eq_add_neg]

/-- `e_{0,q} e_{0,1} = e_{0,q+1}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_mul_01 (θ : ℝ) (n : ℤ) :
    regularUnitary θ 0 n * regularUnitary θ 0 1 = regularUnitary θ 0 (n + 1) := by
  rw [regularUnitary_mul, zero_mul, mul_zero, sub_self, zpow_zero, Circle.coe_one, one_smul, add_zero]

/-- `e_{0,q} e_{0,-1} = e_{0,q-1}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_mul_0neg1 (θ : ℝ) (n : ℤ) :
    regularUnitary θ 0 n * regularUnitary θ 0 (-1) = regularUnitary θ 0 (n - 1) := by
  rw [regularUnitary_mul, zero_mul, mul_zero, sub_self, zpow_zero, Circle.coe_one, one_smul, add_zero,
    ← sub_eq_add_neg]

/-- `e_{p,0} e_{0,q} = t^{pq} e_{p,q}`, `t = e^{πiθ}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_p0_mul_0q (θ : ℝ) (p q : ℤ) :
    regularUnitary θ p 0 * regularUnitary θ 0 q =
      ((Circle.exp (Real.pi * θ) ^ (p * q) : Circle) : ℂ) • regularUnitary θ p q := by
  rw [regularUnitary_mul, mul_zero, sub_zero, add_zero, zero_add]

/-- `e_{-p,-q}` is a right inverse of `e_{p,q}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_mul_neg (θ : ℝ) (p q : ℤ) : regularUnitary θ p q * regularUnitary θ (-p) (-q) = 1 := by
  rw [regularUnitary_mul, show p * -q - q * -p = 0 by ring, add_neg_cancel, add_neg_cancel,
    regularUnitary_zero_zero, zpow_zero, Circle.coe_one, one_smul]

/-- The commutation relation of `A_θ`: `e_{1,0} e_{0,1} = e^{2πiθ} e_{0,1} e_{1,0}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
See more: Frohman–Gelca, Skein modules and the noncommutative torus, §3, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_10_mul_01_eq_exp_smul (θ : ℝ) :
    regularUnitary θ 1 0 * regularUnitary θ 0 1 =
      Complex.exp (2 * Real.pi * θ * Complex.I) • (regularUnitary θ 0 1 * regularUnitary θ 1 0) := by
  rw [regularUnitary_10_mul_01, regularUnitary_01_mul_10, smul_smul]
  congr 1
  rw [Circle.coe_inv, Circle.coe_exp,
    show (2 * Real.pi * θ * Complex.I : ℂ) =
      ((Real.pi * θ : ℝ) : ℂ) * Complex.I + ((Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_add]
  field_simp [Complex.exp_ne_zero]

/-- `e_{p,q}` as a unit of `A_θ`, with inverse `e_{-p,-q}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
noncomputable def rieffelUnit (θ : ℝ) (p q : ℤ) : (regularRotationAlgebra θ)ˣ where
  val := ⟨regularUnitary θ p q, regularUnitary_mem_regularRotationAlgebra θ p q⟩
  inv := ⟨regularUnitary θ (-p) (-q), regularUnitary_mem_regularRotationAlgebra θ (-p) (-q)⟩
  val_inv := Subtype.ext (regularUnitary_mul_neg θ p q)
  inv_val := Subtype.ext (by
    have h := regularUnitary_mul_neg θ (-p) (-q)
    rw [neg_neg, neg_neg] at h
    exact h)

/-- `e_{1,0}^p = e_{p,0}` among the units of `A_θ`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem rieffelUnit_10_zpow (θ : ℝ) (p : ℤ) : rieffelUnit θ 1 0 ^ p = rieffelUnit θ p 0 := by
  induction p using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact Units.ext (Subtype.ext (regularUnitary_zero_zero θ).symm)
  | succ n ih =>
    rw [zpow_add_one, ih]
    exact Units.ext (Subtype.ext (regularUnitary_mul_10 θ n))
  | pred n ih =>
    rw [zpow_sub_one, ih]
    refine Units.ext (Subtype.ext ?_)
    change regularUnitary θ (-n) 0 * regularUnitary θ (-1) (-0) = regularUnitary θ (-n - 1) 0
    rw [neg_zero, regularUnitary_mul_neg10]

/-- `e_{0,1}^q = e_{0,q}` among the units of `A_θ`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered
(due to Rieffel).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem rieffelUnit_01_zpow (θ : ℝ) (q : ℤ) : rieffelUnit θ 0 1 ^ q = rieffelUnit θ 0 q := by
  induction q using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact Units.ext (Subtype.ext (regularUnitary_zero_zero θ).symm)
  | succ n ih =>
    rw [zpow_add_one, ih]
    exact Units.ext (Subtype.ext (regularUnitary_mul_01 θ n))
  | pred n ih =>
    rw [zpow_sub_one, ih]
    refine Units.ext (Subtype.ext ?_)
    change regularUnitary θ 0 (-n) * regularUnitary θ (-0) (-1) = regularUnitary θ 0 (-n - 1)
    rw [neg_zero, regularUnitary_mul_0neg1]

/-- The relation `uv = t² vu` for `u = e_{1,0}`, `v = e_{0,1}` in `A_θ`, `t = e^{πiθ}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem rieffelUnit_rel (θ : ℝ) :
    ((rieffelUnit θ 1 0 * rieffelUnit θ 0 1 : (regularRotationAlgebra θ)ˣ) : regularRotationAlgebra θ) =
      (QuantumTorus.commScalar
          (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) : ℂ) •
        ((rieffelUnit θ 0 1 * rieffelUnit θ 1 0 : (regularRotationAlgebra θ)ˣ) : regularRotationAlgebra θ) := by
  apply Subtype.ext
  have h2 : Complex.exp (2 * Real.pi * θ * Complex.I) =
      Complex.exp (Real.pi * θ * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  simpa [rieffelUnit, QuantumTorus.commScalar, h2] using regularUnitary_10_mul_01_eq_exp_smul θ

/-- The algebra map `C_t[l^{±1}, m^{±1}] → A_θ`, `t = e^{πiθ}`, with `l ↦ e_{1,0}`, `m ↦ e_{0,1}`,
built by `QuantumTorus.lift`; it is injective (`injective_toRotationAlgebra`) and its range is
dense (`denseRange_toRotationAlgebra`).
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
See more: Frohman–Gelca, Skein modules and the noncommutative torus, §3, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
noncomputable def toRotationAlgebra (θ : ℝ) :
    QuantumTorus ℂ (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _))
      →ₐ[ℂ] regularRotationAlgebra θ :=
  QuantumTorus.lift _ (rieffelUnit θ 1 0) (rieffelUnit θ 0 1) (rieffelUnit_rel θ)

/-- `toRotationAlgebra θ` sends `l` to `e_{1,0}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem toRotationAlgebra_l (θ : ℝ) :
    ((toRotationAlgebra θ (QuantumTorus.l
        (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) :
          QuantumTorus ℂ _) : regularRotationAlgebra θ) :
      ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = regularUnitary θ 1 0 := by
  rw [toRotationAlgebra, QuantumTorus.Sanity.lift_l]
  rfl

/-- `toRotationAlgebra θ` sends `m` to `e_{0,1}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem toRotationAlgebra_m (θ : ℝ) :
    ((toRotationAlgebra θ (QuantumTorus.m
        (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) :
          QuantumTorus ℂ _) : regularRotationAlgebra θ) :
      ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = regularUnitary θ 0 1 := by
  rw [toRotationAlgebra, QuantumTorus.Sanity.lift_m]
  rfl

/-- `toRotationAlgebra θ` sends the monomial `l^p m^q` to `e_{p,0} e_{0,q}`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem toRotationAlgebra_l_zpow_mul_m_zpow (θ : ℝ) (p q : ℤ) :
    ((toRotationAlgebra θ ((QuantumTorus.l
        (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) ^ p *
        QuantumTorus.m
        (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) ^ q :
          (QuantumTorus ℂ _)ˣ) : QuantumTorus ℂ _) : regularRotationAlgebra θ) :
      ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = regularUnitary θ p 0 * regularUnitary θ 0 q := by
  have hl : Units.map (toRotationAlgebra θ).toRingHom.toMonoidHom (QuantumTorus.l
      (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _))) =
        rieffelUnit θ 1 0 :=
    Units.ext (Subtype.ext (toRotationAlgebra_l θ))
  have hm : Units.map (toRotationAlgebra θ).toRingHom.toMonoidHom (QuantumTorus.m
      (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _))) =
        rieffelUnit θ 0 1 :=
    Units.ext (Subtype.ext (toRotationAlgebra_m θ))
  change ((Units.map (toRotationAlgebra θ).toRingHom.toMonoidHom
    (QuantumTorus.l
        (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) ^ p *
      QuantumTorus.m
        (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) ^ q) :
          regularRotationAlgebra θ) : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = _
  rw [map_mul, map_zpow, map_zpow, hl, hm, rieffelUnit_10_zpow, rieffelUnit_01_zpow]
  rfl

/-- Every `e_{p,q}` lies in the image of `toRotationAlgebra θ` (as operators on `ℓ²(ℤ²)`).
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_mem_range (θ : ℝ) (p q : ℤ) :
    regularUnitary θ p q ∈
      ((regularRotationAlgebra θ).subtype.toAlgHom.comp (toRotationAlgebra θ)).range := by
  refine ⟨((Circle.exp (Real.pi * θ) ^ (-(p * q)) : Circle) : ℂ) •
    ((QuantumTorus.l
        (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) ^ p *
      QuantumTorus.m
        (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) ^ q :
          (QuantumTorus ℂ _)ˣ) : QuantumTorus ℂ _), ?_⟩
  change ((toRotationAlgebra θ (_ • _) : regularRotationAlgebra θ) :
    ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = _
  rw [map_smul]
  change _ • ((toRotationAlgebra θ _ : regularRotationAlgebra θ) : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = _
  rw [toRotationAlgebra_l_zpow_mul_m_zpow, regularUnitary_p0_mul_0q, smul_smul, ← Circle.coe_mul,
    ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one, one_smul]

/-- The range of `toRotationAlgebra θ : C_t[l^{±1}, m^{±1}] → A_θ` is dense in `A_θ`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
See more: Frohman–Gelca, Skein modules and the noncommutative torus, §3, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem denseRange_toRotationAlgebra (θ : ℝ) : DenseRange (toRotationAlgebra θ) := by
  rw [DenseRange, Topology.IsInducing.subtypeVal.dense_iff]
  intro x
  have hle : (StarAlgebra.adjoin ℂ
      (Set.range fun pq : ℤ × ℤ => regularUnitary θ pq.1 pq.2) : Set (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)))
        ⊆ Subtype.val '' Set.range (toRotationAlgebra θ) := by
    intro y hy
    have hy' : y ∈ (StarAlgebra.adjoin ℂ
        (Set.range fun pq : ℤ × ℤ => regularUnitary θ pq.1 pq.2)).toSubalgebra := hy
    rw [StarAlgebra.adjoin_toSubalgebra] at hy'
    have hsub : Algebra.adjoin ℂ ((Set.range fun pq : ℤ × ℤ => regularUnitary θ pq.1 pq.2) ∪
        star (Set.range fun pq : ℤ × ℤ => regularUnitary θ pq.1 pq.2)) ≤
          ((regularRotationAlgebra θ).subtype.toAlgHom.comp (toRotationAlgebra θ)).range := by
      rw [Algebra.adjoin_le_iff]
      rintro _ (⟨pq, rfl⟩ | ⟨pq, hpq⟩)
      · exact regularUnitary_mem_range θ pq.1 pq.2
      · rename_i z
        rw [← star_star z, ← hpq, regularUnitary_star]
        exact regularUnitary_mem_range θ _ _
    obtain ⟨a, ha⟩ := hsub hy'
    exact ⟨toRotationAlgebra θ a, ⟨a, rfl⟩, ha⟩
  have hx : (x : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) ∈ closure (StarAlgebra.adjoin ℂ
      (Set.range fun pq : ℤ × ℤ => regularUnitary θ pq.1 pq.2) :
        Set (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) := by
    rw [← StarSubalgebra.topologicalClosure_coe]
    exact x.2
  exact closure_mono hle hx

/-- The coefficient of `δ_{pq}` in `T δ_{(0,0)}`, a linear functional of the operator `T`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
noncomputable def coeffAt (pq : ℤ × ℤ) :
    (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) →ₗ[ℂ] ℂ where
  toFun T := T (lp.single 2 (0, 0) 1) pq
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `e_{p',0} e_{0,q'} δ_{(0,0)}` has coefficient `0` at `pq ≠ (p', q')` and a nonzero one at
`pq = (p', q')`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem coeffAt_regularUnitary (θ : ℝ) (pq pq' : ℤ × ℤ) :
    (coeffAt pq (regularUnitary θ pq'.1 0 * regularUnitary θ 0 pq'.2) = 0 ↔ pq ≠ pq') := by
  rw [regularUnitary_p0_mul_0q]
  change ((Circle.exp (Real.pi * θ) ^ (pq'.1 * pq'.2) : Circle) : ℂ) *
    (regularUnitary θ pq'.1 pq'.2 (lp.single 2 (0, 0) 1) pq) = 0 ↔ pq ≠ pq'
  rw [regularUnitary, phaseShift_apply, lp.single_apply, mul_eq_zero, mul_eq_zero]
  simp only [Circle.coe_ne_zero, false_or, Pi.single_apply, Prod.mk_zero_zero, sub_eq_zero,
    Prod.mk.eta, ite_eq_right_iff, one_ne_zero, imp_false]

/-- The algebra map `toRotationAlgebra θ : C_t[l^{±1}, m^{±1}] → A_θ`, `t = e^{πiθ}`, is
injective.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered.
See more: Frohman–Gelca, Skein modules and the noncommutative torus, §3, unnumbered.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem injective_toRotationAlgebra (θ : ℝ) : Function.Injective (toRotationAlgebra θ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (mem_span_l_zpow_mul_m_zpow _ x)
  have key : ∀ pq : ℤ × ℤ, c pq = 0 := by
    intro pq
    have h : ((coeffAt pq).comp ((regularRotationAlgebra θ).subtype.toAlgHom.toLinearMap.comp
        (toRotationAlgebra θ).toLinearMap)) (c.sum fun i a => a •
          ((QuantumTorus.l
            (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) ^ i.1 *
          QuantumTorus.m
            (Units.mk0 (Complex.exp (Real.pi * θ * Complex.I)) (Complex.exp_ne_zero _)) ^ i.2 :
              (QuantumTorus ℂ _)ˣ) : QuantumTorus ℂ _)) = 0 := by
      change coeffAt pq ((toRotationAlgebra θ _ : regularRotationAlgebra θ) :
        ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = 0
      rw [hx]
      exact map_zero _
    rw [Finsupp.sum, map_sum] at h
    simp only [map_smul, smul_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      StarAlgHom.coe_toAlgHom, StarSubalgebra.subtype_apply] at h
    rw [Finset.sum_eq_single pq] at h
    · rw [toRotationAlgebra_l_zpow_mul_m_zpow] at h
      exact (mul_eq_zero.1 h).resolve_right (fun h' => ((coeffAt_regularUnitary θ pq pq).1 h') rfl)
    · intro pq' _ hne
      rw [toRotationAlgebra_l_zpow_mul_m_zpow, (coeffAt_regularUnitary θ pq pq').2 (Ne.symm hne),
        mul_zero]
    · intro hpq
      rw [Finsupp.notMem_support_iff.1 hpq, zero_mul]
  rw [show c = 0 from Finsupp.ext key, Finsupp.sum_zero_index]

end RotationAlgebra.FurtherChecks
