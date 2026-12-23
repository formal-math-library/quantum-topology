import Canon.Other.Proofs.Skein.BasedQuantumTorus.FractionRing
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionRing

/-!
# The multiplicative part of a quantum mutation

For a based quantum torus with skew matrix `L` and an exponent `v ≠ 0` with `X = M^v`, the map
`M^b ↦ P (v L b) * M^b` into the skew field of fractions is an injective algebra map, where
`P 0 = 1` and `P (n + 1) = P n * (1 + u ^ (-(2 n + 1)) X)⁻¹`.

## Main results

* `Canon.BasedQuantumTorus.mutationHom`
* `Canon.BasedQuantumTorus.mutationHom_injective`
-/

namespace Canon.BasedQuantumTorus

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] [IsDomain R] (u : Rˣ)
variable (L : Matrix ι ι ℤ) (v : ι → ℤ)

/-- The integer `v L b` by which `M^v` and `M^b` fail to commute. -/
def mutationDegree : (ι → ℤ) →+ ℤ where
  toFun b := v ⬝ᵥ L.mulVec b
  map_zero' := by simp
  map_add' a b := by simp [Matrix.mulVec_add, dotProduct_add]

/-- The binomial `1 + u ^ (-(2 m + 1)) M^v`. -/
noncomputable def mutationFactor (m : ℤ) : BasedQuantumTorus u L :=
  1 + ((u ^ (-(2 * m + 1)) : Rˣ) : R) • monomial u L v

/-- The binomials are non-zero. -/
theorem mutationFactor_ne_zero (hv : v ≠ 0) (m : ℤ) : mutationFactor u L v m ≠ 0 := by
  intro h
  have := congrArg (fun x => (basis u L).repr x 0) h
  rw [mutationFactor, ← monomial_zero u L] at this
  simp [-monomial_zero, hv] at this

/-- The product of inverse binomials for a positive degree. -/
noncomputable def mutationPos : ℕ → FractionRing u L
  | 0 => 1
  | k + 1 => mutationPos k * (toFractionRing u L (mutationFactor u L v k))⁻¹

/-- The product of binomials for a negative degree. -/
noncomputable def mutationNeg : ℕ → FractionRing u L
  | 0 => 1
  | k + 1 => mutationNeg k * toFractionRing u L (mutationFactor u L v (-(k + 1)))

/-- The rational function `P n` of `M^v`. -/
noncomputable def mutationProd : ℤ → FractionRing u L
  | Int.ofNat k => mutationPos u L v k
  | Int.negSucc k => mutationNeg u L v (k + 1)

/-- In degree zero the product is empty. -/
@[simp]
theorem mutationProd_zero : mutationProd u L v 0 = 1 := rfl

/-- The recursion of the products, in every degree. -/
theorem mutationProd_add_one (hv : v ≠ 0) (n : ℤ) :
    mutationProd u L v (n + 1) =
      mutationProd u L v n * (toFractionRing u L (mutationFactor u L v n))⁻¹ := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    have h := toFractionRing_ne_zero u L (mutationFactor_ne_zero u L v hv (Int.negSucc k))
    rw [eq_mul_inv_iff_mul_eq₀ h]
    cases k with
    | zero => rfl
    | succ k => rfl

/-- The products are non-zero. -/
theorem mutationProd_ne_zero (hv : v ≠ 0) (n : ℤ) : mutationProd u L v n ≠ 0 := by
  have h := fun m => toFractionRing_ne_zero u L (mutationFactor_ne_zero u L v hv m)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [mutationProd_add_one u L v hv]
    exact mul_ne_zero ih (inv_ne_zero (h _))
  | pred k ih =>
    intro h'
    refine ih ?_
    rw [show -(k : ℤ) = -(k : ℤ) - 1 + 1 by ring, mutationProd_add_one u L v hv, h', zero_mul]

variable {u L}

omit [IsDomain R] in
/-- The pairing of a skew matrix changes sign with the order of its arguments. -/
theorem dotProduct_mulVec_eq_neg (hL : L.transpose = -L) (b : ι → ℤ) :
    b ⬝ᵥ L.mulVec v = -(v ⬝ᵥ L.mulVec b) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hL, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm]

omit [IsDomain R] in
/-- A monomial moves a binomial by its degree. -/
theorem monomial_mul_mutationFactor (hL : L.transpose = -L) (b : ι → ℤ) (m : ℤ) :
    monomial u L b * mutationFactor u L v m =
      mutationFactor u L v (m + mutationDegree L v b) * monomial u L b := by
  have key := dotProduct_mulVec_eq_neg v hL b
  rw [mutationFactor, mutationFactor, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
    smul_mul_assoc, monomial_mul_monomial_comm u L b v, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 4
  simp only [mutationDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [key]
  ring

/-- The rule that makes `M^b ↦ P (v L b) * M^b` multiplicative. -/
theorem monomial_mul_mutationProd (hL : L.transpose = -L) (hv : v ≠ 0) (b : ι → ℤ) (m : ℤ) :
    mutationProd u L v (mutationDegree L v b) * toFractionRing u L (monomial u L b) *
        mutationProd u L v m =
      mutationProd u L v (mutationDegree L v b + m) * toFractionRing u L (monomial u L b) := by
  have h := fun m => toFractionRing_ne_zero u L (mutationFactor_ne_zero u L v hv m)
  have step : ∀ m, toFractionRing u L (monomial u L b) *
      (toFractionRing u L (mutationFactor u L v m))⁻¹ =
      (toFractionRing u L (mutationFactor u L v (m + mutationDegree L v b)))⁻¹ *
        toFractionRing u L (monomial u L b) := fun m => by
    rw [eq_inv_mul_iff_mul_eq₀ (h _), ← mul_assoc, ← map_mul, ← monomial_mul_mutationFactor v hL,
      map_mul, mul_assoc, mul_inv_cancel₀ (h m), mul_one]
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [mutationProd_add_one u L v hv, ← mul_assoc, ih, mul_assoc, step, ← mul_assoc,
      add_comm (k : ℤ) (mutationDegree L v b), ← mutationProd_add_one u L v hv, add_assoc]
  | pred k ih =>
    refine mul_right_cancel₀ (inv_ne_zero (h (-(k : ℤ) - 1))) ?_
    rw [mul_assoc _ (mutationProd u L v _), ← mutationProd_add_one u L v hv, sub_add_cancel, ih,
      mul_assoc _ (toFractionRing u L (monomial u L b)), step, ← mul_assoc,
      show -(k : ℤ) - 1 + mutationDegree L v b = mutationDegree L v b + (-(k : ℤ) - 1) by ring,
      ← mutationProd_add_one u L v hv]
    congr 2
    ring

/-- The algebra map `M^b ↦ P (v L b) * M^b`. -/
noncomputable def mutationHom (hL : L.transpose = -L) (hv : v ≠ 0) :
    BasedQuantumTorus u L →ₐ[R] FractionRing u L :=
  lift (fun b => mutationProd u L v (mutationDegree L v b) * toFractionRing u L (monomial u L b))
    (by simp) fun a b => by
      rw [← mul_assoc, monomial_mul_mutationProd v hL hv, mul_assoc, ← map_mul,
        monomial_mul_monomial, map_smul, mul_smul_comm, map_add]

/-- The value of the mutation map at a monomial. -/
theorem mutationHom_monomial (hL : L.transpose = -L) (hv : v ≠ 0) (b : ι → ℤ) :
    mutationHom v hL hv (monomial u L b) =
      mutationProd u L v (mutationDegree L v b) * toFractionRing u L (monomial u L b) :=
  lift_monomial _ _ _ b

/-- The part of degree `n` of an element. -/
noncomputable def degreePart (n : ℤ) : BasedQuantumTorus u L →ₗ[R] BasedQuantumTorus u L :=
  (basis u L).constr R fun b => if mutationDegree L v b = n then monomial u L b else 0

omit [IsDomain R] in
/-- A monomial has one degree. -/
theorem degreePart_monomial (n : ℤ) (b : ι → ℤ) :
    degreePart v n (monomial u L b) = if mutationDegree L v b = n then monomial u L b else 0 := by
  rw [← basis_apply, degreePart, Module.Basis.constr_basis, basis_apply]

/-- Left multiplication by `g` preserves the degree. -/
def IsDegreeZero (g : BasedQuantumTorus u L) : Prop :=
  ∀ n x, degreePart v n (g * x) = g * degreePart v n x

omit [IsDomain R] in
/-- Multiplication by a binomial keeps degrees. -/
theorem isDegreeZero_mutationFactor (hL : L.transpose = -L) (m : ℤ) :
    IsDegreeZero v (mutationFactor u L v m) := by
  have hvv : mutationDegree L v v = 0 := by
    have := dotProduct_mulVec_eq_neg v hL v
    change v ⬝ᵥ L.mulVec v = 0
    omega
  intro n x
  have h : ∀ y, mutationFactor u L v m * y =
      y + ((u ^ (-(2 * m + 1)) : Rˣ) : R) • (monomial u L v * y) := fun y => by
    rw [mutationFactor, add_mul, one_mul, smul_mul_assoc]
  rw [h, h, map_add, map_smul]
  congr 2
  have : degreePart v n ∘ₗ LinearMap.mulLeft R (monomial u L v) =
      LinearMap.mulLeft R (monomial u L v) ∘ₗ degreePart v n := by
    refine (basis u L).ext fun b => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, basis_apply, monomial_mul_monomial,
      map_smul, degreePart_monomial, map_add, hvv, zero_add, mul_ite, mul_zero, smul_ite,
      smul_zero]
  exact LinearMap.congr_fun this x

/-- The product of the binomials of the degrees `N - d, …, N - 1`. -/
noncomputable def commonFactor (N : ℤ) : ℕ → BasedQuantumTorus u L
  | 0 => 1
  | d + 1 => commonFactor N d * mutationFactor u L v (N - d - 1)

/-- Products in two degrees differ by the binomials between them. -/
theorem mutationProd_sub (hv : v ≠ 0) (N : ℤ) (d : ℕ) :
    mutationProd u L v (N - d) =
      mutationProd u L v N * toFractionRing u L (commonFactor v N d) := by
  induction d with
  | zero => simp [commonFactor]
  | succ d ih =>
    have h := mutationProd_add_one u L v hv (N - d - 1)
    rw [sub_add_cancel, eq_mul_inv_iff_mul_eq₀
      (toFractionRing_ne_zero u L (mutationFactor_ne_zero u L v hv _))] at h
    rw [commonFactor, map_mul, ← mul_assoc, ← ih, h, Nat.cast_succ, ← sub_sub]

omit [IsDomain R] in
/-- Multiplication by a product of binomials keeps degrees. -/
theorem isDegreeZero_commonFactor (hL : L.transpose = -L) (N : ℤ) (d : ℕ) :
    IsDegreeZero v (commonFactor v N d : BasedQuantumTorus u L) := by
  induction d with
  | zero => intro n x; simp [commonFactor]
  | succ d ih =>
    intro n x
    rw [commonFactor, mul_assoc, ih, isDegreeZero_mutationFactor v hL, mul_assoc]

/-- The products of binomials are non-zero. -/
theorem commonFactor_ne_zero (hv : v ≠ 0) (N : ℤ) (d : ℕ) :
    (commonFactor v N d : BasedQuantumTorus u L) ≠ 0 := by
  induction d with
  | zero => exact one_ne_zero
  | succ d ih => exact mul_ne_zero ih (mutationFactor_ne_zero u L v hv _)

/-- Multiplication of each monomial by the product that clears the denominator up to `N`. -/
noncomputable def clearDenominator (N : ℤ) :
    BasedQuantumTorus u L →ₗ[R] BasedQuantumTorus u L :=
  (basis u L).constr R fun b =>
    commonFactor v N (N - mutationDegree L v b).toNat * monomial u L b

omit [IsDomain R] in
/-- Clearing denominators multiplies each degree by one product of binomials. -/
theorem degreePart_clearDenominator (hL : L.transpose = -L) (N n : ℤ)
    (x : BasedQuantumTorus u L) :
    degreePart v n (clearDenominator v N x) =
      commonFactor v N (N - n).toNat * degreePart v n x := by
  have : degreePart v n ∘ₗ clearDenominator v N =
      LinearMap.mulLeft R (commonFactor v N (N - n).toNat : BasedQuantumTorus u L) ∘ₗ
        degreePart v n := by
    refine (basis u L).ext fun b => ?_
    rw [LinearMap.comp_apply, clearDenominator, Module.Basis.constr_basis,
      isDegreeZero_commonFactor v hL, LinearMap.comp_apply, LinearMap.mulLeft_apply, basis_apply,
      degreePart_monomial]
    split_ifs with h
    · rw [h]
    · simp
  exact LinearMap.congr_fun this x

/-- The mutation map is injective. -/
theorem mutationHom_injective (hL : L.transpose = -L) (hv : v ≠ 0) :
    Function.Injective (mutationHom (u := u) v hL hv) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ b ∈ ((basis u L).repr x).support, mutationDegree L v b ≤ N := by
    exact ⟨∑ b ∈ ((basis u L).repr x).support, |mutationDegree L v b|, fun b hb =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun b => |mutationDegree L v b|)
        (fun _ _ => abs_nonneg _) hb)⟩
  have key : mutationHom v hL hv x =
      mutationProd u L v N * toFractionRing u L (clearDenominator v N x) := by
    conv_lhs => rw [← sum_repr_smul_monomial u L x]
    conv_rhs => rw [← sum_repr_smul_monomial u L x]
    rw [map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_smul, map_smul, map_smul, mul_smul_comm, mutationHom_monomial, clearDenominator,
      ← basis_apply, Module.Basis.constr_basis, basis_apply, map_mul, ← mul_assoc,
      ← mutationProd_sub v hv, Int.toNat_of_nonneg (sub_nonneg.2 (hN b hb)), sub_sub_cancel]
  rw [hx] at key
  have h₀ : clearDenominator v N x = 0 := by
    by_contra h
    exact mul_ne_zero (mutationProd_ne_zero u L v hv N) (toFractionRing_ne_zero u L h) key.symm
  refine (basis u L).repr.injective (Finsupp.ext fun b => ?_)
  have h₁ := degreePart_clearDenominator v hL N (mutationDegree L v b) x
  rw [h₀, map_zero, eq_comm, mul_eq_zero] at h₁
  have h₂ := congrArg (fun z => (basis u L).repr z b)
    (h₁.resolve_left (commonFactor_ne_zero v hv _ _))
  have h₃ : (Finsupp.lapply b ∘ₗ (basis u L).repr.toLinearMap ∘ₗ
      degreePart v (mutationDegree L v b) : BasedQuantumTorus u L →ₗ[R] R) =
      Finsupp.lapply b ∘ₗ (basis u L).repr.toLinearMap := by
    refine (basis u L).ext fun a => ?_
    simp only [LinearMap.comp_apply, basis_apply, degreePart_monomial]
    by_cases ha : a = b
    · subst ha; simp
    · split_ifs <;> simp [Finsupp.single_eq_of_ne, Ne.symm ha]
  simpa using (LinearMap.congr_fun h₃ x).symm.trans h₂

end Canon.BasedQuantumTorus
