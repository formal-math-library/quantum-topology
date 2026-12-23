import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionHom
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.QuantumMutation

/-!
# The identities of the multiplicative parts of quantum mutations

On the skew field of a based quantum torus with skew matrix `L` every exponent `v ≠ 0` gives an
endomorphism `θ v : M^b ↦ P (v L b) * M^b`, the conjugation by the quantum dilogarithm of `M^v`.
Three identities hold in every lattice, so the exponents may come from a square or a pentagon with
any identifications of its sides: `θ v` and `θ w` commute if `v L w = 0`; `θ v ∘ θ (-v)` is
monomial; and `θ w ∘ θ v = θ v ∘ θ (v + w) ∘ θ w` if `v L w = 1`.

## Main definitions

* `Canon.BasedQuantumTorus.mutationAlgHom`, `Canon.BasedQuantumTorus.transvection`.

## Main results

* `Canon.BasedQuantumTorus.mutationAlgHom_pentagon`
-/

namespace Canon.BasedQuantumTorus

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {R : Type*} [CommRing R] [IsDomain R] {u : Rˣ}
variable {L : Matrix ι ι ℤ} {L' : Matrix κ κ ℤ}

omit [Fintype κ] in
/-- A skew matrix gives degree zero to a pair of equal exponents. -/
theorem dotProduct_mulVec_self (hL : L.transpose = -L) (a : ι → ℤ) : a ⬝ᵥ L.mulVec a = 0 := by
  have := dotProduct_mulVec_eq_neg a hL a
  omega

/-- The extension of `mutationHom` to the skew field of fractions. -/
noncomputable def mutationAlgHom (hL : L.transpose = -L) (v : ι → ℤ) (hv : v ≠ 0) :
    FractionRing u L →ₐ[R] FractionRing u L :=
  liftFraction (mutationHom v hL hv) (mutationHom_injective v hL hv)

/-- The value of `mutationAlgHom` at a monomial. -/
theorem mutationAlgHom_monomial (hL : L.transpose = -L) (v : ι → ℤ) (hv : v ≠ 0) (b : ι → ℤ) :
    mutationAlgHom (u := u) hL v hv (toFractionRing u L (monomial u L b)) =
      mutationProd u L v (v ⬝ᵥ L.mulVec b) * toFractionRing u L (monomial u L b) :=
  (liftFraction_toFractionRing _ _ _).trans (mutationHom_monomial v hL hv b)

/-- A monomial of degree zero is fixed. -/
theorem mutationAlgHom_monomial_of_eq_zero (hL : L.transpose = -L) (v : ι → ℤ) (hv : v ≠ 0)
    {b : ι → ℤ} (hb : v ⬝ᵥ L.mulVec b = 0) :
    mutationAlgHom (u := u) hL v hv (toFractionRing u L (monomial u L b)) =
      toFractionRing u L (monomial u L b) := by
  rw [mutationAlgHom_monomial, hb, mutationProd_zero, one_mul]

/-- The binomial in the skew field, as a polynomial in the monomial `M^v`. -/
theorem toFractionRing_mutationFactor (v : ι → ℤ) (m : ℤ) :
    toFractionRing u L (mutationFactor u L v m) =
      1 + ((u ^ (-(2 * m + 1)) : Rˣ) : R) • toFractionRing u L (monomial u L v) := by
  rw [mutationFactor, map_add, map_one, map_smul]

/-- What commutes with `M^v` commutes with the products in it. -/
theorem commute_mutationProd (v : ι → ℤ) (hv : v ≠ 0) {z : FractionRing u L}
    (h : Commute z (toFractionRing u L (monomial u L v))) (n : ℤ) :
    Commute z (mutationProd u L v n) := by
  have hf : ∀ m, Commute z (toFractionRing u L (mutationFactor u L v m)) := fun m => by
    rw [toFractionRing_mutationFactor]
    exact (Commute.one_right z).add_right (h.smul_right _)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [mutationProd_add_one u L v hv]
    exact ih.mul_right (hf _).inv_right₀
  | pred k ih =>
    have h₁ := mutationProd_add_one u L v hv (-(k : ℤ) - 1)
    rw [sub_add_cancel, eq_mul_inv_iff_mul_eq₀
      (toFractionRing_ne_zero u L (mutationFactor_ne_zero u L v hv _))] at h₁
    rw [← h₁]
    exact ih.mul_right (hf _)

/-- A map of skew fields that sends `M^v` to `M^w` sends the products in the one to those in the
other. -/
theorem map_mutationProd (f : FractionRing u L →ₐ[R] FractionRing u L') (v : ι → ℤ) (hv : v ≠ 0)
    (w : κ → ℤ) (hw : w ≠ 0)
    (h : f (toFractionRing u L (monomial u L v)) = toFractionRing u L' (monomial u L' w)) (n : ℤ) :
    f (mutationProd u L v n) = mutationProd u L' w n := by
  have hf : ∀ m, f (toFractionRing u L (mutationFactor u L v m)) =
      toFractionRing u L' (mutationFactor u L' w m) := fun m => by
    rw [toFractionRing_mutationFactor, toFractionRing_mutationFactor, map_add, map_one, map_smul,
      h]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [mutationProd_add_one u L v hv, mutationProd_add_one u L' w hw, map_mul, map_inv₀, ih, hf]
  | pred k ih =>
    have h₁ := mutationProd_add_one u L v hv (-(k : ℤ) - 1)
    have h₂ := mutationProd_add_one u L' w hw (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h₁ h₂
    rw [h₁, h₂, map_mul, map_inv₀, hf] at ih
    exact mul_right_cancel₀
      (inv_ne_zero (toFractionRing_ne_zero u L' (mutationFactor_ne_zero u L' w hw _))) ih

/-- A lattice map that matches the forms intertwines the mutation endomorphisms. -/
theorem mapFraction_comp_mutationAlgHom (hL : L.transpose = -L) (hL' : L'.transpose = -L')
    (H : (ι → ℤ) →+ (κ → ℤ)) (hH : Function.Injective H)
    (hω : ∀ a b, H a ⬝ᵥ L'.mulVec (H b) = a ⬝ᵥ L.mulVec b) (v : ι → ℤ) (hv : v ≠ 0) :
    (mapFraction H (fun a b => congrArg (u ^ ·) (hω a b)) hH).comp
        (mutationAlgHom (u := u) hL v hv) =
      (mutationAlgHom hL' (H v) ((map_ne_zero_iff H hH).2 hv)).comp
        (mapFraction H (fun a b => congrArg (u ^ ·) (hω a b)) hH) := by
  refine fractionAlgHom_ext fun a => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, mutationAlgHom_monomial, map_mul, mapFraction_monomial,
    mutationAlgHom_monomial, hω,
    map_mutationProd _ v hv (H v) ((map_ne_zero_iff H hH).2 hv) (mapFraction_monomial _ _ _ _)]

/-- Exponents of degree zero with respect to each other give commuting endomorphisms. -/
theorem mutationAlgHom_comm (hL : L.transpose = -L) (v w : ι → ℤ) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : v ⬝ᵥ L.mulVec w = 0) :
    (mutationAlgHom (u := u) hL v hv).comp (mutationAlgHom hL w hw) =
      (mutationAlgHom hL w hw).comp (mutationAlgHom hL v hv) := by
  have h' : w ⬝ᵥ L.mulVec v = 0 := by rw [dotProduct_mulVec_eq_neg v hL w, h, neg_zero]
  have fv := map_mutationProd _ w hw w hw (mutationAlgHom_monomial_of_eq_zero (u := u) hL v hv h)
  have fw := map_mutationProd _ v hv v hv (mutationAlgHom_monomial_of_eq_zero (u := u) hL w hw h')
  refine fractionAlgHom_ext fun b => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, mutationAlgHom_monomial, map_mul, fv,
    mutationAlgHom_monomial, map_mul, fw, mutationAlgHom_monomial, ← mul_assoc, ← mul_assoc]
  congr 1
  have hvw : Commute (toFractionRing u L (monomial u L w))
      (toFractionRing u L (monomial u L v)) := by
    rw [Commute, SemiconjBy, toFractionRing_monomial_mul, toFractionRing_monomial_mul, h, h',
      add_comm]
  exact (commute_mutationProd w hw
    (commute_mutationProd v hv hvw (v ⬝ᵥ L.mulVec b)).symm _).eq.symm

/-- The product of the two products at opposite exponents and degrees is a monomial. -/
theorem mutationProd_mul_neg (hL : L.transpose = -L) (v : ι → ℤ) (hv : v ≠ 0) (n : ℤ) :
    mutationProd u L v n * mutationProd u L (-v) (-n) =
      ((u ^ (n * n) : Rˣ) : R) • toFractionRing u L (monomial u L (-(n • v))) := by
  have hvv := dotProduct_mulVec_self hL v
  have hv' : -v ≠ 0 := neg_ne_zero.2 hv
  have hf := fun m => toFractionRing_ne_zero u L (mutationFactor_ne_zero u L v hv m)
  have hg := fun m => toFractionRing_ne_zero u L (mutationFactor_ne_zero u L (-v) hv' m)
  -- the binomial in the inverse monomial
  have flip : ∀ m, toFractionRing u L (mutationFactor u L (-v) (-m - 1)) =
      ((u ^ (2 * m + 1) : Rˣ) : R) • (toFractionRing u L (monomial u L (-v)) *
        toFractionRing u L (mutationFactor u L v m)) := fun m => by
    rw [toFractionRing_mutationFactor, toFractionRing_mutationFactor, mul_add, mul_one,
      mul_smul_comm, toFractionRing_monomial_mul, smul_add, smul_smul, smul_smul,
      neg_add_cancel, monomial_zero, map_one, neg_dotProduct, hvv, neg_zero, zpow_zero,
      Units.val_one, mul_one, ← Units.val_mul, ← zpow_add, show -(2 * (-m - 1) + 1) = 2 * m + 1 by
        ring, add_neg_cancel, zpow_zero, Units.val_one, one_smul, add_comm]
  have hcomm : ∀ m, Commute (toFractionRing u L (monomial u L (-v)))
      (toFractionRing u L (mutationFactor u L v m)) := fun m => by
    rw [toFractionRing_mutationFactor]
    refine (Commute.one_right _).add_right (Commute.smul_right ?_ _)
    rw [Commute, SemiconjBy, toFractionRing_monomial_mul, toFractionRing_monomial_mul,
      neg_add_cancel, add_neg_cancel, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]
  -- the product changes by one factor `u ^ (2 n + 1) M^(-v)` from `n` to `n + 1`
  have step : ∀ m, mutationProd u L v (m + 1) * mutationProd u L (-v) (-(m + 1)) =
      ((u ^ (2 * m + 1) : Rˣ) : R) • (toFractionRing u L (monomial u L (-v)) *
        (mutationProd u L v m * mutationProd u L (-v) (-m))) := fun m => by
    have e₁ : mutationProd u L (-v) (-(m + 1)) = mutationProd u L (-v) (-m) *
        toFractionRing u L (mutationFactor u L (-v) (-m - 1)) := by
      have := mutationProd_add_one u L (-v) hv' (-m - 1)
      rw [sub_add_cancel, eq_mul_inv_iff_mul_eq₀ (hg _)] at this
      rw [show -(m + 1) = -m - 1 by ring, this]
    have c₀ : ∀ k, Commute (toFractionRing u L (monomial u L (-v)))
        (mutationProd u L v k) := fun k => commute_mutationProd v hv (by
      rw [Commute, SemiconjBy, toFractionRing_monomial_mul, toFractionRing_monomial_mul,
        neg_add_cancel, add_neg_cancel, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]) k
    have c₁ : Commute (toFractionRing u L (mutationFactor u L v m))⁻¹
        (mutationProd u L (-v) (-m)) :=
      commute_mutationProd (-v) hv' (hcomm m).inv_right₀.symm _
    have c₂ : Commute (toFractionRing u L (monomial u L (-v)))
        (mutationProd u L (-v) (-m)) :=
      commute_mutationProd (-v) hv' (Commute.refl _) _
    rw [mutationProd_add_one u L v hv, e₁, mul_assoc, ← mul_assoc _ (mutationProd u L (-v) _),
      c₁.eq, mul_assoc, flip, mul_smul_comm, mul_smul_comm, mul_smul_comm, (hcomm m).eq,
      inv_mul_cancel_left₀ (hf m), ← mul_assoc, ((c₀ m).mul_right c₂).eq]
  have hmul : ∀ m k : ℤ, toFractionRing u L (monomial u L (-(m • v))) *
      toFractionRing u L (monomial u L (-(k • v))) =
      toFractionRing u L (monomial u L (-((m + k) • v))) := fun m k => by
    rw [toFractionRing_monomial_mul, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hvv, smul_zero, smul_zero, neg_zero,
      neg_zero, zpow_zero, Units.val_one, one_smul, add_smul, neg_add]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [step, ih, mul_smul_comm, smul_smul, ← Units.val_mul, ← zpow_add,
      show -v = -((1 : ℤ) • v) by rw [one_smul], hmul, add_comm (1 : ℤ)]
    congr 3
    ring
  | pred k ih =>
    have h := step (-(k : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    have hX : toFractionRing u L (monomial u L (-((-1 : ℤ) • v))) *
        toFractionRing u L (monomial u L (-v)) = 1 := by
      rw [show -v = -((1 : ℤ) • v) by rw [one_smul], hmul]
      simp
    have h' := congrArg (fun z => ((u ^ (-(2 * (-(k : ℤ) - 1) + 1)) : Rˣ) : R) •
      (toFractionRing u L (monomial u L (-((-1 : ℤ) • v))) * z)) h
    rw [mul_smul_comm, mul_smul_comm, hmul, smul_smul, smul_smul, ← mul_assoc _ _ (_ * _), hX,
      one_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul] at h'
    rw [← h']
    congr 3
    · ring
    · ring_nf

/-- The transvection `b ↦ b - (v L b) • v` of the lattice. -/
def transvection (L : Matrix ι ι ℤ) (v : ι → ℤ) : (ι → ℤ) →+ (ι → ℤ) where
  toFun b := b - (v ⬝ᵥ L.mulVec b) • v
  map_zero' := by simp
  map_add' a b := by
    rw [Matrix.mulVec_add, dotProduct_add, add_smul]
    abel

/-- A transvection preserves the form. -/
theorem dotProduct_mulVec_transvection (hL : L.transpose = -L) (v a b : ι → ℤ) :
    transvection L v a ⬝ᵥ L.mulVec (transvection L v b) = a ⬝ᵥ L.mulVec b := by
  simp only [transvection, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec_sub,
    Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_mulVec_self hL, dotProduct_mulVec_eq_neg v hL a]
  ring

/-- A transvection is bijective. -/
theorem transvection_bijective (hL : L.transpose = -L) (v : ι → ℤ) :
    Function.Bijective (transvection L v) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun b => b + (v ⬝ᵥ L.mulVec b) • v, fun b => ?_, fun b => ?_⟩ <;>
  simp [-zsmul_eq_mul, transvection, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_sub,
    dotProduct_add, dotProduct_smul, dotProduct_mulVec_self hL]

/-- The endomorphisms at opposite exponents compose to the monomial map of the transvection. -/
theorem mutationAlgHom_comp_neg (hL : L.transpose = -L) (v : ι → ℤ) (hv : v ≠ 0) :
    (mutationAlgHom (u := u) hL v hv).comp (mutationAlgHom hL (-v) (neg_ne_zero.2 hv)) =
      mapFraction (transvection L v)
        (fun a b => congrArg (u ^ ·) (dotProduct_mulVec_transvection hL v a b))
        (transvection_bijective hL v).1 := by
  have hfix : mutationAlgHom (u := u) hL v hv (toFractionRing u L (monomial u L (-v))) =
      toFractionRing u L (monomial u L (-v)) :=
    mutationAlgHom_monomial_of_eq_zero hL v hv (by
      rw [Matrix.mulVec_neg, dotProduct_neg, dotProduct_mulVec_self hL, neg_zero])
  refine fractionAlgHom_ext fun b => ?_
  rw [AlgHom.comp_apply, mutationAlgHom_monomial, map_mul,
    map_mutationProd _ (-v) (neg_ne_zero.2 hv) (-v) (neg_ne_zero.2 hv) hfix,
    mutationAlgHom_monomial, mapFraction_monomial, ← mul_assoc]
  set n := v ⬝ᵥ L.mulVec b with hn
  have hc : Commute (mutationProd u L (-v) (-n)) (mutationProd u L v n) :=
    commute_mutationProd v hv (commute_mutationProd (-v) (neg_ne_zero.2 hv) (by
      rw [Commute, SemiconjBy, toFractionRing_monomial_mul, toFractionRing_monomial_mul,
        neg_add_cancel, add_neg_cancel, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg]) _).symm
      _
  rw [neg_dotProduct, ← hn, hc.eq, mutationProd_mul_neg hL v hv, smul_mul_assoc,
    toFractionRing_monomial_mul, smul_smul, ← Units.val_mul, ← zpow_add,
    show n * n + -(n • v) ⬝ᵥ L.mulVec b = 0 by
      rw [neg_dotProduct, smul_dotProduct, ← hn, smul_eq_mul, add_neg_cancel],
    zpow_zero, Units.val_one, one_smul, neg_add_eq_sub]
  rfl

/-- The five-term identity: if `v L w = 1` then `θ w ∘ θ v = θ v ∘ θ (v + w) ∘ θ w`. -/
theorem mutationAlgHom_pentagon (hL : L.transpose = -L) (v w : ι → ℤ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : v + w ≠ 0) (h : v ⬝ᵥ L.mulVec w = 1) :
    (mutationAlgHom (u := u) hL w hw).comp (mutationAlgHom hL v hv) =
      (mutationAlgHom hL v hv).comp
        ((mutationAlgHom hL (v + w) hvw).comp (mutationAlgHom hL w hw)) := by
  set f := (mutationAlgHom (u := u) hL w hw).comp (mutationAlgHom hL v hv) with hf
  set g := (mutationAlgHom (u := u) hL v hv).comp
    ((mutationAlgHom hL (v + w) hvw).comp (mutationAlgHom hL w hw)) with hg
  have hwv : w ⬝ᵥ L.mulVec v = -1 := by rw [dotProduct_mulVec_eq_neg v hL w, h]
  have hvv := dotProduct_mulVec_self hL v
  have hww := dotProduct_mulVec_self hL w
  set X := toFractionRing u L (monomial u L v) with hX
  set Y := toFractionRing u L (monomial u L w) with hY
  set Z := toFractionRing u L (monomial u L (v + w)) with hZ
  set p : R := ((u⁻¹ : Rˣ) : R) with hp
  have pu : p * (u : R) = 1 := u.inv_mul
  have fne : ∀ a : ι → ℤ, a ≠ 0 → ∀ m, toFractionRing u L (mutationFactor u L a m) ≠ 0 :=
    fun a ha m => toFractionRing_ne_zero u L (mutationFactor_ne_zero u L a ha m)
  have p1 : ∀ a : ι → ℤ, mutationProd u L a 1 =
      (1 + p • toFractionRing u L (monomial u L a))⁻¹ := fun a => by
    rw [show mutationProd u L a 1 = mutationPos u L a 1 from rfl, mutationPos, mutationPos,
      one_mul, toFractionRing_mutationFactor]
    simp [hp]
  have pm1 : ∀ a : ι → ℤ, mutationProd u L a (-1) =
      1 + (u : R) • toFractionRing u L (monomial u L a) := fun a => by
    rw [show mutationProd u L a (-1) = mutationNeg u L a 1 from rfl, mutationNeg, mutationNeg,
      one_mul, toFractionRing_mutationFactor]
    simp
  have hne : 1 + p • X ≠ 0 := by
    have := fne v hv 0
    rw [toFractionRing_mutationFactor] at this
    simpa [hp] using this
  have YX : Y * X = p • Z := by
    rw [hY, hX, toFractionRing_monomial_mul, hwv, add_comm w, zpow_neg_one]
  have ZX : Z * X = p • (p • (X * Z)) := by
    rw [hZ, hX, toFractionRing_monomial_mul, toFractionRing_monomial_mul, smul_smul, smul_smul,
      add_dotProduct, hvv, hwv, Matrix.mulVec_add, dotProduct_add, hvv, h, add_comm (v + w) v, hp,
      ← Units.val_mul, ← Units.val_mul]
    norm_num [pow_two]
  have θvY : mutationAlgHom hL v hv Y = (1 + p • X)⁻¹ * Y := by
    rw [hY, mutationAlgHom_monomial, h, p1]
  have θwX : mutationAlgHom hL w hw X = (1 + (u : R) • Y) * X := by
    rw [hX, mutationAlgHom_monomial, hwv, pm1]
  have θvX : mutationAlgHom hL v hv X = X :=
    mutationAlgHom_monomial_of_eq_zero hL v hv hvv
  have θwY : mutationAlgHom hL w hw Y = Y :=
    mutationAlgHom_monomial_of_eq_zero hL w hw hww
  have θzY : mutationAlgHom hL (v + w) hvw Y = (1 + p • Z)⁻¹ * Y := by
    rw [hY, mutationAlgHom_monomial, add_dotProduct, h, hww, add_zero, p1]
  have θzX : mutationAlgHom hL (v + w) hvw X = (1 + (u : R) • Z) * X := by
    rw [hX, mutationAlgHom_monomial, add_dotProduct, hwv, hvv, zero_add, pm1]
  have θvZ : mutationAlgHom hL v hv Z = (1 + p • X)⁻¹ * Z := by
    rw [hZ, mutationAlgHom_monomial, Matrix.mulVec_add, dotProduct_add, hvv, h, zero_add, p1]
  have θzZ : mutationAlgHom hL (v + w) hvw Z = Z :=
    mutationAlgHom_monomial_of_eq_zero hL _ hvw (dotProduct_mulVec_self hL _)
  have lhsX : (1 + (u : R) • Y) * X = X + Z := by
    rw [add_mul, one_mul, smul_mul_assoc, YX, smul_smul, mul_comm, pu, one_smul]
  refine fractionAlgHom_ext fun b => mem_agreementSubgroup.1 ?_
  set n := v ⬝ᵥ L.mulVec b with hn
  set m := w ⬝ᵥ L.mulVec b with hm
  rw [show b = (b - n • w + m • v) + n • w + -(m • v) by abel]
  refine add_mem (add_mem ?_ (zsmul_mem ?_ n)) (neg_mem (zsmul_mem ?_ m))
  · have c₁ : v ⬝ᵥ L.mulVec (b - n • w + m • v) = 0 := by
      simp [-zsmul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_sub, dotProduct_smul, h, hvv, ← hn]
    have c₂ : w ⬝ᵥ L.mulVec (b - n • w + m • v) = 0 := by
      simp [-zsmul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_sub, dotProduct_smul, hwv, hww, ← hm]
    have c₃ : (v + w) ⬝ᵥ L.mulVec (b - n • w + m • v) = 0 := by
      rw [add_dotProduct, c₁, c₂, add_zero]
    rw [mem_agreementSubgroup, hf, hg]
    simp only [AlgHom.comp_apply, mutationAlgHom_monomial_of_eq_zero hL v hv c₁,
      mutationAlgHom_monomial_of_eq_zero hL w hw c₂,
      mutationAlgHom_monomial_of_eq_zero hL (v + w) hvw c₃]
  · rw [mem_agreementSubgroup, hf, hg]
    simp only [AlgHom.comp_apply, ← hY, θvY, θwY, θzY, map_mul, map_inv₀, map_add, map_one,
      map_smul, θwX, θvZ]
    rw [← mul_assoc, ← mul_inv_rev, lhsX, mul_add, mul_one, mul_smul_comm,
      mul_inv_cancel_left₀ hne, smul_add, add_assoc]
  · rw [mem_agreementSubgroup, hf, hg]
    simp only [AlgHom.comp_apply, ← hX, θvX, θwX, lhsX, map_add, θzX, θzZ, map_mul, map_one,
      map_smul, θvZ]
    rw [add_mul, one_mul, smul_mul_assoc, mul_assoc, ZX, mul_smul_comm, mul_smul_comm, smul_smul,
      smul_smul, show (u : R) * p * p = p by rw [mul_comm (u : R), pu, one_mul], ← mul_assoc,
      add_assoc, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add_one,
      add_comm (p • X), inv_mul_cancel₀ hne, one_mul]

end Canon.BasedQuantumTorus
