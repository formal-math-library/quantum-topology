import Canon.RepresentationTheory.QuantumGroup.SlTwo.Unrolled
import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

open scoped TensorProduct
open TensorProduct

namespace QuantumSl2.Unrolled

variable {k : Type*} [Field k] {q : kˣ}

theorem sub_qinv_ne_zero (hq : (q : k) ^ 2 ≠ 1) : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
  intro h
  apply hq
  have h' : (q : k) = ((q⁻¹ : kˣ) : k) := sub_eq_zero.mp h
  calc (q : k) ^ 2 = (q : k) * ((q⁻¹ : kˣ) : k) := by rw [sq, ← h']
    _ = 1 := Units.mul_inv q

theorem q_sq_mul_qinv_sq : (q : k) ^ 2 * ((q⁻¹ : kˣ) : k) ^ 2 = 1 := by
  rw [← mul_pow, Units.mul_inv, one_pow]

theorem qinv_sq_mul_q_sq : ((q⁻¹ : kˣ) : k) ^ 2 * (q : k) ^ 2 = 1 := by
  rw [← mul_pow, Units.inv_mul, one_pow]

theorem H_mul_K : (gen .H : Unrolled k q) * gen .K = gen .K * gen .H := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.hK (k := k) (q := q))
  simp only [map_mul] at h; exact h

theorem H_mul_Kinv : (gen .H : Unrolled k q) * gen .Kinv = gen .Kinv * gen .H := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.hKinv (k := k) (q := q))
  simp only [map_mul] at h; exact h

theorem H_comm_E : (gen .H : Unrolled k q) * gen .E - gen .E * gen .H = (2 : k) • gen .E := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.hE (k := k) (q := q))
  simp only [map_mul, map_sub, map_smul] at h; exact h

theorem H_comm_F :
    (gen .H : Unrolled k q) * gen .F - gen .F * gen .H = -((2 : k) • gen .F) := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.hF (k := k) (q := q))
  simp only [map_mul, map_sub, map_smul, map_neg] at h; exact h

theorem K_mul_Kinv : (gen .K : Unrolled k q) * gen .Kinv = 1 := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.kKinv (k := k) (q := q))
  simp only [map_mul, map_one] at h; exact h

theorem Kinv_mul_K : (gen .Kinv : Unrolled k q) * gen .K = 1 := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.kinvK (k := k) (q := q))
  simp only [map_mul, map_one] at h; exact h

theorem K_E_Kinv : (gen .K : Unrolled k q) * gen .E * gen .Kinv = (q : k) ^ 2 • gen .E := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.kE (k := k) (q := q))
  simp only [map_mul, map_smul] at h; exact h

theorem K_F_Kinv :
    (gen .K : Unrolled k q) * gen .F * gen .Kinv = ((q⁻¹ : kˣ) : k) ^ 2 • gen .F := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.kF (k := k) (q := q))
  simp only [map_mul, map_smul] at h; exact h

theorem E_comm_F : (gen .E : Unrolled k q) * gen .F - gen .F * gen .E =
    ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (gen .K - gen .Kinv) := by
  have h := RingQuot.mkAlgHom_rel k (UnrolledRel.eF (k := k) (q := q))
  simp only [map_mul, map_sub, map_smul] at h; exact h

theorem H_comm_E' : (gen .H : Unrolled k q) * gen .E = (2 : k) • gen .E + gen .E * gen .H :=
  sub_eq_iff_eq_add.mp H_comm_E

theorem H_comm_F' :
    (gen .H : Unrolled k q) * gen .F = (-2 : k) • gen .F + gen .F * gen .H := by
  rw [← sub_eq_iff_eq_add]
  exact H_comm_F.trans (neg_smul (2 : k) _).symm

theorem E_comm_F' : (gen .E : Unrolled k q) * gen .F =
    ((q : k) - ((q⁻¹ : kˣ) : k))⁻¹ • (gen .K - gen .Kinv) + gen .F * gen .E :=
  sub_eq_iff_eq_add.mp E_comm_F

theorem mul_K_mul_Kinv (x : Unrolled k q) : x * gen .K * gen .Kinv = x := by
  rw [mul_assoc, K_mul_Kinv, mul_one]

theorem mul_Kinv_mul_K (x : Unrolled k q) : x * gen .Kinv * gen .K = x := by
  rw [mul_assoc, Kinv_mul_K, mul_one]

theorem E_mul_Kinv :
    (gen .E : Unrolled k q) * gen .Kinv = (q : k) ^ 2 • (gen .Kinv * gen .E) := by
  calc (gen .E : Unrolled k q) * gen .Kinv = gen .Kinv * (gen .K * gen .E * gen .Kinv) := by
        rw [← mul_assoc, ← mul_assoc, Kinv_mul_K, one_mul]
    _ = _ := by rw [K_E_Kinv, mul_smul_comm]

theorem K_mul_F :
    (gen .K : Unrolled k q) * gen .F = ((q⁻¹ : kˣ) : k) ^ 2 • (gen .F * gen .K) := by
  calc (gen .K : Unrolled k q) * gen .F = gen .K * gen .F * gen .Kinv * gen .K := by
        rw [mul_Kinv_mul_K]
    _ = _ := by rw [K_F_Kinv, smul_mul_assoc]

theorem mul_Kinv_mul_H (x : Unrolled k q) : x * gen .Kinv * gen .H = x * gen .H * gen .Kinv := by
  rw [mul_assoc, ← H_mul_Kinv, ← mul_assoc]

theorem mul_H_mul_F (x : Unrolled k q) :
    x * gen .H * gen .F = (-2 : k) • (x * gen .F) + x * gen .F * gen .H := by
  rw [mul_assoc, H_comm_F', mul_add, mul_smul_comm, ← mul_assoc]

theorem K_F_E_Kinv :
    (gen .K : Unrolled k q) * gen .F * gen .E * gen .Kinv = gen .F * gen .E := by
  rw [show (gen .K : Unrolled k q) * gen .F * gen .E * gen .Kinv =
      gen .K * gen .F * gen .Kinv * (gen .K * gen .E * gen .Kinv) by
    rw [show (gen .K : Unrolled k q) * gen .F * gen .Kinv * (gen .K * gen .E * gen .Kinv) =
      gen .K * gen .F * (gen .Kinv * gen .K) * gen .E * gen .Kinv by simp only [mul_assoc],
      Kinv_mul_K, mul_one],
    K_F_Kinv, K_E_Kinv, smul_mul_smul_comm, qinv_sq_mul_q_sq, one_smul]

/-- The generators on `k²`: `E ↦ E₁₂`, `F ↦ E₂₁`, `K^{±1} ↦ diag(q^{±1}, q^{∓1})`,
`H ↦ diag(1, −1)`. -/
noncomputable def twoDimAction (q : kˣ) : GeneratorH → Matrix (Fin 2) (Fin 2) k
  | .E => !![0, 1; 0, 0]
  | .F => !![0, 0; 1, 0]
  | .K => !![(q : k), 0; 0, (q : k)⁻¹]
  | .Kinv => !![(q : k)⁻¹, 0; 0, (q : k)]
  | .H => !![1, 0; 0, -1]

/-- The two-dimensional matrices satisfy the nine relations of `U_q^H sl(2)` when `q² ≠ 1`. -/
theorem twoDimAction_respects (hq : (q : k) ^ 2 ≠ 1) ⦃a b : FreeAlgebra k GeneratorH⦄
    (h : UnrolledRel k q a b) :
    FreeAlgebra.lift k (twoDimAction q) a = FreeAlgebra.lift k (twoDimAction q) b := by
  have hq0 : (q : k) ≠ 0 := q.ne_zero
  have h1 : (q : k) - (q : k)⁻¹ ≠ 0 := by
    simpa only [Units.val_inv_eq_inv_val] using sub_qinv_ne_zero hq
  have h2 : ((q : k) - (q : k)⁻¹)⁻¹ * ((q : k)⁻¹ - q) = -1 := by
    rw [show (q : k)⁻¹ - q = -((q : k) - (q : k)⁻¹) by ring, mul_neg, inv_mul_cancel₀ h1]
  cases h <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [twoDimAction, hq0, inv_mul_cancel₀ h1, h2] <;> ring1

/-- The two-dimensional representation of `U_q^H sl(2)`, for `q² ≠ 1`. -/
noncomputable def twoDimRep (hq : (q : k) ^ 2 ≠ 1) : Unrolled k q →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (twoDimAction q), twoDimAction_respects hq⟩

theorem twoDimRep_gen (hq : (q : k) ^ 2 ≠ 1) (g : GeneratorH) :
    twoDimRep hq (gen g) = twoDimAction q g := by
  rw [twoDimRep, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- On the two-dimensional module `[E, F]` acts as `diag(1, −1)`, the action of `H`. -/
theorem twoDimRep_commutator (hq : (q : k) ^ 2 ≠ 1) :
    twoDimRep hq (gen .E * gen .F - gen .F * gen .E) = !![1, 0; 0, -1] := by
  simp only [map_sub, map_mul, twoDimRep_gen]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoDimAction]

/-- The shift `(E v)_0 = 0`, `(E v)_{n+1} = v_n`, that is `E v_n = v_{n+1}` on the basis. -/
def vermaShift (v : ℕ → k) : ℕ → k
  | 0 => 0
  | n + 1 => v n

/-- `d_0 = 0`, `d_{n+1} = d_n − (q^{2n} − q^{−2n})(q − q⁻¹)⁻¹`. -/
noncomputable def vermaCoeff (q : kˣ) : ℕ → k
  | 0 => 0
  | n + 1 => vermaCoeff q n -
      ((q : k) ^ (2 * n) - (q : k)⁻¹ ^ (2 * n)) * ((q : k) - (q : k)⁻¹)⁻¹

/-- The generators on `ℕ → k`: `E v_n = v_{n+1}`, `F v_n = d_n v_{n−1}`, `K^{±1} v_n = q^{±2n} v_n`,
`H v_n = 2n v_n`. -/
noncomputable def vermaAction (q : kˣ) : GeneratorH → Module.End k (ℕ → k)
  | .E =>
    { toFun := vermaShift
      map_add' := fun v w => funext fun n => by cases n <;> simp [vermaShift]
      map_smul' := fun a v => funext fun n => by cases n <;> simp [vermaShift] }
  | .F => LinearMap.pi fun n => vermaCoeff q (n + 1) • LinearMap.proj (n + 1)
  | .K => LinearMap.pi fun n => ((q : k) ^ (2 * n)) • LinearMap.proj n
  | .Kinv => LinearMap.pi fun n => ((q : k)⁻¹ ^ (2 * n)) • LinearMap.proj n
  | .H => LinearMap.pi fun n => (2 * (n : k)) • LinearMap.proj n

theorem vermaE_zero (v : ℕ → k) : vermaAction q .E v 0 = 0 := rfl

theorem vermaE_succ (v : ℕ → k) (n : ℕ) : vermaAction q .E v (n + 1) = v n := rfl

theorem vermaF_apply (v : ℕ → k) (n : ℕ) :
    vermaAction q .F v n = vermaCoeff q (n + 1) * v (n + 1) := rfl

theorem vermaK_apply (v : ℕ → k) (n : ℕ) : vermaAction q .K v n = (q : k) ^ (2 * n) * v n := rfl

theorem vermaKinv_apply (v : ℕ → k) (n : ℕ) :
    vermaAction q .Kinv v n = (q : k)⁻¹ ^ (2 * n) * v n := rfl

theorem vermaH_apply (v : ℕ → k) (n : ℕ) : vermaAction q .H v n = 2 * (n : k) * v n := rfl

/-- The Verma-type operators satisfy the nine relations of `U_q^H sl(2)`, for every unit `q`. -/
theorem vermaAction_respects ⦃a b : FreeAlgebra k GeneratorH⦄ (h : UnrolledRel k q a b) :
    FreeAlgebra.lift k (vermaAction q) a = FreeAlgebra.lift k (vermaAction q) b := by
  have hpow : ∀ m : ℕ, (q : k) ^ m * (q : k)⁻¹ ^ m = 1 := fun m => by
    rw [← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow]
  cases h <;> refine LinearMap.ext fun v => funext fun n => ?_ <;> rcases n with _ | n <;>
    simp only [map_mul, map_sub, map_smul, map_neg, map_one, FreeAlgebra.lift_ι_apply,
      Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      Module.End.one_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      vermaE_zero, vermaE_succ, vermaF_apply, vermaK_apply, vermaKinv_apply, vermaH_apply,
      Units.val_inv_eq_inv_val, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul,
      pow_zero, sub_self, one_mul] <;>
    first
    | ring1
    | (simp only [vermaCoeff]; ring1)
    | linear_combination v (n + 1) * hpow (2 * (n + 1))
    | linear_combination (q : k) ^ 2 * v n * hpow (2 * n)
    | linear_combination (q : k)⁻¹ ^ 2 * vermaCoeff q (n + 1 + 1) * v (n + 1 + 1) *
        hpow (2 * (n + 1))

/-- The Verma-type representation of `U_q^H sl(2)` on `ℕ → k`. -/
noncomputable def vermaRep (q : kˣ) : Unrolled k q →ₐ[k] Module.End k (ℕ → k) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (vermaAction q), vermaAction_respects⟩

theorem vermaRep_gen (g : GeneratorH) : vermaRep q (gen g) = vermaAction q g := by
  rw [vermaRep, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The lowest vector `v_0`. -/
def vermaBase : ℕ → k := fun n => if n = 0 then 1 else 0

theorem vermaAction_E_pow (m : ℕ) :
    (vermaAction q .E ^ m) vermaBase = fun n => if n = m then (1 : k) else 0 := by
  induction m with
  | zero => rw [pow_zero, Module.End.one_apply]; rfl
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    funext n
    rcases n with _ | n
    · rw [vermaE_zero, if_neg (by omega)]
    · rw [vermaE_succ]
      show (if n = m then (1 : k) else 0) = if n + 1 = m + 1 then 1 else 0
      split_ifs <;> first | rfl | omega

/-- `E^r ≠ 0` in `U_q^H sl(2)`, for every `r`, field `k` and unit `q` (unlike in the restricted
quotient): `E^r v_0 = v_r` on the Verma-type module. -/
theorem gen_E_pow_ne_zero (r : ℕ) : (gen .E : Unrolled k q) ^ r ≠ 0 := by
  intro h
  have h' := congrFun (LinearMap.congr_fun (congrArg (vermaRep q) h) vermaBase) r
  rw [map_pow, vermaRep_gen, vermaAction_E_pow, map_zero] at h'
  simp at h'

/-- The generators on `k`: `E, F ↦ 0`, `K, K⁻¹ ↦ ε`, `H ↦ a`. -/
def charAction (ε a : k) : GeneratorH → k
  | .E => 0
  | .F => 0
  | .K => ε
  | .Kinv => ε
  | .H => a

theorem charAction_respects {ε : k} (hε : ε * ε = 1) (a : k) ⦃x y : FreeAlgebra k GeneratorH⦄
    (h : UnrolledRel k q x y) :
    FreeAlgebra.lift k (charAction ε a) x = FreeAlgebra.lift k (charAction ε a) y := by
  cases h <;> simp [charAction, hε, mul_comm]

/-- The one-dimensional module with `K = K⁻¹ = ε` (`ε² = 1`) and `H = a`. -/
noncomputable def character {ε : k} (hε : ε * ε = 1) (a : k) : Unrolled k q →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (charAction ε a), charAction_respects hε a⟩

theorem character_gen {ε : k} (hε : ε * ε = 1) (a : k) (g : GeneratorH) :
    character (q := q) hε a (gen g) = charAction ε a g := by
  rw [character, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- For `q² ≠ 1`, `K` acts by `±1` on every one-dimensional module: `[E, F] = 0` there, so
`K = K⁻¹`. -/
theorem map_K_sq_eq_one (hq : (q : k) ^ 2 ≠ 1) (χ : Unrolled k q →ₐ[k] k) :
    χ (gen .K) ^ 2 = 1 := by
  have h1 := sub_qinv_ne_zero hq
  have e := congrArg χ (E_comm_F (q := q))
  have u := congrArg χ (K_mul_Kinv (q := q))
  simp only [map_sub, map_mul, map_smul, map_one, smul_eq_mul] at e u
  rw [mul_comm (χ (gen .E)), sub_self, eq_comm, mul_eq_zero, inv_eq_zero] at e
  rcases e with e | e
  · exact absurd e h1
  · rw [sq]; nth_rewrite 2 [sub_eq_zero.mp e]; exact u

/-- `K` is not a function of `H`: in characteristic `≠ 2`, for every scalar `a` there are two
one-dimensional modules with `H = a` on which `K` acts by `1` and by `−1`. -/
theorem K_H_independent (h2 : (2 : k) ≠ 0) (a : k) :
    ∃ χ₁ χ₂ : Unrolled k q →ₐ[k] k,
      χ₁ (gen .H) = a ∧ χ₂ (gen .H) = a ∧ χ₁ (gen .K) ≠ χ₂ (gen .K) := by
  refine ⟨character (mul_one (1 : k)) a, character (by ring : (-1 : k) * -1 = 1) a,
    character_gen _ _ _, character_gen _ _ _, ?_⟩
  rw [character_gen, character_gen]
  intro h
  simp only [charAction] at h
  exact h2 (by linear_combination h)

/-- `gen g` is the class of the free generator `g` (Mathlib's `RingQuot.mkAlgHom`). -/
theorem gen_eq_mkAlgHom (g : GeneratorH) :
    (gen g : Unrolled k q) = RingQuot.mkAlgHom k (UnrolledRel k q) (FreeAlgebra.ι k g) := rfl

theorem toRestricted_mkAlgHom (r : ℕ) (x : FreeAlgebra k GeneratorH) :
    toRestricted r (RingQuot.mkAlgHom k (UnrolledRel k q) x) =
      RingQuot.mkAlgHom k (RestrictedRel k q r) x := by
  rw [toRestricted, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `toRestricted r` is Mathlib's `RingQuot.liftAlgHom` of the quotient map of the free algebra
onto `Restricted k q r`. -/
theorem toRestricted_liftAlgHom_symm (r : ℕ) :
    ((RingQuot.liftAlgHom k).symm (toRestricted (q := q) r)).1 =
      RingQuot.mkAlgHom k (RestrictedRel k q r) := by
  rw [toRestricted, Equiv.symm_apply_apply]

/-- Each generator goes to the generator of the same name. -/
theorem toRestricted_gen (r : ℕ) (g : GeneratorH) :
    toRestricted r (gen g : Unrolled k q) = Restricted.gen g :=
  toRestricted_mkAlgHom r _

theorem toRestricted_surjective (r : ℕ) :
    Function.Surjective (toRestricted (k := k) (q := q) r) := by
  intro y
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (RestrictedRel k q r) y
  exact ⟨RingQuot.mkAlgHom k (UnrolledRel k q) x, toRestricted_mkAlgHom r x⟩

/-- The quotient map is never injective: it kills `E^r ≠ 0`. -/
theorem toRestricted_not_injective (r : ℕ) :
    ¬ Function.Injective (toRestricted (k := k) (q := q) r) := by
  intro hinj
  apply gen_E_pow_ne_zero (k := k) (q := q) r
  apply hinj
  have h := RingQuot.mkAlgHom_rel k (RestrictedRel.ePow (k := k) (q := q) (r := r))
  rw [map_pow, map_zero] at h
  rw [map_pow, toRestricted_gen, map_zero]
  exact h

/-- `Δ` on the generators. -/
noncomputable def comulAction : GeneratorH → Unrolled k q ⊗[k] Unrolled k q
  | .E => 1 ⊗ₜ gen .E + gen .E ⊗ₜ gen .K
  | .F => gen .Kinv ⊗ₜ gen .F + gen .F ⊗ₜ 1
  | .K => gen .K ⊗ₜ gen .K
  | .Kinv => gen .Kinv ⊗ₜ gen .Kinv
  | .H => gen .H ⊗ₜ 1 + 1 ⊗ₜ gen .H

/-- `S` on the generators, in the opposite algebra. -/
noncomputable def antipodeAction : GeneratorH → (Unrolled k q)ᵐᵒᵖ
  | .E => .op ((-1 : k) • (gen .E * gen .Kinv))
  | .F => .op ((-1 : k) • (gen .K * gen .F))
  | .K => .op (gen .Kinv)
  | .Kinv => .op (gen .K)
  | .H => .op ((-1 : k) • gen .H)

/-- `Δ` respects the nine relations. -/
theorem comulAction_respects ⦃a b : FreeAlgebra k GeneratorH⦄ (h : UnrolledRel k q a b) :
    FreeAlgebra.lift k (comulAction (q := q)) a = FreeAlgebra.lift k comulAction b := by
  cases h <;>
  simp only [map_mul, map_sub, map_smul, map_one, FreeAlgebra.lift_ι_apply, comulAction,
    mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    H_mul_K, H_mul_Kinv, H_comm_E', H_comm_F', E_comm_F', K_mul_Kinv, Kinv_mul_K, mul_K_mul_Kinv,
    K_E_Kinv, E_mul_Kinv, K_mul_F, tmul_add, add_tmul, tmul_sub, sub_tmul,
    tmul_smul, ← smul_tmul', ← neg_smul, smul_add, smul_sub, smul_smul, smul_mul_assoc,
    qinv_sq_mul_q_sq, one_smul, Algebra.TensorProduct.one_def] <;>
  abel1!

/-- `S` respects the nine relations (as an algebra map to the opposite algebra). -/
theorem antipodeAction_respects ⦃a b : FreeAlgebra k GeneratorH⦄ (h : UnrolledRel k q a b) :
    FreeAlgebra.lift k (antipodeAction (q := q)) a = FreeAlgebra.lift k antipodeAction b := by
  apply MulOpposite.unop_injective
  cases h <;>
  simp only [map_mul, map_sub, map_smul, map_neg, map_one, FreeAlgebra.lift_ι_apply,
    antipodeAction, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_sub,
    MulOpposite.unop_neg, MulOpposite.unop_smul, MulOpposite.unop_one, ← mul_assoc, add_mul,
    smul_mul_assoc, mul_smul_comm, H_mul_K, H_mul_Kinv, H_comm_E', E_comm_F', K_mul_Kinv,
    Kinv_mul_K, mul_Kinv_mul_K, K_E_Kinv, K_F_Kinv, mul_Kinv_mul_H, mul_H_mul_F, K_F_E_Kinv] <;>
  module

/-- The comultiplication of `U_q^H sl(2)`. -/
noncomputable def comulHom : Unrolled k q →ₐ[k] Unrolled k q ⊗[k] Unrolled k q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k comulAction, comulAction_respects⟩

/-- The antipode of `U_q^H sl(2)`. -/
noncomputable def antipodeHom : Unrolled k q →ₐ[k] (Unrolled k q)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k antipodeAction, antipodeAction_respects⟩

theorem comulHom_gen (g : GeneratorH) : comulHom (gen g : Unrolled k q) = comulAction g := by
  rw [comulHom, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem antipodeHom_gen (g : GeneratorH) :
    antipodeHom (gen g : Unrolled k q) = antipodeAction g := by
  rw [antipodeHom, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `U_q^H sl(2)` carries BCGP's Hopf structure, for every field `k` and unit `q`: the
comultiplication, the counit (the one-dimensional module `ε = 1`, `H = 0`) and the antipode. -/
theorem nonempty_hopfStructure : Nonempty (Unrolled.HopfStructure k q) :=
  ⟨{ comul := comulHom
     counit := character (mul_one (1 : k)) 0
     antipode := antipodeHom
     comul_E := comulHom_gen .E
     comul_F := comulHom_gen .F
     comul_K := comulHom_gen .K
     comul_Kinv := comulHom_gen .Kinv
     comul_H := comulHom_gen .H
     counit_E := character_gen _ _ .E
     counit_F := character_gen _ _ .F
     counit_K := character_gen _ _ .K
     counit_Kinv := character_gen _ _ .Kinv
     counit_H := character_gen _ _ .H
     antipode_E := (antipodeHom_gen .E).trans
       (congrArg MulOpposite.op (neg_one_smul k (gen .E * gen .Kinv : Unrolled k q)))
     antipode_F := (antipodeHom_gen .F).trans
       (congrArg MulOpposite.op (neg_one_smul k (gen .K * gen .F : Unrolled k q)))
     antipode_K := antipodeHom_gen .K
     antipode_Kinv := antipodeHom_gen .Kinv
     antipode_H := (antipodeHom_gen .H).trans
       (congrArg MulOpposite.op (neg_one_smul k (gen .H : Unrolled k q))) }⟩

/-- The Hopf structure at `k = ℚ`, `q = 2` (generic: `q² ≠ 1`). This instantiates the Hopf
algebra structure asserted in §2.1 of the source (the source's parameters are `k = ℂ`,
`q = e^{πi/r}`; see `nonempty_hopfStructure_complex`). -/
theorem nonempty_hopfStructure_rat :
    Nonempty (Unrolled.HopfStructure ℚ (Units.mk0 (2 : ℚ) two_ne_zero)) :=
  nonempty_hopfStructure

/-- The Hopf structure at the source's parameters `k = ℂ`, `q = e^{πi/r}` with `r = 3`
(`q² = e^{2πi/3} ≠ 1`). This instantiates the Hopf algebra structure asserted in the source at
its own parameters. -/
theorem nonempty_hopfStructure_complex :
    Nonempty (Unrolled.HopfStructure ℂ
      (Units.mk0 (Complex.exp (Real.pi * Complex.I / 3)) (Complex.exp_ne_zero _))) :=
  nonempty_hopfStructure

/-- Two algebra maps out of `U_q^H sl(2)` agreeing on the five generators are equal. -/
theorem algHom_ext_gen {B : Type*} [Semiring B] [Algebra k B] (f g : Unrolled k q →ₐ[k] B)
    (h : ∀ x, f (gen x) = g (gen x)) : f = g :=
  RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext h))

/-- There is at most one Hopf structure on `U_q^H sl(2)`: comultiplication, counit and antipode are
algebra maps, so their values on the generators determine them. -/
theorem subsingleton_hopfStructure : Subsingleton (Unrolled.HopfStructure k q) := by
  refine ⟨fun h h' => ?_⟩
  have e1 : h.comul = h'.comul := algHom_ext_gen _ _ fun g => by
    cases g <;> simp only [HopfStructure.comul_E, HopfStructure.comul_F, HopfStructure.comul_K,
      HopfStructure.comul_Kinv, HopfStructure.comul_H]
  have e2 : h.counit = h'.counit := algHom_ext_gen _ _ fun g => by
    cases g <;> simp only [HopfStructure.counit_E, HopfStructure.counit_F,
      HopfStructure.counit_K, HopfStructure.counit_Kinv, HopfStructure.counit_H]
  have e3 : h.antipode = h'.antipode := algHom_ext_gen _ _ fun g => by
    cases g <;> simp only [HopfStructure.antipode_E, HopfStructure.antipode_F,
      HopfStructure.antipode_K, HopfStructure.antipode_Kinv, HopfStructure.antipode_H]
  cases h; cases h'; cases e1; cases e2; cases e3; rfl

/-- The left counit law `(ε ⊗ id) ∘ Δ = id`, for every Hopf structure on `U_q^H sl(2)`: checked on
the generators from the pinned values. -/
theorem HopfStructure.lid_counit_comul (h : Unrolled.HopfStructure k q) :
    (Algebra.TensorProduct.lid k (Unrolled k q)).toAlgHom.comp
      ((Algebra.TensorProduct.map h.counit (AlgHom.id k _)).comp h.comul) = AlgHom.id k _ :=
  algHom_ext_gen _ _ fun g => by
    cases g <;> simp [h.comul_E, h.comul_F, h.comul_K, h.comul_Kinv, h.comul_H, h.counit_E,
      h.counit_F, h.counit_K, h.counit_Kinv, h.counit_H]

end QuantumSl2.Unrolled
