/-
Tests for the quotient map onto the restricted unrolled quantum group of `sl(2)`.
-/
import Canon.Published2.UnrolledSl2.Restriction

/-!
# Tests for `Published2.UnrolledSl2.toRestricted`

The map is characterised by the maps that factor through it.  That it is not injective is read off a
representation of the unrolled quantum group on the functions on the integers, in which `E` moves
every function one step to the right.
-/

namespace Published2.UnrolledSl2.RestrictionSanity

open QuantumSl2 Restricted
open QuantumGroup.UnrolledSl2 (E F K Kinv H)

variable {k : Type*} [Field k] {q : kˣ} {r : ℕ}

/-- Value. The quotient map carries generators to generators. -/
theorem toRestricted_generators :
    toRestricted k q r E = gen .E ∧ toRestricted k q r F = gen .F ∧ toRestricted k q r K = gen .K ∧
      toRestricted k q r Kinv = gen .Kinv ∧ toRestricted k q r H = gen .H := by
  simp [toRestricted]

/-- Value. The map is surjective. -/
theorem toRestricted_surjective : Function.Surjective (toRestricted k q r) := by
  obtain ⟨hE, hF, hK, hK', hH⟩ := toRestricted_generators (q := q) (r := r)
  intro a
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (RestrictedRel k q r) a
  induction x using FreeAlgebra.induction with
  | grade0 c => exact ⟨algebraMap _ _ c, by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | grade1 g =>
    cases g
    exacts [⟨E, hE⟩, ⟨F, hF⟩, ⟨K, hK⟩, ⟨Kinv, hK'⟩, ⟨H, hH⟩]
  | mul x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' * y', by rw [map_mul, map_mul, hx, hy]⟩
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩

/-- Value. A map of algebras on the unrolled quantum group factors through the quotient map, in one
way, if and only if it kills `E ^ r` and `F ^ r`. -/
theorem existsUnique_comp_eq_iff {B : Type*} [Ring B] [Algebra k B]
    (φ : QuantumGroup.UnrolledSl2 k q →ₐ[k] B) :
    (∃! ψ : Restricted k q r →ₐ[k] B, ψ.comp (toRestricted k q r) = φ) ↔
      φ E ^ r = 0 ∧ φ F ^ r = 0 := by
  obtain ⟨hE, hF, hK, hK', hH⟩ := toRestricted_generators (q := q) (r := r)
  constructor
  · rintro ⟨ψ, rfl, -⟩
    simp only [AlgHom.comp_apply, hE, hF, ← map_pow, E_pow, F_pow, map_zero, and_self]
  · rintro ⟨h1, h2⟩
    refine ⟨Restricted.lift (fun g ↦ φ (match g with
      | .E => E | .F => F | .K => K | .Kinv => Kinv | .H => H)) ?_, ?_, ?_⟩
    · rintro _ _ (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;>
        simp only [map_mul, map_sub, map_smul, map_pow, map_one, map_zero, map_neg,
          FreeAlgebra.lift_ι_apply] <;>
        simp only [← map_mul, ← map_sub, ← map_smul, ← map_neg, ← map_pow]
      · rw [QuantumGroup.UnrolledSl2.H_mul_K]
      · rw [QuantumGroup.UnrolledSl2.H_mul_Kinv]
      · rw [QuantumGroup.UnrolledSl2.H_mul_E_sub]
      · rw [QuantumGroup.UnrolledSl2.H_mul_F_sub, neg_smul]
      · rw [QuantumGroup.UnrolledSl2.K_mul_Kinv, map_one]
      · rw [QuantumGroup.UnrolledSl2.Kinv_mul_K, map_one]
      · rw [QuantumGroup.UnrolledSl2.K_mul_E_mul_Kinv]
      · rw [QuantumGroup.UnrolledSl2.K_mul_F_mul_Kinv, Units.val_inv_eq_inv_val]
      · rw [QuantumGroup.UnrolledSl2.E_mul_F_sub, Units.val_inv_eq_inv_val]
      · rw [map_pow, h1]
      · rw [map_pow, h2]
    · apply QuantumGroup.UnrolledSl2.hom_ext <;>
        simp only [AlgHom.comp_apply, hE, hF, hK, hK', hH, lift_gen]
    · rintro ψ rfl
      refine algHom_ext_gen fun g ↦ ?_
      cases g <;> simp only [lift_gen, AlgHom.comp_apply, hE, hF, hK, hK', hH]

/-- The operator on the functions on the integers that moves a function by `s` and multiplies it by
the function `c`. -/
private def weightedShift (c : ℤ → k) (s : ℤ) : Module.End k (ℤ → k) where
  toFun f i := c i * f (i - s)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

private theorem weightedShift_mul (c c' : ℤ → k) (s s' : ℤ) :
    weightedShift c s * weightedShift c' s' =
      weightedShift (fun i ↦ c i * c' (i - s)) (s + s') := by
  ext f i
  simp [weightedShift, mul_assoc, sub_sub]

/-- The functions on the integers as a representation of the unrolled quantum group, in which `E` is
the shift by one step. -/
private noncomputable def shiftRep (q : kˣ) :
    QuantumGroup.UnrolledSl2 k q →ₐ[k] Module.End k (ℤ → k) := by
  have hq : (q : k) ≠ 0 := q.ne_zero
  refine QuantumGroup.UnrolledSl2.lift (weightedShift 1 1)
    (weightedShift (fun i ↦ -((q : k) - (q : k)⁻¹)⁻¹ ^ 2 *
      ((q : k) ^ (i + 1) - (q : k) ^ (-(i + 1))) * ((q : k) ^ i - (q : k) ^ (-i))) (-1))
    (weightedShift (fun i ↦ (q : k) ^ (2 * i)) 0) (weightedShift (fun i ↦ (q : k) ^ (-(2 * i))) 0)
    (weightedShift (fun i ↦ 2 * i) 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine LinearMap.ext fun f ↦ funext fun i ↦ ?_ <;>
    simp only [weightedShift, Module.End.mul_apply, Module.End.one_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.one_apply, smul_eq_mul, one_mul, sub_zero, sub_neg_eq_add, Int.cast_sub, Int.cast_add,
      Int.cast_one]
  · ring
  · ring
  · ring
  · ring
  all_goals
    obtain ⟨x, hx⟩ : ∃ x, (q : k) ^ i = x := ⟨_, rfl⟩
    have hx0 : x ≠ 0 := hx ▸ zpow_ne_zero i hq
    have e1 : (q : k) ^ (i + 1) = x * q := by rw [zpow_add_one₀ hq, hx]
    have e2 : (q : k) ^ (i - 1) = x * (q : k)⁻¹ := by rw [zpow_sub_one₀ hq, hx]
    have e3 : (q : k) ^ (2 * i) = x ^ 2 := by rw [mul_comm, zpow_mul, hx, zpow_ofNat]
    have e4 : (q : k) ^ (2 * (i - 1)) = (x * (q : k)⁻¹) ^ 2 := by
      rw [mul_comm, zpow_mul, e2, zpow_ofNat]
    have e5 : (q : k) ^ (2 * (i + 1)) = (x * q) ^ 2 := by rw [mul_comm, zpow_mul, e1, zpow_ofNat]
    simp only [zpow_neg, sub_add_cancel, add_sub_cancel_right, e1, e2, e3, e4, e5, hx]
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · obtain ⟨d, hd⟩ : ∃ d, (q : k) - (q : k)⁻¹ = d := ⟨_, rfl⟩
    rcases eq_or_ne d 0 with h0 | h0
    · simp [hd, h0]
    · have h1 : x * q - (x * q)⁻¹ - (x * (q : k)⁻¹ - (x * (q : k)⁻¹)⁻¹) = (x + x⁻¹) * d := by
        rw [← hd]
        field_simp
        ring
      have h2 : d⁻¹ ^ 2 * d = d⁻¹ := by field_simp
      have h3 : (x - x⁻¹) * (x + x⁻¹) = x ^ 2 - (x ^ 2)⁻¹ := by
        field_simp
        ring
      rw [hd]
      linear_combination d⁻¹ ^ 2 * (x - x⁻¹) * f i * h1 + (x - x⁻¹) * (x + x⁻¹) * f i * h2 +
        d⁻¹ * f i * h3

/-- A failure. The quotient map is not injective: `E ^ r` is not zero in the unrolled quantum
group. -/
theorem not_injective_toRestricted : ¬ Function.Injective (toRestricted k q r) := by
  intro h
  have h1 : (E : QuantumGroup.UnrolledSl2 k q) ^ r = 0 := h (by
    rw [map_pow, toRestricted_generators.1, E_pow, map_zero])
  have h2 : ∀ n : ℕ, (weightedShift (1 : ℤ → k) 1) ^ n = weightedShift 1 n := by
    intro n
    induction n with
    | zero => ext f i; simp [weightedShift]
    | succ n ih => rw [pow_succ, ih, weightedShift_mul]; ext f i; simp [weightedShift]
  have h3 := congrArg (shiftRep q) h1
  rw [map_pow, shiftRep, QuantumGroup.UnrolledSl2.lift_E, h2, map_zero] at h3
  have h4 := congrFun (LinearMap.congr_fun h3 1) 0
  simp [weightedShift] at h4

end Published2.UnrolledSl2.RestrictionSanity
