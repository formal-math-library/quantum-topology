import Canon.RepresentationTheory.Modular.Block
import Canon.RepresentationTheory.Modular.Block.Sanity
import Mathlib.NumberTheory.Padics.RingHoms


open MonoidAlgebra

namespace RT.Witnesses.RepresentationTheory.Modular.Block

local notation "C₂" => Multiplicative (ZMod 2)
local notation "t₂" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

noncomputable abbrev red : ℤ_[2] →+* ZMod 2 := PadicInt.toZMod

theorem t_ne_one : t₂ ≠ 1 := by decide

theorem t_mul_t : t₂ * t₂ = 1 := by decide

theorem decomp {R : Type*} [CommRing R] (f : R[C₂]) :
    f = single 1 (f.coeff 1) + single t₂ (f.coeff t₂) := by
  classical
  ext g
  rcases multiplicative_zmodTwo_eq_one_or g with rfl | rfl <;>
    simp [coeff_add, coeff_single, t_ne_one.symm]

theorem coeff_decomp {R : Type*} [CommRing R] (a b : R) :
    (single 1 a + single t₂ b : R[C₂]).coeff 1 = a ∧
      (single 1 a + single t₂ b : R[C₂]).coeff t₂ = b := by
  classical
  simp [coeff_add, coeff_single, t_ne_one.symm]

theorem idem_eq_zero_or_one (f : ℤ_[2][C₂]) (hf : f * f = f) : f = 0 ∨ f = 1 := by
  rw [decomp f] at hf ⊢
  set a := f.coeff 1
  set b := f.coeff t₂
  have hsq : (single 1 a + single t₂ b : ℤ_[2][C₂]) * (single 1 a + single t₂ b) =
      single 1 (a * a + b * b) + single t₂ (a * b + b * a) := by
    rw [add_mul, mul_add, mul_add, single_mul_single, single_mul_single, single_mul_single,
      single_mul_single, one_mul, mul_one, one_mul, t_mul_t, single_add, single_add]
    abel
  rw [hsq] at hf
  have h1 := congrArg (fun x => x.coeff 1) hf
  have h2 := congrArg (fun x => x.coeff t₂) hf
  simp only [(coeff_decomp _ _).1, (coeff_decomp _ _).2] at h1 h2
  have hb : b = 0 := by
    have h2a : b * (2 * a - 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h2a with h | h
    · exact h
    · exfalso
      have := congrArg red h
      rw [map_sub, map_mul, map_one, map_zero, map_ofNat] at this
      revert this; generalize red a = x; revert x; decide
  rw [hb, mul_zero, add_zero] at h1
  rw [hb, single_zero, add_zero]
  rcases mul_eq_zero.1 (show a * (a - 1) = 0 by linear_combination h1) with h | h
  · left; rw [h, single_zero]
  · right; rw [sub_eq_zero.1 h]; rfl

theorem brauerMap_one_ne_zero :
    brauerMap (⊤ : Subgroup C₂) (Subgroup.centralizer ((⊤ : Subgroup C₂) : Set C₂))
      (1 : (ZMod 2)[C₂]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => x.coeff 1) h
  simp only [coeff_brauerMap, OneMemClass.coe_one, Subgroup.one_mem, if_true,
    coeff_one_one] at h1
  exact one_ne_zero h1

theorem src1 :
    IsSourceIdempotent red (1 : ℤ_[2][C₂]) ⊤ 1 1 where
  mul_block := one_mul _
  fixed _ _ := by rw [mul_one, one_mul]
  isIdempotentElem := IsIdempotentElem.one
  ne_zero := one_ne_zero
  primitive j _ _ hj _ _ := idem_eq_zero_or_one j hj.eq
  brauer_ne_zero := by rw [map_one]; exact brauerMap_one_ne_zero
  brauer_mul := mul_one _

end RT.Witnesses.RepresentationTheory.Modular.Block
