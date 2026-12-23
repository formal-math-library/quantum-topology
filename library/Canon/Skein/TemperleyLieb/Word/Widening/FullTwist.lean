import Canon.Skein.TemperleyLieb.Word
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module


namespace FullTwistWidening

open TemperleyLieb

theorem e_mul_self {R : Type*} [CommRing R] (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    e R δ n i * e R δ n i = δ • e R δ n i := by
  have := RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R δ n) (Or.inl ⟨i, rfl, rfl⟩)
  simpa only [map_mul, map_smul, TemperleyLieb.e] using this

theorem fullTwist_two_eq {R : Type*} [CommRing R] (q : Rˣ) :
    fullTwist R 2 q = 1 + ((q : R) ^ 2 * (q - ↑q⁻¹)) • e R _ 2 ⟨0, by decide⟩ := by
  have hl : List.finRange (2 - 1) = [⟨0, by decide⟩] := rfl
  have hu := e_mul_self ((q : R) + ↑q⁻¹) 2 ⟨0, by decide⟩
  have hs : (q : R) ^ 2 * (q - ↑q⁻¹) = q * (q * (q + ↑q⁻¹)) - 2 * q := by
    linear_combination (-2 * (q : R)) * q.mul_inv
  rw [fullTwist, hl, hs]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sq, sub_mul,
    mul_sub, one_mul, smul_mul_assoc, mul_smul_comm, hu, smul_smul]
  module

def qTwo : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

theorem fullTwist_zmod_seven :
    fullTwist (ZMod 7) 2 qTwo = 1 - e (ZMod 7) _ 2 ⟨0, by decide⟩ := by
  have h : ((qTwo : ZMod 7) ^ 2 * (qTwo - ↑qTwo⁻¹)) = -1 := by decide
  rw [fullTwist_two_eq, h]
  module

theorem isEmpty_ringEquiv_complex : IsEmpty (ZMod 7 ≃+* ℂ) := by
  refine ⟨fun φ => ?_⟩
  have h : φ 7 = 7 := map_ofNat φ 7
  have h0 : (7 : ZMod 7) = 0 := by decide
  rw [h0, map_zero] at h
  norm_num at h

theorem fullTwist_two_complex (q : ℂ) (hq : q ≠ 0) :
    fullTwist ℂ 2 (Units.mk0 q hq) = 1 + (q ^ 2 * (q - q⁻¹)) • e ℂ _ 2 ⟨0, by decide⟩ :=
  fullTwist_two_eq (Units.mk0 q hq)

end FullTwistWidening
