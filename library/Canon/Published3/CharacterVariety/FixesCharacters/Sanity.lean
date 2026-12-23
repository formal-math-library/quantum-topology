import Canon.Published3.CharacterVariety.FixesCharacters
import Canon.Lemmas.Links3.CharacterVariety.InversionTrace
import Mathlib.Tactic.NormNum

/-!
# Tests for the endomorphisms that fix the characters of a group

Inner automorphisms fix all characters. So does the automorphism of the free group of rank two that
inverts both generators, although it is not inner. The automorphism of the free group of rank three
that inverts the three generators, and the exchange of two free generators, do not.
-/

namespace Published3.CharacterVariety.FixesCharacters.Sanity

open Matrix

open scoped MatrixGroups

section General

variable {G : Type*} [Group G]

/-- Property: an inner automorphism fixes the characters. -/
theorem fixesCharacters_conj (h : G) : FixesCharacters (MulAut.conj h).toMonoidHom := by
  intro ρ
  funext g
  show (ρ (h * g * h⁻¹)).1.trace = (ρ g).1.trace
  rw [map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, ← map_mul,
    inv_mul_cancel, map_one, SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Property: the endomorphisms that fix the characters are closed under composition. -/
theorem fixesCharacters_comp {φ ψ : G →* G} (hφ : FixesCharacters φ) (hψ : FixesCharacters ψ) :
    FixesCharacters (φ.comp ψ) := fun ρ => by
  rw [← MonoidHom.comp_assoc, hψ, hφ]

/-- Property: the inverse of an automorphism that fixes the characters fixes them. -/
theorem fixesCharacters_symm {φ : G ≃* G} (hφ : FixesCharacters φ.toMonoidHom) :
    FixesCharacters φ.symm.toMonoidHom := fun ρ => by
  rw [← hφ (ρ.comp φ.symm.toMonoidHom)]
  congr 1
  ext g
  simp

/-- Property: an endomorphism fixes the characters exactly when composition with it is the identity
on the set of characters, read on the trace functions. -/
theorem fixesCharacters_iff_traceFunction {φ : G →* G} : FixesCharacters φ ↔
    ∀ g, _root_.CharacterVariety.traceFunction (φ g) =
      (_root_.CharacterVariety.traceFunction g : _root_.CharacterVariety.characterSet G → ℂ) := by
  constructor
  · rintro h g
    funext ⟨_, ρ, rfl⟩
    exact congrFun (h ρ) g
  · exact fun h ρ => funext fun g => congrFun (h g) ⟨_, ρ, rfl⟩

end General

section Free

/-- The endomorphism of a free group that inverts the generators. -/
def invert (α : Type*) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun s => (FreeGroup.of s)⁻¹

/-- Example: the automorphism of the free group of rank two that inverts both generators fixes the
characters. -/
theorem fixesCharacters_invert_bool : FixesCharacters (invert Bool) := by
  intro ρ
  funext g
  have h1 : ρ.comp (invert Bool) = FreeGroup.lift fun s => (ρ (FreeGroup.of s))⁻¹ :=
    FreeGroup.ext_hom _ _ fun s => by simp [invert]
  have h2 : ρ = FreeGroup.lift fun s => ρ (FreeGroup.of s) := FreeGroup.ext_hom _ _ fun s => by simp
  show ((ρ.comp (invert Bool)) g).1.trace = (ρ g).1.trace
  rw [h1, trace_lift_inv, ← h2]

/-- The automorphism that inverts both generators of the free group of rank two is not inner: it
moves the classes in the abelianisation. -/
theorem invert_bool_ne_conj (h : FreeGroup Bool) : invert Bool ≠ (MulAut.conj h).toMonoidHom := by
  intro e
  have h1 := congrArg (FreeGroup.lift fun _ : Bool => Multiplicative.ofAdd (1 : ℤ))
    (DFunLike.congr_fun e (FreeGroup.of true))
  simp only [invert, FreeGroup.lift_apply_of, map_inv, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, MulAut.conj_apply, map_mul, mul_inv_cancel_comm] at h1
  exact absurd h1 (by decide)

/-- Non-example: the automorphism of the free group of rank three that inverts the generators `x`,
`y`, `z` does not fix the characters: the traces of `x y z` and `x⁻¹ y⁻¹ z⁻¹` differ in general. -/
theorem not_fixesCharacters_invert_three : ¬ FixesCharacters (invert (Fin 3)) := by
  intro h
  let x : SL(2, ℂ) := ⟨!![1, 1; 0, 1], by simp⟩
  let y : SL(2, ℂ) := ⟨!![1, 0; 1, 1], by simp⟩
  let z : SL(2, ℂ) := ⟨!![2, 0; 0, 1 / 2], by simp⟩
  have h1 : (x⁻¹ * y⁻¹ * z⁻¹).1.trace = (x * y * z).1.trace := by
    have h2 := congrFun (h (FreeGroup.lift ![x, y, z]))
      (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)
    simpa [_root_.CharacterVariety.character, invert] using h2
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv] at h1
  have hx : x.1 = !![1, 1; 0, 1] := rfl
  have hy : y.1 = !![1, 0; 1, 1] := rfl
  have hz : z.1 = !![2, 0; 0, 1 / 2] := rfl
  rw [hx, hy, hz] at h1
  simp only [adjugate_fin_two_of, Matrix.mul_fin_two, trace_fin_two_of] at h1
  norm_num at h1

/-- Non-example: the exchange of the two generators of a free group of rank two does not fix the
characters. -/
theorem not_fixesCharacters_swap :
    ¬ FixesCharacters (FreeGroup.map not : FreeGroup Bool →* FreeGroup Bool) := by
  intro h
  let a : Bool → SL(2, ℂ) := fun b => cond b 1 (-1)
  have h1 := congrFun (h (FreeGroup.lift a)) (FreeGroup.of true)
  simp [_root_.CharacterVariety.character, a, Matrix.trace] at h1
  norm_num at h1

end Free

end Published3.CharacterVariety.FixesCharacters.Sanity
