import Canon.Skein.CharacterVariety.Scheme

namespace Skein

open Matrix
open scoped MatrixGroups

/-- Conjugating a `2 × 2` matrix by `e P`, for a unit scalar `e` and an invertible `P`, is the
same as conjugating it by `P`: scalars act trivially by conjugation.
Catalogue: qt-def-sl2-c-character-scheme. -/
theorem smul_conj_eq_conj {S : Type*} [CommRing S] (e : Sˣ) (P M : Matrix (Fin 2) (Fin 2) S)
    (hP : IsUnit P.det) : ((e : S) • P)⁻¹ * M * ((e : S) • P) = P⁻¹ * M * P := by
  have hinv : ((e : S) • P)⁻¹ = ((e⁻¹ : Sˣ) : S) • P⁻¹ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hP,
        Units.inv_mul, one_smul])
  rw [hinv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul,
    one_smul]

variable (π : Type*) [Group π]

/-- Every `A ∈ GL₂(ℂ)` acts on `Rep_2^ℂ(π)` by conjugation as some `B ∈ SL₂(ℂ)` does: `A = c B`
with `c² = det A`, and conjugation by the scalar `c` is trivial.
Catalogue: qt-def-sl2-c-character-scheme. -/
theorem exists_SL2_conjAction_eq (A : GL (Fin 2) ℂ) :
    ∃ B : SL(2, ℂ), conjAction ℂ 2 π (SpecialLinearGroup.toGL B) = conjAction ℂ 2 π A := by
  have hA : IsUnit (A : Matrix (Fin 2) (Fin 2) ℂ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (A : Matrix (Fin 2) (Fin 2) ℂ).det two_pos
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hA.ne_zero (by rw [← hc]; ring)
  let B : SL(2, ℂ) := ⟨c⁻¹ • (A : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [det_smul, Fintype.card_fin, ← hc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc0)]⟩
  refine ⟨B, ?_⟩
  let f := algebraMap ℂ (SLRepRing ℂ 2 π)
  let w : (SLRepRing ℂ 2 π)ˣ := Units.map f.toMonoidHom (Units.mk0 c hc0)
  set U := GeneralLinearGroup.map f (SpecialLinearGroup.toGL B) with hU
  set V := GeneralLinearGroup.map f A with hV
  have hUV : (V : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 π)) = w • (U : Matrix _ _ _) := by
    ext i j
    rw [Matrix.smul_apply, Units.smul_def, hV, hU, GeneralLinearGroup.map_apply,
      GeneralLinearGroup.map_apply]
    change f (A i j) = f c * f (c⁻¹ * A i j)
    rw [← map_mul, mul_inv_cancel_left₀ hc0]
  have hUdet : IsUnit (U : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 π)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 U.isUnit
  refine congrArg SLRepRing.lift (MonoidHom.ext fun g => Subtype.ext ?_)
  change ((U⁻¹ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 π)) *
      (universalRep ℂ 2 π g : Matrix (Fin 2) (Fin 2) _) * (U : Matrix _ _ _) =
    ((V⁻¹ : GL (Fin 2) _) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 π)) *
      (universalRep ℂ 2 π g : Matrix (Fin 2) (Fin 2) _) * (V : Matrix _ _ _)
  rw [coe_units_inv, coe_units_inv, hUV, Units.smul_def]
  exact (smul_conj_eq_conj w _ _ hUdet).symm

/-- The universal character ring `Rep_2^ℂ(π)^{GL₂(ℂ)}` equals the ring `Rep_2^ℂ(π)^{SL₂(ℂ)}` of
elements fixed by conjugation by every `B ∈ SL₂(ℂ)`, since `GL₂(ℂ) = ℂ^* · SL₂(ℂ)` and the scalars
act trivially: the coordinate ring of `sl2CharacterScheme π` is `ℂ[Hom(π, SL₂(ℂ))]^{SL₂}`.
Catalogue: qt-def-sl2-c-character-scheme. -/
theorem characterRing_eq_iInf_SL2_d9 :
    characterRing ℂ 2 π = ⨅ B : SL(2, ℂ),
      AlgHom.equalizer (conjAction ℂ 2 π (SpecialLinearGroup.toGL B)) (AlgHom.id ℂ _) := by
  unfold characterRing
  refine le_antisymm (le_iInf fun B => iInf_le _ _) (le_iInf fun A => ?_)
  obtain ⟨B, hB⟩ := exists_SL2_conjAction_eq π A
  rw [← hB]
  exact iInf_le (fun B : SL(2, ℂ) =>
    AlgHom.equalizer (conjAction ℂ 2 π (SpecialLinearGroup.toGL B)) (AlgHom.id ℂ _)) B

/-- An element of `Rep_2^ℂ(π)` lies in the universal character ring exactly when conjugation by
every `B ∈ SL₂(ℂ)` fixes it.
Catalogue: qt-def-sl2-c-character-scheme. -/
theorem mem_characterRing_iff_SL2_d9 (r : SLRepRing ℂ 2 π) :
    r ∈ characterRing ℂ 2 π ↔
      ∀ B : SL(2, ℂ), conjAction ℂ 2 π (SpecialLinearGroup.toGL B) r = r := by
  rw [characterRing_eq_iInf_SL2_d9, Algebra.mem_iInf]
  rfl

end Skein
