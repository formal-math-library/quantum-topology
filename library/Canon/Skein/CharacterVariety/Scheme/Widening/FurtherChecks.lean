import Canon.Skein.CharacterVariety.Scheme
import Mathlib.Analysis.Complex.Polynomial.Basic

open Matrix
open scoped MatrixGroups

namespace Skein

/-- The centre of `SL₂(ℂ)` is `{I, -I}`: the values of a central representation.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  pp. 7–8, prose.
Catalogue: qt-def-central-character. -/
theorem mem_center_SL2_complex_iff (A : SL(2, ℂ)) :
    A ∈ Subgroup.center SL(2, ℂ) ↔ A = 1 ∨ A = -1 := by
  rw [SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, hA⟩
    rcases mul_self_eq_one_iff.1 ((sq r).symm.trans hr) with rfl | rfl
    · exact Or.inl (Subtype.ext (hA.symm.trans (map_one _)))
    · refine Or.inr (Subtype.ext (hA.symm.trans ?_))
      rw [map_neg, map_one, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2, map_one _⟩
    · refine ⟨-1, by norm_num, ?_⟩
      rw [map_neg, map_one, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]

/-- The centre of `SL₂(ℂ)` is `{I, -I}`, as a set.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  pp. 7–8, prose.
Catalogue: qt-def-central-character. -/
theorem center_SL2_complex :
    (Subgroup.center SL(2, ℂ) : Set SL(2, ℂ)) = {1, -1} := by
  ext A
  exact mem_center_SL2_complex_iff A

variable {π : Type*} [Group π]

namespace FurtherChecks

/-- Conjugating by `A u`, with `u` a scalar matrix, is conjugating by `A`.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 2, prose.
Catalogue: qt-def-sl2-c-character-scheme. -/
theorem conjRep_mul_scalar {S : Type*} [CommRing S] [Algebra ℂ S] (A u : GL (Fin 2) ℂ) (c : ℂ)
    (hu : (u : Matrix (Fin 2) (Fin 2) ℂ) = scalar (Fin 2) c) (ρ : π →* SL(2, S)) :
    conjRep (A * u) ρ = conjRep A ρ := by
  refine MonoidHom.ext fun g => Subtype.ext ?_
  change ((((GeneralLinearGroup.map (algebraMap ℂ S) (A * u))⁻¹ : GL (Fin 2) S) :
      Matrix (Fin 2) (Fin 2) S) * ρ g *
      (GeneralLinearGroup.map (algebraMap ℂ S) (A * u) : Matrix (Fin 2) (Fin 2) S)) =
    (((GeneralLinearGroup.map (algebraMap ℂ S) A)⁻¹ : GL (Fin 2) S) :
      Matrix (Fin 2) (Fin 2) S) * ρ g *
      (GeneralLinearGroup.map (algebraMap ℂ S) A : Matrix (Fin 2) (Fin 2) S)
  set U := GeneralLinearGroup.map (algebraMap ℂ S) u
  set A' := GeneralLinearGroup.map (algebraMap ℂ S) A
  have hU : (U : Matrix (Fin 2) (Fin 2) S) = scalar (Fin 2) (algebraMap ℂ S c) := by
    ext i j
    rw [GeneralLinearGroup.map_apply, hu, scalar_apply, scalar_apply, diagonal_apply,
      diagonal_apply]
    split_ifs <;> simp only [map_zero]
  have hcomm : ∀ X : Matrix (Fin 2) (Fin 2) S, X * (U : Matrix (Fin 2) (Fin 2) S) =
      (U : Matrix (Fin 2) (Fin 2) S) * X := fun X => by
    rw [hU]; exact (scalar_commute _ (fun _ => Commute.all _ _) X).eq.symm
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  calc ((U⁻¹ : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) * ((A'⁻¹ : GL (Fin 2) S) :
        Matrix (Fin 2) (Fin 2) S) * (ρ g : Matrix (Fin 2) (Fin 2) S) *
        ((A' : Matrix (Fin 2) (Fin 2) S) * (U : Matrix (Fin 2) (Fin 2) S))
      = ((U⁻¹ : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) *
        ((((A'⁻¹ : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) * (ρ g : Matrix (Fin 2) (Fin 2) S) *
          (A' : Matrix (Fin 2) (Fin 2) S)) * (U : Matrix (Fin 2) (Fin 2) S)) := by
        simp only [Matrix.mul_assoc]
    _ = ((U⁻¹ : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) * ((U : Matrix (Fin 2) (Fin 2) S) *
        (((A'⁻¹ : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S) * (ρ g : Matrix (Fin 2) (Fin 2) S) *
          (A' : Matrix (Fin 2) (Fin 2) S))) := by rw [hcomm]
    _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul]

/-- `GL₂(ℂ) = SL₂(ℂ) · ℂ^*`: every `A ∈ GL₂(ℂ)` is `B u` with `B ∈ SL₂(ℂ)` and `u` scalar.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 2, prose.
Catalogue: qt-def-sl2-c-character-scheme. -/
theorem exists_SL2_mul_scalar (A : GL (Fin 2) ℂ) :
    ∃ (B : SL(2, ℂ)) (u : GL (Fin 2) ℂ) (c : ℂ),
      (u : Matrix (Fin 2) (Fin 2) ℂ) = scalar (Fin 2) c ∧ A = SpecialLinearGroup.toGL B * u := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (A : Matrix (Fin 2) (Fin 2) ℂ).det two_pos
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  have hc0 : c ≠ 0 := by rintro rfl; exact hdet (by rw [← hc, zero_pow two_ne_zero])
  refine ⟨⟨c⁻¹ • (A : Matrix (Fin 2) (Fin 2) ℂ), by
      rw [det_smul, Fintype.card_fin, inv_pow, hc, inv_mul_cancel₀ hdet]⟩,
    ⟨scalar (Fin 2) c, scalar (Fin 2) c⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hc0, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]⟩, c, rfl, Units.ext ?_⟩
  change (A : Matrix (Fin 2) (Fin 2) ℂ) = c⁻¹ • (A : Matrix (Fin 2) (Fin 2) ℂ) * scalar (Fin 2) c
  rw [Matrix.smul_mul, ← (scalar_commute c (fun _ => Commute.all _ _) _).eq, scalar_apply,
    ← smul_eq_diagonal_mul, smul_smul, inv_mul_cancel₀ hc0, one_smul]

end FurtherChecks

/-- The universal character ring `characterRing ℂ 2 π`, defined as the `GL₂(ℂ)`-invariants of
`SLRepRing ℂ 2 π`, is the ring of `SL₂(ℂ)`-conjugation invariants `ℂ[Hom(π, SL₂)]^{SL₂}`:
`GL₂(ℂ) = ℂ^* · SL₂(ℂ)` and scalars act trivially.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 2, prose.
Catalogue: qt-def-sl2-c-character-scheme. -/
theorem characterRing_eq_iInf_SL2 (π : Type*) [Group π] :
    characterRing ℂ 2 π = ⨅ A : SL(2, ℂ),
      AlgHom.equalizer (conjAction ℂ 2 π (SpecialLinearGroup.toGL A)) (AlgHom.id ℂ _) := by
  refine le_antisymm (le_iInf fun B => iInf_le _ (SpecialLinearGroup.toGL B)) ?_
  intro f hf
  refine Algebra.mem_iInf.2 fun A => ?_
  obtain ⟨B, u, c, hu, rfl⟩ := FurtherChecks.exists_SL2_mul_scalar A
  have h := Algebra.mem_iInf.1 hf B
  rw [AlgHom.mem_equalizer] at h ⊢
  rw [conjAction, FurtherChecks.conjRep_mul_scalar _ u c hu]
  exact h

/-- `f ∈ ℂ[Hom(π, SL₂)]` lies in `characterRing ℂ 2 π` iff every `A ∈ SL₂(ℂ)` fixes it.
See more: Detcherry–Kalfagianni–Sikora, Kauffman bracket skein modules of small 3-manifolds,
  p. 2, prose.
Catalogue: qt-def-sl2-c-character-scheme. -/
theorem mem_characterRing_iff_SL2 (f : SLRepRing ℂ 2 π) :
    f ∈ characterRing ℂ 2 π ↔
      ∀ A : SL(2, ℂ), conjAction ℂ 2 π (SpecialLinearGroup.toGL A) f = f := by
  rw [characterRing_eq_iInf_SL2, Algebra.mem_iInf]
  exact forall_congr' fun A => AlgHom.mem_equalizer _ _ _

end Skein
