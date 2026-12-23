/-
Tests for complex conjugation of hyperbolic 3-space.
-/
import Canon.Published2.Hyperbolic.Conjugation
import Canon.Lemmas.Hyperbolic.CommutingPair

/-!
# Tests for complex conjugation of hyperbolic 3-space
-/

namespace Published2.Hyperbolic.ConjugationSanity

open ComplexConjugate Matrix
open _root_.Hyperbolic

/-- `conjugation` is the reflection that the classification of the isometries of hyperbolic 3-space
is stated with. -/
theorem conjugation_eq_reflection : conjugation = reflection :=
  IsometryEquiv.ext fun _ => rfl

/-- `conjugation` is an involution. -/
theorem conjugation_conjugation (p : UpperHalfSpace) : conjugation (conjugation p) = p :=
  conjugation.left_inv p

/-- `conjugation` fixes the points above the real axis and no others. -/
theorem conjugation_eq_self_iff {p : UpperHalfSpace} : conjugation p = p ↔ p.z.im = 0 :=
  ⟨fun h => Complex.conj_eq_iff_im.1 (congrArg UpperHalfSpace.z h),
    fun h => UpperHalfSpace.ext (Complex.conj_eq_iff_im.2 h) rfl⟩

/-- `conjugation` reverses the orientation: it is the extension of no Möbius transformation. -/
theorem conjugation_notMem : conjugation ∉ orientationPreserving := by
  rw [conjugation_eq_reflection]
  exact reflection_notMem_orientationPreserving

/-- Conjugating the extension of a Möbius transformation by `conjugation` conjugates the entries of
its matrix. -/
theorem conjugation_moebius (A : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    conjugation (moebius A (conjugation p)) = moebius (A.map (starRingEnd ℂ)) p := by
  rw [conjugation_eq_reflection, ← reflection_mul_moebius_mul_reflection]
  rfl

/-- Together with the extensions of the Möbius transformations `conjugation` generates the group of
all isometries of hyperbolic 3-space. -/
theorem closure_insert_conjugation :
    Subgroup.closure (insert conjugation (orientationPreserving : Set _)) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun f => ?_
  have hmem (A : SpecialLinearGroup (Fin 2) ℂ) :
      moebius A ∈ Subgroup.closure (insert conjugation (orientationPreserving : Set _)) :=
    Subgroup.subset_closure (.inr ⟨A, rfl⟩)
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · exact hmem A
  · exact mul_mem (hmem A) (Subgroup.subset_closure (.inl conjugation_eq_reflection.symm))

end Published2.Hyperbolic.ConjugationSanity
