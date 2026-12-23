/-
Proof of the quadruple dual formula for finite tensor categories.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.LeftDual
import Canon.Lemmas.TensorCat.RadfordFourth.QuadrupleDual
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.TensorCat.QuadrupleDual.Statements

/-!
# Proof of the quadruple dual formula

The formula itself is `TensorCat.exists_conjugation_iso_fourthDual`; here it is brought to the
bundled monoidal functors of the statement.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]

/-- **The quadruple dual formula**: a finite tensor category over a perfect field has a
distinguished invertible object `D`, simple, invertible and unique up to isomorphism, the quadruple
dual is an autoequivalence, and conjugation by `D` is monoidally the quadruple dual.

Route: the source reads the isomorphism off the value of the field theory of `C` on the Radford
bordism, by Theorem 3.2.4 and Lemma 2.4.3. Departure: no field theory is used, and neither is the
Deligne product `C ⊠ Cᵐᵖ` with the internal endomorphisms of the unit. The existence, simplicity and
invertibility of the socle of the projective cover of the unit are
`TensorCat.exists_invertible_socle` and `TensorCat.isIso_pairing_of_socle`, and the monoidal
isomorphism is `TensorCat.exists_conjugation_iso_fourthDual`. Both come from Serre traces on
projective objects, whose two partial traces give the twisted half-braiding of the value of the
Serre functor at the unit. Perfectness of the field is not used. -/
theorem exists_distinguishedInvertible_quadrupleDual_proved (k : Type w) [Field k]
    [PerfectField k] [Linear k C] [IsTensor k C] (hC : IsFiniteTensorCategory k C) :
    (∃ D : C, IsDistinguishedInvertible D) ∧
      (quadrupleDual C).toFunctor.IsEquivalence ∧
      ∀ D : C, IsDistinguishedInvertible D →
        Simple D ∧ IsInvertible D ∧
        (∀ D' : C, IsDistinguishedInvertible D' → Nonempty (D ≅ D')) ∧
        (∀ (E : C) [ExactPairing D E],
          Nonempty (conjugationFunctor D E ≅ quadrupleDual C)) ∧
        ∀ (E : C) [ExactPairing E D],
          Nonempty (doubleLeftDual C ≅
            .of ((doubleRightDual C).toFunctor ⋙ (conjugationFunctor E D).toFunctor)) := by
  have := hC.2
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have := isFiniteTensorCategory_of_isTensor k C
  have := simple_tensorUnit_of_isTensor k C
  let _ : (doubleDualFunctor C).Monoidal := (doubleRightDualCore C).toMonoidal
  have hδ : ∀ X Y : C, δ (doubleDualFunctor C) X Y = doubleDualTensorHom X Y := fun _ _ => rfl
  refine ⟨?_, ?_, fun D hD => ?_⟩
  · obtain ⟨P, p, hp⟩ := exists_isUniversalProjectiveCover_of_simple k (𝟙_ C)
    obtain ⟨D, -, -, i, -, -, hD, hi, hsoc⟩ := exists_invertible_socle k hp
    exact ⟨D, P, p, hp, i, hi, hsoc, fun _ _ _ h => h D i hD hi⟩
  · have := doubleDualFunctor_isEquivalence (C := C) fun _ => ⟨inferInstance⟩
    exact inferInstanceAs (doubleDualFunctor C ⋙ doubleDualFunctor C).IsEquivalence
  have hsimple : ∀ X : C, IsDistinguishedInvertible X → Simple X := by
    rintro X ⟨Q, q, hq, j, hj, hsocX, hminX⟩
    obtain ⟨Y, -, -, m, -, -, hY, hm, hsocY⟩ := exists_invertible_socle k hq
    obtain ⟨f, hf⟩ := hminX Y m hm hsocY
    obtain ⟨g, hg⟩ := hsocX Y m hY hm
    let d : X ≅ Y :=
      ⟨f, g, (cancel_mono j).1 (by simp [hf, hg]), (cancel_mono m).1 (by simp [hf, hg])⟩
    exact Simple.of_iso d
  have hs := hsimple D hD
  obtain ⟨P, p, hp, i, hi, hsoc, -⟩ := hD
  have hinv : IsInvertible D :=
    ⟨Dᘁ, inferInstance, (isIso_pairing_of_socle k hp D Dᘁ i hsoc).2,
      (isIso_pairing_of_socle k hp D Dᘁ i hsoc).1⟩
  have hconj : ∀ (E : C) [ExactPairing D E],
      Nonempty (conjugationFunctor D E ≅ quadrupleDual C) := fun E _ => by
    obtain ⟨hη, hε⟩ := isIso_pairing_of_socle k hp D E i hsoc
    obtain ⟨f, hf⟩ := exists_conjugation_iso_fourthDual k hδ hp D E i hsoc
    exact ⟨@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (conjugationFunctor D E) (quadrupleDual C) f hf⟩
  refine ⟨hs, hinv, ?_, hconj, fun E _ => ?_⟩
  · intro D' hD'
    have hs' := hsimple D' hD'
    obtain ⟨P', p', hp', i', hi', hsoc', -⟩ := hD'
    have := CategoryTheory.IsFiniteAbelian.finiteDimensional_hom (k := k) P P
    obtain ⟨e, -⟩ := hp.nonempty_iso k hp'
    exact nonempty_iso_of_socle i' (i ≫ e.hom) hsoc'
  · obtain ⟨hη, hε⟩ := hinv.isIso_leftPairing E
    exact nonempty_doubleLeftDual_iso E D (hconj E)

end TensorCat
