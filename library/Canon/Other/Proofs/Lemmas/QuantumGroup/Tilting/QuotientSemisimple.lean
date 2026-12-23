import Canon.Other.Proofs.Lemmas.Category.Splitting.FamilyCongr
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.QuotientFusion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The simple objects and the dimension of the tilting quotient over the complex numbers

Let `A` be a finite set of dominant weights such that `T(n)` exists and has non-zero dimension for
`n` in `A` and every indecomposable tilting module with a maximal weight outside `A` has dimension
zero. Then the quotient of tilting modules is a fusion category whose simple objects are the
classes of the `T(n)`, and if their dimensions are real its dimension is not zero.

## Main statements

* `Canon.LusztigSpecialisation.exists_isFiniteSemisimpleSpherical_sphericalDim_ne_zero`
* `Canon.LusztigSpecialisation.exists_isFusionCategory_simples_tiltingQuotient`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.LusztigSpecialisation

variable {I : Type} {D : CartanDatum I} {ζ : ℂˣ}

/-- With finitely many classes of non-zero real dimension the quotient of tilting modules is finite
semisimple spherical of non-zero dimension. -/
theorem exists_isFiniteSemisimpleSpherical_sphericalDim_ne_zero (hD : D.IsFiniteType)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    (A : Set (I → ℕ)) [Finite A] :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    haveI := tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hD
    (∀ n ∈ A, ∃ T : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ T.obj n) →
    (∀ n ∈ A, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n → ∃ r : ℝ, r ≠ 0 ∧ catDim T = (r : ℂ) • 𝟙 _) →
    (∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj →
      IsMaximalWeight D ζ T.obj (fun i => (n i : ℤ)) → n ∉ A → catDim T = 0) →
    ∃ (_ : IsFiniteSemisimpleSpherical ℂ
        (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : Finite (SimpleClass (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))),
      sphericalDim ℂ (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) ≠ 0 := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  have hC := tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hD
  intro hex hreal hzero
  have hne : ∀ n ∈ A, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n → catDim T ≠ 0 := fun n hn T hT h0 => by
    obtain ⟨r, hr, h⟩ := hreal n hn T hT
    refine hr (Complex.ofReal_eq_zero.1 ((IsAdditiveSpherical.unit_bijective (k := ℂ)
      (C := (tiltingModules D ζ).FullSubcategory)).1 (a₂ := 0) ?_))
    show (r : ℂ) • 𝟙 (𝟙_ (tiltingModules D ζ).FullSubcategory) = (0 : ℂ) • 𝟙 _
    rw [← h, h0, zero_smul]
  obtain ⟨T, hT, hs⟩ := exists_isSplittingFamily_tiltingQuotient hD A hex hne hzero
  have := Fintype.ofFinite A
  have := IsAdditiveSpherical.toIsSpherical (k := ℂ) (C := (tiltingModules D ζ).FullSubcategory)
  have hQ : IsFiniteSemisimpleSpherical ℂ
      (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
    { toIsAdditiveSpherical := NegligibleQuotient.isAdditiveSpherical
      nondegenerate := NegligibleQuotient.isNondegenerateSpherical _
      exists_completeSimpleFamily := by
        classical
        exact ⟨_, _, (hs.of_equiv_iso (Fintype.equivFin A).symm
          fun _ => Iso.refl _).isCompleteSimpleFamily ℂ⟩ }
  have := hs.finite_simpleClass
  refine ⟨hQ, this, ?_⟩
  rw [hs.sphericalDim_eq]
  choose r hr0 hr using fun a : A => hreal a a.2 (T a) (hT a)
  have hq : ∀ a : A, qdim ℂ ((NegligibleQuotient.functor
      (tiltingModules D ζ).FullSubcategory).obj (T a)) = (r a : ℂ) := fun a =>
    endScalar_eq_iff.2 (congrArg (NegligibleQuotient.functor
      (tiltingModules D ζ).FullSubcategory).map (hr a))
  simp only [hq, ← Complex.ofReal_pow, ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero]
  have : Nonempty A := by
    obtain ⟨n, idx, u, v, huv⟩ := hs.exists_sum_eq_id (𝟙_ _)
    rcases n with _ | n
    · rw [Fintype.sum_empty] at huv
      exact absurd ((hQ.unit_bijective.1 (a₁ := 1) (a₂ := 0))
        ((one_smul ℂ _).trans (huv.symm.trans (zero_smul ℂ _).symm))) one_ne_zero
    · exact ⟨idx 0⟩
  exact (Finset.sum_pos (fun a _ => by have := hr0 a; positivity) Finset.univ_nonempty).ne'

/-- The quotient of tilting modules is a fusion category, and its simple objects are, without
repetition, the classes of the `T(n)` with `n` in `A`, each of which is unique up to
isomorphism. -/
theorem exists_isFusionCategory_simples_tiltingQuotient (hD : D.IsFiniteType)
    [(tiltingModules D ζ).IsMonoidal] [IsClosedUnderRightDuals (tiltingModules D ζ)]
    (A : Set (I → ℕ)) [Finite A] :
    letI := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
    letI := DualClosed.rightRigidCategory (tiltingModules D ζ)
    letI := DualClosed.pivotalCategory (tiltingModules D ζ)
    haveI := tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hD
    (∀ n ∈ A, ∃ T : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ T.obj n) →
    (∀ n ∈ A, ∀ T : (tiltingModules D ζ).FullSubcategory,
      IsHighestWeightTilting D ζ T.obj n → catDim T ≠ 0) →
    (∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      IsIndecomposableModule (LusztigSpecialisation D ζ) T.obj →
      IsMaximalWeight D ζ T.obj (fun i => (n i : ℤ)) → n ∉ A → catDim T = 0) →
    (∃ (_ : IsNormalMonoCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : IsNormalEpiCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasFiniteProducts (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasKernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (_ : HasCokernels (NegligibleQuotient (tiltingModules D ζ).FullSubcategory))
      (L : LeftRigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)),
      letI : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
      letI : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := { L with }
      IsFusionCategory ℂ (NegligibleQuotient (tiltingModules D ζ).FullSubcategory)) ∧
    (∀ n ∈ A, ∃ T : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ T.obj n ∧
      ∀ T' : (tiltingModules D ζ).FullSubcategory, IsHighestWeightTilting D ζ T'.obj n →
        Nonempty (T' ≅ T)) ∧
    (∀ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory), n ∈ A →
      IsHighestWeightTilting D ζ T.obj n →
      Simple ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj T)) ∧
    (∀ (n n' : I → ℕ) (T T' : (tiltingModules D ζ).FullSubcategory), n ∈ A → n' ∈ A →
      IsHighestWeightTilting D ζ T.obj n → IsHighestWeightTilting D ζ T'.obj n' →
      Nonempty ((NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj T ≅
        (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj T') → n = n') ∧
    (∀ S : (NegligibleQuotient (tiltingModules D ζ).FullSubcategory), Simple S →
      ∃ (n : I → ℕ) (T : (tiltingModules D ζ).FullSubcategory),
      n ∈ A ∧ IsHighestWeightTilting D ζ T.obj n ∧
      Nonempty (S ≅ (NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory).obj T)) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_pivotalElement (ζ := ζ) hD)
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  let := DualClosed.pivotalCategory (tiltingModules D ζ)
  have hC := tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hD
  intro hex hne hzero
  obtain ⟨T, hT, hs⟩ := exists_isSplittingFamily_tiltingQuotient hD A hex hne hzero
  have := Fintype.ofFinite A
  let F := NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory
  have key : ∀ (n : I → ℕ) (hn : n ∈ A) (U : (tiltingModules D ζ).FullSubcategory),
      IsHighestWeightTilting D ζ U.obj n → Nonempty (F.obj U ≅ F.obj (T ⟨n, hn⟩)) :=
    fun n hn U hU => (exists_iso_of_isHighestWeightTilting hD (hT ⟨n, hn⟩) hU).map F.mapIso
  refine ⟨exists_isFusionCategory_tiltingQuotient hD T hs,
    fun n hn => ⟨T ⟨n, hn⟩, hT ⟨n, hn⟩,
      fun U hU => exists_iso_of_isHighestWeightTilting hD (hT ⟨n, hn⟩) hU⟩,
    fun n U hn hU => ?_, fun n n' U U' hn hn' hU hU' he => ?_, fun S hS => ?_⟩
  · obtain ⟨e⟩ := key n hn U hU
    have := hs.simple ⟨n, hn⟩
    exact Simple.of_iso e
  · obtain ⟨e⟩ := he
    obtain ⟨a⟩ := key n hn U hU
    obtain ⟨b⟩ := key n' hn' U' hU'
    by_contra hne'
    refine hs.id_ne_zero ⟨n, hn⟩ ?_
    rw [← (a.symm ≪≫ e ≪≫ b).hom_inv_id,
      hs.eq_zero ⟨n, hn⟩ ⟨n', hn'⟩ (fun h => hne' (congrArg Subtype.val h)) (a.symm ≪≫ e ≪≫ b).hom,
      zero_comp]
  · obtain ⟨a, he⟩ := hs.exists_iso_of_simple S
    exact ⟨a, T a, a.2, hT a, he⟩

end Canon.LusztigSpecialisation

end
