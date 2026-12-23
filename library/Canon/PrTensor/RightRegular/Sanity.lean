/-
Tests for the central algebras that are regular as modules over their target.
-/
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.ForgottenAction
import Canon.Lemmas.PrTensor.InflatedCentral
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.RightRestrictedRegular
import Canon.Lemmas.PrTensor.ZeroCentral
import Canon.PrTensor.RegularAlgebra
import Canon.PrTensor.RightRegular

/-!
# Tests for right regular central algebras

* The regular central algebra of a braided tensor category is right regular.
* A braided tensor category `B` is right regular as an algebra over the pair of the source of a
  braided functor into it and itself; so the representations of a group are right regular as an
  algebra over the vector spaces and themselves, though their left restriction is not an
  equivalence.
* The representations of the Klein four-group, over the representations of the group of signs by
  inflation, are not right regular, although inflation is fully faithful; nor are the vector spaces
  by the functor that forgets the action of a group, which is not full; nor is the zero algebra.
* An algebra whose tensor category is that of the target need not be right regular.
-/

namespace PrTensor.RightRegularSanity

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k]

/-- A regular central algebra structure is right regular. -/
theorem isRightRegular_toCentralAlg {A : BrTensCat k} (R : CentralAlg.Regular A) :
    R.toCentralAlg.IsRightRegular :=
  Functor.isEquivalence_of_iso (F := 𝟭 A.carrier) R.rightFunctorIso.symm

/-- The regular central algebra is right regular. -/
theorem isRightRegular_regular (A : BrTensCat k) : (CentralAlg.regular A).IsRightRegular :=
  isRightRegular_toCentralAlg (CentralAlg.Regular.canonical A)

/-- For a braided functor from `S` to `B`, the category `B` over `S` and itself is right
regular. -/
theorem isRightRegular_target (S B : BrTensCat k) (J : S.carrier ⥤ B.carrier) [J.Braided]
    (hJ : IsCocontinuousLinear k J) :
    (PrTensorLemmas.targetCentralAlg S B J hJ).IsRightRegular :=
  Functor.isEquivalence_of_iso (F := 𝟭 B.carrier)
    (PrTensorLemmas.sectRForgetIso (C' := B.carrier) J (𝟭 B.carrier)).symm

/-- The left restriction of that algebra is the functor `J`. -/
theorem nonempty_target_left_iso (S B : BrTensCat k) (J : S.carrier ⥤ B.carrier) [J.Braided]
    (hJ : IsCocontinuousLinear k J) :
    Nonempty ((PrTensorLemmas.targetCentralAlg S B J hJ).left ⋙
      Center.forget (PrTensorLemmas.targetCentralAlg S B J hJ).carrier ≅ J) :=
  ⟨PrTensorLemmas.sectLForgetIso (C' := B.carrier) J (𝟭 B.carrier)⟩

/-- **Example.**  The representations of the group of signs are right regular over the
vector spaces and themselves. -/
theorem isRightRegular_unit :
    (PrTensorLemmas.unitCentralAlg k ℤˣ).IsRightRegular :=
  @isRightRegular_target k _ (PrTensorLemmas.repBrTensCat k Unit)
    (PrTensorLemmas.repBrTensCat k ℤˣ) (Action.res (ModuleCat.{u} k) (1 : ℤˣ →* Unit))
    (TensorCat.FunctorExamples.resBraided (ModuleCat.{u} k) (1 : ℤˣ →* Unit))
    (PrTensorLemmas.isCocontinuousLinear_res k _)

/-- Restriction along a homomorphism of monoids that kills an element other than `1` is not
essentially surjective on representations: the representation on functions is not a
restriction. -/
theorem not_essSurj_res {G H : Type} [Monoid G] [Monoid H] (f : G →* H) {g : G} (hg : f g = 1)
    (hg1 : g ≠ 1) : ¬ (Action.res (ModuleCat.{u} k) f).EssSurj := by
  classical
  intro h
  obtain ⟨X, ⟨e⟩⟩ := h.mem_essImage (PrTensorLemmas.functionRep k G)
  have h0 : ((Action.res (ModuleCat.{u} k) f).obj X).ρ g = 𝟙 _ :=
    (congrArg X.ρ hg).trans X.ρ.map_one
  have h1 := e.hom.comm g
  rw [h0, Category.id_comp] at h1
  have h2 : (PrTensorLemmas.functionRep k G).ρ g = 𝟙 _ :=
    (cancel_epi e.hom.hom).1 (h1.symm.trans (Category.comp_id _).symm)
  have h3 : ((PrTensorLemmas.functionRep k G).ρ g).hom (Pi.single (1 : G) (1 : k)) 1 =
      (Pi.single (1 : G) (1 : k) : G → k) 1 := by
    rw [h2]
    rfl
  rw [PrTensorLemmas.functionRep_ρ_apply, one_mul, Pi.single_eq_same, Pi.single_eq_of_ne hg1] at h3
  exact zero_ne_one h3

attribute [local instance] TensorCat.FunctorExamples.resMonoidal
  TensorCat.FunctorExamples.resBraided

/-- Right regular is a condition on the side of the target only: for the representations of the
group of signs over the vector spaces and themselves the left restriction is not an
equivalence. -/
theorem exists_isRightRegular_not_left :
    ∃ (A B : BrTensCat k) (C : CentralAlg A B), C.IsRightRegular ∧
      ¬ (C.left ⋙ Center.forget C.carrier).IsEquivalence := by
  refine ⟨_, _, PrTensorLemmas.unitCentralAlg k ℤˣ, isRightRegular_unit, fun h => ?_⟩
  let f : ℤˣ →* Unit := 1
  obtain ⟨e⟩ := @nonempty_target_left_iso k _ (PrTensorLemmas.repBrTensCat k Unit)
    (PrTensorLemmas.repBrTensCat k ℤˣ) (Action.res (ModuleCat.{u} k) f)
    (TensorCat.FunctorExamples.resBraided (ModuleCat.{u} k) f)
    (PrTensorLemmas.isCocontinuousLinear_res k f)
  exact not_essSurj_res (k := k) f (g := -1) rfl (by decide)
    ((@Functor.isEquivalence_of_iso _ _ _ _ _ _ e h).essSurj)

/-- **Non-example.**  The representations of the Klein four-group, over the representations of
the group of signs by inflation along a projection, are not right regular, although inflation
is fully faithful. -/
theorem not_isRightRegular_infl : ¬ (PrTensorLemmas.inflFlipCentralAlg k).IsRightRegular := by
  intro h
  let J := PrTensorLemmas.inflSnd.{u} k
  have e : (PrTensorLemmas.inflFlipCentralAlg k).right ⋙
      Center.forget (PrTensorLemmas.inflFlipCentralAlg k).carrier ≅ J :=
    PrTensorLemmas.sectRForgetIso J J
  exact not_essSurj_res (k := k) (MonoidHom.snd ℤˣ ℤˣ) (g := (-1, 1)) rfl (by decide)
    ((@Functor.isEquivalence_of_iso _ _ _ _ _ _ e h).essSurj)

/-- **Non-example.**  The vector spaces, over the representations of the group of signs by
forgetting the action, are not right regular, although this functor is faithful and essentially
surjective: a linear map of representations need not respect the action. -/
theorem not_isRightRegular_forget : ¬ (PrTensorLemmas.forgetCentralAlg k ℤˣ).IsRightRegular := by
  classical
  intro h
  let M := PrTensorLemmas.functionRep k ℤˣ
  let J := PrTensorLemmas.forgetAction k ℤˣ
  have hJ : J.IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (PrTensorLemmas.forgetCentralAlgRightIso k ℤˣ) h
  let p : J.obj M ⟶ J.obj M :=
    ⟨ModuleCat.ofHom (LinearMap.single k (fun _ : ℤˣ => k) 1 ∘ₗ LinearMap.proj 1), fun _ => by
      change M.ρ 1 ≫ _ = _ ≫ M.ρ 1
      rw [M.ρ.map_one]
      rfl⟩
  obtain ⟨f, hf⟩ := hJ.full.map_surjective p
  have hc : M.ρ (-1) ≫ p.hom = p.hom ≫ M.ρ (-1) := by
    rw [← hf]
    exact f.comm (-1)
  have h1 := congrArg (fun φ : M.V ⟶ M.V => φ.hom (Pi.single (1 : ℤˣ) (1 : k)) (-1 : ℤˣ)) hc
  change (Pi.single 1 ((Pi.single 1 1 : ℤˣ → k) (1 * -1)) : ℤˣ → k) (-1) =
    (Pi.single 1 ((Pi.single 1 1 : ℤˣ → k) 1) : ℤˣ → k) (-1 * -1) at h1
  simp at h1

/-- **Non-example.**  That the tensor category of the algebra is the target does not suffice: the
representations of the group of signs, acting on themselves through their underlying spaces, are not
right regular. -/
theorem exists_toTensCat_eq_not_isRightRegular :
    ∃ (B : BrTensCat k) (C : CentralAlg B B), C.toTensCat = B.toTensCat ∧ ¬ C.IsRightRegular := by
  let J : Action (ModuleCat.{u} k) ℤˣ ⥤ Action (ModuleCat.{u} k) ℤˣ :=
    Action.res (ModuleCat.{u} k) (1 : ℤˣ →* ℤˣ)
  let B := PrTensorLemmas.repBrTensCat k ℤˣ
  let C : CentralAlg B B :=
    { toTensCat := B.toTensCat
      functor := (PrTensorLemmas.restrictedRegularFunctor J :
        Action (ModuleCat.{u} k) ℤˣ × Action (ModuleCat.{u} k) ℤˣ ⥤ _)
      monoidal := PrTensorLemmas.restrictedRegularFunctorMonoidal J
      isProdBraided := PrTensorLemmas.isProdBraided_restrictedRegularFunctor J
      isCocontinuousBilinear :=
        PrTensorLemmas.isCocontinuousBilinear_restrictedRegularFunctor B B J
          (PrTensorLemmas.isCocontinuousLinear_res k _) }
  have e : C.right ⋙ Center.forget C.carrier ≅ J := PrTensorLemmas.sectRForgetIso J J
  exact ⟨B, C, rfl, fun h => not_essSurj_res (k := k) (1 : ℤˣ →* ℤˣ) (g := -1) rfl (by decide)
    ((@Functor.isEquivalence_of_iso _ _ _ _ _ _ e h).essSurj)⟩

/-- **Non-example.**  The zero algebra is not right regular over the vector spaces. -/
theorem not_isRightRegular_zero (A : BrTensCat k) :
    ¬ (CentralAlg.zero A (BrTensCat.vect k)).IsRightRegular := by
  intro h
  have hf : ((CentralAlg.zero A (BrTensCat.vect k)).right ⋙
      Center.forget (CentralAlg.zero A (BrTensCat.vect k)).carrier).Faithful :=
    @Functor.IsEquivalence.faithful _ _ _ _ _ h
  exact PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    ((Limits.IsZero.iff_id_eq_zero _).2 (hf.map_injective
      (@Subsingleton.elim _ (PrTensor.subsingleton_hom_moduleCat_punit _ _) _ _)))

end PrTensor.RightRegularSanity
