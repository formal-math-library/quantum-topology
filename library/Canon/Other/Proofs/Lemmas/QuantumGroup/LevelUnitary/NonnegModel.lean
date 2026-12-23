import Canon.Other.Proofs.Lemmas.Category.Unitary.NonnegObject
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.AlcoveFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Assembly
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.DirectSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Letters
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.Nonneg
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SingularSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.WeylLetters
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.QuotientFusion

/-!
# The unitary category of a level from the positivity of the generators

The non-negative form objects at the root of a level contain the unit and the Weyl modules of the
alcove. If the product of such a module with one of a minuscule weight or of the highest short root
is positive on singular vectors, they are closed under products, so they carry the unitary
category of the level.

## Main statements

* `Canon.LusztigSpecialisation.exists_levelCategory_isUnitary_of_generators`
-/

open CategoryTheory MonoidalCategory Limits ComplexConjugate
open scoped ComplexOrder

noncomputable section

namespace Canon.LusztigSpecialisation

open FinDimModule (FormObject Formed IsTensorClosed lin lin_smul lin_injective braidMap)

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- The phase of the weight zero is one. -/
theorem twistPhase_weight_zero (t : ℝ) : D.twistPhase ℓ t (0 : I → ℕ) = 1 := by
  simp [CartanDatum.twistPhase, weylTwistExponent, CartanDatum.weightExponent,
    CartanDatum.weightForm, CartanDatum.weightPairing, Finsupp.linearCombination_apply,
    dotProduct]

omit [Fintype I] in
/-- The image of the highest weight vector of a Weyl module under a morphism is singular. -/
theorem lin_weylVector_mem_singularSpace {ζ : ℂˣ} {n : I → ℕ}
    {P : ObjectProperty (FinDimModule ℂ (LusztigSpecialisation D ζ))} {X Y : P.FullSubcategory}
    (e : X.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) (f : X ⟶ Y) :
    lin f (e.symm (weylVector D ζ n)) ∈
      singularSpace D ζ Y.obj fun i => (n i : ℤ) := by
  let φ : WeylModule D ζ n →ₗ[LusztigSpecialisation D ζ] Y.obj :=
    { toFun := fun x => lin f (e.symm x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun h x => by
        rw [map_smul e.symm]
        exact FinDimModule.comm_apply f.hom h (e.symm x) }
  refine mem_singularSpace.2 ⟨map_mem_weightSpace φ weylVector_mem_weightSpace, fun i r hr => ?_⟩
  show ofForm D ζ (lusztigForm.dividedE D i r) • φ (weylVector D ζ n) = 0
  rw [← map_smul, dividedE_smul_weylVector i hr, map_zero]

/-- A unitary modular category of the level, given that products of alcove modules with minuscule
ones and that of the highest short root are positive on singular vectors. -/
theorem exists_levelCategory_isUnitary_of_generators (hD : D.IsNormalisedSimple) {κ : ℕ}
    (hκ : D.dualCoxeterNumber ≤ κ) (hℓ : ℓ = D.lacingNumber * κ)
    {φ : I →₀ ℤ} (hφ : D.IsHighestShortRoot φ)
    (hpos : ∀ [(tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).IsMonoidal]
      [IsClosedUnderRightDuals (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))]
      [BraidedCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory],
      letI := DualClosed.rightRigidCategory
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
      ∀ [RibbonCategory
        (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory]
      (hℓ0 : ℓ ≠ 0) {word : List I} (_ : D.IsLongestWord word)
      (hβ : ∀ X Y : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
        IsRMatrixCommutor D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj Y.obj
          (β_ X Y).hom.hom.hom.hom.hom)
      (hθ : ∀ X : (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator)).FullSubcategory,
        IsInverseRibbonAction D (D.levelRoot ℓ ^ D.weightDenominator) (D.levelRoot ℓ) word X.obj
          (RibbonCategory.twist X).hom.hom.hom.hom.hom)
      (i a g : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}),
      (2 * D.weightPairing (fun i => (g.1 i : ℤ)) φ ≤ D.form φ φ ∨
        (fun i => (g.1 i : ℤ)) = D.weightLattice.rootHom φ) →
      ∀ v : ((weylLetter hD hℓ0 hβ hθ a).obj ⊗ (weylLetter hD hℓ0 hβ hθ g).obj).obj,
        v ∈ singularSpace D (D.levelRoot ℓ ^ D.weightDenominator)
          ((weylLetter hD hℓ0 hβ hθ a).obj ⊗ (weylLetter hD hℓ0 hβ hθ g).obj).obj
          (fun j => (i.1 j : ℤ)) →
        0 ≤ conj (D.twistPhase ℓ 1 i.1) *
          FinDimModule.tensorForm (weylLetter hD hℓ0 hβ hθ a).form
            (weylLetter hD hℓ0 hβ hθ g).form v v) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : RigidCategory C)
      (_ : BraidedCategory C) (_ : RibbonCategory C) (_ : IsModularCategory ℂ C)
      (_ : Finite (SimpleClass C)), IsLevelCategory D ℓ Set.univ C ∧ IsUnitary C := by
  refine exists_levelCategory_isUnitary_of_nonneg hD hκ hℓ
    (D.conj_levelRoot_pow_weightDenominator ℓ) ?_
  intro _ _ _
  let := DualClosed.rightRigidCategory (tiltingModules D (D.levelRoot ℓ ^ D.weightDenominator))
  intro _ hβ hθ
  obtain ⟨word, hw⟩ := hD.1.1.exists_isLongestWord
  have hℓ0 : ℓ ≠ 0 := (level_pos hD hκ hℓ).ne'
  let ζ := D.levelRoot ℓ ^ D.weightDenominator
  have hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ) := D.conj_levelRoot_pow_weightDenominator ℓ
  let F := NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory
  -- all form objects, with their dagger
  let All : FormObject (tiltingModules D ζ) (star hζ) → Prop := fun _ => True
  have : IsTensorClosed All := ⟨isCoalgebraStar_star hζ, trivial, fun _ _ _ _ => trivial⟩
  have hneg : ∀ {A B : Formed All} (f : A.1.obj ⟶ B.1.obj),
      IsNegligible f → IsNegligible (FormObject.dagger f) := fun _ hf =>
    isNegligible_dagger _ hD.1.1 hζ (hβ word hw) (hθ word hw) hf
  let U := Formed.monoidalDagger hneg
  have hU : ∀ {A B : Formed All} (f : A.1.obj ⟶ B.1.obj),
      U.dagger (Formed.ofHom f) = Formed.ofHom (FormObject.dagger f) := fun f =>
    Formed.dagger_ofHom hneg f
  -- the letters
  let s : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → Formed All :=
    fun a => ⟨weylLetter hD hℓ0 (hβ word hw) (hθ word hw) a, trivial⟩
  have hT : ∀ a, IsHighestWeightTilting D ζ (s a).1.obj.obj a.1 := fun a =>
    (isSimpleModule_weylModule_levelRoot hD hℓ0 a.2).2
  have hprim : IsPrimitiveRoot (D.levelRoot ℓ) (2 * (ℓ * D.weightDenominator)) :=
    D.isPrimitiveRoot_levelRoot (Nat.pos_of_ne_zero hℓ0)
  have hpiv := pivotalCategory_eq_of_isInverseRibbonAction hD.1.1 hw rfl (hβ word hw) (hθ word hw)
  have hs : IsSplittingFamily ℂ s :=
    isSplittingFamily_formed hD hκ hℓ hprim rfl hpiv s hT
  have hsQ : IsSplittingFamily ℂ fun a => Formed.forget.obj (s a) :=
    isSplittingFamily_alcove hD hκ hℓ hprim rfl hpiv (fun a => (s a).1.obj) hT
  let top : ∀ a, (s a).1.obj.obj := fun a => weylVector D ζ a.1
  have hend : ∀ a (h : (s a).1.obj ⟶ (s a).1.obj), ∃ c : ℂ, h = c • 𝟙 _ := fun a h => by
    have := (isSimpleModule_weylModule_levelRoot hD hℓ0 a.2).1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((weightSpace_weylModule_top ζ hD.1.1).le
      (mem_singularSpace.1 (lin_weylVector_mem_singularSpace (LinearEquiv.refl _ _) h)).1)
    refine ⟨c, lin_injective (LinearMap.ext fun x => ?_)⟩
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
      ((IsSimpleModule.span_singleton_eq_top (LusztigSpecialisation D ζ)
        (weylVector_ne_zero (D := D) (ζ := ζ) (n := a.1))).ge (Submodule.mem_top (x := x)))
    exact (FinDimModule.comm_apply h.hom u _).trans ((congrArg ((s a).1.obj.obj.action u)
      hc.symm).trans (map_smul ((s a).1.obj.obj.action u) c _))
  have key : ∀ A : Formed All,
      (∀ i (f : (s i).1.obj ⟶ A.1.obj), lin f (top i) ∈
          singularSpace D ζ A.1.obj.obj (fun j => (i.1 j : ℤ)) →
        0 ≤ conj (D.twistPhase ℓ 1 i.1) * A.1.form (lin f (top i)) (lin f (top i))) →
      U.IsNonnegObject s A := fun A hA =>
    Formed.isNonnegObject_of_top hU top (fun i => D.twistPhase ℓ 1 i.1)
      (fun i => D.conj_twistPhase_mul ℓ 1 i.1)
      (fun i => weylLetter_form_weylVector hD hℓ0 (hβ word hw) (hθ word hw) i) hend A
      fun i f => hA i f (lin_weylVector_mem_singularSpace (LinearEquiv.refl _ _) f)
  have hunit : U.IsNonnegObject s (𝟙_ (Formed All)) := key _ fun i f hv => by
    rcases eq_or_ne (lin f (top i)) 0 with h | h
    · rw [h]
      simp
    · have hi : (fun j => (i.1 j : ℤ)) = 0 := weightsIn_unit (⊥ : AddSubgroup (I → ℤ)) _
        ((Submodule.ne_bot_iff _).2 ⟨_, singularSpace_le_weightSpace _ hv, h⟩)
      have hi0 : i.1 = 0 := funext fun j => by simpa using congrFun hi j
      rw [hi0, twistPhase_weight_zero, map_one, one_mul]
      exact star_mul_self_nonneg (R := ℂ) (lin f (top i) : ℂ)
  have hgen : ∀ a g, g ∈ {g : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} |
        2 * D.weightPairing (fun i => (g.1 i : ℤ)) φ ≤ D.form φ φ ∨
          (fun i => (g.1 i : ℤ)) = D.weightLattice.rootHom φ} →
      U.IsNonnegObject s (s a ⊗ s g) := fun a g hg => key _ fun i _ hv =>
    hpos hℓ0 hw (hβ word hw) (hθ word hw) i a g hg _ hv
  have hpair : ∀ a b, U.IsNonnegObject s (s a ⊗ s b) :=
    MonoidalDagger.isNonnegObject_tensor_of_generators hs _ _ hgen
      (exists_hom_tensor_generator_formed hD hκ hℓ hprim rfl hφ hpiv s hT)
  have hnn : ∀ a, U.IsNonnegObject s (s a) := MonoidalDagger.isNonnegObject_self hs
  have := tiltingModules_hasFiniteBiproducts (D := D) (ζ := ζ)
  refine ⟨fun A => U.IsNonnegObject s ⟨A, trivial⟩, hunit,
    fun A B hA hB => MonoidalDagger.IsNonnegObject.tensor hs hA hB hpair, fun X => ?_,
    fun A B hA _ f h => Formed.map_eq_zero_of_nonneg hU hs (A := ⟨A, trivial⟩) (B := ⟨B, trivial⟩)
      hA f h⟩
  obtain ⟨A, hA, e⟩ := Formed.exists_nonneg_iso (fun _ => trivial) hU hsQ hnn X
  exact ⟨A.1, hA, e⟩

end Canon.LusztigSpecialisation

end
