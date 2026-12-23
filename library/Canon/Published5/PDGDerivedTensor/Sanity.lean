/-
Tests for the derived tensor functors of p-DG bimodules.
-/
import Canon.Algebra.PDG.Induction.Sanity
import Canon.Lemmas.Checks.PDG.DerivedTensor
import Canon.Lemmas.Checks.PDG.InductionClass
import Canon.Lemmas.Published5.PDGDerivedTensorValue
import Canon.Lemmas.Published5.PDGTensorRegular
import Canon.Published5.PDGDerivedTensor
import Canon.Published5.PDGTensor.Sanity
import Canon.Published5.PDGTensorBimodule

/-!
# Tests for the derived tensor functors of p-DG bimodules

The functor is the tensor product with a resolution, as in the source, and it takes `B` to `X`.  For
the bimodule `A`, on which `B` acts by a morphism, it is the induction of p-DG modules, and over `A`
itself the identity.  Along the augmentation of `𝔽₃[x]` it is not the tensor product itself.
-/

noncomputable section

open CategoryTheory

namespace Published5.PDG

open _root_.PDG

namespace DerivedTensorSanity

open TensorSanity

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  (X : Bimodule A B)

/-- Law. Natural maps to the tensor functor factor uniquely through the derived tensor functor. -/
theorem derivedTensor_universal {F : DerivedCategory B ⥤ DerivedCategory A}
    (α : derivedQ B ⋙ F ⟶ homotopyTensor X ⋙ derivedQ A) : ∃! β : F ⟶ derivedTensor X,
      Functor.whiskerLeft (derivedQ B) β ≫ derivedTensorCounit X = α :=
  ⟨(derivedTensor X).leftDerivedLift (derivedTensorCounit X) (quasiIso B) F α,
    Functor.leftDerived_fac _ _ _ _ _, fun _ hβ => Functor.leftDerived_ext (derivedTensor X)
      (derivedTensorCounit X) (quasiIso B) F _ _
        (hβ.trans (Functor.leftDerived_fac _ _ _ _ _).symm)⟩

/-- Property. For every functorial resolution `R` by modules that are left orthogonal to the
quasi-isomorphisms the derived tensor functor resolves a module, applies `X ⊗_B -` and passes to the
derived category. -/
theorem derivedTensor_iff_resolution {R : HomotopyCategory B ⥤ HomotopyCategory B}
    (ε : R ⟶ 𝟭 (HomotopyCategory B)) (hε : ∀ N, quasiIso B (ε.app N))
    (hR : ∀ N, (quasiIso B).LeftOrthogonal (R.obj N))
    (F : DerivedCategory B ⥤ DerivedCategory A) : Nonempty (F ≅ derivedTensor X) ↔
      Nonempty (derivedQ B ⋙ F ≅ R ⋙ homotopyTensor X ⋙ derivedQ A) := by
  have h := Checks.PDGDerivedTensor.exists_isLeftDerivedFunctor_iff (derivedQ B)
    (homotopyTensor X ⋙ derivedQ A) ε hε hR
  refine ⟨fun ⟨e⟩ => ?_, fun he => ?_⟩
  · obtain ⟨i⟩ := (h _).1 ⟨_, isLeftDerivedFunctor_derivedTensor X⟩
    exact ⟨Functor.isoWhiskerLeft (derivedQ B) e ≪≫ i⟩
  · obtain ⟨θ, hθ⟩ := (h F).2 he
    exact ⟨(derivedTensor X).leftDerivedUnique F θ (derivedTensorCounit X) (quasiIso B)⟩

/-- Give-back. On the page the resolution consists of cofibrant modules. -/
theorem derivedTensor_iff_cofibrant_resolution {R : HomotopyCategory B ⥤ HomotopyCategory B}
    (ε : R ⟶ 𝟭 (HomotopyCategory B)) (hε : ∀ N, quasiIso B (ε.app N))
    (hR : ∀ N, Checks.PDGDerivedTensor.IsCofibrant (R.obj N).as)
    (F : DerivedCategory B ⥤ DerivedCategory A) : Nonempty (F ≅ derivedTensor X) ↔
      Nonempty (derivedQ B ⋙ F ≅ R ⋙ homotopyTensor X ⋙ derivedQ A) :=
  derivedTensor_iff_resolution X ε hε (fun N => (hR N).leftOrthogonal) F

/-- Example. Resolutions by left orthogonal modules exist, and the derived tensor functor is the
tensor product with them. -/
theorem exists_resolution : ∃ (R : HomotopyCategory B ⥤ HomotopyCategory B)
    (ε : R ⟶ 𝟭 (HomotopyCategory B)), (∀ N, quasiIso B (ε.app N)) ∧
      (∀ N, (quasiIso B).LeftOrthogonal (R.obj N)) ∧
        Nonempty (derivedQ B ⋙ derivedTensor X ≅ R ⋙ homotopyTensor X ⋙ derivedQ A) := by
  obtain ⟨R, ε, hε, hR⟩ := Checks.PDGResolution.exists_homotopy_resolution B
  exact ⟨R, ε, hε, hR, (derivedTensor_iff_resolution X ε hε hR _).1 ⟨Iso.refl _⟩⟩

/-- The value of the functor on the module `B`. -/
def regularValue : (derivedTensor X).obj (toDerived (Mod.regular B)) ≅ toDerived (left X) :=
  @asIso _ _ _ _ ((derivedTensorCounit X).app ((toHomotopy B).obj (Mod.regular B)))
    (isIso_derivedTensorCounit_app X (Checks.PDGDerivedTensor.leftOrthogonal_of_retract
      (Checks.PDGResolution.leftOrthogonal_regular B 0)
        ((toHomotopy B).mapIso (Mod.shiftZeroIso (Mod.regular B))).inv_hom_id)) ≪≫
    toDerivedIso (tensorRegularIso X)

/-- Value. On the module `B` the functor is the left module `X`. -/
theorem derivedTensor_regular :
    Nonempty ((derivedTensor X).obj (toDerived (Mod.regular B)) ≅ toDerived (left X)) :=
  ⟨regularValue X⟩

section Along

variable (φ : PDG.AlgHom B A) (h1 : φ.toNonUnitalAlgHom 1 = 1)

/-- Give-back. For the bimodule `A`, on which `B` acts by `φ`, the functor is the induction. -/
theorem isInduction_derivedTensor : IsInduction φ (derivedTensor (along φ h1)) := by
  obtain ⟨R, ε, hε, hR, ⟨e⟩⟩ := exists_resolution (along φ h1)
  obtain ⟨i⟩ := homotopyTensor_along φ h1
  exact (Checks.PDGDerivedTensor.isInduction_iff_resolution φ ε hε hR _).2
    ⟨e ≪≫ Functor.isoWhiskerLeft R (Functor.isoWhiskerRight i (derivedQ A))⟩

/-- Value. Tensoring with `A` over `A` changes nothing. -/
theorem derivedTensor_regularBimodule :
    Nonempty (derivedTensor (regularBimodule A) ≅ 𝟭 (DerivedCategory A)) :=
  InductionSanity.isInduction_unique _ (isInduction_derivedTensor _ _)
    (InductionSanity.isInduction_id A)

end Along

open InductionSanity in
/-- Non-example. For the bimodule `𝔽₃`, on which `𝔽₃[x]` acts by `x ↦ 0`, it is not the tensor
functor itself. -/
theorem not_nonempty_iso_homotopyTensor (h1 : evalHom.toNonUnitalAlgHom 1 = 1) :
    ¬ Nonempty (derivedQ _ ⋙ derivedTensor (along evalHom h1) ≅
      homotopyTensor (along evalHom h1) ⋙ derivedQ _) := fun ⟨e⟩ => by
  obtain ⟨i⟩ := homotopyTensor_along evalHom h1
  exact not_exists_iso_inductionTensor ⟨_, ⟨e ≪≫ Functor.isoWhiskerRight i _⟩⟩

end DerivedTensorSanity

end Published5.PDG

end
