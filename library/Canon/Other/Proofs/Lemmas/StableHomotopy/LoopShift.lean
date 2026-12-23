import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv

/-!
# Loops and suspension are inverse on the stable homotopy category

On the stable homotopy category the loop spectrum is an equivalence, inverse to the shift by one,
so maps of a spectrum to a suspension are maps of its loop spectrum to the spectrum.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum

/-- Loop spectra, as a functor. -/
def loopSpectrumFunctor : Spectrum ⥤ Spectrum where
  obj E := E.loop
  map φ := loopMap φ
  map_id _ := Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)
  map_comp _ _ := Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)

/-- The shift by one, as a functor. -/
def shiftSpectrumFunctor : Spectrum ⥤ Spectrum where
  obj E := E.shift 1
  map φ := shiftMap φ 1

/-- Loop spectra on the stable homotopy category. -/
def loopClasses : stableEquivalences.Localization ⥤ stableEquivalences.Localization :=
  Localization.Construction.lift (loopSpectrumFunctor ⋙ stableEquivalences.Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (loopMap_mem h)

/-- The shift by one on the stable homotopy category. -/
def suspensionClasses : stableEquivalences.Localization ⥤ stableEquivalences.Localization :=
  Localization.Construction.lift (shiftSpectrumFunctor ⋙ stableEquivalences.Q)
    fun _ _ _ h => MorphismProperty.Q_inverts _ _ (shiftMap_mem h 1)

/-- The loop spectrum is an equivalence of the stable homotopy category with itself, inverse to
the shift by one. -/
theorem nonempty_loopEquivalence :
    Nonempty (suspensionClasses ⋙ loopClasses ≅ 𝟭 stableEquivalences.Localization) ∧
      Nonempty (loopClasses ⋙ suspensionClasses ≅ 𝟭 stableEquivalences.Localization) := by
  obtain ⟨i⟩ := nonempty_underlyingTwist_iso
  have h₁ : suspensionClasses ⋙ loopClasses = _ := Localization.Construction.uniq _
    (Localization.Construction.lift
      (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))) rfl
  have h₂ : loopClasses ⋙ suspensionClasses = _ := Localization.Construction.uniq _
    (Localization.Construction.lift
      (gammaTwistFunctor ⋙ Action.forget Spectrum TwoGroup ⋙ stableEquivalences.Q)
      (fun _ _ _ h => MorphismProperty.Q_inverts _ _ (gammaTwistFunctor_map_mem h))) rfl
  exact ⟨⟨eqToIso h₁ ≪≫ i⟩, ⟨eqToIso h₂ ≪≫ i⟩⟩

/-- The classes of maps to the shift of a spectrum are those of maps of the loop spectrum to the
spectrum. -/
theorem nonempty_classesShiftEquiv (A B : Spectrum) :
    Nonempty (HomotopyClasses A (B.shift 1) ≃ HomotopyClasses A.loop B) := by
  obtain ⟨⟨u⟩, ⟨v⟩⟩ := nonempty_loopEquivalence
  let L : stableEquivalences.Localization ≌ stableEquivalences.Localization :=
    CategoryTheory.Equivalence.mk loopClasses suspensionClasses v.symm u
  exact ⟨(L.fullyFaithfulFunctor.homEquiv (X := stableEquivalences.Q.obj A)
    (Y := stableEquivalences.Q.obj (B.shift 1))).trans
      ((Iso.refl _).homCongr (u.app (stableEquivalences.Q.obj B)))⟩

/-- An additive function stays additive when the degree is written differently. -/
theorem nonempty_additive_cast {A : Type} [Add A] {E : Spectrum} {j k : ℤ} (h : j = k) :
    Nonempty ({χ : E.StableHomotopyGroup j → A | E.IsAdditive j χ} ≃
      {χ : E.StableHomotopyGroup k → A | E.IsAdditive k χ}) := by
  subst h
  exact ⟨Equiv.refl _⟩

/-- The additive functions on the stable homotopy of a loop spectrum are those on the stable
homotopy of the spectrum one degree higher. -/
def loopAdditiveEquiv (A : Type) [AddCommGroup A] (E : Spectrum) (k : ℤ) :
    {χ : E.loop.StableHomotopyGroup k → A | E.loop.IsAdditive k χ} ≃
      {χ : E.StableHomotopyGroup (k + 1) → A | E.IsAdditive (k + 1) χ} where
  toFun χ := ⟨χ.1 ∘ (E.loopHomotopyEquiv k).symm, fun n m h f g => by
    let φ := (AddEquiv.mk' (E.loopHomotopyEquiv k) (fun a b => loopHomotopyEquiv_add a b)).symm
    refine (congrArg (χ.1 ∘ φ) (mk_add_mk h f g).symm).trans ?_
    exact (congrArg χ.1 (φ.map_add _ _)).trans (χ.2.map_add _ _)⟩
  invFun χ := ⟨χ.1 ∘ E.loopHomotopyEquiv k, fun n m h f g => by
    refine (congrArg (χ.1 ∘ E.loopHomotopyEquiv k) (mk_add_mk h f g).symm).trans ?_
    exact (congrArg χ.1 (loopHomotopyEquiv_add _ _)).trans (χ.2.map_add _ _)⟩
  left_inv χ := Subtype.ext (funext fun c => congrArg χ.1 (Equiv.symm_apply_apply _ c))
  right_inv χ := Subtype.ext (funext fun c => congrArg χ.1 (Equiv.apply_symm_apply _ c))

end StableHomotopy

end Canon

end
