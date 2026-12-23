/-
The associators and unitors of relative tensor products, read in a space presented as Tens.
-/
import Canon.BraidedDualizability.Base.Proofs.Associator
import Canon.Lemmas.BraidedDualizability.TwoCells.AssociatorNaturality
import Canon.Lemmas.BraidedDualizability.TwoCells.Constraints
import Canon.Lemmas.BraidedDualizability.TwoCells.InducedCongr
import Canon.Lemmas.BraidedDualizability.TwoCells.Pentagon
import Canon.Lemmas.BraidedDualizability.TwoCells.Triangle
import Canon.Lemmas.BraidedDualizability.TwoCells.Unitors
import Canon.Lemmas.BraidedDualizability.UnitBimodComposite
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.OneCells.Labels

/-!
# The standard constraints on labelled 1-morphisms of Tens

The associativity equivalences of relative tensor products and the unit constraints given by the
actions are a second system of constraints on the bicategory of labels.

* `BraidedDualizability.RigidTensField.standardConstraints`: the second system.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat PrTensor

namespace BraidedDualizability.RigidTensField

open AdjointOne Reading

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  (P : TensPresentation k A) {B₀ : Type u'} [Bicategory.{w, w'} B₀]
  (C₀ : Comparison P.complete B₀) {i j l m : (tensLabels P).Bicat C₀}

/-- The invertible 2-morphism of an equivalence of cells. -/
def equivalenceIso {f g : i ⟶ j} (e : Bicategory.Equivalence (cellOf P C₀ f) (cellOf P C₀ g)) :
    f ≅ g where
  hom := functorMor P C₀ e.hom
  inv := functorMor P C₀ e.inv
  hom_inv_id := by
    rw [functorMor_comp, ← functorMor_id f]
    exact (functorMor_eq_iff _ _).2 ⟨e.unit.symm⟩
  inv_hom_id := by
    rw [functorMor_comp, ← functorMor_id g]
    exact (functorMor_eq_iff _ _).2 ⟨e.counit⟩

/-- An associativity equivalence between chosen composites. -/
def associatorEquivalence (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m) :
    Bicategory.Equivalence (cellOf P C₀ ((f ≫ g) ≫ h)) (cellOf P C₀ (f ≫ g ≫ h)) :=
  (exists_centeredAssociator (chosen P C₀ f g) (chosen P C₀ (f ≫ g) h) (chosen P C₀ g h)
    (chosen P C₀ f (g ≫ h))).choose

/-- It is an associator of the chosen composites. -/
theorem isAssociator_associatorEquivalence (f : i ⟶ j) (g : j ⟶ l) (h : l ⟶ m) :
    TensorCat.IsAssociator (chosen P C₀ f g).toComposite.functor
      (chosen P C₀ (f ≫ g) h).toComposite.functor (chosen P C₀ g h).toComposite.functor
      (chosen P C₀ f (g ≫ h)).toComposite.functor
      (associatorEquivalence P C₀ f g h).hom.toHom.toBimoduleFunctor :=
  (exists_centeredAssociator (chosen P C₀ f g) (chosen P C₀ (f ≫ g) h) (chosen P C₀ g h)
    (chosen P C₀ f (g ≫ h))).choose_spec

/-- The equivalence between the chosen composite with an identity and the left action. -/
def leftUnitEquivalence (f : i ⟶ j) :
    Bicategory.Equivalence (cellOf P C₀ (𝟙 i ≫ f)) (cellOf P C₀ f) :=
  (exists_equivalence_of_composites (chosen P C₀ (𝟙 i) f)
    (CenteredBimod.Composite.ofLeftAction (cellOf P C₀ f))).choose

/-- It is induced by the identities. -/
theorem isInducedFunctor_leftUnitEquivalence (f : i ⟶ j) :
    CenteredBimod.IsInducedFunctor (chosen P C₀ (𝟙 i) f)
        (CenteredBimod.Composite.ofLeftAction (cellOf P C₀ f)) (𝟙 _) (𝟙 _)
        (leftUnitEquivalence P C₀ f).hom ∧
      CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofLeftAction (cellOf P C₀ f))
        (chosen P C₀ (𝟙 i) f) (𝟙 _) (𝟙 _) (leftUnitEquivalence P C₀ f).inv :=
  (exists_equivalence_of_composites (chosen P C₀ (𝟙 i) f)
    (CenteredBimod.Composite.ofLeftAction (cellOf P C₀ f))).choose_spec

/-- The equivalence between the chosen composite with an identity and the right action. -/
def rightUnitEquivalence (f : i ⟶ j) :
    Bicategory.Equivalence (cellOf P C₀ (f ≫ 𝟙 j)) (cellOf P C₀ f) :=
  (exists_equivalence_of_composites (chosen P C₀ f (𝟙 j))
    (CenteredBimod.Composite.ofRightAction (cellOf P C₀ f))).choose

/-- It is induced by the identities. -/
theorem isInducedFunctor_rightUnitEquivalence (f : i ⟶ j) :
    CenteredBimod.IsInducedFunctor (chosen P C₀ f (𝟙 j))
        (CenteredBimod.Composite.ofRightAction (cellOf P C₀ f)) (𝟙 _) (𝟙 _)
        (rightUnitEquivalence P C₀ f).hom ∧
      CenteredBimod.IsInducedFunctor (CenteredBimod.Composite.ofRightAction (cellOf P C₀ f))
        (chosen P C₀ f (𝟙 j)) (𝟙 _) (𝟙 _) (rightUnitEquivalence P C₀ f).inv :=
  (exists_equivalence_of_composites (chosen P C₀ f (𝟙 j))
    (CenteredBimod.Composite.ofRightAction (cellOf P C₀ f))).choose_spec

/-- The associativity equivalences and the unit constraints of relative tensor products, as
constraints on the bicategory of labels. -/
def standardConstraints : TwoCells.Constraints ((tensLabels P).Bicat C₀) where
  associator f g h := equivalenceIso P C₀ (associatorEquivalence P C₀ f g h)
  leftUnitor f := equivalenceIso P C₀ (leftUnitEquivalence P C₀ f)
  rightUnitor f := equivalenceIso P C₀ (rightUnitEquivalence P C₀ f)
  associator_naturality_left {a b c d f f'} η g h := by
    obtain ⟨F, rfl⟩ := exists_functorMor_eq η
    obtain ⟨F₁, eF₁, h₁⟩ := exists_whiskerRight F g
    obtain ⟨F₂, eF₂, h₂⟩ := exists_whiskerRight F₁ h
    obtain ⟨F₄, eF₄, h₄⟩ := exists_whiskerRight F (g ≫ h)
    rw [← eF₁, ← eF₂, ← eF₄]
    simp only [equivalenceIso, functorMor_comp]
    exact (functorMor_eq_iff _ _).2
      (TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ f g h)
      (isAssociator_associatorEquivalence P C₀ f' g h)
      h₁ h₂ (isInducedFunctor_id_centered _) h₄)
  associator_naturality_middle {a b c d} f {g g'} η h := by
    obtain ⟨G, rfl⟩ := exists_functorMor_eq η
    obtain ⟨G₁, eG₁, h₁⟩ := exists_whiskerLeft f G
    obtain ⟨G₂, eG₂, h₂⟩ := exists_whiskerRight G₁ h
    obtain ⟨G₃, eG₃, h₃⟩ := exists_whiskerRight G h
    obtain ⟨G₄, eG₄, h₄⟩ := exists_whiskerLeft f G₃
    rw [← eG₁, ← eG₂, ← eG₃, ← eG₄]
    simp only [equivalenceIso, functorMor_comp]
    exact (functorMor_eq_iff _ _).2
      (TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ f g h)
      (isAssociator_associatorEquivalence P C₀ f g' h) h₁ h₂ h₃ h₄)
  associator_naturality_right {a b c d} f g {h h'} η := by
    obtain ⟨H, rfl⟩ := exists_functorMor_eq η
    obtain ⟨H₂, eH₂, h₂⟩ := exists_whiskerLeft (f ≫ g) H
    obtain ⟨H₃, eH₃, h₃⟩ := exists_whiskerLeft g H
    obtain ⟨H₄, eH₄, h₄⟩ := exists_whiskerLeft f H₃
    rw [← eH₂, ← eH₃, ← eH₄]
    simp only [equivalenceIso, functorMor_comp]
    exact (functorMor_eq_iff _ _).2
      (TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ f g h)
      (isAssociator_associatorEquivalence P C₀ f g h')
      (isInducedFunctor_id_centered _) h₂ h₃ h₄)
  leftUnitor_naturality {a b f g} η := by
    obtain ⟨F, rfl⟩ := exists_functorMor_eq η
    obtain ⟨F₁, eF₁, h₁⟩ := exists_whiskerLeft (𝟙 a) F
    rw [← eF₁]
    simp only [equivalenceIso, functorMor_comp]
    refine (functorMor_eq_iff _ _).2 ?_
    exact nonempty_comp_iso_comp_of_isInducedFunctor h₁
      (isInducedFunctor_leftUnitEquivalence P C₀ g).1
      (isInducedFunctor_leftUnitEquivalence P C₀ f).1
      (F₂ := 𝟙 _) (G₂ := F) (H₂ := F)
      (isInducedFunctor_of_isLeftUnit (isLeftUnitBimodComposite_ofLeftAction _)
        (isLeftUnitBimodComposite_ofLeftAction _) F.toHom)
      (Iso.refl _) (Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm)
  rightUnitor_naturality {a b f g} η := by
    obtain ⟨F, rfl⟩ := exists_functorMor_eq η
    obtain ⟨F₁, eF₁, h₁⟩ := exists_whiskerRight F (𝟙 b)
    rw [← eF₁]
    simp only [equivalenceIso, functorMor_comp]
    refine (functorMor_eq_iff _ _).2 ?_
    exact nonempty_comp_iso_comp_of_isInducedFunctor h₁
      (isInducedFunctor_rightUnitEquivalence P C₀ g).1
      (isInducedFunctor_rightUnitEquivalence P C₀ f).1
      (F₂ := F) (G₂ := 𝟙 _) (H₂ := F)
      (isInducedFunctor_of_isRightUnit (isRightUnitBimodComposite_ofRightAction _)
        (isRightUnitBimodComposite_ofRightAction _) F.toHom)
      (Bicategory.rightUnitor _ ≪≫ (Bicategory.leftUnitor _).symm) (Iso.refl _)
  pentagon f g h i := by
    obtain ⟨b₁, eb₁, hb₁⟩ := exists_whiskerRight (f := (f ≫ g) ≫ h) (f' := f ≫ g ≫ h)
      (associatorEquivalence P C₀ f g h).hom i
    obtain ⟨b₃, eb₃, hb₃⟩ := exists_whiskerLeft f (g := (g ≫ h) ≫ i) (g' := g ≫ h ≫ i)
      (associatorEquivalence P C₀ g h i).hom
    simp only [equivalenceIso]
    rw [← eb₁, ← eb₃]
    simp only [functorMor_comp]
    refine (functorMor_eq_iff _ _).2 ⟨Iso.symm ?_⟩
    exact (TwoCells.nonempty_iso_associator_pentagon _ _ _ _ _ _ _ _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ (f ≫ g) h i)
      (isAssociator_associatorEquivalence P C₀ f g (h ≫ i))
      (isAssociator_associatorEquivalence P C₀ f g h) hb₁
      (isAssociator_associatorEquivalence P C₀ f (g ≫ h) i)
      (isAssociator_associatorEquivalence P C₀ g h i) hb₃).some
  triangle {a b c} f g := by
    obtain ⟨L₁, eL₁, hL₁⟩ := exists_whiskerLeft f (g := 𝟙 b ≫ g) (g' := g)
      (leftUnitEquivalence P C₀ g).hom
    obtain ⟨R₁, eR₁, hR₁⟩ := exists_whiskerRight (f := f ≫ 𝟙 b) (f' := f)
      (rightUnitEquivalence P C₀ f).hom g
    simp only [equivalenceIso]
    rw [← eL₁, ← eR₁]
    simp only [functorMor_comp]
    exact (functorMor_eq_iff _ _).2 (TwoCells.nonempty_iso_associator_triangle
      _ _ _ _ _
      (isAssociator_associatorEquivalence P C₀ f (𝟙 b) g)
      (isRightUnitBimodComposite_ofRightAction _) (isLeftUnitBimodComposite_ofLeftAction _)
      (isInducedFunctor_rightUnitEquivalence P C₀ f).1
      (isInducedFunctor_leftUnitEquivalence P C₀ g).1 hR₁ hL₁)

end BraidedDualizability.RigidTensField

end
