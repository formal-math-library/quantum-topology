/-
Adjunctions of bimodule categories give standard adjunctions of labelled 1-morphisms of Tens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.StandardAdjunctions
import Canon.BraidedDualizability.RigidBrTens.Proofs.TwoAdjunctions
import Canon.Lemmas.PrTensor.RigidBrTensClosure
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.NaturalZigzag
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.OneCells.StandardConstraints

/-!
# Standard adjunctions of labelled 1-morphisms of RigidTens

An adjunction of centred bimodule categories over the vector spaces, read at the chosen
composites, has the zigzag identities for the standard constraints. So a bimodule category with
enough compact projectives between cp-rigid tensor categories is both members of adjunctions for
them.

* `BraidedDualizability.RigidTensField.standard_left_zigzag_eq`, `standard_right_zigzag_eq`.
* `BraidedDualizability.RigidTensField.exists_isStandard`: the adjunctions.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Corollary 5.5.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat PrTensor

namespace BraidedDualizability.RigidTensField

open AdjointOne Reading RigidField
open PrTensorLemmas (rigidBrTens isRigidBrTens_rigidBrTens)

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  (P : TensPresentation k A) {B₀ : Type u'} [Bicategory.{w, w'} B₀]
  (C₀ : Comparison P.complete B₀) {i j : (tensLabels P).Bicat C₀} {f : i ⟶ j} {g : j ⟶ i}

variable (k) in
/-- The vector spaces as an object of `RigidBrTens`. -/
abbrev rigidVect : (rigidBrTens (k := k)).Obj :=
  ⟨BrTensCat.vect k, (rigidBrTens (k := k)).obj_vect⟩

/-- A cell is of `RigidTens`. -/
abbrev IsRigid {C D : TensCat k} (M : Cell C D) : Prop :=
  (rigidBrTens (k := k)).two M

/-- The zigzag at the left member of an adjunction of centred bimodule categories, read at chosen
composites, is an identity for the standard constraints. -/
theorem standard_left_zigzag_eq
    {hi : (rigidBrTens (k := k)).one (vectLoop i.val)}
    {hj : (rigidBrTens (k := k)).one (vectLoop j.val)}
    {hf : IsRigid (cellOf P C₀ f)} {hg : IsRigid (cellOf P C₀ g)}
    (adj : BimoduleAdjunction (rigidBrTens (k := k)) (X := rigidVect k)
      (Y := rigidVect k) (C := ⟨vectLoop i.val, hi⟩) (D := ⟨vectLoop j.val, hj⟩)
      ⟨cellOf P C₀ f, hf⟩ ⟨cellOf P C₀ g, hg⟩)
    {e : Bicategory.Equivalence adj.MN.1 (cellOf P C₀ (f ≫ g))}
    {d : Bicategory.Equivalence adj.NM.1 (cellOf P C₀ (g ≫ f))}
    {η : cellOf P C₀ (𝟙 i) ⟶ cellOf P C₀ (f ≫ g)}
    {ε : cellOf P C₀ (g ≫ f) ⟶ cellOf P C₀ (𝟙 j)}
    (he : CenteredBimod.IsInducedFunctor adj.compMN (chosen P C₀ f g) (𝟙 _) (𝟙 _) e.hom)
    (hd : CenteredBimod.IsInducedFunctor adj.compNM (chosen P C₀ g f) (𝟙 _) (𝟙 _) d.hom)
    (hη : η = adj.unit.1 ≫ e.hom) (hε : ε = d.inv ≫ adj.counit.1) :
    functorMor P C₀ η ▷ f ≫ ((standardConstraints P C₀).associator f g f).hom ≫
        f ◁ functorMor P C₀ ε =
      ((standardConstraints P C₀).leftUnitor f).hom ≫
        ((standardConstraints P C₀).rightUnitor f).inv := by
  obtain ⟨H₁, eH₁, hH₁⟩ := exists_whiskerRight η f
  obtain ⟨H₂, eH₂, hH₂⟩ := exists_whiskerLeft f ε
  simp only [standardConstraints, equivalenceIso]
  rw [← eH₁, ← eH₂]
  simp only [functorMor_comp]
  apply (functorMor_eq_iff _ _).2
  obtain ⟨l, r, R, Q, cR, cQ, h₁, a, h₂, hl, hr, hh₁, ha, -, -, hh₂, ⟨z⟩⟩ := adj.left_zigzag
  obtain ⟨t, ht⟩ := PrTensorLemmas.exists_isInducedFunctor cR (chosen P C₀ (f ≫ g) f)
    e.hom (𝟙 _)
  obtain ⟨t', ht'⟩ := PrTensorLemmas.exists_isInducedFunctor cQ (chosen P C₀ f (g ≫ f))
    (𝟙 _) d.hom
  obtain ⟨i₂⟩ := TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _ ha
    (isAssociator_associatorEquivalence P C₀ f g f) he ht hd ht'
  have hc₁ :
      CenteredBimod.IsInducedFunctor (chosen P C₀ (𝟙 i) f) (chosen P C₀ (f ≫ g) f)
        (𝟙 (cellOf P C₀ (𝟙 i)) ≫ 𝟙 (cellOf P C₀ (𝟙 i)) ≫ adj.unit.1 ≫ e.hom)
        (𝟙 (cellOf P C₀ f) ≫ 𝟙 (cellOf P C₀ f) ≫ 𝟙 (cellOf P C₀ f) ≫ 𝟙 (cellOf P C₀ f))
        ((leftUnitEquivalence P C₀ f).hom ≫ 𝟙 (cellOf P C₀ f) ≫ h₁.1 ≫ t) :=
    isInducedFunctor_comp_bimod (isInducedFunctor_leftUnitEquivalence P C₀ f).1
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isLeftUnit (isLeftUnitBimodComposite_ofLeftAction _) hl (𝟙 _))
        (isInducedFunctor_comp_bimod hh₁ ht))
  obtain ⟨i₁⟩ := nonempty_iso_of_isInducedFunctor_of_iso hH₁ hc₁
    (eqToIso hη ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
    ((λ_ _).symm ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
  have hc₃ :
      CenteredBimod.IsInducedFunctor cQ (chosen P C₀ f (𝟙 j))
        (𝟙 (cellOf P C₀ f) ≫ 𝟙 (cellOf P C₀ f) ≫ 𝟙 (cellOf P C₀ f))
        (adj.counit.1 ≫ 𝟙 (cellOf P C₀ (𝟙 j)) ≫ 𝟙 (cellOf P C₀ (𝟙 j)))
        (h₂.1 ≫ 𝟙 (cellOf P C₀ f) ≫ (rightUnitEquivalence P C₀ f).inv) :=
    isInducedFunctor_comp_bimod hh₂
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isRightUnit hr (isRightUnitBimodComposite_ofRightAction _) (𝟙 _))
        (isInducedFunctor_rightUnitEquivalence P C₀ f).2)
  obtain ⟨i₃⟩ := nonempty_iso_of_isInducedFunctor_of_iso
    (isInducedFunctor_comp_centered ht' hH₂) hc₃
    (whiskerLeftIso _ (λ_ _).symm)
    (whiskerLeftIso _ (eqToIso hε) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso d.unit.symm _ ≪≫
      λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (λ_ _).symm)
  exact nonempty_zigzag_transport (i₁ ≪≫ whiskerLeftIso _ (λ_ _)) i₂
    (i₃ ≪≫ whiskerLeftIso _ (λ_ _)) z

/-- The zigzag at the right member of an adjunction of centred bimodule categories, read at chosen
composites, is an identity for the standard constraints. -/
theorem standard_right_zigzag_eq
    {hi : (rigidBrTens (k := k)).one (vectLoop i.val)}
    {hj : (rigidBrTens (k := k)).one (vectLoop j.val)}
    {hf : IsRigid (cellOf P C₀ f)} {hg : IsRigid (cellOf P C₀ g)}
    (adj : BimoduleAdjunction (rigidBrTens (k := k)) (X := rigidVect k)
      (Y := rigidVect k) (C := ⟨vectLoop i.val, hi⟩) (D := ⟨vectLoop j.val, hj⟩)
      ⟨cellOf P C₀ f, hf⟩ ⟨cellOf P C₀ g, hg⟩)
    {e : Bicategory.Equivalence adj.MN.1 (cellOf P C₀ (f ≫ g))}
    {d : Bicategory.Equivalence adj.NM.1 (cellOf P C₀ (g ≫ f))}
    {η : cellOf P C₀ (𝟙 i) ⟶ cellOf P C₀ (f ≫ g)}
    {ε : cellOf P C₀ (g ≫ f) ⟶ cellOf P C₀ (𝟙 j)}
    (he : CenteredBimod.IsInducedFunctor adj.compMN (chosen P C₀ f g) (𝟙 _) (𝟙 _) e.hom)
    (hd : CenteredBimod.IsInducedFunctor adj.compNM (chosen P C₀ g f) (𝟙 _) (𝟙 _) d.hom)
    (hη : η = adj.unit.1 ≫ e.hom) (hε : ε = d.inv ≫ adj.counit.1) :
    g ◁ functorMor P C₀ η ≫ ((standardConstraints P C₀).associator g f g).inv ≫
        functorMor P C₀ ε ▷ g =
      ((standardConstraints P C₀).rightUnitor g).hom ≫
        ((standardConstraints P C₀).leftUnitor g).inv := by
  obtain ⟨H₁, eH₁, hH₁⟩ := exists_whiskerLeft g η
  obtain ⟨H₂, eH₂, hH₂⟩ := exists_whiskerRight ε g
  simp only [standardConstraints, equivalenceIso]
  rw [← eH₁, ← eH₂]
  simp only [functorMor_comp]
  apply (functorMor_eq_iff _ _).2
  obtain ⟨r, l, R, Q, cR, cQ, h₁, a, h₂, hr, hl, hh₁, ha, -, -, hh₂, ⟨z⟩⟩ := adj.right_zigzag
  obtain ⟨t, ht⟩ := PrTensorLemmas.exists_isInducedFunctor cR (chosen P C₀ g (f ≫ g))
    (𝟙 _) e.hom
  obtain ⟨t', ht'⟩ := PrTensorLemmas.exists_isInducedFunctor cQ (chosen P C₀ (g ≫ f) g)
    d.hom (𝟙 _)
  obtain ⟨i₂⟩ := TwoCells.nonempty_iso_associator_naturality _ _ _ _ _ _ _ _ ha
    (isAssociator_associatorEquivalence P C₀ g f g) hd ht' he ht
  have hc₁ :
      CenteredBimod.IsInducedFunctor (chosen P C₀ g (𝟙 i)) (chosen P C₀ g (f ≫ g))
        (𝟙 (cellOf P C₀ g) ≫ 𝟙 (cellOf P C₀ g) ≫ 𝟙 (cellOf P C₀ g) ≫ 𝟙 (cellOf P C₀ g))
        (𝟙 (cellOf P C₀ (𝟙 i)) ≫ 𝟙 (cellOf P C₀ (𝟙 i)) ≫ adj.unit.1 ≫ e.hom)
        ((rightUnitEquivalence P C₀ g).hom ≫ 𝟙 (cellOf P C₀ g) ≫ h₁.1 ≫ t) :=
    isInducedFunctor_comp_bimod (isInducedFunctor_rightUnitEquivalence P C₀ g).1
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isRightUnit (isRightUnitBimodComposite_ofRightAction _) hr (𝟙 _))
        (isInducedFunctor_comp_bimod hh₁ ht))
  obtain ⟨i₁⟩ := nonempty_iso_of_isInducedFunctor_of_iso hH₁ hc₁
    ((λ_ _).symm ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
    (eqToIso hη ≪≫ (λ_ _).symm ≪≫ (λ_ _).symm)
  have hc₃ :
      CenteredBimod.IsInducedFunctor cQ (chosen P C₀ (𝟙 j) g)
        (adj.counit.1 ≫ 𝟙 (cellOf P C₀ (𝟙 j)) ≫ 𝟙 (cellOf P C₀ (𝟙 j)))
        (𝟙 (cellOf P C₀ g) ≫ 𝟙 (cellOf P C₀ g) ≫ 𝟙 (cellOf P C₀ g))
        (h₂.1 ≫ 𝟙 (cellOf P C₀ g) ≫ (leftUnitEquivalence P C₀ g).inv) :=
    isInducedFunctor_comp_bimod hh₂
      (isInducedFunctor_comp_bimod
        (isInducedFunctor_of_isLeftUnit hl (isLeftUnitBimodComposite_ofLeftAction _) (𝟙 _))
        (isInducedFunctor_leftUnitEquivalence P C₀ g).2)
  obtain ⟨i₃⟩ := nonempty_iso_of_isInducedFunctor_of_iso
    (isInducedFunctor_comp_centered ht' hH₂) hc₃
    (whiskerLeftIso _ (eqToIso hε) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso d.unit.symm _ ≪≫
      λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ (λ_ _).symm)
    (whiskerLeftIso _ (λ_ _).symm)
  exact nonempty_zigzag_transport (i₁ ≪≫ whiskerLeftIso _ (λ_ _))
    (inverseSquare a (associatorEquivalence P C₀ g f g) i₂)
    (i₃ ≪≫ whiskerLeftIso _ (λ_ _)) z

/-- An adjunction of centred bimodule categories is an adjunction for the standard constraints. -/
theorem exists_isStandard_of_bimoduleAdjunction
    {hi : (rigidBrTens (k := k)).one (vectLoop i.val)}
    {hj : (rigidBrTens (k := k)).one (vectLoop j.val)}
    {hf : IsRigid (cellOf P C₀ f)} {hg : IsRigid (cellOf P C₀ g)}
    (adj : BimoduleAdjunction (rigidBrTens (k := k)) (X := rigidVect k)
      (Y := rigidVect k) (C := ⟨vectLoop i.val, hi⟩) (D := ⟨vectLoop j.val, hj⟩)
      ⟨cellOf P C₀ f, hf⟩ ⟨cellOf P C₀ g, hg⟩) :
    ∃ (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j),
      IsStandard (standardConstraints P C₀) η ε := by
  obtain ⟨e, he, -⟩ := exists_equivalence_of_composites adj.compMN (chosen P C₀ f g)
  obtain ⟨d, hd, -⟩ := exists_equivalence_of_composites adj.compNM (chosen P C₀ g f)
  let η : cellOf P C₀ (𝟙 i) ⟶ cellOf P C₀ (f ≫ g) := adj.unit.1 ≫ e.hom
  let ε : cellOf P C₀ (g ≫ f) ⟶ cellOf P C₀ (𝟙 j) := d.inv ≫ adj.counit.1
  exact ⟨functorMor P C₀ η, functorMor P C₀ ε,
    standard_left_zigzag_eq P C₀ adj he hd (η := η) (ε := ε) rfl rfl,
    standard_right_zigzag_eq P C₀ adj he hd (η := η) (ε := ε) rfl rfl⟩

/-- A cell of `RigidTens` is both members of adjunctions for the standard constraints, the other
members being of the same kind. -/
theorem exists_isStandard (f : i ⟶ j) (hf : IsRigid (cellOf P C₀ f)) :
    (∃ g : j ⟶ i, IsRigid (cellOf P C₀ g) ∧ ∃ (η : 𝟙 i ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 j),
      IsStandard (standardConstraints P C₀) η ε) ∧
      ∃ g : j ⟶ i, IsRigid (cellOf P C₀ g) ∧ ∃ (η : 𝟙 j ⟶ g ≫ f) (ε : f ≫ g ⟶ 𝟙 i),
        IsStandard (standardConstraints P C₀) η ε := by
  obtain ⟨⟨L, hL, ⟨adjL⟩⟩, N, hN, ⟨adjR⟩⟩ :=
    exists_bimoduleAdjunctions (isRigidBrTens_rigidBrTens (k := k))
      (cellOf P C₀ f) hf
  exact ⟨⟨(N : Cell j.val i.val), hN,
      exists_isStandard_of_bimoduleAdjunction P C₀ (f := f) (g := (N : Cell j.val i.val)) adjR⟩,
    (L : Cell j.val i.val), hL,
    exists_isStandard_of_bimoduleAdjunction P C₀ (f := (L : Cell j.val i.val)) (g := f) adjL⟩

end BraidedDualizability.RigidTensField

end
