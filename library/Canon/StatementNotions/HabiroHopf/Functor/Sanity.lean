/-
Tests for the functor from the free category on a Habiro Hopf algebra.
-/
import Canon.Lemmas.StatementNotions.HabiroHopf.MappedToBP
import Canon.Lemmas.StatementNotions.HabiroHopf.PairingBraiding

/-!
# Tests for the functor from the free category on a Habiro Hopf algebra

One braided monoidal functor between the free categories carries the generating Habiro Hopf algebra
to the generating BP Hopf algebra, up to monoidal isomorphism, and it is an equivalence.  Its values
on the structure morphisms are given in the pairs of elements of any group.

The constant functor at the unit object carries none, and no functor carries the Habiro Hopf algebra
on the generating object whose pairing crosses its factors.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal CrossedSetRel
open BPHopfObj.Transfer (Sq tensorIso' unitIso)

namespace StatementNotions.HabiroHopfFunctorSanity

open FreeHabiroHopfCat (gen habiroHopfObj)

/-- **There is a functor that carries the generating Habiro Hopf algebra to the generating BP Hopf
algebra.** -/
theorem exists_isMappedToBP :
    ∃ (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) (_ : Γ.Braided) (A : HabiroHopfObj gen)
      (K : BPHopfObj FreeFactorizableBPHopfCat.gen), A.IsMappedToBP Γ K := by
  obtain ⟨K, hf, hn, hK⟩ := FreeFactorizableBPHopfCat.exists_factorizable_bpHopfObj
  obtain ⟨Γ, _, h, -⟩ := exists_isEquivalence_isMappedToBP hf hn hK
  exact ⟨Γ, inferInstance, _, K, h⟩

/-- **The constant functor at the unit object carries no Habiro Hopf algebra to a BP Hopf
algebra.** -/
theorem exists_not_isMappedToBP :
    ∃ (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) (_ : Γ.Braided),
      ∀ (A : HabiroHopfObj gen) (K : BPHopfObj FreeFactorizableBPHopfCat.gen),
        ¬ A.IsMappedToBP Γ K :=
  ⟨(Functor.const _).obj (𝟙_ _), braidedConst _ _, fun _ _ ⟨_, _, e, _⟩ =>
    isEmpty_gen_iso_unit.false e.symm⟩

/-- **No functor carries another Habiro Hopf algebra on the generating object**: there is one whose
pairing crosses its factors. -/
theorem exists_crossed_not_isMappedToBP :
    (∃ A : HabiroHopfObj gen, A.pairing = (β_ gen gen).hom ≫ habiroHopfObj.pairing) ∧
      ∀ (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) [Γ.Braided] (A : HabiroHopfObj gen)
        (K : BPHopfObj FreeFactorizableBPHopfCat.gen),
        A.pairing = (β_ gen gen).hom ≫ habiroHopfObj.pairing → ¬ A.IsMappedToBP Γ K := by
  obtain ⟨A, -, -, -, -, -, -, -, h, -⟩ :=
    HabiroHopfObj.exists_crossed FreeHabiroHopfCat.exists_hasStructureMaps
  refine ⟨⟨A, h⟩, ?_⟩
  rintro Γ _ _ K h ⟨rfl, -⟩
  exact FreeHabiroHopfCat.braiding_pairing_ne h.symm

variable {Γ Γ' : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat} [Γ.Braided] [Γ'.Braided]
  {A A' : HabiroHopfObj gen} {K K' : BPHopfObj FreeFactorizableBPHopfCat.gen}

/-- **There is a functor for each copy of the generating BP Hopf algebra.** -/
theorem exists_isMappedToBP_of_isMappedTo
    (hK : FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K) :
    ∃ (Γ : FreeHabiroHopfCat ⥤ FreeFactorizableBPHopfCat) (_ : Γ.Braided),
      habiroHopfObj.IsMappedToBP Γ K := by
  obtain ⟨hf, hn⟩ := isFactorizable_of_isMappedTo hK
  obtain ⟨Γ, _, h, -⟩ := exists_isEquivalence_isMappedToBP hf hn hK
  exact ⟨Γ, inferInstance, h⟩

/-- **The functor carries the ribbon morphism and the integrals as well**: it is the functor that
carries the BP Hopf algebra of the generating Habiro Hopf algebra to the generating one. -/
theorem isMappedToBP_iff_isMappedTo : habiroHopfObj.IsMappedToBP Γ K ↔
    habiroHopfObj.toBP.IsMappedTo Γ K ∧
      FreeBPHopfCat.bpHopfObj.IsMappedTo FreeFactorizableBPHopfCat.quotientFunctor K :=
  HabiroHopfObj.isMappedToBP_iff_toBP

/-- **The functor is unique** up to a monoidal isomorphism, and it is an equivalence. -/
theorem isMappedToBP_unique (h : A.IsMappedToBP Γ K) (h' : A'.IsMappedToBP Γ' K') :
    Γ.IsEquivalence ∧ ∃ φ : Γ ≅ Γ', NatTrans.IsMonoidal φ.hom :=
  ⟨h.isEquivalence, h.exists_iso h'⟩

/-- **The image is factorizable and anomaly-free.** -/
theorem isMappedToBP_isFactorizable (h : A.IsMappedToBP Γ K) :
    K.IsFactorizable ∧ K.IsAnomalyFree :=
  h.isFactorizable

/-- **The values of the functor** on the ribbon element and its inverse, the copairing, the pairing,
the product, the unit, the coproduct, the counit and the antipode: some functor `Ψ` to relations
takes the image of the generating object to the pairs of elements of a group. -/
theorem isMappedToBP_values (h : A.IsMappedToBP Γ K) (G : Type) [Group G] :
    ∃ (Ψ : FreeFactorizableBPHopfCat ⥤ CrossedSetRel G) (_ : Ψ.Braided)
      (e : (Γ ⋙ Ψ).obj gen ≅ pairs G), ∀ x y z : G × G,
      ((ε (Γ ⋙ Ψ) ≫ (Γ ⋙ Ψ).map A.ribbon ≫ e.hom).rel .unit x ↔ x.2 = x.1⁻¹) ∧
      ((ε (Γ ⋙ Ψ) ≫ (Γ ⋙ Ψ).map A.ribbonInv ≫ e.hom).rel .unit x ↔ x.2 = x.1) ∧
      ((ε (Γ ⋙ Ψ) ≫ (Γ ⋙ Ψ).map A.copairing ≫ δ (Γ ⋙ Ψ) gen gen ≫ (e.hom ⊗ₘ e.hom)).rel .unit
        (x, y) ↔ x.1 = commutator y.1 y.2 * y.2⁻¹ ∧ x.2 = y.2 * y.1⁻¹ * y.2⁻¹) ∧
      (((e.inv ⊗ₘ e.inv) ≫ μ (Γ ⋙ Ψ) gen gen ≫ (Γ ⋙ Ψ).map A.pairing ≫ η (Γ ⋙ Ψ)).rel
        (x, y) .unit ↔ y.1 = commutator x.1 x.2 * x.2⁻¹ ∧ y.2 = x.2 * x.1⁻¹ * x.2⁻¹) ∧
      (((e.inv ⊗ₘ e.inv) ≫ μ (Γ ⋙ Ψ) gen gen ≫ (Γ ⋙ Ψ).map A.hopf.mul ≫ e.hom).rel (x, y) z ↔
        x.1 = y.2 * y.1 * y.2⁻¹ ∧ z.1 = y.1 ∧ z.2 = x.2 * y.2) ∧
      ((ε (Γ ⋙ Ψ) ≫ (Γ ⋙ Ψ).map A.hopf.one ≫ e.hom).rel .unit x ↔ x.2 = 1) ∧
      ((e.inv ≫ (Γ ⋙ Ψ).map A.hopf.comul ≫ δ (Γ ⋙ Ψ) gen gen ≫ (e.hom ⊗ₘ e.hom)).rel x (y, z) ↔
        z.2 = x.2 ∧ y.2 = x.2 * (commutator z.1 x.2)⁻¹ ∧
          y.1 = commutator z.1 x.2 * (x.1 * z.1⁻¹) * (commutator z.1 x.2)⁻¹) ∧
      ((e.inv ≫ (Γ ⋙ Ψ).map A.hopf.counit ≫ η (Γ ⋙ Ψ)).rel x .unit ↔ x.1 = 1) ∧
      ((e.inv ≫ (Γ ⋙ Ψ).map A.hopf.antipode ≫ e.hom).rel x y ↔
        y.1 = x.2 * x.1⁻¹ * x.2⁻¹ ∧ y.2 = commutator x.1 x.2 * x.2⁻¹) := by
  obtain ⟨Ψ, _, e, k⟩ := h.exists_pairs G
  have h₄ := (show CarriesHabiro (Γ ⋙ Ψ) e A (pairHabiro G) from
    ⟨k.hopf, k.copairing, k.ribbon⟩).pairing
  obtain ⟨⟨h₅, h₆, h₇, h₈, h₉⟩, h₃, h₁, h₂⟩ := k
  simp only [Sq, ← Iso.inv_comp_eq] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  simp only [tensorIso', unitIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    tensorIso_inv, tensorIso_hom, Category.assoc, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv]
    at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  refine ⟨Ψ, inferInstance, e, fun ⟨a, b⟩ _ _ => ?_⟩
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
  exact ⟨show (pairOne ≫ pairRibbon.inv).rel .unit (a, b) ↔ b = a⁻¹ by simp,
    show (pairOne ≫ pairRibbon.hom).rel .unit (a, b) ↔ b = a by simp,
    .rfl, .rfl, .rfl, .rfl, .rfl, .rfl, .rfl⟩

end StatementNotions.HabiroHopfFunctorSanity

end
