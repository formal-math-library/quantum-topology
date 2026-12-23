import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.CalabiYauTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.FreeEvaluation
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreZigzag
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.CircleWords
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedTransformation

/-!
# Models of the oriented presentation with a given Calabi–Yau value

A cusp of the positive point is the same as a trivialisation of the Serre automorphism, by
coherence cells. So, once an evaluation with adjoints on both sides and any cusp extend to coherent
cell data, every Calabi–Yau object is the value, with its transported trivialisation, of a model of
the oriented presentation.

## Main definitions

* `Bord2.Oriented.presentedTrivialisation`: the trivialisation at the positive point.
* `Bord2.Oriented.completion`: cell data on an evaluation with a right adjoint.

## Main results

* `Bord2.Oriented.exists_model_eq`: every Calabi–Yau object is the value of a model.
-/

open CategoryTheory Bicategory

namespace Canon.Bord2.Oriented

open SymmetricMonoidalBicategoryData SymmetricMonoidalPresentation.Free

universe w v u

variable {M : Type u} [Bicategory.{w, v} M]

section
variable [SymmetricMonoidalBicategoryData M]

/-- The trivialisation of the Serre automorphism given by coherent cell data: coherence cells
followed by the cusp of the positive point. -/
def CellData.serreTrivialisation (D : CellData M) (hD : D.IsCoherent) :
    serreAutomorphism (D.serreData hD) ≅ 𝟙 D.plus :=
  serreZigzagIso (D.serreData hD) ≪≫
    ⟨D.cuspPlus.hom, D.cuspPlus.inv, hD.cuspPlus_hom_inv, hD.cuspPlus_inv_hom⟩

variable {X X' : M} {ev : tensorObj X X' ⟶ unit} {R : unit ⟶ tensorObj X X'}

/-- Cell data on an evaluation with the unit and counit of an adjunction to `R`. -/
abbrev completion (η : 𝟙 _ ⟶ ev ≫ R) (ε : R ≫ ev ⟶ 𝟙 _) (θ : ev ≫ R ⟶ 𝟙 _)
    (cup : 𝟙 _ ⟶ R ≫ ev) (p : CellPair (zigzagFst ev (R ≫ braiding X X')) (𝟙 X))
    (q : CellPair (zigzagSnd ev (R ≫ braiding X X')) (𝟙 X')) : CellData M :=
  ⟨X, X', ev, R, ⟨θ, η⟩, cup, ε, p, q⟩

end

/-- The trivialisation of the Serre automorphism of the positive point of the presentation. -/
def presentedTrivialisation :
    serreAutomorphism (presentedData.serreData isCoherent_presentedData) ≅ 𝟙 presentedData.plus :=
  presentedData.serreTrivialisation isCoherent_presentedData

variable [SymmetricMonoidalBicategory M]

set_option maxHeartbeats 4000000 in
-- The value of a long pasting has to be unfolded.
/-- Evaluation takes the trivialisation of the presentation to that of the data. -/
theorem map₂_presentedTrivialisation (D : CellData M) (hD : D.IsCoherent) :
    (evalHomomorphism (D.toModel hD)).map₂ presentedTrivialisation.hom =
      (D.serreTrivialisation hD).hom := rfl

variable {X X' : M} {ev : tensorObj X X' ⟶ unit} {R : unit ⟶ tensorObj X X'}

set_option maxHeartbeats 4000000 in
-- Both sides are unfolded down to the evaluation, its adjoint and the adjunction.
/-- The comparison of Serre automorphisms depends only on the evaluation and the adjunction. -/
theorem serreComparison_completion (η : 𝟙 _ ⟶ ev ≫ R) (ε : R ≫ ev ⟶ 𝟙 _)
    {θ θ' cup cup' p p' q q'} (hD : (completion η ε θ cup p q).IsCoherent)
    (hD' : (completion η ε θ' cup' p' q').IsCoherent) (h : IsFullyDualizableObject X) :
    (evalHomomorphism ((completion η ε θ cup p q).toModel hD)).serreComparison
        (presentedData.serreData isCoherent_presentedData) h =
      (evalHomomorphism ((completion η ε θ' cup' p' q').toModel hD')).serreComparison
        (presentedData.serreData isCoherent_presentedData) h := rfl

variable (M) in
/-- An evaluation with adjoints on both sides and any cusp extend to coherent cell data. -/
def HasCompletions : Prop :=
  ∀ {X X' : M} {ev : tensorObj X X' ⟶ unit} {R : unit ⟶ tensorObj X X'} (adj : ev ⊣ R),
    Nonempty (R ⊣ ev) → Nonempty (zigzagSnd ev (R ≫ braiding X X') ≅ 𝟙 X') →
      ∀ p : zigzagFst ev (R ≫ braiding X X') ≅ 𝟙 X, ∃ θ cup q,
        (completion adj.unit adj.counit θ cup ⟨p.hom, p.inv⟩ q).IsCoherent

set_option maxHeartbeats 4000000 in
-- The image of the trivialisation is unfolded.
/-- Every Calabi–Yau object is the value at the positive point of a model, with its transported
trivialisation. -/
theorem exists_model_eq (hM : HasCompletions M) (Y : CalabiYauObject M) :
    ∃ (I : presentation.Model M)
      (h : IsFullyDualizableObject ((evalHomomorphism I).obj presentedData.plus)),
      (⟨_, h, (evalHomomorphism I).trivialisationImage h presentedTrivialisation⟩ :
        CalabiYauObject M) = Y := by
  obtain ⟨X, hX, t₀⟩ := Y
  let d := hX.serreData
  obtain ⟨i⟩ := d.nonempty_evRight_iso t₀
  have : IsRightAdjoint d.ev := hX.exists_adjoint_ev.choose_spec.1
  obtain ⟨j⟩ := d.toDualData.nonempty_leftAdjoint_iso (BicatAdjunction.ofIsoRight d.adj i)
    (Adjunction.ofIsRightAdjoint d.ev)
  have hL : Nonempty (d.evRight ⊣ d.ev) :=
    ⟨BicatAdjunction.ofIsoLeft (Adjunction.ofIsRightAdjoint d.ev) (j ≪≫ i.symm)⟩
  let r : d.evRight ≫ braiding X d.dual ≅ d.coev :=
    whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (syllepsis d.dual X).symm ≪≫ ρ_ _
  have hz : Nonempty (zigzagSnd d.ev (d.evRight ≫ braiding X d.dual) ≅ 𝟙 d.dual) :=
    ⟨zigzagSndCongr (Iso.refl _) r ≪≫ d.zigzag'.some⟩
  let p₀ := zigzagFstCongr (Iso.refl d.ev) r ≪≫ d.zigzag.some
  obtain ⟨θ₀, cup₀, q₀, h₀⟩ := hM d.adj hL hz p₀
  let Z₀ := evalHomomorphism ((completion _ _ θ₀ cup₀ ⟨p₀.hom, p₀.inv⟩ q₀).toModel h₀)
  let U : serreAutomorphism d ≅ zigzagFst d.ev (d.evRight ≫ braiding X d.dual) :=
    Z₀.serreComparison (presentedData.serreData isCoherent_presentedData) hX ≪≫
      serreZigzagIso d
  obtain ⟨θ, cup, q, hD⟩ := hM d.adj hL hz (U.symm ≪≫ t₀)
  refine ⟨(completion _ _ θ cup _ q).toModel hD, hX, ?_⟩
  congr 1
  refine Iso.ext ?_
  let Z := evalHomomorphism ((completion _ _ θ cup _ q).toModel hD)
  change (Z.serreComparison (presentedData.serreData isCoherent_presentedData) hX).hom ≫
    Z.map₂ presentedTrivialisation.hom ≫ 𝟙 _ = t₀.hom
  rw [serreComparison_completion _ _ hD h₀ hX, map₂_presentedTrivialisation]
  change (Z₀.serreComparison (presentedData.serreData isCoherent_presentedData) hX).hom ≫
      ((serreZigzagIso d).hom ≫
    (U.symm ≪≫ t₀).hom) ≫ 𝟙 _ = t₀.hom
  refine (congrArg _ (Category.comp_id _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (U.hom_inv_id_assoc t₀.hom)

/-- The cell data of the universal model are the generators. -/
theorem universalData_eq : universalData = presentedData := by
  simp only [universalData, CellData.ofModel, presentedData, genCell,
    eq_of_heq (universalModel_hom₂ .circleBirth), eq_of_heq (universalModel_hom₂ .circleDeath),
    eq_of_heq (universalModel_hom₂ .saddle), eq_of_heq (universalModel_hom₂ .saddle'),
    eq_of_heq (universalModel_hom₂ .cuspPlusDeath), eq_of_heq (universalModel_hom₂ .cuspPlusBirth),
    eq_of_heq (universalModel_hom₂ .cuspMinusDeath),
    eq_of_heq (universalModel_hom₂ .cuspMinusBirth)]
  rfl

/-- Evaluation at the positive point is surjective on objects. -/
theorem exists_evaluation_obj_eq (hM : HasCompletions M) (Y : CalabiYauObject M) :
    ∃ Z, (evaluation M).obj Z = Y := by
  obtain ⟨I, h, hI⟩ := exists_model_eq hM Y
  refine ⟨evalHomomorphism I, hI ▸ ?_⟩
  have key : ∀ (D₀ : CellData presentation.Free) (e : presentedData = D₀) (h₀ : D₀.IsCoherent)
      (g : IsFullyDualizableObject ((evalHomomorphism I).obj D₀.plus)),
      (⟨_, g, (evalHomomorphism I).trivialisationImage g (D₀.serreTrivialisation h₀)⟩ :
        CalabiYauObject M) = ⟨_, h,
          (evalHomomorphism I).trivialisationImage h presentedTrivialisation⟩ := by
    rintro D₀ rfl h₀ g
    rfl
  exact key universalData universalData_eq.symm isCoherent_universalData _

end Canon.Bord2.Oriented
