import Canon.DGGPR.Proofs.StateSpace.HandleAdjoint
import Canon.StatementNotions.LyubashenkoRepresentation.Proofs.NestedCopairing
import Canon.Lyubashenko.Proofs.Bichrome.IntegralAntipode
import Canon.TensorCat.CoendMonodromy

/-!
# The copairing of the coend by the integral

The coproduct of the normalised integral is a non-degenerate copairing of the coend of a
factorizable finite ribbon category with itself.  Lyubashenko's operators are their own adjoints for
it: `T`, the conjugate of `T` by `S`, and the twist `(T ⊗ T) Ω` of the inner legs of two factors for
the nested copairing of `F ⊗ F`.

## Main definitions

* `StatementNotions.DGGPR.innerPairing`: the operator `Ω`.

## Main results

* `StatementNotions.DGGPR.joinOperator_eq`: the twist of the inner legs is `(T ⊗ T) Ω`.
* `StatementNotions.DGGPR.exists_contraction`: the operator `S`, and the conjugate of `T` by it.
* `StatementNotions.DGGPR.exists_handleCopairing`: the copairing and the adjoints.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v u

namespace StatementNotions.DGGPR

section Copairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F : C}

/-- The inner legs of the coproducts of two factors, paired. -/
def innerPairing (Δ : F ⟶ F ⊗ F) (w : F ⊗ F ⟶ 𝟙_ C) : F ⊗ F ⟶ F ⊗ F :=
  (Δ ⊗ₘ Δ) ≫ (α_ F F (F ⊗ F)).hom ≫ F ◁ ((α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom)

/-- An endomorphism that is its own adjoint for a copairing is so on both factors for the nested
copairing. -/
theorem nestCopairing_comp_tensorHom {c : 𝟙_ C ⟶ F ⊗ F} {T : F ⟶ F}
    (h : c ≫ T ▷ F = c ≫ F ◁ T) :
    nestCopairing c c (𝟙 _) ≫ (T ⊗ₘ T) ▷ (F ⊗ F) =
      nestCopairing c c (𝟙 _) ≫ (F ⊗ F) ◁ (T ⊗ₘ T) := by
  have h₁ := nestCopairing_comp_outer (P := c) (s := 𝟙 (F ⊗ F)) h
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h₂ := nestCopairing_comp_inner (c := c) (s := 𝟙 (F ⊗ F)) h
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  conv_lhs => rw [MonoidalCategory.tensorHom_def', comp_whiskerRight, reassoc_of% h₂,
    whisker_exchange, reassoc_of% h₁]
  rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp]

/-- The pairing of inner legs is its own adjoint for the nested coproducts of a point whose two
contractions agree. -/
theorem nestCopairing_comp_innerPairing {Δ : F ⟶ F ⊗ F} {w : F ⊗ F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
    (hΔ : Δ ≫ Δ ▷ F ≫ (α_ F F F).hom = Δ ≫ F ◁ Δ)
    (h : (λ_ F).inv ≫ (Λ ≫ Δ) ▷ F ≫ (α_ F F F).hom ≫ F ◁ w ≫ (ρ_ F).hom =
      (ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom) :
    nestCopairing (Λ ≫ Δ) (Λ ≫ Δ) (𝟙 _) ≫ innerPairing Δ w ▷ (F ⊗ F) =
      nestCopairing (Λ ≫ Δ) (Λ ≫ Δ) (𝟙 _) ≫ (F ⊗ F) ◁ innerPairing Δ w := by
  obtain ⟨S, hS⟩ : ∃ S : F ⟶ F, S = (λ_ F).inv ≫ (Λ ≫ Δ) ▷ F ≫ (α_ F F F).hom ≫ F ◁ w ≫
    (ρ_ F).hom := ⟨_, rfl⟩
  have e₁ : nestCopairing (Λ ≫ Δ) (Λ ≫ Δ) (𝟙 _) ≫ innerPairing Δ w ▷ (F ⊗ F) =
      Λ ≫ Δ ≫ F ◁ (Δ ≫ (S ≫ Δ) ▷ F ≫ (α_ F F F).hom) ≫ (α_ F F (F ⊗ F)).inv := by
    calc _ = Λ ≫ Δ ≫ (F ◁ ((λ_ F).inv ≫ (Λ ≫ Δ) ▷ F) ≫ Δ ▷ ((F ⊗ F) ⊗ F)) ⊗≫
          F ◁ (F ◁ ((Δ ▷ F) ▷ F)) ⊗≫ F ◁ (w ▷ (F ⊗ (F ⊗ F))) ⊗≫ 𝟙 ((F ⊗ F) ⊗ (F ⊗ F)) := by
          rw [nestCopairing, innerPairing, MonoidalCategory.tensorHom_def]
          monoidal
      _ = Λ ≫ (Δ ≫ Δ ▷ F ≫ (α_ F F F).hom) ≫
          F ◁ (F ◁ ((λ_ F).inv ≫ (Λ ≫ (Δ ≫ Δ ▷ F ≫ (α_ F F F).hom)) ▷ F)) ⊗≫
            F ◁ (w ▷ (F ⊗ (F ⊗ F))) ⊗≫ 𝟙 ((F ⊗ F) ⊗ (F ⊗ F)) := by
          rw [whisker_exchange]; monoidal
      _ = Λ ≫ Δ ≫ F ◁ Δ ≫ F ◁ (F ◁ ((λ_ F).inv ≫ (Λ ≫ Δ) ▷ F)) ⊗≫
            F ◁ (((F ⊗ F) ◁ Δ ≫ w ▷ (F ⊗ F)) ▷ F) ⊗≫ 𝟙 ((F ⊗ F) ⊗ (F ⊗ F)) := by
          rw [hΔ]; monoidal
      _ = Λ ≫ Δ ≫ F ◁ (Δ ≫ (((ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ w ▷ F ≫
          (λ_ F).hom) ≫ Δ) ▷ F ≫ (α_ F F F).hom) ≫ (α_ F F (F ⊗ F)).inv := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [← h, hS]
  have e₂ : nestCopairing (Λ ≫ Δ) (Λ ≫ Δ) (𝟙 _) ≫ (F ⊗ F) ◁ innerPairing Δ w =
      Λ ≫ Δ ≫ F ◁ (Δ ≫ (S ≫ Δ) ▷ F ≫ (α_ F F F).hom) ≫ (α_ F F (F ⊗ F)).inv := by
    calc _ = Λ ≫ Δ ≫ F ◁ ((λ_ F).inv ≫ ((Λ ≫ Δ) ▷ F ≫ (F ⊗ F) ◁ Δ)) ⊗≫
          F ◁ (F ◁ (Δ ▷ (F ⊗ F))) ⊗≫ (F ⊗ (F ⊗ F)) ◁ (w ▷ F) ⊗≫ 𝟙 ((F ⊗ F) ⊗ (F ⊗ F)) := by
          rw [nestCopairing, innerPairing, MonoidalCategory.tensorHom_def']
          monoidal
      _ = Λ ≫ (Δ ≫ F ◁ Δ) ≫ F ◁ (((λ_ F).inv ≫ (Λ ≫ (Δ ≫ F ◁ Δ)) ▷ F) ▷ F) ⊗≫
          (F ⊗ (F ⊗ F)) ◁ (w ▷ F) ⊗≫ 𝟙 ((F ⊗ F) ⊗ (F ⊗ F)) := by
          rw [← whisker_exchange]; monoidal
      _ = Λ ≫ (Δ ≫ Δ ▷ F ≫ (α_ F F F).hom) ≫ F ◁ (((λ_ F).inv ≫ (Λ ≫ Δ) ▷ F) ▷ F) ⊗≫
          F ◁ ((Δ ▷ (F ⊗ F) ≫ (F ⊗ F) ◁ w) ▷ F) ⊗≫ 𝟙 ((F ⊗ F) ⊗ (F ⊗ F)) := by
          rw [← hΔ]; monoidal
      _ = _ := by rw [hΔ, ← whisker_exchange, hS]; monoidal
  rw [e₁, e₂]

/-- A copairing whose two contractions with a pairing are one automorphism, self-adjoint for the
pairing, is the coevaluation of an exact pairing. -/
@[instance_reducible]
def contractionPairing {c : 𝟙_ C ⟶ F ⊗ F} {w : F ⊗ F ⟶ 𝟙_ C} (S : F ≅ F)
    (hl : S.hom = (λ_ F).inv ≫ c ▷ F ≫ (α_ F F F).hom ≫ F ◁ w ≫ (ρ_ F).hom)
    (hr : S.hom = (ρ_ F).inv ≫ F ◁ c ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom)
    (hs : S.inv ▷ F ≫ w = F ◁ S.inv ≫ w) : ExactPairing F F where
  coevaluation' := c
  evaluation' := S.inv ▷ F ≫ w
  coevaluation_evaluation' := by
    calc _ = (F ◁ c ≫ S.inv ▷ (F ⊗ F)) ≫ (α_ F F F).inv ≫ w ▷ F := by monoidal
      _ = (ρ_ F).hom ≫ S.inv ≫ ((ρ_ F).inv ≫ F ◁ c ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom) ≫
          (λ_ F).inv := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [← hr, Iso.inv_hom_id_assoc]
  evaluation_coevaluation' := by
    calc _ = (c ▷ F ≫ (F ⊗ F) ◁ S.inv) ≫ (α_ F F F).hom ≫ F ◁ w := by rw [hs]; monoidal
      _ = (λ_ F).hom ≫ S.inv ≫ ((λ_ F).inv ≫ c ▷ F ≫ (α_ F F F).hom ≫ F ◁ w ≫ (ρ_ F).hom) ≫
          (ρ_ F).inv := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← hl, Iso.inv_hom_id_assoc]

end Copairing

section Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F}

/-- The pairing of inner legs is the monodromy of the inner strands. -/
theorem leg_innerPairing (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) (X Y : C) :
    (i X ⊗ₘ i Y) ≫ innerPairing Δ w =
      (𝟙 _ ⊗≫ X ◁ (((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C)) ⊗≫ 𝟙 _) ≫
        (i X ⊗ₘ i Y) := by
  obtain ⟨M, hM⟩ : ∃ M : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y,
    M = (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom := ⟨_, rfl⟩
  have key : (coendComulLeg X ⊗ₘ coendComulLeg Y) ≫
      (α_ (X ⊗ (ᘁX : C)) (X ⊗ (ᘁX : C)) ((Y ⊗ (ᘁY : C)) ⊗ (Y ⊗ (ᘁY : C)))).hom ≫
        (X ⊗ (ᘁX : C)) ◁ ((α_ (X ⊗ (ᘁX : C)) (Y ⊗ (ᘁY : C)) (Y ⊗ (ᘁY : C))).inv ≫
          coendPairingTangle X Y ▷ (Y ⊗ (ᘁY : C)) ≫ (λ_ (Y ⊗ (ᘁY : C))).hom) =
      𝟙 _ ⊗≫ X ◁ (M ▷ (ᘁY : C)) ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ X ◁ (η_ (ᘁX : C) X ▷ ((ᘁX : C) ⊗ (Y ⊗ (ᘁY : C)))) ⊗≫
          X ◁ ((ᘁX : C) ◁ (X ◁ (((ᘁX : C) ⊗ Y) ◁ (η_ (ᘁY : C) Y ▷ (ᘁY : C)) ≫
            M ▷ (((ᘁY : C) ⊗ Y) ⊗ (ᘁY : C))))) ⊗≫
          X ◁ ((ᘁX : C) ◁ (ε_ (ᘁX : C) X ▷ ((Y ⊗ (ᘁY : C)) ⊗ (Y ⊗ (ᘁY : C))))) ⊗≫
          X ◁ ((ᘁX : C) ◁ (ε_ (ᘁY : C) Y ▷ (Y ⊗ (ᘁY : C)))) ⊗≫ 𝟙 _ := by
          rw [coendPairingTangle, ← hM, MonoidalCategory.tensorHom_def]
          simp only [coendComulLeg, MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ ((η_ (ᘁX : C) X ▷ ((ᘁX : C) ⊗ Y) ≫ ((ᘁX : C) ⊗ X) ◁ M) ▷ (ᘁY : C)) ⊗≫
          X ◁ ((ᘁX : C) ◁ ((X ⊗ (ᘁX : C)) ◁ (Y ◁ (η_ (ᘁY : C) Y ▷ (ᘁY : C))) ≫
            ε_ (ᘁX : C) X ▷ (Y ⊗ (((ᘁY : C) ⊗ Y) ⊗ (ᘁY : C))))) ⊗≫
          X ◁ ((ᘁX : C) ◁ (ε_ (ᘁY : C) Y ▷ (Y ⊗ (ᘁY : C)))) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (M ▷ (ᘁY : C)) ⊗≫
          X ◁ ((η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ _ _ _).hom ≫ (ᘁX : C) ◁ ε_ (ᘁX : C) X) ▷
            (Y ⊗ (ᘁY : C))) ⊗≫
          X ◁ ((ᘁX : C) ◁ ((Y ◁ η_ (ᘁY : C) Y ≫ (α_ _ _ _).inv ≫ ε_ (ᘁY : C) Y ▷ Y) ▷
            (ᘁY : C))) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (η_ (ᘁX : C) X) M, whisker_exchange (ε_ (ᘁX : C) X)]
          monoidal
      _ = _ := by
          rw [ExactPairing.evaluation_coevaluation, ExactPairing.coevaluation_evaluation]
          monoidal
  have h : (i X ⊗ₘ (i Y ⊗ₘ i Y)) ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom =
      ((α_ (X ⊗ (ᘁX : C)) (Y ⊗ (ᘁY : C)) (Y ⊗ (ᘁY : C))).inv ≫
        coendPairingTangle X Y ▷ (Y ⊗ (ᘁY : C)) ≫ (λ_ (Y ⊗ (ᘁY : C))).hom) ≫ i Y := by
    rw [← hw, associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
      MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, leftUnitor_naturality]
  rw [innerPairing, tensorHom_comp_tensorHom_assoc, hΔ, hΔ, ← tensorHom_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft, h, ← hM, ← key]
  simp only [Category.assoc, whiskerLeft_comp_tensorHom]

omit [BraidedCategory C] in
/-- An endomorphism of the coend on both factors acts on the inner strands. -/
theorem leg_tensorHom {T : F ⟶ F} {X Y : C} {a : (ᘁX : C) ⟶ (ᘁX : C)} {b : Y ⟶ Y}
    (ha : i X ≫ T = X ◁ a ≫ i X) (hb : i Y ≫ T = b ▷ (ᘁY : C) ≫ i Y) :
    (i X ⊗ₘ i Y) ≫ (T ⊗ₘ T) =
      (𝟙 _ ⊗≫ X ◁ ((a ⊗ₘ b) ▷ (ᘁY : C)) ⊗≫ 𝟙 _) ≫ (i X ⊗ₘ i Y) := by
  rw [tensorHom_comp_tensorHom, ha, hb, ← tensorHom_comp_tensorHom]
  congr 1
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- The twist of the coend, read on the second strand of a leg. -/
theorem leg_twist (hθ : IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i) {T : F ⟶ F}
    (hT : ∀ X : C, i X ≫ T = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) (X : C) :
    i X ≫ T = X ◁ (θ.hom.app (ᘁX : C) : (ᘁX : C) ⟶ (ᘁX : C)) ≫ i X := by
  have h := hF.1 (θ.hom.app X : X ⟶ X)
  rw [hθ.leftAdjointMate_app X] at h
  exact (hT X).trans h

/-- **The pairing of inner legs with the twist of both factors** is the twist of the pair of inner
strands. -/
theorem leg_innerPairing_twist (hθ : IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i)
    (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) {T : F ⟶ F}
    (hT : ∀ X : C, i X ≫ T = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) (X Y : C) :
    (i X ⊗ₘ i Y) ≫ innerPairing Δ w ≫ (T ⊗ₘ T) =
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫
        (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
          ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
          (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
        (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y) := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hM : t ((ᘁX : C) ⊗ Y) =
      ((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ≫ (t (ᘁX : C) ⊗ₘ t Y) := by
    rw [ht, Category.assoc]
    exact hθ.1 _ _
  have key : ∀ s : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y,
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
        s ▷ (ᘁY : C) ≫ (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
          (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y) =
        (𝟙 _ ⊗≫ X ◁ (s ▷ (ᘁY : C)) ⊗≫ 𝟙 _) ≫ (i X ⊗ₘ i Y) := fun s => by
    simp only [monoidalComp]
    monoidal
  have hTT : (i X ⊗ₘ i Y) ≫ (T ⊗ₘ T) =
      (𝟙 _ ⊗≫ X ◁ ((t (ᘁX : C) ⊗ₘ t Y) ▷ (ᘁY : C)) ⊗≫ 𝟙 _) ≫ (i X ⊗ₘ i Y) :=
    leg_tensorHom (by rw [ht]; exact leg_twist hθ hF hT X) (by rw [ht]; exact hT Y)
  refine Eq.trans ?_ ((key (t ((ᘁX : C) ⊗ Y))).symm.trans (by rw [ht]))
  rw [hM, ← Category.assoc, leg_innerPairing hw hΔ, Category.assoc, hTT]
  simp only [monoidalComp]
  monoidal

/-- **The twist of the inner legs** is the twist of both factors with the pairing of inner legs, in
either order. -/
theorem joinOperator_eq (hθ : IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i)
    (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) {T : F ⟶ F} {J : F ⊗ F ⟶ F ⊗ F}
    (hT : ∀ X : C, i X ≫ T = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hJ : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ J =
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫
        (X ◁ ((α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
          ((θ.hom.app ((ᘁX : C) ⊗ Y) : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y) ▷ (ᘁY : C)) ≫
          (α_ (ᘁX : C) Y (ᘁY : C)).hom)) ≫
        (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (i X ⊗ₘ i Y)) :
    J = (T ⊗ₘ T) ≫ innerPairing Δ w ∧ J = innerPairing Δ w ≫ (T ⊗ₘ T) := by
  have h : J = innerPairing Δ w ≫ (T ⊗ₘ T) := hF.pair_hom_ext fun X Y =>
    (hJ X Y).trans (leg_innerPairing_twist hθ hF hw hΔ hT X Y).symm
  refine ⟨h.trans (hF.pair_hom_ext fun X Y => ?_), h⟩
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hTT : (i X ⊗ₘ i Y) ≫ (T ⊗ₘ T) =
      (𝟙 _ ⊗≫ X ◁ ((t (ᘁX : C) ⊗ₘ t Y) ▷ (ᘁY : C)) ⊗≫ 𝟙 _) ≫ (i X ⊗ₘ i Y) :=
    leg_tensorHom (by rw [ht]; exact leg_twist hθ hF hT X) (by rw [ht]; exact hT Y)
  have hc : ((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ≫ (t (ᘁX : C) ⊗ₘ t Y) =
      (t (ᘁX : C) ⊗ₘ t Y) ≫ (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom := by
    rw [Category.assoc, ← BraidedCategory.braiding_naturality,
      ← BraidedCategory.braiding_naturality_assoc]
  have key : ∀ p q : (ᘁX : C) ⊗ Y ⟶ (ᘁX : C) ⊗ Y,
      (𝟙 ((X ⊗ (ᘁX : C)) ⊗ (Y ⊗ (ᘁY : C))) ⊗≫ X ◁ (p ▷ (ᘁY : C)) ⊗≫
        𝟙 ((X ⊗ (ᘁX : C)) ⊗ (Y ⊗ (ᘁY : C)))) ≫
        (𝟙 _ ⊗≫ X ◁ (q ▷ (ᘁY : C)) ⊗≫ 𝟙 _) ≫ (i X ⊗ₘ i Y) =
      (𝟙 _ ⊗≫ X ◁ ((p ≫ q) ▷ (ᘁY : C)) ⊗≫ 𝟙 _) ≫ (i X ⊗ₘ i Y) := fun p q => by
    simp only [monoidalComp]
    monoidal
  rw [← Category.assoc, leg_innerPairing hw hΔ, Category.assoc, hTT, key, hc, ← key,
    ← leg_innerPairing hw hΔ, ← Category.assoc, ← hTT, Category.assoc]

/-- The monodromy of the coend with itself pairs the inner legs. -/
theorem innerPairing_eq (hF : IsDualCoend (𝟭 C) F i)
    (hw : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) {Ω : F ⊗ F ⟶ F ⊗ F}
    (hΩ : IsCoendMonodromy (𝟭 C) F i Ω) : innerPairing Δ w = Ω := by
  refine hF.pair_hom_ext fun X Y => ?_
  rw [leg_innerPairing hw hΔ, hΩ.2.2]
  refine congrArg (· ≫ (i X ⊗ₘ i Y)) ?_
  simp [onTensor, monoidalComp]

end Legs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F}
  {T S : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}

omit [IsAlgClosed k] [RigidCategory C] [BraidedCategory C] in
/-- A multiple of an integral is an integral. -/
theorem isTwoSidedIntegral_smul {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} (h : IsTwoSidedIntegral m ε Λ)
    (c : k) : IsTwoSidedIntegral m ε (c • Λ) :=
  ⟨by rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, h.1,
      Linear.comp_smul],
    by rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, h.2,
      Linear.comp_smul]⟩

omit [IsAlgClosed k] in
/-- **The contraction by the integral.** For an integral with non-zero twist values the contraction
of its coproduct with the pairing is an automorphism `S`, the same from either side and its own
adjoint.  It conjugates `T` to the insertion of the integral, scaled to have value one and twisted
back. -/
theorem exists_contraction (hθ : IsRibbon θ) (hF : IsDualCoend (𝟭 C) F i)
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y) (hnd : IsNondegeneratePairing w)
    (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
    (hT : ∀ X : C, i X ≫ T.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X)
    (hΛ : IsTwoSidedIntegral m ε Λ) {dp dm : k} (hp : dp ≠ 0) (hq : dm ≠ 0)
    (hdp : Λ ≫ T.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ T.inv ≫ ε = dm • 𝟙 (𝟙_ C)) :
    ∃ (S : F ≅ F) (Λ' : 𝟙_ C ⟶ F) (c : k) (M : F ≅ F),
      (IsTwoSidedIntegral m ε Λ' ∧ Λ' ≫ T.inv ≫ ε = 𝟙 (𝟙_ C) ∧
        Λ' ≫ T.hom ≫ ε = c • 𝟙 (𝟙_ C) ∧ M.hom = Lyubashenko.MappingClass.insert m (Λ' ≫ T.inv)) ∧
      S.hom = (λ_ F).inv ≫ ((Λ ≫ Δ) ▷ F) ≫ (α_ F F F).hom ≫ (F ◁ w) ≫ (ρ_ F).hom ∧
      M.hom ≫ S.hom = S.hom ≫ T.hom ∧ T.hom ≫ S.hom = S.hom ≫ M.hom ∧
      S.hom = (ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom ∧
      S.inv ▷ F ≫ w = F ◁ S.inv ≫ w := by
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  obtain ⟨N, hN, hN'⟩ := hF.exists_twistAuto θ
  obtain rfl : T = N := Iso.ext (hF.hom_ext fun X => (hT X).trans (hN X).symm)
  have hΛ' := isTwoSidedIntegral_smul hΛ dm⁻¹
  have hd' : (dm⁻¹ • Λ) ≫ T.inv ≫ ε = 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, hdm, smul_smul, inv_mul_cancel₀ hq, one_smul]
  have hdp' : (dm⁻¹ • Λ) ≫ T.hom ≫ ε = (dm⁻¹ * dp) • 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, hdp, smul_smul]
  obtain ⟨M, hM, hSM, hMs, hMN⟩ := Lyubashenko.MappingClass.exists_loopIso
    (Lyubashenko.MappingClass.hasStrandTwists_of_isDualCoend hF θ) hθ hω hm.isLegMul hN hN' he hΛ'
    hd' k hΔ hγ.2 hnd (mul_ne_zero (inv_ne_zero hq) hp) hdp'
  let K : F ≅ F := T.symm ≪≫ M.symm ≪≫ T.symm
  have hK : K.hom = M.inv ≫ T.inv ≫ M.inv := by
    rw [← cancel_epi M.hom]
    exact hMN.trans (by simp)
  let S : F ≅ F := ⟨dp • K.hom, dp⁻¹ • K.inv, by simp [smul_smul, hp], by simp [smul_smul, hp]⟩
  have hs : ∀ {X : C} {f : X ⟶ F} {g : X ⟶ F}, f = (dm⁻¹ * dp) • g → dm • f = dp • g := fun h => by
    rw [h, smul_smul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  refine ⟨S, dm⁻¹ • Λ, dm⁻¹ * dp, M, ⟨hΛ', hd', hdp', hM⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hs (Lyubashenko.MappingClass.leftContract_eq k hnd hSM hMs)
    simp only [Linear.smul_comp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ hq, one_smul] at h
    exact h.symm
  · change M.hom ≫ (dp • K.hom) = (dp • K.hom) ≫ T.hom
    rw [Linear.comp_smul, Linear.smul_comp]
    exact congrArg (dp • ·) hMN
  · change T.hom ≫ (dp • K.hom) = (dp • K.hom) ≫ M.hom
    rw [Linear.comp_smul, Linear.smul_comp]
    conv_rhs => rw [hK]
    simp [K]
  · have h := hs hSM
    simp only [Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ hq, one_smul] at h
    exact h.symm
  · refine _root_.DGGPR.inv_whiskerRight_pairing ?_
    change (dp • K.hom) ▷ F ≫ w = F ◁ (dp • K.hom) ≫ w
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.smul_comp]
    exact congrArg (dp • ·) hMs

/-- **The loop of the coend**: the conjugate of `T` by `S` is the insertion of the integral, scaled
to have value one and twisted back.  The operator `S` contracts the coproduct of the integral from
either side and is its own adjoint for the pairing. -/
theorem exists_loop (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hop : Lyubashenko.IsHandleOperators θ i w Δ Λ T S J) :
    ∃ (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (Λ' : 𝟙_ C ⟶ F) (c : k) (M : F ≅ F),
      (IsDualCoendMul (𝟭 C) hop.isLeftCoendPairing.1 m ∧ (∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X) ∧
        IsTwoSidedIntegral m ε Λ' ∧ Λ' ≫ T.inv ≫ ε = 𝟙 (𝟙_ C) ∧
        Λ' ≫ T.hom ≫ ε = c • 𝟙 (𝟙_ C) ∧ M.hom = Lyubashenko.MappingClass.insert m (Λ' ≫ T.inv)) ∧
      M.hom ≫ S.hom = S.hom ≫ T.hom ∧ T.hom ≫ S.hom = S.hom ≫ M.hom ∧
      S.hom = (ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ w ▷ F ≫ (λ_ F).hom ∧
      S.inv ▷ F ≫ w = F ◁ S.inv ≫ w := by
  obtain ⟨m, ε, hm, hε, hΛ, hn⟩ := hop.exists_isTwoSidedIntegral
  have he : ∀ X : C, i X ≫ ε = ε_ (ᘁX : C) X := fun X => by simpa using hε.2 X
  obtain ⟨dp, hdp⟩ := Lyubashenko.exists_eq_smul_id hC h1 (Λ ≫ T.hom ≫ ε)
  obtain ⟨dm, hdm⟩ := Lyubashenko.exists_eq_smul_id hC h1 (Λ ≫ T.inv ≫ ε)
  have hd : dp * dm ≠ 0 := fun h => id_nonzero (𝟙_ C) (by
    rw [← hn, hdp, hdm, Linear.smul_comp, Linear.comp_smul, smul_smul, h, zero_smul])
  obtain ⟨S', Λ', c, M, h, hS, h'⟩ := exists_contraction hop.isRibbon hop.isLeftCoendPairing.1
    hop.isLeftCoendPairing.2 hop.isNondegenerate (fun X => by simpa using hop.isCoendComul.2 X)
    hop.comp_T hm he hΛ (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd) hdp hdm
  obtain rfl : S = S' := Iso.ext (hop.S_hom.trans hS.symm)
  exact ⟨m, ε, Λ', c, M, ⟨hm, he, h⟩, h'⟩

/-- **The coproduct of the integral is a copairing** for which Lyubashenko's operators are their
own adjoints. -/
theorem exists_handleCopairing (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hop : Lyubashenko.IsHandleOperators θ i w Δ Λ T S J) :
    ∃ P : ExactPairing F F, @ExactPairing.coevaluation _ _ _ _ _ P = Λ ≫ Δ ∧
      (Λ ≫ Δ) ≫ T.hom ▷ F = (Λ ≫ Δ) ≫ F ◁ T.hom ∧
      (Λ ≫ Δ) ≫ (S ≪≫ T ≪≫ S.symm).hom ▷ F = (Λ ≫ Δ) ≫ F ◁ (S ≪≫ T ≪≫ S.symm).hom ∧
      nestCopairing (Λ ≫ Δ) (Λ ≫ Δ) (𝟙 _) ≫ J.hom ▷ (F ⊗ F) =
        nestCopairing (Λ ≫ Δ) (Λ ≫ Δ) (𝟙 _) ≫ (F ⊗ F) ◁ J.hom := by
  obtain ⟨m, ε, Λ', c, M, ⟨hm, he, hΛ, hd, -, hM⟩, hMS, hTS, hr, hs⟩ := exists_loop hC h1 hop
  have hθ := hop.isRibbon
  have hF := hop.isLeftCoendPairing.1
  have hω := hop.isLeftCoendPairing.2
  have hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X) := fun X => by
    simpa using hop.isCoendComul.2 X
  obtain ⟨N, hN, hN'⟩ := hF.exists_twistAuto θ
  obtain rfl : T = N := Iso.ext (hF.hom_ext fun X => (hop.comp_T X).trans (hN X).symm)
  have hB : (S ≪≫ T ≪≫ S.symm).hom = M.hom := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, hMS]
  have hw₁ : M.hom ▷ F ≫ w = F ◁ T.hom ≫ w := hM ▸
    Lyubashenko.MappingClass.insert_whiskerRight_pairing hF.isLegFamily hθ hω hm.isLegMul hN hN' he
      hΛ hd hΔ
  have hw₂ : F ◁ M.hom ≫ w = T.hom ▷ F ≫ w := hM ▸
    Lyubashenko.MappingClass.whiskerLeft_insert_pairing hθ hω hm.isLegMul hN hN' he hΛ hd
      (Lyubashenko.MappingClass.hasStrandTwists_of_isDualCoend hF θ)
  let P := contractionPairing S hop.S_hom hr hs
  have hadj : ∀ {A B : F ⟶ F}, A ≫ S.hom = S.hom ≫ B → A ▷ F ≫ w = F ◁ B ≫ w →
      (Λ ≫ Δ) ≫ B ▷ F = (Λ ≫ Δ) ≫ F ◁ B := fun {A B} hS h =>
    @coevaluation_comp_eq _ _ _ _ _ P _ _ (by
      change F ◁ B ≫ S.inv ▷ F ≫ w = B ▷ F ≫ S.inv ▷ F ≫ w
      rw [whisker_exchange_assoc, ← h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        (Iso.inv_comp_eq S).2 ((Iso.eq_comp_inv S).2 hS |>.trans (Category.assoc _ _ _))])
  have hT := hadj hMS hw₁
  refine ⟨P, rfl, hT, ?_, ?_⟩
  · rw [hB]
    exact hadj hTS hw₂.symm
  · obtain ⟨h₁, h₂⟩ := joinOperator_eq hθ hF hω hΔ hop.comp_T hop.comp_J
    have hΩ := nestCopairing_comp_innerPairing (hF.isLegFamily.comul_coassoc hΔ)
      (hop.S_hom.symm.trans hr)
    rw [h₁, comp_whiskerRight, reassoc_of% nestCopairing_comp_tensorHom hT, whisker_exchange,
      reassoc_of% hΩ, ← MonoidalCategory.whiskerLeft_comp, ← h₂, h₁]

end StatementNotions.DGGPR

end
