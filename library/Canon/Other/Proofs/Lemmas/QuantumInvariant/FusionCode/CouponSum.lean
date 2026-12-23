import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Object
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Coupons
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PairingValue
import Canon.Other.Proofs.Lemmas.StateSum.PairingContraction

/-!
# Sums of coupons over dual bases

At a tunnel the two coupons given by dual bases of the states of the two sides, crossed with the
strand over, sum to a block of the induced half-braiding, or of its inverse, weighted by the
inverse dimension of the state below. The pairing of two states is the trace of the composite of
their coupons, one of them turned, so dual bases of states go to dual bases of morphisms.

## Main results

* `Canon.FusionCode.sum_strand_over_eq`: entered from the lower left, the block.
* `Canon.FusionCode.sum_coStrand_under_eq`: entered from the lower right, the inverse block.
-/

open CategoryTheory MonoidalCategory ExactPairing Module Limits

noncomputable section

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The second zigzag identity for `coevalVia` and `evalVia`. -/
theorem coevalVia_zigzag {U : C} (ψ : U ≅ ((Uᘁ)ᘁ : C)) :
    coevalVia ψ ▷ (Uᘁ : C) ⊗≫ (Uᘁ : C) ◁ evalVia ψ = (λ_ (Uᘁ : C)).hom ≫ (ρ_ (Uᘁ : C)).inv := by
  calc
    _ = 𝟙 _ ⊗≫ η_ (Uᘁ : C) (Uᘁ)ᘁ ▷ (Uᘁ : C) ⊗≫
        (Uᘁ : C) ◁ (ψ.inv ≫ ψ.hom) ▷ (Uᘁ : C) ⊗≫ (Uᘁ : C) ◁ ε_ (Uᘁ : C) (Uᘁ)ᘁ ⊗≫ 𝟙 _ := by
      dsimp only [coevalVia, evalVia]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Uᘁ : C) (Uᘁ)ᘁ ▷ (Uᘁ : C) ⊗≫ (Uᘁ : C) ◁ ε_ (Uᘁ : C) (Uᘁ)ᘁ) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- The mate of the morphism with mate `m` is `m`. -/
theorem mateIncl_coevalVia_evalVia {U V J : C} (ψJ : J ≅ ((Jᘁ)ᘁ : C)) (ψU : U ≅ ((Uᘁ)ᘁ : C))
    (m : (Uᘁ : C) ⟶ (Jᘁ : C) ⊗ V) :
    mateIncl ψJ ψU ((ρ_ J).inv ≫ J ◁ (coevalVia ψU ≫ m ▷ U ≫ (α_ _ V U).hom) ≫
      (α_ _ _ _).inv ≫ evalVia ψJ ▷ (V ⊗ U) ≫ (λ_ (V ⊗ U)).hom) =
      m := by
  calc
    _ = 𝟙 _ ⊗≫ (coevalVia ψJ ▷ (𝟙_ C ⊗ (Uᘁ : C)) ≫
          ((Jᘁ : C) ⊗ J) ◁ (coevalVia ψU ▷ (Uᘁ : C))) ⊗≫
        ((Jᘁ : C) ⊗ J) ◁ m ▷ (U ⊗ (Uᘁ : C)) ⊗≫ (Jᘁ : C) ◁ evalVia ψJ ▷ (V ⊗ U ⊗ (Uᘁ : C)) ⊗≫
        ((Jᘁ : C) ⊗ V) ◁ evalVia ψU ⊗≫ 𝟙 _ := by
      dsimp only [mateIncl]; monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψU ▷ (Uᘁ : C) ⊗≫
        (coevalVia ψJ ▷ ((Uᘁ : C) ⊗ U ⊗ (Uᘁ : C)) ≫
          ((Jᘁ : C) ⊗ J) ◁ (m ▷ (U ⊗ (Uᘁ : C)))) ⊗≫
        (Jᘁ : C) ◁ evalVia ψJ ▷ (V ⊗ U ⊗ (Uᘁ : C)) ⊗≫
        ((Jᘁ : C) ⊗ V) ◁ evalVia ψU ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψU ▷ (Uᘁ : C) ⊗≫ m ▷ (U ⊗ (Uᘁ : C)) ⊗≫
        (coevalVia ψJ ▷ (Jᘁ : C) ⊗≫ (Jᘁ : C) ◁ evalVia ψJ) ▷ (V ⊗ U ⊗ (Uᘁ : C)) ⊗≫
        ((Jᘁ : C) ⊗ V) ◁ evalVia ψU ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψU ▷ (Uᘁ : C) ⊗≫
        (m ▷ (U ⊗ (Uᘁ : C)) ≫ ((Jᘁ : C) ⊗ V) ◁ evalVia ψU) ⊗≫ 𝟙 _ := by
      rw [coevalVia_zigzag]; monoidal
    _ = 𝟙 _ ⊗≫ (coevalVia ψU ▷ (Uᘁ : C) ⊗≫ (Uᘁ : C) ◁ evalVia ψU) ⊗≫ m ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [coevalVia_zigzag]; monoidal

namespace FusionCode

variable [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k]
  [Linear k C] [MonoidalLinear k C] {O N U M : C}

/-- A bent vector before the vector it closes with: if the composite is a scalar, that scalar is
the closed value, in units of the dimension. -/
theorem closed_eq_of_comp_unmateProj (φ : 𝟙_ C ⟶ O ⊗ ((Nᘁ : C) ⊗ M))
    (ψ : 𝟙_ C ⟶ (U ⊗ N) ⊗ (Oᘁ : C)) (E : M ⊗ U ⟶ 𝟙_ C) (c : k)
    (hc : ((λ_ O).inv ≫ ψ ▷ O ≫ (α_ _ _ _).hom ≫ (U ⊗ N) ◁ ε_ O (Oᘁ : C) ≫ (ρ_ (U ⊗ N)).hom) ≫
      unmateProj ((Oᘁ : C) ◁ ((λ_ U).inv ≫ φ ▷ U ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ε_ O (Oᘁ : C) ▷ (((Nᘁ : C) ⊗ M) ⊗ U) ≫ (λ_ _).hom ≫ (α_ _ _ _).hom ≫ (Nᘁ : C) ◁ E ≫
          (ρ_ (Nᘁ : C)).hom) = c • 𝟙 O) :
    φ ≫ (ρ_ _).inv ≫ (O ⊗ ((Nᘁ : C) ⊗ M)) ◁ ψ ≫ (α_ _ _ _).hom ≫
        O ◁ ((α_ _ _ _).hom ≫ (Nᘁ : C) ◁ ((α_ M _ _).inv ≫
            ((α_ M U N).inv ≫ E ▷ N ≫ (λ_ N).hom) ▷ (Oᘁ : C)) ≫
          (α_ _ _ _).inv ≫ ε_ N (Nᘁ : C) ▷ (Oᘁ : C) ≫ (λ_ _).hom) ≫ pivotalEvaluation O =
      c • (η_ O (Oᘁ : C) ≫ pivotalEvaluation O) := by
  have hP : unmateProj ((Oᘁ : C) ◁ ((λ_ U).inv ≫ φ ▷ U ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ε_ O (Oᘁ : C) ▷ (((Nᘁ : C) ⊗ M) ⊗ U) ≫ (λ_ _).hom ≫ (α_ _ _ _).hom ≫ (Nᘁ : C) ◁ E ≫
          (ρ_ (Nᘁ : C)).hom) =
      𝟙 _ ⊗≫ φ ▷ (U ⊗ N) ⊗≫ O ◁ (Nᘁ : C) ◁ E ▷ N ⊗≫ O ◁ ε_ N (Nᘁ : C) ⊗≫ 𝟙 O := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ O (Oᘁ : C) ▷ (𝟙_ C ⊗ (U ⊗ N)) ≫
            (O ⊗ (Oᘁ : C)) ◁ (φ ▷ (U ⊗ N))) ⊗≫
          O ◁ ε_ O (Oᘁ : C) ▷ ((Nᘁ : C) ⊗ M ⊗ U ⊗ N) ⊗≫ O ◁ (Nᘁ : C) ◁ E ▷ N ⊗≫
          O ◁ ε_ N (Nᘁ : C) ⊗≫ 𝟙 O := by
        dsimp only [unmateProj]; monoidal
      _ = 𝟙 _ ⊗≫ φ ▷ (U ⊗ N) ⊗≫
          (η_ O (Oᘁ : C) ▷ O ⊗≫ O ◁ ε_ O (Oᘁ : C)) ▷ ((Nᘁ : C) ⊗ M ⊗ U ⊗ N) ⊗≫
          O ◁ (Nᘁ : C) ◁ E ▷ N ⊗≫ O ◁ ε_ N (Nᘁ : C) ⊗≫ 𝟙 O := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  rw [hP] at hc
  have h1 : c • (η_ O (Oᘁ : C) ≫ pivotalEvaluation O) =
      η_ O (Oᘁ : C) ≫ (c • 𝟙 O) ▷ (Oᘁ : C) ≫ pivotalEvaluation O := by
    simp
  rw [h1, ← hc]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ O (Oᘁ : C) ≫ ψ ▷ (O ⊗ (Oᘁ : C))) ⊗≫
        (U ⊗ N) ◁ ε_ O (Oᘁ : C) ▷ (Oᘁ : C) ⊗≫ φ ▷ ((U ⊗ N) ⊗ (Oᘁ : C)) ⊗≫
        O ◁ (Nᘁ : C) ◁ E ▷ (N ⊗ (Oᘁ : C)) ⊗≫
        O ◁ ε_ N (Nᘁ : C) ▷ (Oᘁ : C) ⊗≫ pivotalEvaluation O := by monoidal
    _ = 𝟙 _ ⊗≫ ψ ⊗≫
        (U ⊗ N) ◁ ((Oᘁ : C) ◁ η_ O (Oᘁ : C) ⊗≫ ε_ O (Oᘁ : C) ▷ (Oᘁ : C)) ⊗≫
        φ ▷ ((U ⊗ N) ⊗ (Oᘁ : C)) ⊗≫ O ◁ (Nᘁ : C) ◁ E ▷ (N ⊗ (Oᘁ : C)) ⊗≫
        O ◁ ε_ N (Nᘁ : C) ▷ (Oᘁ : C) ⊗≫ pivotalEvaluation O := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ ψ ≫ φ ▷ ((U ⊗ N) ⊗ (Oᘁ : C))) ⊗≫
        O ◁ (Nᘁ : C) ◁ E ▷ (N ⊗ (Oᘁ : C)) ⊗≫
        O ◁ ε_ N (Nᘁ : C) ▷ (Oᘁ : C) ⊗≫ pivotalEvaluation O := by
      rw [coevaluation_evaluation'']; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [PivotalCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A turned vector before the morphism it closes with: if both ways of cutting the closed value
give scalars, the value is the scalar at either cut times the right dimension there. -/
theorem closed_eq_of_unmateIncl_comp (φ : 𝟙_ C ⟶ O ⊗ ((Nᘁ : C) ⊗ U))
    (g : U ⟶ N ⊗ (Oᘁ : C)) (ψN : N ≅ ((Nᘁ)ᘁ : C)) (ψO : O ≅ ((Oᘁ)ᘁ : C)) :
    coevalVia ψN ≫ (Nᘁ : C) ◁ (((ρ_ N).inv ≫
        N ◁ (coevalVia ψO ≫ ((ρ_ _).inv ≫ (Oᘁ : C) ◁ φ ≫ (α_ _ _ _).inv ≫
        ε_ O (Oᘁ : C) ▷ ((Nᘁ : C) ⊗ U) ≫ (λ_ _).hom) ▷ O ≫ (α_ _ U O).hom) ≫
        (α_ _ _ _).inv ≫ evalVia ψN ▷ (U ⊗ O) ≫ (λ_ (U ⊗ O)).hom) ≫
      (g ▷ O ≫ (α_ _ _ _).hom ≫ N ◁ ε_ O (Oᘁ : C) ≫ (ρ_ N).hom)) ≫ ε_ N (Nᘁ : C) =
    coevalVia ψO ≫ (Oᘁ : C) ◁ ((λ_ O).inv ≫ (φ ≫ O ◁ ((Nᘁ : C) ◁ g ≫ (α_ _ _ _).inv ≫
        ε_ N (Nᘁ : C) ▷ (Oᘁ : C) ≫ (λ_ _).hom)) ▷ O ≫
      (α_ _ _ _).hom ≫ O ◁ ε_ O (Oᘁ : C) ≫ (ρ_ O).hom) ≫ ε_ O (Oᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ (coevalVia ψN ▷ (𝟙_ C) ≫ ((Nᘁ : C) ⊗ N) ◁ coevalVia ψO) ⊗≫
        ((Nᘁ : C) ⊗ N) ◁ (Oᘁ : C) ◁ φ ▷ O ⊗≫
        ((Nᘁ : C) ⊗ N) ◁ ε_ O (Oᘁ : C) ▷ ((Nᘁ : C) ⊗ U ⊗ O) ⊗≫
        (Nᘁ : C) ◁ evalVia ψN ▷ (U ⊗ O) ⊗≫ (Nᘁ : C) ◁ g ▷ O ⊗≫
        (Nᘁ : C) ◁ N ◁ ε_ O (Oᘁ : C) ⊗≫ ε_ N (Nᘁ : C) := by monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψO ⊗≫
        (coevalVia ψN ▷ ((Oᘁ : C) ⊗ O) ≫ ((Nᘁ : C) ⊗ N) ◁ (𝟙 ((Oᘁ : C) ⊗ O) ⊗≫
          (Oᘁ : C) ◁ φ ▷ O ⊗≫ ε_ O (Oᘁ : C) ▷ ((Nᘁ : C) ⊗ U ⊗ O) ⊗≫
            𝟙 ((Nᘁ : C) ⊗ U ⊗ O))) ⊗≫
        (Nᘁ : C) ◁ evalVia ψN ▷ (U ⊗ O) ⊗≫ (Nᘁ : C) ◁ g ▷ O ⊗≫
        (Nᘁ : C) ◁ N ◁ ε_ O (Oᘁ : C) ⊗≫ ε_ N (Nᘁ : C) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψO ⊗≫ (Oᘁ : C) ◁ φ ▷ O ⊗≫
        ε_ O (Oᘁ : C) ▷ ((Nᘁ : C) ⊗ U ⊗ O) ⊗≫
        (coevalVia ψN ▷ (Nᘁ : C) ⊗≫ (Nᘁ : C) ◁ evalVia ψN) ▷ (U ⊗ O) ⊗≫ (Nᘁ : C) ◁ g ▷ O ⊗≫
        (((Nᘁ : C) ⊗ N) ◁ ε_ O (Oᘁ : C) ≫ ε_ N (Nᘁ : C) ▷ (𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψO ⊗≫ (Oᘁ : C) ◁ φ ▷ O ⊗≫
        (ε_ O (Oᘁ : C) ▷ ((Nᘁ : C) ⊗ U ⊗ O) ≫
          (𝟙_ C) ◁ (𝟙 ((Nᘁ : C) ⊗ U ⊗ O) ⊗≫ (Nᘁ : C) ◁ g ▷ O ⊗≫
            ε_ N (Nᘁ : C) ▷ ((Oᘁ : C) ⊗ O) ⊗≫ 𝟙 ((Oᘁ : C) ⊗ O))) ⊗≫ ε_ O (Oᘁ : C) := by
      rw [coevalVia_zigzag, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ coevalVia ψO ⊗≫ (Oᘁ : C) ◁ φ ▷ O ⊗≫ (Oᘁ : C) ◁ O ◁ (Nᘁ : C) ◁ g ▷ O ⊗≫
        (Oᘁ : C) ◁ O ◁ ε_ N (Nᘁ : C) ▷ ((Oᘁ : C) ⊗ O) ⊗≫
        (ε_ O (Oᘁ : C) ▷ ((Oᘁ : C) ⊗ O) ≫ (𝟙_ C) ◁ ε_ O (Oᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [PivotalCategory C] in
/-- A vector of `O ⊗ Oᘁ` whose bent morphism is a scalar is a multiple of the coevaluation. -/
theorem eq_smul_coevaluation (r : 𝟙_ C ⟶ O ⊗ (Oᘁ : C)) (c : k)
    (hr : (λ_ O).inv ≫ r ▷ O ≫ (α_ _ _ _).hom ≫ O ◁ ε_ O (Oᘁ : C) ≫ (ρ_ O).hom = c • 𝟙 O) :
    r = c • η_ O (Oᘁ : C) := by
  have h1 : η_ O (Oᘁ : C) ≫ (c • 𝟙 O) ▷ (Oᘁ : C) = c • η_ O (Oᘁ : C) := by simp
  rw [← h1, ← hr]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ O (Oᘁ : C) ≫ r ▷ (O ⊗ (Oᘁ : C))) ⊗≫
        O ◁ ε_ O (Oᘁ : C) ▷ (Oᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ r ⊗≫ O ◁ ((Oᘁ : C) ◁ η_ O (Oᘁ : C) ⊗≫ ε_ O (Oᘁ : C) ▷ (Oᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

/-- A turned vector before the morphism it closes with: if the composite is a scalar and the
other cut is at an object of scalar endomorphisms, the closed value is the scalar times the
dimension. -/
theorem closed_eq_of_unmateIncl_scalar (φ : 𝟙_ C ⟶ O ⊗ ((Nᘁ : C) ⊗ U))
    (g : U ⟶ N ⊗ (Oᘁ : C)) (ψN : N ≅ ((Nᘁ)ᘁ : C)) (ψO : O ≅ ((Oᘁ)ᘁ : C)) (c dN dO : k)
    (hO : ∀ f : O ⟶ O, ∃ a : k, f = a • 𝟙 O)
    (hdN : rightQuantumTrace ψN.inv = dN • 𝟙 (𝟙_ C))
    (hdO : rightQuantumTrace ψO.inv = dO • 𝟙 (𝟙_ C))
    (hev : η_ O (Oᘁ : C) ≫ pivotalEvaluation O = dO • 𝟙 (𝟙_ C))
    (hc : ((ρ_ N).inv ≫
        N ◁ (coevalVia ψO ≫ ((ρ_ _).inv ≫ (Oᘁ : C) ◁ φ ≫ (α_ _ _ _).inv ≫
          ε_ O (Oᘁ : C) ▷ ((Nᘁ : C) ⊗ U) ≫ (λ_ _).hom) ▷ O ≫ (α_ _ U O).hom) ≫
        (α_ _ _ _).inv ≫ evalVia ψN ▷ (U ⊗ O) ≫ (λ_ (U ⊗ O)).hom) ≫
      (g ▷ O ≫ (α_ _ _ _).hom ≫ N ◁ ε_ O (Oᘁ : C) ≫ (ρ_ N).hom) = c • 𝟙 N) :
    (φ ≫ O ◁ ((Nᘁ : C) ◁ g ≫ (α_ _ _ _).inv ≫ ε_ N (Nᘁ : C) ▷ (Oᘁ : C) ≫ (λ_ _).hom)) ≫
      pivotalEvaluation O = (c * dN) • 𝟙 (𝟙_ C) := by
  have hclosed := closed_eq_of_unmateIncl_comp φ g ψN ψO
  generalize φ ≫ O ◁ ((Nᘁ : C) ◁ g ≫ (α_ _ _ _).inv ≫ ε_ N (Nᘁ : C) ▷ (Oᘁ : C) ≫
    (λ_ _).hom) = r at hclosed ⊢
  obtain ⟨a, ha⟩ := hO ((λ_ O).inv ≫ r ▷ O ≫ (α_ _ _ _).hom ≫ O ◁ ε_ O (Oᘁ : C) ≫ (ρ_ O).hom)
  rw [hc, ha] at hclosed
  have hN : coevalVia ψN ≫ ε_ N (Nᘁ : C) = rightQuantumTrace ψN.inv := by
    simp [coevalVia, rightQuantumTrace]
  have hO' : coevalVia ψO ≫ ε_ O (Oᘁ : C) = rightQuantumTrace ψO.inv := by
    simp [coevalVia, rightQuantumTrace]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, hN, hO', hdN, hdO, smul_smul] at hclosed
  rw [eq_smul_coevaluation r a ha, Linear.smul_comp, hev, smul_smul]
  exact hclosed.symm

end FusionCode

namespace FusionCode

open StringNet.Block (bendBoth nestedCap statePairing_smul_id)

variable [PivotalCategory C] {κ : Type*} {F : κ → C} {o n u y u' : κ}

/-- The left coupon from the lower left bends the last end down. -/
theorem overLeft_eq (ψ : 𝟙_ C ⟶ F u ⊗ (F y ⊗ ((F u')ᘁ ⊗ (F n ⊗ ((F o)ᘁ ⊗ 𝟙_ C))))) :
    overLeft (F := F) (o := o) (n := n) (u := u) (y := y) (u' := u') ψ =
      (λ_ (F o)).inv ≫ (ψ ⊗≫ 𝟙 ((((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ F n) ⊗ ((F o)ᘁ : C))) ▷ F o ≫
        (α_ _ _ _).hom ≫
        (((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ F n) ◁ ε_ (F o) ((F o)ᘁ : C) ≫ (ρ_ _).hom := by
  simp only [overLeft, bendBoth, nestedCap]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, tripleIso, TuraevViro.reverseEnds, StringNet.capEnd,
    StringNet.SlicedNet.deathMap, endObject, signedObject, TangleEnd.flip, tensorList]
  simp only [not, cond_true, cond_false]
  repeat erw [nestedCap]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, StringNet.capEnd, StringNet.SlicedNet.deathMap, endObject,
    signedObject, TangleEnd.flip, tensorList, TuraevViro.reverseEnds]
  simp only [not, cond_true, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- The right coupon from the lower left bends the first end and the three last ends down. -/
theorem overRight_eq (φ : 𝟙_ C ⟶ F o ⊗ ((F n)ᘁ ⊗ (F u' ⊗ ((F y)ᘁ ⊗ ((F u)ᘁ ⊗ 𝟙_ C))))) :
    overRight (F := F) (o := o) (n := n) (u := u) (y := y) (u' := u') φ =
      ((F o)ᘁ : C) ◁ ((λ_ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C))).inv ≫
          (φ ⊗≫ 𝟙 (F o ⊗ (((F n)ᘁ : C) ⊗ (F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C)))))) ▷
            ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ε_ (F o) ((F o)ᘁ : C) ▷ ((((F n)ᘁ : C) ⊗ (F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C)))) ⊗
          ((F u ⊗ F y) ⊗ ((F u')ᘁ : C))) ≫ (λ_ _).hom ≫ (α_ _ _ _).hom ≫
        ((F n)ᘁ : C) ◁ (𝟙 ((F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C))) ⊗
            ((F u ⊗ F y) ⊗ ((F u')ᘁ : C))) ⊗≫
          (F u' ⊗ ((F y)ᘁ : C)) ◁ ε_ (F u) ((F u)ᘁ : C) ▷ (F y ⊗ ((F u')ᘁ : C)) ⊗≫
          F u' ◁ ε_ (F y) ((F y)ᘁ : C) ▷ ((F u')ᘁ : C) ⊗≫ pivotalEvaluation (F u')) ≫
          (ρ_ ((F n)ᘁ : C)).hom := by
  simp only [overRight, bendBoth, nestedCap]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, tripleIso, TuraevViro.reverseEnds, StringNet.capEnd,
    StringNet.SlicedNet.deathMap, endObject, signedObject, TangleEnd.flip, tensorList]
  simp only [not, cond_true, cond_false]
  repeat erw [nestedCap]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, StringNet.capEnd, StringNet.SlicedNet.deathMap, endObject,
    signedObject, TangleEnd.flip, tensorList, TuraevViro.reverseEnds]
  simp only [not, cond_true, cond_false, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- The left coupon from the lower right bends the three first ends and the last end down. -/
theorem underLeft_eq (ψ : 𝟙_ C ⟶ F u' ⊗ ((F y)ᘁ ⊗ ((F u)ᘁ ⊗ (F n ⊗ ((F o)ᘁ ⊗ 𝟙_ C))))) :
    underLeft (F := F) (o := o) (n := n) (u := u) (y := y) (u' := u') ψ =
      (𝟙 ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗≫ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ◁ ψ ⊗≫
          (𝟙 (((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ (F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C)))) ⊗≫
            (F u ⊗ F y) ◁ ε_ (F u') ((F u')ᘁ : C) ▷ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C)) ⊗≫
            F u ◁ pivotalEvaluation (F y) ▷ ((F u)ᘁ : C) ⊗≫ pivotalEvaluation (F u)) ▷
              (F n ⊗ ((F o)ᘁ : C)) ⊗≫ 𝟙 (F n ⊗ ((F o)ᘁ : C))) ▷ F o ≫ (α_ _ _ _).hom ≫
        F n ◁ ε_ (F o) ((F o)ᘁ : C) ≫ (ρ_ (F n)).hom := by
  simp only [underLeft, bendBoth, nestedCap]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, tripleIso, TuraevViro.reverseEnds, StringNet.capEnd,
    StringNet.SlicedNet.deathMap, endObject, signedObject, TangleEnd.flip, tensorList]
  simp only [not, cond_true, cond_false]
  repeat erw [nestedCap]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, StringNet.capEnd, StringNet.SlicedNet.deathMap, endObject,
    signedObject, TangleEnd.flip, tensorList, TuraevViro.reverseEnds]
  simp only [not, cond_true, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- The right coupon from the lower right bends the first end down. -/
theorem underRight_eq (φ : 𝟙_ C ⟶ F o ⊗ ((F n)ᘁ ⊗ (F u ⊗ (F y ⊗ ((F u')ᘁ ⊗ 𝟙_ C))))) :
    underRight (F := F) (o := o) (n := n) (u := u) (y := y) (u' := u') φ =
      (ρ_ _).inv ≫ ((F o)ᘁ : C) ◁
        (φ ⊗≫ 𝟙 (F o ⊗ (((F n)ᘁ : C) ⊗ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C))))) ≫
        (α_ _ _ _).inv ≫ ε_ (F o) ((F o)ᘁ : C) ▷ (((F n)ᘁ : C) ⊗ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C))) ≫
        (λ_ _).hom := by
  simp only [underRight, bendBoth, nestedCap]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, tripleIso, TuraevViro.reverseEnds, StringNet.capEnd,
    StringNet.SlicedNet.deathMap, endObject, signedObject, TangleEnd.flip, tensorList]
  simp only [not, cond_true]
  repeat erw [nestedCap]
  dsimp [padEnds, tensorListAppendIso, StringNet.capEnd, StringNet.SlicedNet.deathMap, endObject,
    signedObject, TangleEnd.flip, tensorList, TuraevViro.reverseEnds]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]

omit [Linear k C] [MonoidalLinear k C] in
/-- Bending is additive in the vector. -/
theorem bendBoth_add (s₁ s₂ t : List (TangleEnd κ))
    (φ φ' : 𝟙_ C ⟶ endsObject F
      (TuraevViro.reverseEnds s₁ ++ (t ++ TuraevViro.reverseEnds s₂))) :
    bendBoth s₁ s₂ t (φ + φ') = bendBoth s₁ s₂ t φ + bendBoth s₁ s₂ t φ' := by
  simp [bendBoth, padEnds]

/-- Bending commutes with scalars. -/
theorem bendBoth_smul (s₁ s₂ t : List (TangleEnd κ)) (a : k)
    (φ : 𝟙_ C ⟶ endsObject F (TuraevViro.reverseEnds s₁ ++ (t ++ TuraevViro.reverseEnds s₂))) :
    bendBoth s₁ s₂ t (a • φ) = a • bendBoth s₁ s₂ t φ := by
  simp [bendBoth, padEnds]

variable (F o n u y u') in
/-- The left coupon from the lower left, linearly. -/
def overLeftHom :
    (𝟙_ C ⟶ endsObject F [(u, true), (y, true), (u', false), (n, true), (o, false)]) →ₗ[k]
      (F o ⟶ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ F n) where
  toFun := overLeft
  map_add' a b := by
    simp only [overLeft]
    erw [bendBoth_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a b := by
    simp only [overLeft]
    erw [bendBoth_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

variable (F o n u y u') in
/-- The right coupon from the lower left, linearly. -/
def overRightHom :
    (𝟙_ C ⟶ endsObject F [(o, true), (n, false), (u', true), (y, false), (u, false)]) →ₗ[k]
      (((F o)ᘁ : C) ⊗ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⟶ ((F n)ᘁ : C)) where
  toFun := overRight
  map_add' a b := by
    simp only [overRight]
    erw [bendBoth_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a b := by
    simp only [overRight]
    erw [bendBoth_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

variable (F o n u y u') in
/-- The left coupon from the lower right, linearly. -/
def underLeftHom :
    (𝟙_ C ⟶ endsObject F [(u', true), (y, false), (u, false), (n, true), (o, false)]) →ₗ[k]
      (((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ F o ⟶ F n) where
  toFun := underLeft
  map_add' a b := by
    simp only [underLeft]
    erw [bendBoth_add, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
  map_smul' a b := by
    simp only [underLeft]
    erw [bendBoth_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
    rfl

variable (F o n u y u') in
/-- The right coupon from the lower right, linearly. -/
def underRightHom :
    (𝟙_ C ⟶ endsObject F [(o, true), (n, false), (u, true), (y, true), (u', false)]) →ₗ[k]
      (((F o)ᘁ : C) ⟶ ((F n)ᘁ : C) ⊗ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C))) where
  toFun := underRight
  map_add' a b := by
    simp only [underRight]
    erw [bendBoth_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a b := by
    simp only [underRight]
    erw [bendBoth_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

end Linear

variable [Preadditive C] [MonoidalPreadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- The pairing of the two vectors of a tunnel from the lower left. -/
theorem statePairing_over
    (φ : 𝟙_ C ⟶ F o ⊗ ((F n)ᘁ ⊗ (F u' ⊗ ((F y)ᘁ ⊗ ((F u)ᘁ ⊗ 𝟙_ C)))))
    (ψ : 𝟙_ C ⟶ F u ⊗ (F y ⊗ ((F u')ᘁ ⊗ (F n ⊗ ((F o)ᘁ ⊗ 𝟙_ C))))) :
    TuraevViro.statePairing F k [(o, true), (n, false), (u', true), (y, false), (u, false)] φ ψ •
        𝟙 (𝟙_ C) =
      (φ ⊗≫ 𝟙 (F o ⊗ (((F n)ᘁ : C) ⊗ (F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C)))))) ≫ (ρ_ _).inv ≫
        (F o ⊗ (((F n)ᘁ : C) ⊗ (F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C))))) ◁
          (ψ ⊗≫ 𝟙 ((((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ F n) ⊗ ((F o)ᘁ : C))) ≫ (α_ _ _ _).hom ≫
        F o ◁ ((α_ _ _ _).hom ≫ ((F n)ᘁ : C) ◁
          ((α_ (F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C))) _ _).inv ≫
            ((α_ (F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C))) ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) (F n)).inv ≫
              (𝟙 ((F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C))) ⊗
            ((F u ⊗ F y) ⊗ ((F u')ᘁ : C))) ⊗≫
          (F u' ⊗ ((F y)ᘁ : C)) ◁ ε_ (F u) ((F u)ᘁ : C) ▷ (F y ⊗ ((F u')ᘁ : C)) ⊗≫
          F u' ◁ ε_ (F y) ((F y)ᘁ : C) ▷ ((F u')ᘁ : C) ⊗≫ pivotalEvaluation (F u')) ▷
                F n ≫ (λ_ (F n)).hom) ▷ ((F o)ᘁ : C)) ≫
          (α_ _ _ _).inv ≫ ε_ (F n) ((F n)ᘁ : C) ▷ ((F o)ᘁ : C) ≫ (λ_ _).hom) ≫
        pivotalEvaluation (F o) := by
  refine (statePairing_smul_id (F := F) k
    [(o, true), (n, false), (u', true), (y, false), (u, false)] φ ψ).trans ?_
  rw [StringNet.capBundle_cons, StringNet.capBundle_cons, StringNet.capBundle_cons,
    StringNet.capBundle_cons, StringNet.capBundle_cons, StringNet.capBundle_nil]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, TuraevViro.reverseEnds, StringNet.capEnd,
    StringNet.SlicedNet.deathMap, endObject, signedObject, TangleEnd.flip, tensorList]
  simp only [not, cond_true, cond_false, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- The pairing of the two vectors of a tunnel from the lower right. -/
theorem statePairing_under
    (φ : 𝟙_ C ⟶ F o ⊗ ((F n)ᘁ ⊗ (F u ⊗ (F y ⊗ ((F u')ᘁ ⊗ 𝟙_ C)))))
    (ψ : 𝟙_ C ⟶ F u' ⊗ ((F y)ᘁ ⊗ ((F u)ᘁ ⊗ (F n ⊗ ((F o)ᘁ ⊗ 𝟙_ C))))) :
    TuraevViro.statePairing F k [(o, true), (n, false), (u, true), (y, true), (u', false)] φ ψ •
        𝟙 (𝟙_ C) =
      ((φ ⊗≫ 𝟙 (F o ⊗ (((F n)ᘁ : C) ⊗ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C))))) ≫
        F o ◁ (((F n)ᘁ : C) ◁
          (𝟙 ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗≫ ((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ◁ ψ ⊗≫
          (𝟙 (((F u ⊗ F y) ⊗ ((F u')ᘁ : C)) ⊗ (F u' ⊗ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C)))) ⊗≫
            (F u ⊗ F y) ◁ ε_ (F u') ((F u')ᘁ : C) ▷ (((F y)ᘁ : C) ⊗ ((F u)ᘁ : C)) ⊗≫
            F u ◁ pivotalEvaluation (F y) ▷ ((F u)ᘁ : C) ⊗≫ pivotalEvaluation (F u)) ▷
              (F n ⊗ ((F o)ᘁ : C)) ⊗≫ 𝟙 (F n ⊗ ((F o)ᘁ : C))) ≫
          (α_ _ _ _).inv ≫ ε_ (F n) ((F n)ᘁ : C) ▷ ((F o)ᘁ : C) ≫ (λ_ _).hom)) ≫
        pivotalEvaluation (F o) := by
  refine (statePairing_smul_id (F := F) k
    [(o, true), (n, false), (u, true), (y, true), (u', false)] φ ψ).trans ?_
  rw [StringNet.capBundle_cons, StringNet.capBundle_cons, StringNet.capBundle_cons,
    StringNet.capBundle_cons, StringNet.capBundle_cons, StringNet.capBundle_nil]
  repeat erw [eqToHom_refl]
  dsimp [padEnds, tensorListAppendIso, TuraevViro.reverseEnds, StringNet.capEnd,
    StringNet.SlicedNet.deathMap, endObject, signedObject, TangleEnd.flip, tensorList]
  simp only [not, cond_true, cond_false, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

end FusionCode

namespace FusionCode

open DrinfeldCenter TuraevViro StateSum

universe x i

variable [PivotalCategory C] {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] {ι : Type i} {s : ι → C}

/-- The evaluation of the coevaluation is the dimension. -/
theorem coevaluation_pivotalEvaluation (X : C) :
    η_ X (Xᘁ : C) ≫ pivotalEvaluation X = qdim k X • 𝟙 (𝟙_ C) := by
  rw [qdim, endScalar_smul_id]; rfl

/-- Sums over a basis against the dual family are a combination with the coordinates. -/
theorem sum_pairing_smul {H H' : Type v} [AddCommGroup H] [Module k H] [AddCommGroup H']
    [Module k H'] {τ : Type*} [Fintype τ] [DecidableEq τ] (P : H →ₗ[k] H' →ₗ[k] k)
    (hP : Function.Bijective P.flip) (b : Basis τ k H) (x : H) :
    ∑ t, P x (pairingDualBasis P hP b t) • b t = x := by
  simp only [pairing_apply_pairingDualBasis]
  exact b.sum_repr x

variable {τ : Type x} [Fintype τ] [DecidableEq τ] [Fintype ι]
  (h : IsSplittingFamily k s) (hδ0 : ∀ j, qdim k (s j) ≠ 0) (B Y X : C) (i l : ι)

include hδ0 in
/-- **The coupons from the lower left sum to the block**: crossed with the strand over, dual bases
of the states of the two sides give the block of the induced half-braiding, weighted by the inverse
dimension of the state below. -/
theorem sum_strand_over_eq
    (b : Basis τ k (𝟙_ C ⟶ endsObject id (overWord (s i) (s l) B Y))) :
    ∑ t, strand X (overLeft (F := id) (o := s i) (n := s l) (u := B) (y := Y) (u' := B)
          (pairingDualBasis (statePairing id k (overWord (s i) (s l) B Y))
            (statePairing_flip_bijective id k _) b t))
        (overRight (F := id) (o := s i) (n := s l) (u := B) (y := Y) (u' := B) (b t)) =
      (qdim k (s i))⁻¹ • inductionBlock h X ((B ⊗ Y) ⊗ (Bᘁ : C)) i l := by
  set S := statePairing (F := (id : C → C)) k (overWord (s i) (s l) B Y) with hS
  set d := pairingDualBasis S (statePairing_flip_bijective id k _) b
  set U := (B ⊗ Y) ⊗ (Bᘁ : C)
  let L : (𝟙_ C ⟶ endsObject id (reverseEnds (overWord (s i) (s l) B Y))) →ₗ[k]
      (s i ⟶ U ⊗ s l) := overLeftHom (id : C → C) (s i) (s l) B Y B
  let R : (𝟙_ C ⟶ endsObject id (overWord (s i) (s l) B Y)) →ₗ[k]
      (((s i)ᘁ : C) ⊗ U ⟶ ((s l)ᘁ : C)) := overRightHom (id : C → C) (s i) (s l) B Y B
  let P : (𝟙_ C ⟶ endsObject id (overWord (s i) (s l) B Y)) →ₗ[k] (U ⊗ s l ⟶ s i) :=
    { toFun := fun φ => unmateProj (R φ)
      map_add' := fun a a' => by rw [R.map_add a a']; simp [unmateProj, monoidalComp]
      map_smul' := fun a a' => by rw [R.map_smul a a']; simp [unmateProj, monoidalComp] }
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun he =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1 (by simp [he]))
  have key : ∀ φ ψ, L ψ ≫ P φ = (S φ ψ * (qdim k (s i))⁻¹) • 𝟙 (s i) := by
    intro φ ψ
    obtain ⟨c, hc⟩ := h.exists_smul i (L ψ ≫ P φ)
    have hc' := hc
    change overLeft ψ ≫ unmateProj (overRight φ) = _ at hc'
    erw [overLeft_eq (F := (id : C → C)) (o := s i) (n := s l) (u := B) (y := Y) (u' := B),
      overRight_eq (F := (id : C → C)) (o := s i) (n := s l) (u := B) (y := Y) (u' := B)] at hc'
    have hval := (statePairing_over (F := (id : C → C)) (o := s i) (n := s l) (u := B) (y := Y)
      (u' := B) k φ ψ).trans
      (closed_eq_of_comp_unmateProj _ _ _ c hc')
    rw [coevaluation_pivotalEvaluation (k := k), smul_smul] at hval
    have := smul_left_injective k h1 hval
    rw [hc, hS, this, id, mul_assoc, mul_inv_cancel₀ (hδ0 i), mul_one]
  have hinj : Function.Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun φ hφ => b.repr.injective (Finsupp.ext fun t => ?_)
    rw [map_zero, Finsupp.zero_apply]
    have h0 := key φ (d t)
    rw [hφ, comp_zero, pairing_apply_pairingDualBasis] at h0
    have := smul_eq_zero.1 h0.symm
    simpa [h.id_ne_zero, hδ0 i] using this
  let e : (U ⊗ s l ⟶ s i) ≃ₗ[k] (𝟙_ C ⟶ endsObject id (overWord (s i) (s l) B Y)) :=
    haveI : ExactPairing (endsObject id (triple B Y B ++ [(s l, true)]))
        (endsObject id [(s l, false), (B, true), (Y, false), (B, false)]) :=
      endsPairing (id : C → C) [(s l, false), (B, true), (Y, false), (B, false)]
    (Linear.homCongr k ((λ_ (endsObject id (triple B Y B ++ [(s l, true)]))) ≪≫
      tensorListAppendIso _ (triple B Y B) [(s l, true)] ≪≫
        (tripleIso (id : C → C) B Y B ⊗ᵢ ρ_ (s l))).symm (Iso.refl (s i))).trans
      (HomFinrank.tensorRightLinearEquiv k (𝟙_ C)
        (endsObject id (triple B Y B ++ [(s l, true)]))
        (endsObject id [(s l, false), (B, true), (Y, false), (B, false)]) (s i))
  have hsurj : Function.Surjective P := fun p => by
    have := Module.Finite.of_basis b
    obtain ⟨φ, hφ⟩ := LinearMap.surjective_of_injective
      (f := e.toLinearMap.comp P) (e.injective.comp hinj) (e p)
    exact ⟨φ, e.injective hφ⟩
  choose q hq using fun β => hsurj (h.proj (U ⊗ s l) i β)
  have hmate : ∀ φ, mateProj (P φ) = R φ := fun φ => mateProj_unmateProj _
  let T := strandHom (k := k) X U U (s i) (s l) ((s i)ᘁ : C) ((s l)ᘁ : C)
  show ∑ t, T (L (d t)) (R (b t)) = _
  have hexp : ∀ t, L (d t) =
      ∑ β, (S (q β) (d t) * (qdim k (s i))⁻¹) • h.incl (U ⊗ s l) i β := fun t => by
    refine (h.eq_sum_incl (L (d t))).trans (Finset.sum_congr rfl fun β _ => ?_)
    rw [← hq β, key, Linear.smul_comp, Category.id_comp]
  calc
    _ = ∑ β, (qdim k (s i))⁻¹ •
        T (h.incl (U ⊗ s l) i β) (∑ t, S (q β) (d t) • R (b t)) := by
      simp only [hexp, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun t _ => by rw [mul_comm]
    _ = _ := by
      rw [inductionBlock, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => congrArg ((qdim k (s i))⁻¹ • ·) ?_
      simp only [← map_smul R, ← map_sum R]
      rw [sum_pairing_smul, ← hmate, hq]
      rfl

include hδ0 in
/-- **The coupons from the lower right sum to the inverse block**: crossed with the strand over,
dual bases of the states of the two sides give the block of the inverse half-braiding, weighted by
the inverse dimension of the state below. -/
theorem sum_coStrand_under_eq
    (hδ : ∀ j, rightQuantumTrace (PivotalCategory.pivotalIso (s j)).inv =
      qdim k (s j) • 𝟙 (𝟙_ C))
    (b : Basis τ k (𝟙_ C ⟶ endsObject id (underWord (s i) (s l) B Y))) :
    ∑ t, coStrand X (underLeft (F := id) (o := s i) (n := s l) (u := B) (y := Y) (u' := B)
          (pairingDualBasis (statePairing id k (underWord (s i) (s l) B Y))
            (statePairing_flip_bijective id k _) b t))
        (underRight (F := id) (o := s i) (n := s l) (u := B) (y := Y) (u' := B) (b t)) =
      (qdim k (s i))⁻¹ • inductionBlockInv h (fun j => PivotalCategory.pivotalIso (s j))
        (fun j => qdim k (s j)) X ((B ⊗ Y) ⊗ (Bᘁ : C)) i l := by
  set ψ₀ := fun j => PivotalCategory.pivotalIso (s j)
  set S := statePairing (F := (id : C → C)) k (underWord (s i) (s l) B Y) with hS
  set d := pairingDualBasis S (statePairing_flip_bijective id k _) b
  set U := (B ⊗ Y) ⊗ (Bᘁ : C)
  let L : (𝟙_ C ⟶ endsObject id (reverseEnds (underWord (s i) (s l) B Y))) →ₗ[k]
      (U ⊗ s i ⟶ s l) := underLeftHom (id : C → C) (s i) (s l) B Y B
  let R : (𝟙_ C ⟶ endsObject id (underWord (s i) (s l) B Y)) →ₗ[k]
      (((s i)ᘁ : C) ⟶ ((s l)ᘁ : C) ⊗ U) := underRightHom (id : C → C) (s i) (s l) B Y B
  let Q : (𝟙_ C ⟶ endsObject id (underWord (s i) (s l) B Y)) →ₗ[k] (s l ⟶ U ⊗ s i) :=
    { toFun := fun φ => (ρ_ (s l)).inv ≫
        s l ◁ (coevalVia (ψ₀ i) ≫ R φ ▷ s i ≫ (α_ _ U (s i)).hom) ≫
        (α_ _ _ _).inv ≫ evalVia (ψ₀ l) ▷ (U ⊗ s i) ≫ (λ_ (U ⊗ s i)).hom
      map_add' := fun a a' => by rw [R.map_add a a']; simp
      map_smul' := fun a a' => by rw [R.map_smul a a']; simp }
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun he =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1 (by simp [he]))
  have hmate : ∀ φ, mateIncl (ψ₀ l) (ψ₀ i) (Q φ) = R φ :=
    fun φ => mateIncl_coevalVia_evalVia _ _ _
  have key : ∀ φ ψ, Q φ ≫ L ψ = (S φ ψ * (qdim k (s l))⁻¹) • 𝟙 (s l) := by
    intro φ ψ
    obtain ⟨c, hc⟩ := h.exists_smul l (Q φ ≫ L ψ)
    have hc₁ := hc
    change ((ρ_ (s l)).inv ≫ s l ◁ (coevalVia (ψ₀ i) ≫ underRight φ ▷ s i ≫ _) ≫ _) ≫
      underLeft ψ = _ at hc₁
    erw [underLeft_eq (F := (id : C → C)) (o := s i) (n := s l) (u := B) (y := Y) (u' := B),
      underRight_eq (F := (id : C → C)) (o := s i) (n := s l) (u := B) (y := Y) (u' := B)] at hc₁
    have hval := (statePairing_under (F := (id : C → C)) (o := s i) (n := s l) (u := B) (y := Y)
      (u' := B) k φ ψ).trans (closed_eq_of_unmateIncl_scalar _ _ (ψ₀ l) (ψ₀ i) c _ _
        (h.exists_smul i) (hδ l) (hδ i) (coevaluation_pivotalEvaluation (s i)) hc₁)
    have := smul_left_injective k h1 hval
    rw [hc, hS, this, mul_assoc, mul_inv_cancel₀ (hδ0 l), mul_one]
  have hinj : Function.Injective Q := by
    refine (injective_iff_map_eq_zero Q).2 fun φ hφ => b.repr.injective (Finsupp.ext fun t => ?_)
    rw [map_zero, Finsupp.zero_apply]
    have h0 := key φ (d t)
    rw [hφ, zero_comp, pairing_apply_pairingDualBasis] at h0
    have := smul_eq_zero.1 h0.symm
    simpa [h.id_ne_zero, hδ0 l] using this
  let e : (𝟙_ C ⟶ endsObject id (underWord (s i) (s l) B Y)) ≃ₗ[k] (s l ⟶ U ⊗ s i) :=
    (HomFinrank.tensorLeftLinearEquiv k (𝟙_ C) (s i) ((s i)ᘁ : C)
        (endsObject id ((s l, false) :: triple B Y B))).symm.trans
      ((Linear.homCongr k (ρ_ ((s i)ᘁ : C))
          (whiskerLeftIso ((s l)ᘁ : C) (tripleIso (id : C → C) B Y B))).trans
        ((HomFinrank.tensorLeftLinearEquiv k ((s i)ᘁ : C) ((s l)ᘁ : C) (((s l)ᘁ)ᘁ : C) U).symm.trans
          ((HomFinrank.tensorRightLinearEquiv k (((s l)ᘁ)ᘁ : C) ((s i)ᘁ : C)
              (((s i)ᘁ)ᘁ : C) U).trans
            (Linear.homCongr k (ψ₀ l).symm (whiskerLeftIso U (ψ₀ i).symm)))))
  have hsurj : Function.Surjective Q := fun p => by
    have := Module.Finite.of_basis b
    obtain ⟨φ, hφ⟩ := LinearMap.surjective_of_injective
      (f := e.symm.toLinearMap.comp Q) (e.symm.injective.comp hinj) (e.symm p)
    exact ⟨φ, e.symm.injective hφ⟩
  choose q hq using fun β => hsurj (h.incl (U ⊗ s i) l β)
  have hexp : ∀ t, L (d t) =
      ∑ β, (S (q β) (d t) * (qdim k (s l))⁻¹) • h.proj (U ⊗ s i) l β := fun t => by
    refine (h.eq_sum_proj (L (d t))).trans (Finset.sum_congr rfl fun β _ => ?_)
    rw [← hq β, key, Linear.comp_smul, Category.comp_id]
  let T := coStrandHom (k := k) X U U (s l) (s i) ((s l)ᘁ : C) ((s i)ᘁ : C)
  show ∑ t, T (L (d t)) (R (b t)) = _
  calc
    _ = ∑ β, (qdim k (s l))⁻¹ •
        T (h.proj (U ⊗ s i) l β) (∑ t, S (q β) (d t) • R (b t)) := by
      simp only [hexp, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun t _ => by rw [mul_comm]
    _ = _ := by
      rw [inductionBlockInv, smul_smul, ← mul_assoc, inv_mul_cancel₀ (hδ0 i), one_mul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => congrArg ((qdim k (s l))⁻¹ • ·) ?_
      simp only [← map_smul R, ← map_sum R]
      rw [sum_pairing_smul, ← hmate, hq]
      rfl

end FusionCode

end Canon
