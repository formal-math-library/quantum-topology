/-
The field theory of the surgery invariant of a modular category.
-/
import Canon.DGGPR.Proofs
import Canon.Lemmas.TensorCat.GaussSum
import Canon.TensorCat.ExtendedModularFunctor.Proofs.GraphTheory
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.Data

/-!
# The field theory of a modular category

For a modular category and a square root `D` of its dimension the universal construction on the
surgery invariant, with `δ = D / τ⁻`, is a symmetric monoidal functor on decorated cobordisms.

## Main definitions

* `BordismPresentation.ModularFunctor.HasInvariantValue θ I D T`: the values of the theory `T` on
  closed cobordisms are those of an extension of this invariant.

## Main results

* `BordismPresentation.ModularFunctor.exists_graphTheory`: such a theory exists.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Universal DGGPR.Spanning
open TensorCat
open Canon.SpinTQFT Canon.SpinTQFT.Space

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

/-- The values of `T` on closed cobordisms are those of an extension of the surgery invariant of
the data `I` with the scalars `D` and `δ = D / τ⁻`. -/
def HasInvariantValue (I : InvariantData θ) (D : ℂ) (T : GraphTheory C) : Prop :=
  ∃ (Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → ℂ)
    (hZ : IsInvariantExtension θ I.isCoend (regularElement ℂ θ I.leg) I.modTrace D
      (gaussSum ℂ θ (-1)) Z),
    T.value = DGGPR.Universal.value hZ.congr

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The value of a cobordism is that of the extension. -/
theorem HasInvariantValue.exists_value_homMk {I : InvariantData θ} {D : ℂ} {T : GraphTheory C}
    (hT : HasInvariantValue I D T) :
    ∃ Z, IsInvariantExtension θ I.isCoend (regularElement ℂ θ I.leg) I.modTrace D
      (gaussSum ℂ θ (-1)) Z ∧
      ∀ (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty) (hM : M.IsAdmissible), T.value (Cob.homMk M hM) = Z M :=
  let ⟨Z, hZ, hv⟩ := hT
  ⟨Z, hZ, fun _ _ => hv ▸ rfl⟩

/-- **The field theory of a modular category.** For every square root `D` of the dimension there
is a theory whose values are those of the surgery invariant. -/
theorem exists_graphTheory (h : IsModular ℂ θ) (I : InvariantData θ) {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) :
    ∃ T : GraphTheory C, HasInvariantValue I D T := by
  have := h.1.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hC := isFiniteTensorCategory_of_isFusion (C := C)
  have hu := isDistinguishedInvertible_unit h
  obtain ⟨hΛ, hΛi⟩ := I.isIntegral
  have hdp := regularElement_twist h.1 I.isCounit I.leg_twist
  have hdm := regularElement_inv_twist h.1 I.isCounit I.leg_twist
  have hmulN := h.gaussSum_mul_gaussSum ℂ
  have hd : gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) ≠ 0 := hmulN ▸ h.premodularDim_ne_zero
  have hD' : D ^ 2 = gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) := by rw [hmulN, hD]
  have hδ : D / gaussSum ℂ θ (-1) ≠ 0 := div_ne_zero
    (fun h0 => hd (by rw [← hD', h0, zero_pow two_ne_zero])) (right_ne_zero_of_mul hd)
  obtain ⟨Z, hcongr, hone, hmul, hclosed, hparts⟩ :=
    ClosedInvariant.exists_closedInvariant (θ := θ) (hF := I.isCoend)
      (Λ := regularElement ℂ θ I.leg) (t := I.modTrace) (D := D) hδ
      (fun N _ _ _ _ _ _ o T hT => ((Lyubashenko.renormalized_invariant_proved hC h1 h.1.2 hu).2
        I.isCoend I.isMul I.isCounit I.leg_twist hΛ hΛi hdp hdm hd hD' I.isTrace T hT).1)
      fun N _ _ _ _ _ _ o T hT => ((Lyubashenko.renormalized_invariant_proved hC h1 h.1.2 hu).2
        I.isCoend I.isMul I.isCounit I.leg_twist hΛ hΛi hdp hdm hd hD' I.isTrace T hT).2
  have hZ : IsInvariantExtension θ I.isCoend (regularElement ℂ θ I.leg) I.modTrace D
      (gaussSum ℂ θ (-1)) Z := ⟨hcongr, hmul, hclosed, hparts⟩
  have hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
      I.leg P ≫ (λ_ I.coend).inv ≫ regularElement ℂ θ I.leg ▷ I.coend ≫ I.pairing =
        L ▷ (ᘁP : C) ≫ ε_ (ᘁP : C) P →
      I.modTrace ⟨P, hp.projective⟩ L = gaussSum ℂ θ 1 * gaussSum ℂ θ (-1) := fun P p hp L hL =>
    (I.normalised P p hp L hL).trans hmulN.symm
  have hspans : ∀ S : Cob (cobordismLaws C), ∃ (n : ℕ)
      (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ S)),
      SpansBeside (value hcongr) g := fun S => by
    refine hZ.exists_spansBeside_unit
      (fun S => hZ.exists_finger hC
        (hZ.eq_of_eval_eq hC h1 h.1.2 hu I.isMul I.isCounit hΛi I.isTrace) S)
      (fun S hS hb => ?_) (fun S hS hb hne => ?_) S
    · obtain ⟨G, -, -, hepi, -⟩ := Lyubashenko.Bichrome.exists_generator hC I.isCoend
      exact hZ.exists_compress G (fun p hp => hZ.exists_trade_law hC h1 h.1.2 hu I.isMul I.isCounit
        I.leg_twist hΛ hΛi hdp hdm hd hD' I.isTrace hepi p hp) S hS hb
    · refine hZ.neck_of_cutRelation hC h1 hu I.isTrace (normalised_ne_zero hu hd hN)
        (fun row hr hrow n x y hxy => ?_) S hS hb hne
      exact SphereSum.isCutRelation_of_models hZ.congr hZ.mul
        (fun X X' hX hX' hwt hXc M N _ _ f hf g hg TX T φ₁ φ₂ e hTX hT hcut =>
          SphereSum.eq_sum_of_selfFigureCuts hC h1 h.1.2 hu I.isCoend I.isPairing I.isNondegenerate
            I.isMul I.isCounit I.leg_twist hΛ hΛi hdp hdm hd hD' I.isTrace hN hZ row hr hrow x y
            hxy X X' hX hX' hwt hXc M N f hf g hg TX T φ₁ φ₂ e hTX hT hcut)
        (fun X X' hX hX' hXc ι e φ φ' hcut hι hcomp =>
          SphereSum.eq_sum_of_separatingCuts hC h1 h.1.2 hu I.isCoend I.isMul I.isCounit
            I.leg_twist hΛ hΛi hdp hdm hd hD' I.isTrace hN hZ row hr hrow x y hxy X X' hX hX' hXc
            ι e φ φ' hcut hι hcomp)
  have hτ : ∀ f g : 𝟙_ (Cob (cobordismLaws C)) ⟶ 𝟙_ (Cob (cobordismLaws C)),
      value hcongr (f ≫ g) = value hcongr f * value hcongr g := fun f g => by
    induction f using Quotient.inductionOn with | _ M => ?_
    induction g using Quotient.inductionOn with | _ N => ?_
    exact hmul _ _ _ M.2 N.2 (Cob.isGluing_glue M N)
  have hτ1 : value hcongr (𝟙 (𝟙_ (Cob (cobordismLaws C)))) = 1 :=
    hone _ (Cob.cylinder _ _).2 (Cob.isMappingCylinder_cylinder _)
  have hF : ∀ S : Cob (cobordismLaws C), Module.Finite ℂ (Space (value hcongr) S) := fun S =>
    have ⟨_, _, hg⟩ := hspans S
    finite_of_spansBeside hτ hτ1 hg
  have hS : ∀ S T : Cob (cobordismLaws C), Function.Surjective
      (TensorProduct.lift (join (τ := value hcongr) (X := S) (Y := T))) := fun S =>
    have ⟨_, _, hg⟩ := hspans S
    surjective_join_of_spansBeside hg
  exact ⟨{ functor := functor hF
           monoidal := coreMonoidal hF hτ hτ1 hS
           braided := functor_braided hF hτ hS
           value := value hcongr
           map_closed := functor_value hF hτ hτ1
           span := functor_span hF hτ hτ1
           separates := functor_separates hF }, Z, hZ, rfl⟩

end BordismPresentation.ModularFunctor

end
