import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Lemmas.TensorCat.CoendPairing
import Canon.Lemmas.TensorCat.CoendPairingExact
import Canon.Lemmas.TensorCat.CoendRightDual
import Canon.Lemmas.TensorCat.CoendRightDualCowedge
import Canon.Lemmas.TensorCat.FiniteCoend.Completion
import Canon.Lemmas.TensorCat.SidedPairing
import Canon.Lemmas.TensorCat.VecG.CoendEvaluationFamily
import Canon.Lemmas.TensorCat.VecG.CoendExtraFamily
import Canon.Lemmas.TensorCat.VecG.CoendHopf
import Canon.Lemmas.TensorCat.VecG.CoendRightPairing
import Canon.Lemmas.TensorCat.VecG.CyclicThree
import Canon.TensorCat.CoendHopfPairing
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tests for the Hopf pairing of the coend

* Links: the pairing of the coend of `X ⊗ ᘁX` is `IsPairingOfCoend` at the identity functor; it
  is also the pairing of the coend of `Xᘁ ⊗ X`; the coend of a coend algebra is a coend here;
  the coend is Mathlib's universal cowedge, and a non-degenerate pairing is the evaluation of an
  exact pairing.
* Completions: in a braided finite tensor category the coend of `X ⊗ ᘁX` and its pairing exist,
  and they are the coend and the pairing of every completion that keeps finite colimits.
* In spans of rational vector spaces: a pairing that is weakly factorizable on one side only.
* Properties: existence and uniqueness in rigid categories, the law `ev ∘ (ω' ⊗ F) = ω` of the
  transpose, its composition through the other dual, and a non-degenerate pairing is weakly
  factorizable, but not conversely: a zero pairing off the trivial degree.
* Models in graded vector spaces: the toric code (non-degenerate, weakly factorizable), super
  vector spaces (neither), `c(x, y) = 2 ^ (x y)` on `ℤ/3` over `ℤ/7` (values of both pairings),
  and cowedges that are not coends.
* Over `ℤ`: pairings with `Ω` injective only or surjective only.
-/

namespace TensorCat

namespace CoendHopfPairingSanity

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Link. The pairing of the coend of `X ⊗ ᘁX` is the pairing of the coend at the identity
functor. -/
theorem isLeftCoendPairing_iff_isPairingOfCoend [BraidedCategory C] [LeftRigidCategory C]
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} :
    IsLeftCoendPairing F i ω ↔ IsPairingOfCoend (𝟭 C) F i ω := by
  constructor <;> rintro ⟨h₁, h₂⟩ <;> refine ⟨h₁, fun X Y => ?_⟩
  · simpa using h₂ X Y
  · simpa using h₂ X Y

/-- Link. In a category with both duals the pairing of the coend of `X ⊗ ᘁX` is that of the
coend of `Xᘁ ⊗ X`, with the legs `Xᘁ ⊗ X ≅ Xᘁ ⊗ ᘁ(Xᘁ) ⟶ F`. -/
theorem isRightCoendPairing_rightCoendLeg [BraidedCategory C] [RightRigidCategory C]
    [LeftRigidCategory C] {F : C}
    {i : ∀ X : C, X ⊗ @HasLeftDual.leftDual C _ _ X (LeftRigidCategory.leftDual X) ⟶ F}
    {ω : F ⊗ F ⟶ 𝟙_ C} (h : IsLeftCoendPairing F i ω) :
    IsRightCoendPairing F (rightCoendLeg i) ω := by
  refine ⟨⟨h.1.rightCoendLeg_universal.1, h.1.rightCoendLeg_universal.2⟩, fun X Y => ?_⟩
  rw [rightCoendPairingTangle, rightLinkedEvaluation_eq, ← h.2, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom]
  rfl

/-- Link. A coend algebra of a category with right duals is, by its maps at the chosen duals,
the coend of `Xᘁ ⊗ X`. -/
theorem isRightDualCoend_of_coendAlgebra [BraidedCategory C] [RightRigidCategory C]
    (A : CategoryTheory.BraidedCategory.CoendAlgebra C) :
    IsRightDualCoend A.X (fun X => A.ι X) := by
  refine ⟨fun X Y f => A.dinatural X Y f, fun Z g hg => ?_⟩
  let g' : ∀ (V : C) [HasRightDual V], Vᘁ ⊗ V ⟶ Z := fun V inst =>
    @rightAdjointMate C _ _ V V (RightRigidCategory.rightDual V) inst (𝟙 V) ▷ V ≫ g V
  have hcl : ∀ X : C, g' X = g X := fun X => by
    change ((𝟙 X)ᘁ) ▷ X ≫ g X = g X
    rw [rightAdjointMate_id, id_whiskerRight, Category.id_comp]
  have hg' : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      rightAdjointMate f ▷ V ≫ g' V = Wᘁ ◁ f ≫ g' W := by
    intro V W iV iW f
    change _ ≫ _ ▷ V ≫ g V = _ ≫ _ ▷ W ≫ g W
    rw [whisker_exchange_assoc, ← hg f, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    rw [← @comp_rightAdjointMate C _ _ V V W (RightRigidCategory.rightDual V) iV iW (𝟙 V) f,
      ← @comp_rightAdjointMate C _ _ V W W (RightRigidCategory.rightDual V)
        (RightRigidCategory.rightDual W) iW f (𝟙 W), Category.id_comp, Category.comp_id]
  obtain ⟨h, hh, hu⟩ := A.universal Z g' hg'
  refine ⟨h, fun X => (hh X).trans (hcl X), fun h' hh' => hu h' fun V inst => ?_⟩
  change A.ι V ≫ h' = _ ▷ V ≫ g V
  rw [← hh' V, ← Category.assoc,
    @CategoryTheory.BraidedCategory.CoendAlgebra.dinatural C _ _ _ A V V
      (RightRigidCategory.rightDual V) inst (𝟙 V),
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Link. The coend of `Xᘁ ⊗ X` is a universal cowedge, in Mathlib's sense, of the bifunctor
`(Y, X) ↦ Yᘁ ⊗ X`. -/
theorem isRightDualCoend_iff_isUniversalCowedge [RightRigidCategory C] {F : C}
    (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) :
    IsRightDualCoend F i ↔
      ∃ h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ i X = (Yᘁ : C) ◁ f ≫ i Y,
        Nonempty (Limits.IsColimit
          (Limits.Cowedge.mk (F := rightDualTensorBifunctor C) F i h)) :=
  isRightDualCoend_iff_exists_cowedge i

/-- Link. Where Mathlib's coend of `(Y, X) ↦ Yᘁ ⊗ X` exists, it is the coend of `Xᘁ ⊗ X`. -/
theorem isRightDualCoend_mathlibCoend [RightRigidCategory C]
    [Limits.HasCoend (rightDualTensorBifunctor C)] :
    IsRightDualCoend (Limits.coend (rightDualTensorBifunctor C))
      fun X => Limits.coend.ι (rightDualTensorBifunctor C) X :=
  isRightDualCoend_coend

/-- Property. The morphisms of a coend are jointly epimorphic. -/
theorem hom_ext_of_isRightDualCoend [RightRigidCategory C] {F Z : C}
    {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (h : IsRightDualCoend F i) {a b : F ⟶ Z}
    (hab : ∀ X : C, i X ≫ a = i X ≫ b) : a = b := by
  refine (h.universal (fun X => i X ≫ a) fun X Y f => ?_).unique (fun _ => rfl)
    fun X => (hab X).symm
  rw [← Category.assoc, h.dinatural f, Category.assoc]

/-- Property. In a rigid category the coend of `X ⊗ ᘁX` has exactly one pairing. -/
theorem existsUnique_isLeftCoendPairing [BraidedCategory C] [RightRigidCategory C]
    [LeftRigidCategory C] {F : C}
    {i : ∀ X : C, X ⊗ @HasLeftDual.leftDual C _ _ X (LeftRigidCategory.leftDual X) ⟶ F}
    (h : IsDualCoend (𝟭 C) F i) : ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsLeftCoendPairing F i ω := by
  have : HasLeftDual F := LeftRigidCategory.leftDual F
  obtain ⟨ω, hω, hu⟩ := h.existsUnique_isPairingOfCoend
  exact ⟨ω, isLeftCoendPairing_iff_isPairingOfCoend.2 hω,
    fun ω' h' => hu ω' (isLeftCoendPairing_iff_isPairingOfCoend.1 h')⟩

variable {F : C} [HasRightDual F]

/-- Property. The transpose `ω'` satisfies `ev_F ∘ (ω' ⊗ F) = ω`. -/
theorem pairingTranspose_law (ω : F ⊗ F ⟶ 𝟙_ C) :
    pairingTranspose ω ▷ F ≫ ε_ F (Fᘁ : C) = ω := by
  apply (tensorRightHomEquiv F F (Fᘁ : C) (𝟙_ C)).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
  simp [pairingTranspose, tensorRightHomEquiv]

/-- Property. A pairing is non-degenerate exactly when an isomorphism `t : F ⟶ F*` has
`ev_F ∘ (t ⊗ F) = ω`. -/
theorem isNondegeneratePairing_iff (ω : F ⊗ F ⟶ 𝟙_ C) :
    IsNondegeneratePairing ω ↔
      ∃ t : F ⟶ (Fᘁ : C), IsIso t ∧ t ▷ F ≫ ε_ F (Fᘁ : C) = ω := by
  refine ⟨fun h => ⟨_, h, pairingTranspose_law ω⟩, fun ⟨t, ht, e⟩ => ?_⟩
  have : t = pairingTranspose ω :=
    eq_of_whiskerRight_comp_evaluation (e.trans (pairingTranspose_law ω).symm)
  subst this
  exact ht

/-- Link. A pairing is non-degenerate exactly when it is the evaluation of an exact pairing of
`F` with itself. -/
theorem isNondegeneratePairing_iff_exactPairing (ω : F ⊗ F ⟶ 𝟙_ C) :
    IsNondegeneratePairing ω ↔
      CategoryTheory.MonoidalCategory.IsNondegeneratePairing ω :=
  isNondegeneratePairing_iff_isEvaluation ω

/-- Property. Non-degeneracy may be read off the other transpose, the coevaluation of the left
dual followed by `ω`, an `F ⟶ ᘁF`. -/
theorem isNondegeneratePairing_iff_leftTranspose [HasLeftDual F] (ω : F ⊗ F ⟶ 𝟙_ C) :
    IsNondegeneratePairing ω ↔
      IsIso ((λ_ F).inv ≫ η_ (ᘁF : C) F ▷ F ≫ (α_ (ᘁF : C) F F).hom ≫ (ᘁF : C) ◁ ω ≫
        (ρ_ (ᘁF : C)).hom) := by
  rw [isNondegeneratePairing_iff_exactPairing]
  generalize hs : (λ_ F).inv ≫ η_ (ᘁF : C) F ▷ F ≫ (α_ (ᘁF : C) F F).hom ≫ (ᘁF : C) ◁ ω ≫
    (ρ_ (ᘁF : C)).hom = s
  have law : F ◁ s ≫ ε_ (ᘁF : C) F = ω := by
    apply (tensorLeftHomEquiv F (ᘁF : C) F (𝟙_ C)).injective
    rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation, ← hs]
    simp [tensorLeftHomEquiv]
  constructor
  · rintro ⟨P, hP⟩
    let e : F ≅ (ᘁF : C) := leftDualIso P HasLeftDual.exact
    have he : F ◁ e.hom ≫ ε_ (ᘁF : C) F = ω := by
      rw [← hP]
      have h := @leftAdjointMate_comp_evaluation C _ _ F F ⟨(ᘁF : C)⟩ ⟨F⟩ (𝟙 F)
      rw [id_whiskerRight, Category.id_comp] at h
      exact h
    have : s = e.hom := by
      apply (cancel_mono (ρ_ (ᘁF : C)).inv).1
      rw [← tensorLeftHomEquiv_whiskerLeft_comp_evaluation,
        ← tensorLeftHomEquiv_whiskerLeft_comp_evaluation, law, he]
    rw [this]
    infer_instance
  · intro h
    exact ⟨exactPairingCongrLeft (asIso s), law⟩

/-- Property. A non-degenerate pairing is weakly factorizable: `Hom(𝟙, F) ≅ Hom(𝟙, F*)` and
`Hom(𝟙, F*) ≅ Hom(F, 𝟙)`. -/
theorem isWeaklyFactorizablePairing_of_isNondegeneratePairing {ω : F ⊗ F ⟶ 𝟙_ C}
    (h : IsNondegeneratePairing ω) : IsWeaklyFactorizablePairing ω := by
  obtain ⟨t, ht, e⟩ := (isNondegeneratePairing_iff ω).1 h
  have key : ∀ f : 𝟙_ C ⟶ F,
      tensorRightHomEquiv (𝟙_ C) F (Fᘁ : C) (𝟙_ C) (f ▷ F ≫ ω) =
        f ≫ t ≫ (λ_ (Fᘁ : C)).inv := by
    intro f
    rw [← e, ← comp_whiskerRight_assoc, tensorRightHomEquiv_whiskerRight_comp_evaluation,
      Category.assoc]
  constructor
  · intro f g hfg
    have := congrArg (tensorRightHomEquiv (𝟙_ C) F (Fᘁ : C) (𝟙_ C))
      ((cancel_epi (λ_ F).inv).1 hfg)
    rw [key, key, cancel_mono] at this
    exact this
  · intro g
    refine ⟨tensorRightHomEquiv (𝟙_ C) F (Fᘁ : C) (𝟙_ C) ((λ_ F).hom ≫ g) ≫
      (λ_ (Fᘁ : C)).hom ≫ inv t, ?_⟩
    rw [Iso.inv_comp_eq]
    apply (tensorRightHomEquiv (𝟙_ C) F (Fᘁ : C) (𝟙_ C)).injective
    rw [key]
    simp

end General

section Completion

open Limits

universe w v₂ u₂

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [LeftRigidCategory C] [BraidedCategory C]

/-- Property. In a braided finite tensor category the coend of `X ⊗ ᘁX` and its pairing exist. -/
theorem exists_isLeftCoendPairing (hC : IsFiniteTensorCategory k C) :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C), IsLeftCoendPairing F i ω :=
  FurtherNotions.exists_isLeftCoendPairing hC

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D] (ι : C ⥤ D)
  [ι.Monoidal] [ι.Additive] [PreservesFiniteColimits ι]

/-- Link. Let a finite tensor category lie in a larger category that keeps its finite colimits, such
as a cocompletion.  Then the pairing of the coend taken in the small category is the pairing of the
coend taken in the larger one. -/
theorem isLeftCoendPairing_iff_completion [ι.Full] [ι.Faithful] (hC : IsFiniteTensorCategory k C)
    {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} :
    IsLeftCoendPairing F i ω ↔
      IsPairingOfCoend ι (ι.obj F) (fun X => ι.map (i X))
        (Functor.LaxMonoidal.μ ι F F ≫ ι.map ω ≫ Functor.OplaxMonoidal.η ι) :=
  FurtherNotions.isLeftCoendPairing_iff_isPairingOfCoend_map ι hC

/-- Link. Conversely every coend with its pairing in the larger category comes, up to an isomorphism
that keeps the legs and the pairing, from a coend with its pairing in the finite tensor category. -/
theorem exists_isLeftCoendPairing_of_completion (hC : IsFiniteTensorCategory k C) {F' : D}
    {i' : ∀ X : C, ι.obj (X ⊗ (ᘁX : C)) ⟶ F'} {ω' : F' ⊗ F' ⟶ 𝟙_ D}
    (h : IsPairingOfCoend ι F' i' ω') :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C) (e : ι.obj F ≅ F'),
      IsLeftCoendPairing F i ω ∧ (∀ X, ι.map (i X) ≫ e.hom = i' X) ∧
        (e.hom ⊗ₘ e.hom) ≫ ω' =
          Functor.LaxMonoidal.μ ι F F ≫ ι.map ω ≫ Functor.OplaxMonoidal.η ι :=
  FurtherNotions.exists_iso_of_isPairingOfCoend ι hC h

end Completion

section Models

open VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- Example. In graded vector spaces the form `e_g ⊗ e_h ↦ c(g⁻¹, h) c(h, g⁻¹)`, up to the
scalars of the evaluations, is the pairing of the coend of `X ⊗ ᘁX`. -/
theorem isLeftCoendPairing_coendPairing :
    IsLeftCoendPairing (coendObj k (toCocycle ζ)) coendι (coendPairing ζ) :=
  isLeftCoendPairing_iff_isPairingOfCoend.2 (isPairingOfCoend_coendPairing ζ)

/-- Example. The same form is the pairing of the coend of `Xᘁ ⊗ X`. -/
theorem isRightCoendPairing_coendPairing :
    IsRightCoendPairing (coendObj k (toCocycle ζ))
      (rightCoendLeg coendι) (coendPairing ζ) :=
  isRightCoendPairing_rightCoendLeg (isLeftCoendPairing_coendPairing ζ)

/-- Property. The pairing of the coend of graded vector spaces is that form. -/
theorem eq_coendPairing {ω : coendObj k (toCocycle ζ) ⊗
      coendObj k (toCocycle ζ) ⟶ 𝟙_ _}
    (h : IsLeftCoendPairing (coendObj k (toCocycle ζ)) coendι ω) :
    ω = coendPairing ζ :=
  coendι_tensorHom_jointly_epi _ _ _ fun X Y =>
    (h.2 X Y).trans ((isLeftCoendPairing_coendPairing ζ).2 X Y).symm

end Models

section Values

open VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

attribute [local instance] Pointed.fact_prime_seven

/-- Example. For `c(x, y) = 2 ^ (x y)` on `ℤ/3` the form is the pairing of the coend of
`X ⊗ ᘁX`. -/
theorem isLeftCoendPairing_cyclicThree :
    IsLeftCoendPairing (coendObj (ZMod 7) (toCocycle cyclicThree)) coendι
      (coendPairing cyclicThree) :=
  isLeftCoendPairing_coendPairing cyclicThree

/-- Example. For `c(x, y) = 2 ^ (x y)` on `ℤ/3` the form is the pairing of the coend of
`Xᘁ ⊗ X`. -/
theorem isRightCoendPairing_cyclicThree :
    IsRightCoendPairing (coendObj (ZMod 7) (toCocycle cyclicThree))
        (rightCoendLeg coendι) (coendPairing cyclicThree) :=
  isRightCoendPairing_coendPairing cyclicThree

/-- Value. For `c(x, y) = 2 ^ (x y)` on `ℤ/3` the pairing of the coend of `X ⊗ ᘁX` sends
`e_1 ⊗ e_1` to `c(2, 1) c(1, 2) = 2` and `e_1 ⊗ e_2` to `4`.  With the inverse double braiding
these would be `4` and `2`, without braiding `1`. -/
theorem mat_pairing_cyclicThree
    (ω : coendObj (ZMod 7) (toCocycle cyclicThree) ⊗ coendObj (ZMod 7) (toCocycle cyclicThree) ⟶
      𝟙_ (VecG (ZMod 7) (toCocycle cyclicThree)))
    (h : IsLeftCoendPairing (coendObj (ZMod 7) (toCocycle cyclicThree)) coendι ω) :
    mat ω (Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 3)) PUnit.unit = 2 ∧
      mat ω (Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (2 : ZMod 3)) PUnit.unit =
        4 := by
  rw [eq_coendPairing cyclicThree h, mat_coendPairing, mat_coendPairing]
  decide

/-- Value. For `c(x, y) = 2 ^ (x y)` on `ℤ/3` a pairing of a coend of `Xᘁ ⊗ X`, composed with
the morphisms of two copies of the simple object of degree `1`, is `c(1, 2) c(2, 1) = 2`. -/
theorem mat_rightPairing_cyclicThree {F : VecG (ZMod 7) (toCocycle cyclicThree)}
    (i : ∀ X : VecG (ZMod 7) (toCocycle cyclicThree),
      (Xᘁ : VecG (ZMod 7) (toCocycle cyclicThree)) ⊗ X ⟶ F)
    (ω : F ⊗ F ⟶ 𝟙_ (VecG (ZMod 7) (toCocycle cyclicThree)))
    (h : IsRightCoendPairing F i ω) :
    mat ((i (single (ZMod 7) _ (Multiplicative.ofAdd (1 : ZMod 3))) ⊗ₘ
        i (single (ZMod 7) _ (Multiplicative.ofAdd (1 : ZMod 3)))) ≫ ω)
      ((PUnit.unit, PUnit.unit), (PUnit.unit, PUnit.unit)) PUnit.unit = 2 := by
  rw [h.2, rightCoendPairingTangle, mat_rightLinkedEvaluation, if_pos ⟨rfl, rfl⟩]
  decide

/-- Non-example. The zero morphism is not the pairing of the coend. -/
theorem not_isLeftCoendPairing_zero :
    ¬ IsLeftCoendPairing (coendObj (ZMod 7) (toCocycle cyclicThree)) coendι
      (0 : coendObj (ZMod 7) (toCocycle cyclicThree) ⊗ coendObj (ZMod 7) (toCocycle cyclicThree) ⟶
        𝟙_ (VecG (ZMod 7) (toCocycle cyclicThree))) := by
  intro h
  have h1 := (mat_pairing_cyclicThree 0 h).1
  rw [mat_zero_apply] at h1
  revert h1
  decide

/-- Non-example. The coend with one more basis vector, with the same morphisms, is not a
coend: they do not determine the morphisms out of it. -/
theorem not_isRightDualCoend_extra :
    ¬ IsRightDualCoend (coendExtra (ZMod 7) (toCocycle cyclicThree))
      (fun X => rightCoendLeg coendι X ≫ coendExtraIncl) := by
  intro h
  refine coendExtraProj_comp_incl_ne_id
    (hom_ext_of_isRightDualCoend h fun X => ?_)
  rw [Category.assoc, ← Category.assoc coendExtraIncl, coendExtraIncl_comp_proj,
    Category.id_comp, Category.comp_id]

/-- Non-example. The legs of the coend plus `dim X` times the evaluation on a further basis
vector are not a coend, as they are not dinatural. -/
theorem not_isRightDualCoend_coendExtraLeg :
    ¬ IsRightDualCoend (coendExtra (ZMod 7) (toCocycle cyclicThree))
      coendExtraLeg := by
  intro h
  obtain ⟨X, Y, f, hf⟩ := exists_not_dinatural_coendExtraLeg (k := ZMod 7)
    (ω := mulAbelianCocycles₃.toCocycle cyclicThree)
  exact hf (h.dinatural f)

/-- Non-example. The unit object with the evaluations is not the coend: they are dinatural and
jointly epimorphic, and the morphisms of the coend do not factor through them. -/
theorem not_isRightDualCoend_evaluation :
    ¬ IsRightDualCoend (𝟙_ (VecG (ZMod 7) (toCocycle cyclicThree)))
      (fun X => ε_ X (Xᘁ : VecG (ZMod 7) (toCocycle cyclicThree))) := by
  intro h
  obtain ⟨hdin, -⟩ := (isDualCoend_coendObj (k := ZMod 7)
    (ω := toCocycle cyclicThree)).rightCoendLeg_universal
  obtain ⟨g, hg, -⟩ := h.universal _ hdin
  exact not_exists_evaluation_comp_eq ⟨g, hg⟩

/-- Non-example. A larger object that carries a form with the prescribed values has no pairing
of the coend. -/
theorem not_isRightCoendPairing_extra :
    ¬ IsRightCoendPairing (coendExtra (ZMod 7) (toCocycle cyclicThree))
      (fun X => rightCoendLeg coendι X ≫ coendExtraIncl)
      ((coendExtraProj ⊗ₘ coendExtraProj) ≫ coendPairing cyclicThree) :=
  fun h => not_isRightDualCoend_extra h.1

/-- Non-example. The same for the coend of `X ⊗ ᘁX`. -/
theorem not_isLeftCoendPairing_extra :
    ¬ IsLeftCoendPairing (coendExtra (ZMod 7) (toCocycle cyclicThree))
      (fun X => coendι X ≫ coendExtraIncl)
      ((coendExtraProj ⊗ₘ coendExtraProj) ≫ coendPairing cyclicThree) := by
  intro h
  refine coendExtraProj_comp_incl_ne_id (h.1.hom_ext fun X => ?_)
  change (coendι X ≫ coendExtraIncl) ≫ _ = (coendι X ≫ coendExtraIncl) ≫ _
  rw [Category.assoc, ← Category.assoc coendExtraIncl, coendExtraIncl_comp_proj,
    Category.id_comp, Category.comp_id]

end Values

section Degeneracy

open VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

/-- Example (toric code). The pairing of the coend is non-degenerate: the matrix of its
transpose squares to `4`. -/
theorem isNondegeneratePairing_toric :
    IsNondegeneratePairing (coendPairing (toricCocycle ℚ)) := by
  rw [isNondegeneratePairing_iff]
  refine ⟨coendTransposeOf _ (Matrix.of fun g h => (pairingScalar (toricCocycle ℚ) g h : ℚ)),
    ⟨ofMat (X := dual (coendObj ℚ (toCocycle (toricCocycle ℚ))))
        (Y := (coendObj ℚ (toCocycle (toricCocycle ℚ))))
      (Matrix.of fun g h => (4 : ℚ)⁻¹ * (pairingScalar (toricCocycle ℚ) g h : ℚ))
      (fun _ _ h => absurd inv_one h), ?_, ?_⟩, ?_⟩
  · apply hom_ext
    intro g g'
    rw [mat_comp_apply, mat_id_apply]
    change ∑ h, (pairingScalar (toricCocycle ℚ) g h : ℚ) *
      ((4 : ℚ)⁻¹ * (pairingScalar (toricCocycle ℚ) h g' : ℚ)) = _
    simp only [mul_left_comm _ (4 : ℚ)⁻¹, ← Finset.mul_sum, sum_pairingScalar_toric]
    split_ifs <;> norm_num
  · apply hom_ext
    intro g g'
    rw [mat_comp_apply, mat_id_apply]
    change ∑ h, ((4 : ℚ)⁻¹ * (pairingScalar (toricCocycle ℚ) g h : ℚ)) *
      (pairingScalar (toricCocycle ℚ) h g' : ℚ) = _
    simp only [mul_assoc, ← Finset.mul_sum, sum_pairingScalar_toric]
    split_ifs <;> norm_num
  · apply hom_ext
    rintro ⟨g, h⟩ u
    rw [mat_whiskerRight_comp_evaluation _ (fun _ _ _ => rfl), mat_coendTransposeOf,
      mat_coendPairing]
    rfl

/-- Example (toric code). The pairing of the coend is weakly factorizable. -/
theorem isWeaklyFactorizablePairing_toric :
    IsWeaklyFactorizablePairing (coendPairing (toricCocycle ℚ)) :=
  isWeaklyFactorizablePairing_of_isNondegeneratePairing isNondegeneratePairing_toric

/-- Non-example (super vector spaces). The two basis elements `𝟙 ⟶ F` have the same image
under `Ω`, so the pairing is not weakly factorizable. -/
theorem not_isWeaklyFactorizablePairing_sVec :
    ¬ IsWeaklyFactorizablePairing (coendPairing (sVecCocycle ℚ)) := by
  intro h
  have h1 := h.1 (a₁ := coendBasis ℚ (sVecCocycle ℚ) 1)
    (a₂ := coendBasis ℚ (sVecCocycle ℚ) (Multiplicative.ofAdd 1)) (by
      apply hom_ext
      intro x u
      simp only
      rw [mat_unit_comp_coendPairing _ (fun _ _ _ => rfl),
        mat_unit_comp_coendPairing _ (fun _ _ _ => rfl)]
      simp only [mat_coendBasis, pairingScalar_sVecCocycle, Units.val_one, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, if_true])
  have h2 := congrArg (fun φ => mat φ PUnit.unit (1 : Multiplicative (ZMod 2))) h1
  simp only [mat_coendBasis] at h2
  rw [if_pos trivial, if_neg (by decide)] at h2
  exact one_ne_zero h2

/-- Non-example (super vector spaces). The pairing of the coend is degenerate, though it is
not zero. -/
theorem not_isNondegeneratePairing_sVec :
    ¬ IsNondegeneratePairing (coendPairing (sVecCocycle ℚ)) ∧
      coendPairing (sVecCocycle ℚ) ≠ 0 := by
  refine ⟨fun h => not_isWeaklyFactorizablePairing_sVec
    (isWeaklyFactorizablePairing_of_isNondegeneratePairing h), fun h => ?_⟩
  have h1 := congrArg (fun φ => mat φ (1, 1) PUnit.unit) h
  simp only [mat_coendPairing, mat_zero_apply] at h1
  exact Units.ne_zero _ h1

attribute [local instance] Pointed.fact_prime_seven

/-- The simple object of degree `1` of graded vector spaces on `ℤ/3`. -/
abbrev lineOne : VecG (ZMod 7) (toCocycle cyclicThree) :=
  single (ZMod 7) _ (Multiplicative.ofAdd (1 : ZMod 3))

/-- Non-example. The zero pairing of the simple object of degree `1` is weakly factorizable, as
this object receives nothing from the unit and sends nothing to it, and it is degenerate: weak
factorizability of a pairing does not make it non-degenerate. -/
theorem not_isNondegeneratePairing_offDegree :
    IsWeaklyFactorizablePairing (0 : lineOne ⊗ lineOne ⟶ 𝟙_ _) ∧
      ¬ IsNondegeneratePairing (0 : lineOne ⊗ lineOne ⟶ 𝟙_ _) := by
  refine ⟨⟨fun f g _ => hom_ext fun i j => ?_, fun φ => ⟨0, hom_ext fun i j => ?_⟩⟩, fun h => ?_⟩
  · rw [mat_eq_zero f, mat_eq_zero g] <;>
      change (1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 <;> decide
  · have hne : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := by decide
    exact (mat_eq_zero _ hne).trans (mat_eq_zero φ hne).symm
  · obtain ⟨r, htr, -⟩ := h.out
    have ht : pairingTranspose (0 : lineOne ⊗ lineOne ⟶ 𝟙_ _) = 0 := by
      simp [pairingTranspose]
    have h1 := congrArg (fun φ => mat φ PUnit.unit PUnit.unit) htr
    simp only [ht, Limits.zero_comp, mat_id_apply_self] at h1
    exact zero_ne_one h1

end Degeneracy

section Integers

open VecG groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

/-- Non-example (over `ℤ`). Twice the unit constraint is a pairing of the unit object whose
transpose is injective and which is not non-degenerate. -/
theorem not_isNondegeneratePairing_two :
    ¬ IsNondegeneratePairing
      ((2 : ℤ) • (λ_ (𝟙_ (VecG ℤ (toCocycle (toricCocycle ℤ))))).hom) := by
  intro h
  obtain ⟨t, ⟨s, hts, -⟩, e⟩ := (isNondegeneratePairing_iff _).1 h
  have h1 := congrArg (fun φ => mat φ PUnit.unit PUnit.unit) hts
  have h2 := congrArg (fun φ => mat φ (PUnit.unit, PUnit.unit) PUnit.unit) e
  simp only [mat_id_apply_self] at h1 h2
  change ∑ _u : PUnit, _ = (1 : ℤ) at h1
  change ∑ q : PUnit × PUnit, mat (t ▷ 𝟙_ (VecG ℤ (toCocycle (toricCocycle ℤ))))
      (PUnit.unit, PUnit.unit) q * (1 : ℤ) = 2 * 1 at h2
  rw [Fintype.sum_unique] at h1
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique] at h2
  rw [mat_whiskerRight, if_pos rfl, mul_one, mul_one] at h2
  change mat t PUnit.unit PUnit.unit = 2 at h2
  change mat t PUnit.unit PUnit.unit * _ = (1 : ℤ) at h1
  rw [h2] at h1
  omega

open scoped TensorProduct

/-- Non-example (over `ℤ`). For twice the multiplication of `ℤ` the map `Ω` is injective, and
not surjective. -/
theorem not_isWeaklyFactorizablePairing_two :
    ¬ IsWeaklyFactorizablePairing ((2 : ℤ) • (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom) := by
  intro h
  obtain ⟨f, hf⟩ := h.2 (𝟙 _)
  have h1 := congrArg (fun φ : (𝟙_ (ModuleCat.{0} ℤ)) ⟶ 𝟙_ (ModuleCat.{0} ℤ) =>
    φ.hom (1 : ℤ)) hf
  change (2 : ℤ) * (f.hom (1 : ℤ) * 1) = 1 at h1
  omega

/-- Non-example (over `ℤ`). For the zero pairing of `ℤ/2` the map `Ω` is surjective, as every
`ℤ/2 ⟶ ℤ` is zero, and not injective. -/
theorem not_isWeaklyFactorizablePairing_zero_zmod :
    ¬ IsWeaklyFactorizablePairing
      (0 : ModuleCat.of ℤ (ZMod 2) ⊗ ModuleCat.of ℤ (ZMod 2) ⟶ 𝟙_ (ModuleCat.{0} ℤ)) := by
  intro h
  have h1 := h.1 (a₁ := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 2) 1))
    (a₂ := (0 : 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ (ZMod 2))) (by simp)
  have h2 := congrArg
    (fun φ : (𝟙_ (ModuleCat.{0} ℤ)) ⟶ ModuleCat.of ℤ (ZMod 2) => φ.hom (1 : ℤ)) h1
  change (1 : ℤ) • (1 : ZMod 2) = 0 at h2
  revert h2
  decide

end Integers

section Spans

/-- Example (spans of rational vector spaces). For `F = (ℚ² ← ℚ → 0)`, the arrow the first
inclusion, and the form `(a, b) ↦ a₁ b₂`, the map `f ↦ ω ∘ (f ⊗ F)` is bijective although
`f ↦ ω ∘ (F ⊗ f)` is zero: the element goes to the first slot. -/
theorem isWeaklyFactorizablePairing_sided :
    IsWeaklyFactorizablePairing SidedPairing.pairing :=
  SidedPairing.bijective_left

end Spans

end CoendHopfPairingSanity

end TensorCat
