import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoEnd
import Canon.TensorCat.CoendHopfPairing.HopfCoend
import Canon.TensorCat.CoendPairing.Sanity
import Canon.TensorCat.DualCoendMul.Sanity
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.SweedlerIntegral
import Canon.Lemmas.TensorCat.AntipodeIntegral
import Canon.Lemmas.TensorCat.CrossedHopfCoend
import Canon.Lemmas.TensorCat.NormalisedCointegral
import Canon.Lemmas.TensorCat.VecG.CoendAntipodeMatrix
import Canon.Lemmas.TensorCat.VecG.CoendCointegral
import Canon.Lemmas.TensorCat.VecG.CoendInvolution
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tests for the Hopf algebra structure of the coend

* The notion is the condition on the components under which the coend has a quotient by the
  annihilator of its pairing, and the coend has at most one such structure.  The pairing is a Hopf
  pairing for it.
* For an abelian group with trivial associator the coend is the group algebra, with
  `e_g e_h = e_{gh}`, `Δ e_g = e_g ⊗ e_g`, `ε e_g = 1` and the antipode `e_g ↦ e_{g⁻¹}`.  The group
  law shifted by `(1, 0)` is another Hopf algebra on the coend of the toric code, and the coend of
  `ℤ/3` over the field with three elements has another coproduct for the same product and counit.
* For the crossed sets of a group `G`, where the braiding is not symmetric, the coend consists of
  the pairs `(s, c)` of elements of `G`, with the partial product
  `(s, c) (s', s c s⁻¹) = (s' s, c)`.  For the symmetric group on three letters the inverse braiding
  gives another product.
* Cointegrals are the integrals of the opposite category, on the end of a ribbon category the forms
  called integrals there, and for a Hopf algebra over a field the linear forms that are left and
  right integrals on it.
* On the coend either of the two equations of a cointegral gives the other, and a unimodular
  category has a cointegral other than zero.  On Sweedler's Hopf algebra neither equation gives the
  other.
* A cointegral with the value one on an integral is fixed by the antipode.  On the group algebra, and
  on a Hopf algebra of finite dimension, no cointegral other than zero vanishes on an integral other
  than zero.
-/

namespace TensorCat.HopfCoendTest

open CategoryTheory MonoidalCategory VecG groupCohomology CoendPairingSanity
open scoped MonObj ComonObj HopfObj

universe v u

/-! ### The structure of the coend -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A Hopf algebra is the coend with its structure exactly when it is the coend and has the
operations of the coend on the components. -/
theorem isHopfCoend_iff [LeftRigidCategory C] {F : C} [HopfObj F]
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} :
    IsHopfCoend F i ↔ IsDualCoend (𝟭 C) F i ∧ IsCoendHopfAlgebra (𝟭 C) F i :=
  ⟨fun h => ⟨h.isCoendComul.1, fun L M => (h.isDualCoendMul L M).1, h.isCoendCounit.2,
      h.isCoendComul.2⟩,
    fun ⟨hF, h⟩ => ⟨⟨hF, h.2.2⟩, ⟨hF, h.2.1⟩, (isDualCoendMul_iff_LM _).2 h.1⟩⟩

/-- The coend has at most one such Hopf algebra structure. -/
theorem eq_of_isHopfCoend [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (H H' : HopfObj F) (h : @IsHopfCoend C _ _ _ _ F H i) (h' : @IsHopfCoend C _ _ _ _ F H' i) :
    H = H' := by
  have hF := (@IsHopfCoend.isCoendComul C _ _ _ _ F H i h).1
  have hμ : H.toMonObj = H'.toMonObj := MonObj.ext _ _ <| hF.pair_hom_ext fun X Y =>
    (@IsHopfCoend.isDualCoendMul C _ _ _ _ F H i h X Y).1.trans
      (@IsHopfCoend.isDualCoendMul C _ _ _ _ F H' i h' X Y).1.symm
  have hΔ : H.comul = H'.comul := hF.hom_ext fun X =>
    ((@IsHopfCoend.isCoendComul C _ _ _ _ F H i h).2 X).trans
      ((@IsHopfCoend.isCoendComul C _ _ _ _ F H' i h').2 X).symm
  have hε : H.counit = H'.counit := hF.hom_ext fun X =>
    ((@IsHopfCoend.isCoendCounit C _ _ _ _ F H i h).2 X).trans
      ((@IsHopfCoend.isCoendCounit C _ _ _ _ F H' i h').2 X).symm
  have h₁ : ∀ A B : ComonObj F, A.comul = B.comul → A.counit = B.counit → A = B := by
    rintro ⟨⟩ ⟨⟩ rfl rfl
    rfl
  have h₂ : ∀ A B : BimonObj F, A.toMonObj = B.toMonObj → A.toComonObj = B.toComonObj →
      A = B := by
    rintro ⟨⟩ ⟨⟩ h h'
    cases h
    cases h'
    rfl
  have hB : H.toBimonObj = H'.toBimonObj := h₂ _ _ hμ (h₁ _ _ hΔ hε)
  clear h h' hμ hΔ hε
  cases H with | @mk b a hl hr
  cases H' with | @mk _ a' hl' hr'
  cases hB
  have hf : @IsBimonHom C _ _ _ F F b b (𝟙 F) :=
    @IsBimonHom.mk C _ _ _ F F b b (𝟙 F) inferInstance inferInstance
  have hS := @HopfObj.hom_antipode C _ _ _ F F ⟨a, hl, hr⟩ ⟨a', hl', hr'⟩ (𝟙 F) hf
  rw [Category.id_comp, Category.comp_id] at hS
  cases hS
  rfl

/-- Link. The pairing of the coend is a Hopf pairing for this structure: it turns the product into
the coproduct and the unit into the counit. -/
theorem pairing_of_isHopfCoend [RigidCategory C] {F : C} [HopfObj F] {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (h : IsHopfCoend F i) {ω : F ⊗ F ⟶ 𝟙_ C} (hω : IsPairingOfCoend (𝟭 C) F i ω) :
    (μ[F] ▷ F ≫ ω =
      (α_ F F F).hom ≫ F ◁ (F ◁ Δ[F] ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) ≫ ω) ∧
    (F ◁ μ[F] ≫ ω =
      (α_ F F F).inv ≫ (Δ[F] ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom) ▷ F ≫ ω) ∧
    η[F] ▷ F ≫ ω = (λ_ F).hom ≫ ε[F] ∧ F ◁ η[F] ≫ ω = (ρ_ F).hom ≫ ε[F] :=
  have hF := (isHopfCoend_iff.1 h).2
  have : ∀ Z : C, (tensorLeft Z).IsLeftAdjoint := fun Z =>
    (tensorLeftAdjunction (ᘁZ : C) Z).isLeftAdjoint
  have : ∀ Z : C, (tensorRight Z).IsLeftAdjoint := fun Z =>
    (tensorRightAdjunction Z (Zᘁ : C)).isLeftAdjoint
  ⟨hω.mul_whiskerRight_comp hF, hω.whiskerLeft_mul_comp hF, hω.one_whiskerRight_comp hF,
    hω.whiskerLeft_one_comp hF⟩

end General

/-! ### Group algebras -/

section GroupAlgebra

open mulAbelianCocycles₃ (toCocycle)

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ}

/-- Example. For an abelian group and a trivial associator the coend is the group algebra. -/
theorem isHopfCoend_groupAlgebra (h1 : ∀ a b c, ζ.1.1 a b c = 1) :
    letI := coendHopfObj ζ h1 1
    IsHopfCoend (coendObj k (toCocycle ζ)) coendι :=
  isHopfCoend_coendHopfObj h1

/-- Value. The operations of the coend are `e_g e_h = e_{gh}` with unit `e_1`,
`Δ e_g = e_g ⊗ e_g` with `ε e_g = 1`, and the antipode `e_g ↦ e_{g⁻¹}`. -/
theorem mat_of_isHopfCoend (h1 : ∀ a b c, ζ.1.1 a b c = 1) [H : HopfObj (coendObj k (toCocycle ζ))]
    (h : IsHopfCoend (coendObj k (toCocycle ζ)) coendι) (g g' x x' : G) :
    mat μ[coendObj k (toCocycle ζ)] (g, g') x = (if g * g' = x then 1 else 0) ∧
      mat η[coendObj k (toCocycle ζ)] PUnit.unit x = (if 1 = x then 1 else 0) ∧
      mat Δ[coendObj k (toCocycle ζ)] g (x, x') = (if (g, g) = (x, x') then 1 else 0) ∧
      mat ε[coendObj k (toCocycle ζ)] g PUnit.unit = 1 ∧
      mat 𝒮[coendObj k (toCocycle ζ)] g x = if g⁻¹ = x then 1 else 0 := by
  obtain rfl := eq_of_isHopfCoend _ _ h (isHopfCoend_coendHopfObj h1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change mat (shiftMul ζ 1) _ _ = _
    rw [shiftMul, mat_smap, inv_one, mul_one]
  · change mat (shiftOne ζ 1) _ _ = _
    rw [shiftOne, mat_smap]
  · change mat (diagComul ζ) _ _ = _
    rw [diagComul, mat_smap]
  · change mat (sumCounit ζ) _ _ = _
    rw [sumCounit, mat_smap]
    exact if_pos rfl
  · change mat (shiftInv ζ 1) _ _ = _
    rw [shiftInv, mat_smap, mul_one, mul_one]

/-- Link. The antipode is that of the coend. -/
theorem isCoendAntipode_of_isHopfCoend (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    [H : HopfObj (coendObj k (toCocycle ζ))]
    (h : IsHopfCoend (coendObj k (toCocycle ζ)) coendι) :
    IsCoendAntipode (𝟭 _) h.isDualCoendMul 𝒮[coendObj k (toCocycle ζ)] := by
  have hm := isDualCoendMul_coendMul ζ h1 isDualCoend_coendObj
  have e : μ[coendObj k (toCocycle ζ)] = coendMul k ζ :=
    isDualCoend_coendObj.pair_hom_ext fun X Y => (h.isDualCoendMul X Y).1.trans (hm X Y).1.symm
  intro X
  rw [e]
  refine (isCoendAntipode_iff ζ h1 hm _).2 ?_ X
  apply hom_ext
  intro g x
  rw [(mat_of_isHopfCoend h1 h g g x x).2.2.2.2]
  rfl

/-- Non-example (toric code). The group law shifted by `(1, 0)` gives another Hopf algebra on the
coend, with the same coproduct and counit, and not the structure of the coend. -/
theorem not_isHopfCoend_shift_toric :
    letI := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl) (Multiplicative.ofAdd (1, 0))
    ¬ IsHopfCoend (coendObj ℚ (toCocycle (toricCocycle ℚ))) coendι :=
  letI := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl) (Multiplicative.ofAdd (1, 0))
  fun h => not_isCoendHopfAlgebra_shift_toric (isHopfCoend_iff.1 h).2

/-- Non-example. On the group algebra of `ℤ/3` over the field with three elements there is another
coproduct with the same product, unit and counit, and it is not the structure of the coend. -/
theorem exists_not_isHopfCoend_comul :
    ∃ H : HopfObj (coendObj (ZMod 3) (toCocycle cubeCocycle)),
      H.toMonObj = (coendHopfObj cubeCocycle (fun _ _ _ => rfl) 1).toMonObj ∧
        H.counit = sumCounit cubeCocycle ∧ ¬ @IsHopfCoend _ _ _ _ _ _ H coendι := by
  obtain ⟨H, h₁, h₂, h₃⟩ := exists_hopfObj_comul_ne
  exact ⟨H, h₁, h₂, fun h => h₃ (by
    rw [eq_of_isHopfCoend _ _ h (isHopfCoend_coendHopfObj fun _ _ _ => rfl)]
    rfl)⟩

end GroupAlgebra

/-! ### Crossed sets -/

section Crossed

open CrossedRel

/-- Example. The coend of the crossed sets of a group, where the braiding is not symmetric. -/
theorem isHopfCoend_crossed {G : Type} [Group G] :
    IsHopfCoend (leftCoend G) fun V => leftCoendι V :=
  ⟨⟨isDualCoend_leftCoend, fun X => (leftCoendι_comp_comul X).trans (by simp)⟩,
    ⟨isDualCoend_leftCoend, fun X => (leftCoendι_comp_counit X).trans (by simp)⟩,
    (DualCoendMulSanity.isDualCoendMul_crossed_iff _).2.2 rel_leftCoendMul⟩

/-- Value. For crossed sets the operations of the coend on points are the partial product
`(s, c) (s', s c s⁻¹) = (s' s, c)` with the unit `{(1, c)}`, the coproduct that carries `(s, c)` to
the pairs of `(c₂ s c₂⁻¹, c₁)` and `(s, c₂)` with `c₁ c₂ = c`, the counit that is defined on the
pairs `(s, 1)`, and the antipode `(s, c) ↦ (c s⁻¹ c⁻¹, c s c⁻¹ s⁻¹ c⁻¹)`. -/
theorem rel_of_isHopfCoend_crossed {G : Type} [Group G] (H : HopfObj (leftCoend G))
    (h : @IsHopfCoend _ _ _ _ _ _ H fun V => leftCoendι V) (p p' q q' : CoendPt G) :
    (Hom.rel H.mul ((p, p') : CoendPt G × CoendPt G) q ↔
      p'.move = p.base * p.move * p.base⁻¹ ∧ q = ⟨p'.base * p.base, p.move⟩) ∧
    (Hom.rel H.one PUnit.unit q ↔ q.base = 1) ∧
    (Hom.rel H.comul p ((q, q') : CoendPt G × CoendPt G) ↔
      q.move * q'.move = p.move ∧ q.base = q'.move * p.base * q'.move⁻¹ ∧ q'.base = p.base) ∧
    (Hom.rel H.counit p PUnit.unit ↔ p.move = 1) ∧
    (Hom.rel H.antipode p q ↔ q = ⟨p.move * p.base⁻¹ * p.move⁻¹,
      p.move * p.base * p.move⁻¹ * p.base⁻¹ * p.move⁻¹⟩) := by
  let _ : RigidCategory (CrossedRel G) := {}
  obtain rfl := eq_of_isHopfCoend _ _ h isHopfCoend_crossed
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Non-example (symmetric group on three letters). The product of the coend of crossed sets is not
the one that the inverse braiding gives. -/
theorem not_isDualCoendMul_reverse (H : HopfObj (leftCoend (Equiv.Perm (Fin 3))))
    (h : @IsHopfCoend _ _ _ _ _ _ H fun V => leftCoendι V) :
    letI : BraidedCategory (CrossedRel (Equiv.Perm (Fin 3))) := reverseBraiding _
    ¬ IsDualCoendMul (𝟭 (CrossedRel (Equiv.Perm (Fin 3)))) isDualCoend_leftCoend H.mul := by
  let _ : RigidCategory (CrossedRel (Equiv.Perm (Fin 3))) := {}
  obtain rfl := eq_of_isHopfCoend _ _ h isHopfCoend_crossed
  exact not_isDualCoendMul_reverseBraiding

end Crossed

/-! ### Cointegrals -/

section Cointegral

open mulAbelianCocycles₃ (toCocycle)

/-- Link. The cointegrals are the integrals of the opposite category. -/
theorem isTwoSidedCointegral_iff_op {C : Type u} [Category.{v} C] [MonoidalCategory C] {H : C}
    (Δ' : H ⟶ H ⊗ H) (e : 𝟙_ C ⟶ H) (l : H ⟶ 𝟙_ C) :
    IsTwoSidedCointegral Δ' e l ↔
      IsTwoSidedIntegral (D := Cᵒᵖ) (H := .op H) Δ'.op e.op l.op :=
  ⟨fun h => ⟨congrArg Quiver.Hom.op ((Category.assoc _ _ _).trans h.1),
      congrArg Quiver.Hom.op ((Category.assoc _ _ _).trans h.2)⟩,
    fun h => ⟨(Category.assoc _ _ _).symm.trans (congrArg Quiver.Hom.unop h.1),
      (Category.assoc _ _ _).symm.trans (congrArg Quiver.Hom.unop h.2)⟩⟩

/-- Link. On the end of a ribbon category the cointegrals are the forms that are called two-sided
integrals there. -/
theorem isTwoSidedCointegral_iff_lyubashenkoEnd {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
    (E : RibbonCategory.LyubashenkoEnd C) (l : E.obj ⟶ 𝟙_ C) :
    IsTwoSidedCointegral E.comul E.one l ↔ E.IsTwoSidedIntegral l :=
  and_comm

/-- The form `g` on `X ⊗ X∨` is an endomorphism of `X`.  The transpose of this is `g` read as an
endomorphism of `X∨`. -/
theorem leftAdjointMate_of_form {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] {X : C} (g : X ⊗ (ᘁX : C) ⟶ 𝟙_ C) :
    (ᘁ((ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ X (ᘁX : C) X).inv ≫ g ▷ X ≫ (λ_ X).hom)) =
      (λ_ _).inv ≫ η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ _ _ _).hom ≫ (ᘁX : C) ◁ g ≫ (ρ_ _).hom := by
  calc _ = 𝟙 _ ⊗≫ η_ (ᘁX : C) X ▷ (ᘁX : C) ⊗≫ (ᘁX : C) ◁ X ◁ η_ (ᘁX : C) X ▷ (ᘁX : C) ⊗≫
        (ᘁX : C) ◁ (g ▷ (X ⊗ (ᘁX : C)) ≫ 𝟙_ C ◁ ε_ (ᘁX : C) X) ⊗≫ 𝟙 _ := by
        rw [leftAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁX : C) X ▷ (ᘁX : C) ⊗≫ (ᘁX : C) ◁ X ◁ (η_ (ᘁX : C) X ▷ (ᘁX : C) ⊗≫
        (ᘁX : C) ◁ ε_ (ᘁX : C) X) ⊗≫ (ᘁX : C) ◁ g ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

section Coend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Δ' : F ⟶ F ⊗ F}

/-- Property. For every form `f` on the coend `(f ⊗ F) ∘ Δ = (F ⊗ f) ∘ Δ`. -/
theorem whiskerRight_eq_whiskerLeft_of_isCoendComul (h : IsCoendComul (𝟭 C) F i Δ')
    (f : F ⟶ 𝟙_ C) : Δ' ≫ f ▷ F ≫ (λ_ F).hom = Δ' ≫ F ◁ f ≫ (ρ_ F).hom := by
  refine h.1.hom_ext fun X => ?_
  have hX : i X ≫ Δ' = coendComulLeg X ≫ (i X ⊗ₘ i X) := by
    rw [h.2 X, Functor.OplaxMonoidal.id_δ]; exact congrArg _ (Category.id_comp _)
  have hd := h.1.1 ((ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ X (ᘁX : C) X).inv ≫ (i X ≫ f) ▷ X ≫
    (λ_ X).hom)
  rw [leftAdjointMate_of_form] at hd
  have hl : (i X ⊗ₘ i X) ≫ f ▷ F ≫ (λ_ F).hom = (i X ≫ f) ▷ _ ≫ (λ_ _).hom ≫ i X := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc,
      whisker_exchange_assoc, leftUnitor_naturality]
  have hr : (i X ⊗ₘ i X) ≫ F ◁ f ≫ (ρ_ F).hom = _ ◁ (i X ≫ f) ≫ (ρ_ _).hom ≫ i X := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality]
  calc i X ≫ Δ' ≫ f ▷ F ≫ (λ_ F).hom
      = coendComulLeg X ≫ (i X ≫ f) ▷ _ ≫ (λ_ _).hom ≫ i X := by rw [reassoc_of% hX, hl]
    _ = ((ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ X (ᘁX : C) X).inv ≫ (i X ≫ f) ▷ X ≫
        (λ_ X).hom) ▷ (ᘁX : C) ≫ i X := by rw [coendComulLeg]; monoidal
    _ = X ◁ ((λ_ (ᘁX : C)).inv ≫ η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ _ _ _).hom ≫
        (ᘁX : C) ◁ (i X ≫ f) ≫ (ρ_ _).hom) ≫ i X := hd
    _ = coendComulLeg X ≫ _ ◁ (i X ≫ f) ≫ (ρ_ _).hom ≫ i X := by rw [coendComulLeg]; monoidal
    _ = i X ≫ Δ' ≫ F ◁ f ≫ (ρ_ F).hom := by rw [reassoc_of% hX, hr]

/-- Link. On the coend the right cointegrals, with `(l ⊗ F) ∘ Δ = u ∘ l`, are two-sided. -/
theorem isTwoSidedCointegral_iff_right (h : IsCoendComul (𝟭 C) F i Δ') (e : 𝟙_ C ⟶ F)
    (l : F ⟶ 𝟙_ C) : IsTwoSidedCointegral Δ' e l ↔ Δ' ≫ l ▷ F ≫ (λ_ F).hom = l ≫ e :=
  ⟨And.left, fun hl => ⟨hl, (whiskerRight_eq_whiskerLeft_of_isCoendComul h l).symm.trans hl⟩⟩

/-- Example. The coend of a unimodular finite tensor category has a cointegral other than zero. -/
theorem exists_isTwoSidedCointegral_of_unimodular {C : Type u} [Category.{v} C] [Abelian C]
    {k : Type*} [Field k] [IsAlgClosed k] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [LeftRigidCategory C]
    (hD : IsDistinguishedInvertible (𝟙_ C)) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {Δ' : F ⟶ F ⊗ F} (h : IsCoendComul (𝟭 C) F i Δ') :
    ∃ l : F ⟶ 𝟙_ C, l ≠ 0 ∧ IsTwoSidedCointegral Δ' (coendUnit (𝟭 C) i) l :=
  exists_cointegral_of_isDistinguishedInvertible_unit k hD h.1 fun X => by
    rw [h.2 X, Functor.OplaxMonoidal.id_δ]; exact congrArg _ (Category.id_comp _)

end Coend

/-- Property. The antipode fixes a cointegral with the value one on an integral. -/
theorem antipode_comp_isTwoSidedCointegral {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {H : C} [HopfObj H] {Λ : 𝟙_ C ⟶ H} {l : H ⟶ 𝟙_ C}
    (hl : IsTwoSidedCointegral Δ[H] η[H] l) (hΛ : IsTwoSidedIntegral μ[H] ε[H] Λ)
    (h : Λ ≫ l = 𝟙 (𝟙_ C)) : 𝒮[H] ≫ l = l :=
  hl.antipode_comp hl hΛ h h

section Field

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

/-- Link. For a Hopf algebra over a field the cointegrals are the linear forms that are right and left
integrals on it. -/
theorem isTwoSidedCointegral_hopfAlgebra_iff (l : H →ₗ[k] k) :
    IsTwoSidedCointegral (C := ModuleCat.{u} k) (H := .of k H)
        (ModuleCat.ofHom (Y := TensorProduct k H H) Coalgebra.comul)
        (ModuleCat.ofHom (X := k) (Algebra.linearMap k H)) (ModuleCat.ofHom l) ↔
      Hopf.IsRightIntegralOn k l ∧ Hopf.IsLeftIntegralOn k l := by
  have hl (h : H) : Algebra.linearMap k H (l h) = l h • (1 : H) :=
    Algebra.algebraMap_eq_smul_one (l h)
  exact and_congr
    ⟨fun e h => (congrArg (fun f => f.hom h) e).trans (hl h),
      fun e => ModuleCat.hom_ext (LinearMap.ext fun h => (e h).trans (hl h).symm)⟩
    ⟨fun e h => (congrArg (fun f => f.hom h) e).trans (hl h),
      fun e => ModuleCat.hom_ext (LinearMap.ext fun h => (e h).trans (hl h).symm)⟩

/-- Property. On a Hopf algebra of finite dimension a cointegral other than zero does not vanish on an
integral other than zero. -/
theorem apply_ne_zero_of_isTwoSidedCointegral [FiniteDimensional k H] {l : H →ₗ[k] k} {Λ : H}
    (hl : IsTwoSidedCointegral (C := ModuleCat.{u} k) (H := .of k H)
      (ModuleCat.ofHom (Y := TensorProduct k H H) Coalgebra.comul)
      (ModuleCat.ofHom (X := k) (Algebra.linearMap k H)) (ModuleCat.ofHom l))
    (hl0 : l ≠ 0) (hΛ : Hopf.IsLeftIntegral k Λ) (hΛ0 : Λ ≠ 0) : l Λ ≠ 0 :=
  ((isTwoSidedCointegral_hopfAlgebra_iff l).1 hl).1.apply_isLeftIntegral_ne_zero hl0 hΛ hΛ0

end Field

section Sweedler

open Hopf.Sweedler

/-- Non-example. On Sweedler's Hopf algebra the coefficient of `gx` satisfies only the first equation
of a cointegral. -/
theorem not_isTwoSidedCointegral_coeffGX :
    ¬ IsTwoSidedCointegral (C := ModuleCat.{0} ℚ) (H := .of ℚ (Hopf.Sweedler ℚ))
      (ModuleCat.ofHom (Y := TensorProduct ℚ (Hopf.Sweedler ℚ) (Hopf.Sweedler ℚ)) Coalgebra.comul)
      (ModuleCat.ofHom (X := ℚ) (Algebra.linearMap ℚ (Hopf.Sweedler ℚ)))
      (ModuleCat.ofHom coeffGXLin) := fun h =>
  one_ne_zero ((forall_rid_lTensor_comul_iff _).1
    ((isTwoSidedCointegral_hopfAlgebra_iff _).1 h).2).2.2

/-- Non-example. On Sweedler's Hopf algebra the coefficient of `x` satisfies only the second equation
of a cointegral. -/
theorem not_isTwoSidedCointegral_coeffX :
    ¬ IsTwoSidedCointegral (C := ModuleCat.{0} ℚ) (H := .of ℚ (Hopf.Sweedler ℚ))
      (ModuleCat.ofHom (Y := TensorProduct ℚ (Hopf.Sweedler ℚ) (Hopf.Sweedler ℚ)) Coalgebra.comul)
      (ModuleCat.ofHom (X := ℚ) (Algebra.linearMap ℚ (Hopf.Sweedler ℚ)))
      (ModuleCat.ofHom coeffXLin) := fun h =>
  one_ne_zero ((forall_lid_rTensor_comul_iff _).1
    ((isTwoSidedCointegral_hopfAlgebra_iff _).1 h).1).2.2

end Sweedler

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ}

/-- Value. A form on the group algebra is a cointegral exactly when it vanishes on all `e_g` with
`g ≠ 1`. -/
theorem isTwoSidedCointegral_groupAlgebra_iff (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    (l : coendObj k (toCocycle ζ) ⟶ 𝟙_ _) :
    IsTwoSidedCointegral (diagComul ζ) (shiftOne ζ 1) l ↔
      ∀ g : G, g ≠ 1 → mat l g PUnit.unit = 0 :=
  isTwoSidedCointegral_iff_mat h1 l

/-- Example. The coefficient of `e_1` is a cointegral of the group algebra. -/
theorem exists_isTwoSidedCointegral (h1 : ∀ a b c, ζ.1.1 a b c = 1) :
    ∃ l : coendObj k (toCocycle ζ) ⟶ 𝟙_ _,
      IsTwoSidedCointegral (diagComul ζ) (shiftOne ζ 1) l ∧ mat l (1 : G) PUnit.unit = 1 := by
  refine ⟨smap (fun _ => PUnit.unit) (fun g : G => if g = 1 then 1 else 0) fun _ _ => rfl,
    (isTwoSidedCointegral_iff_mat h1 _).2 fun g hg => ?_, ?_⟩
  · rw [mat_smap, if_pos rfl, if_neg hg]
  · rw [mat_smap, if_pos rfl, if_pos rfl]

/-- Non-example (toric code). The counit of the group algebra is no cointegral. -/
theorem not_isTwoSidedCointegral_toric :
    ¬ IsTwoSidedCointegral (diagComul (toricCocycle ℚ)) (shiftOne (toricCocycle ℚ) 1)
      (sumCounit (toricCocycle ℚ)) := fun h => by
  have e := (isTwoSidedCointegral_iff_mat (fun _ _ _ => rfl) _).1 h (.ofAdd (1, 0)) (by decide)
  rw [sumCounit, mat_smap, if_pos rfl] at e
  exact one_ne_zero e

/-- Property. On the group algebra a cointegral other than zero does not vanish on an integral other
than zero. -/
theorem comp_ne_zero_of_isTwoSidedCointegral (h1 : ∀ a b c, ζ.1.1 a b c = 1)
    {Λ : 𝟙_ _ ⟶ coendObj k (toCocycle ζ)} {l : coendObj k (toCocycle ζ) ⟶ 𝟙_ _}
    (hΛ : IsTwoSidedIntegral (shiftMul ζ 1) (sumCounit ζ) Λ)
    (hl : IsTwoSidedCointegral (diagComul ζ) (shiftOne ζ 1) l) (hΛ0 : Λ ≠ 0) (hl0 : l ≠ 0) :
    Λ ≫ l ≠ 0 := fun e => by
  have hΛ' := (isTwoSidedIntegral_iff_mat h1 Λ).1 hΛ
  have hl' := (isTwoSidedCointegral_iff_mat h1 l).1 hl
  have h : mat Λ PUnit.unit (1 : G) * mat l (1 : G) PUnit.unit = 0 := by
    have h := congrArg (fun φ => mat φ PUnit.unit PUnit.unit) e
    rw [mat_comp_apply] at h
    change ∑ g : G, mat Λ PUnit.unit g * mat l g PUnit.unit = _ at h
    rw [Finset.sum_eq_single 1 (fun g _ hg => by rw [hl' g hg, mul_zero])
      fun h => absurd (Finset.mem_univ _) h] at h
    exact h
  rcases mul_eq_zero.1 h with h | h
  · exact hΛ0 (hom_ext fun u g => (hΛ' g).trans h)
  · refine hl0 (hom_ext fun g u => ?_)
    by_cases hg : g = 1
    · subst hg; exact h
    · exact hl' g hg

end Cointegral

end TensorCat.HopfCoendTest
