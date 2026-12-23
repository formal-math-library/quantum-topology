/-
The associator on pants with a unit leg.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.GluedValue
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.SimpleFamily
import Canon.TuraevViro.ExtendedTheory.Proofs.Trees.Pentagon

/-!
# Scalars of the associator

Let the pieces of the pants have values in morphisms out of the unit, on which the associator of a
coherent system is that of the category up to the quotient `γ l / γ i` of scalars of the outer
legs.  The pentagon for two unit legs then makes `γ` multiplicative: `γ i * γ j = γ o * γ x`
whenever there are nonzero vectors of the pants with legs `i`, `j` and outgoing colour `x`, where
`o` is the unit colour.

## Main results

* `PieceSystem.mul_eq_mul_of_ne_zero`: **the scalars are multiplicative.**
-/

universe w v v' u' u

open CategoryTheory MonoidalCategory
open CategoryTheory.Bicategory (BinarySentence RibbonGen₁)
open Bicategory.RibbonGen₁ (A one a)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] {C : Type u'} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {I : Type u} (z : I → C) {S : PieceSystem.{v'} I k CylinderCell.{u}}

namespace PieceSystem

section Nonzero

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  (T : PieceSystem.{v'} I k G₂) {a b c a' b' : FreeMonoidalCategory G₀}

/-- Nonzero vectors have a nonzero union. -/
theorem union_ne_zero {s : BinarySentence G₁ a b} {t : BinarySentence G₁ a' b'} {X : WordColour I a}
    {Y : WordColour I b} {X' : WordColour I a'} {Y' : WordColour I b'} {v : T.space s X Y}
    {w : T.space t X' Y'} (hv : v ≠ 0) (hw : w ≠ 0) : T.union s t X Y X' Y' v w ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_functional_eq_one (K := k) hv
  obtain ⟨ψ, hψ⟩ := exists_functional_eq_one (K := k) hw
  obtain ⟨L, hL⟩ := T.exists_apply_union (s := s) (t := t) (X := X) (Y := Y) (X' := X') (Y' := Y')
    (φ.smulRight ψ)
  intro h
  have := hL v w
  rw [h, map_zero, LinearMap.smulRight_apply, hφ, one_smul, hψ] at this
  exact zero_ne_one this

/-- Nonzero vectors are glued to a nonzero vector. -/
theorem glue_ne_zero {t : BinarySentence G₁ b c} {s : BinarySentence G₁ a b} {X : WordColour I a}
    {y : WordColour I b} {Y : WordColour I c} {v : T.space s X y} {w : T.space t y Y} (hv : v ≠ 0)
    (hw : w ≠ 0) : T.glue t s X y Y v w ≠ 0 := by
  classical
  obtain ⟨φ, hφ⟩ := exists_functional_eq_one (K := k) hv
  obtain ⟨ψ, hψ⟩ := exists_functional_eq_one (K := k) hw
  obtain ⟨L, hL⟩ := T.exists_apply_glue (t := t) (s := s) (X := X) (Y := Y)
    (Function.update (fun _ => 0) y (φ.smulRight ψ))
  intro h
  have := hL y v w
  rw [h, map_zero, Function.update_self, LinearMap.smulRight_apply, hφ, one_smul, hψ] at this
  exact zero_ne_one this

end Nonzero

variable (hW : IsSimpleFamily k fun i => (HasRightDual.rightDual (z i) : C)) (o : I)
  (ι : 𝟙_ C ≅ (HasRightDual.rightDual (z o) : C))
  (Φ : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y ≃ₗ[k]
    (𝟙_ C ⟶ z y ⊗ ((HasRightDual.rightDual (z i) : C) ⊗ (HasRightDual.rightDual (z j) : C))))

/-- The isomorphism that adds a unit leg. -/
def unitLeg (x : I) : (HasRightDual.rightDual (z x) : C) ≅
    (HasRightDual.rightDual (z x) : C) ⊗ (HasRightDual.rightDual (z o) : C) :=
  (ρ_ (HasRightDual.rightDual (z x) : C)).symm ≪≫ MonoidalCategory.whiskerLeftIso _ ι

omit [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The associator is natural in the unit leg. -/
theorem unitLeg_comp {i j x : I} (f : (HasRightDual.rightDual (z x) : C) ⟶
      (HasRightDual.rightDual (z i) : C) ⊗ (HasRightDual.rightDual (z j) : C)) :
    (unitLeg z o ι x).hom ≫ f ▷ (HasRightDual.rightDual (z o) : C) ≫
        (α_ (HasRightDual.rightDual (z i) : C) (HasRightDual.rightDual (z j) : C)
          (HasRightDual.rightDual (z o) : C)).hom =
      f ≫ (HasRightDual.rightDual (z i) : C) ◁ (unitLeg z o ι j).hom := by
  simp only [unitLeg, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeftIso_hom,
    Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, associator_naturality_right]
  simp

/-- The vector of the pants with a unit leg. -/
def unitVec (x : I) : S.space RibbonGen₁.m (x, o) x :=
  (Φ x o x).symm ((bendEquiv k (z x) _).symm (unitLeg z o ι x).hom)

/-- The bent value of the vector of the pants with a unit leg. -/
theorem bendEquiv_unitVec (x : I) :
    bendEquiv k (z x) _ (Φ x o x (unitVec z o ι Φ x)) = (unitLeg z o ι x).hom := by
  rw [unitVec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

include hW

/-- The vector of the pants with a unit leg is not zero. -/
theorem unitVec_ne_zero (x : I) : unitVec z o ι Φ x ≠ 0 := by
  intro h
  have h' := bendEquiv_unitVec z o ι Φ x
  rw [h, map_zero, map_zero] at h'
  have h₀ : 𝟙 (HasRightDual.rightDual (z x) : C) = 0 := by
    rw [← (unitLeg z o ι x).hom_inv_id, ← h', Limits.zero_comp]
  exact one_ne_zero ((hW.bijective_smul x).1 (by simp [h₀] : (1 : k) • 𝟙 _ = (0 : k) • 𝟙 _))

include ι Φ in
/-- Pants with a unit leg and different colours have no vectors. -/
theorem eq_zero_of_unitLeg {j x : I} (h : x ≠ j) (v : S.space RibbonGen₁.m (j, o) x) : v = 0 := by
  refine (Φ j o x).map_eq_zero_iff.1 ((bendEquiv k (z x) _).map_eq_zero_iff.1 ?_)
  rw [← cancel_mono (unitLeg z o ι j).inv, Limits.zero_comp]
  exact hW.eq_zero h _

/-- The vectors of the pants with a unit leg are multiples of one. -/
theorem exists_eq_smul_unitVec {j : I} (v : S.space RibbonGen₁.m (j, o) j) :
    ∃ c : k, v = c • unitVec z o ι Φ j := by
  obtain ⟨c, hc⟩ := hW.exists_eq_smul (bendEquiv k (z j) _ (Φ j o j v) ≫ (unitLeg z o ι j).inv)
  refine ⟨c, (Φ j o j).injective ((bendEquiv k (z j) _).injective ?_)⟩
  rw [map_smul, map_smul, bendEquiv_unitVec, ← cancel_mono (unitLeg z o ι j).inv, hc,
    Linear.smul_comp, Iso.hom_inv_id]

/-- Every vector of two pants with a unit leg, glued along the right leg, is glued from the vector
of the unit leg. -/
theorem exists_eq_rightTree (hS : S.IsSpanned) {i j y : I}
    (t : S.space ((RibbonGen₁.m.comp ((one A).tensor RibbonGen₁.m)).comp a) ((i, j), o) y) :
    ∃ w : S.space RibbonGen₁.m (i, j) y, t = S.rightTree (unitVec z o ι Φ j) w := by
  let F : S.space RibbonGen₁.m (i, j) y →ₗ[k]
      S.space ((RibbonGen₁.m.comp ((one A).tensor RibbonGen₁.m)).comp a) ((i, j), o) y :=
    S.glue (RibbonGen₁.m.comp ((one A).tensor RibbonGen₁.m)) a ((i, j), o) (i, (j, o)) y
      (S.symVec (.assoc A A A) ((i, j), o)) ∘ₗ
      S.glue RibbonGen₁.m ((one A).tensor RibbonGen₁.m) (i, (j, o)) (i, j) y
        (S.union (one A) RibbonGen₁.m i i (j, o) j (S.symVec (.id A) i) (unitVec z o ι Φ j))
  have h : (LinearMap.range F).mkQ = 0 := rightTreeValues_unique hS fun x v w => by
    refine ((Submodule.Quotient.mk_eq_zero _).2 ?_).trans (LinearMap.zero_apply _).symm
    by_cases hx : x = j
    · subst hx
      obtain ⟨c, rfl⟩ := exists_eq_smul_unitVec z hW o ι Φ v
      refine ⟨c • w, ?_⟩
      simp [F]
    · rw [eq_zero_of_unitLeg z hW o ι Φ hx v]
      simp
  obtain ⟨w, hw⟩ : t ∈ LinearMap.range F :=
    (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h t)
  exact ⟨w, hw.symm⟩

variable {γ : I → k}
  {R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((one A).tensor RibbonGen₁.m)).comp a)
    ((i, j), l) y →ₗ[k] (𝟙_ C ⟶ z y ⊗ ((HasRightDual.rightDual (z i) : C) ⊗
      ((HasRightDual.rightDual (z j) : C) ⊗ (HasRightDual.rightDual (z l) : C))))}
  (hR : ∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
    R i j l y (S.rightTree v w) = Φ i x y w ≫ z y ◁ ((HasRightDual.rightDual (z i) : C) ◁
      bendEquiv k (z x) _ (Φ j l x v)))
  (hRα : ∀ (i j l x y : I) (v : S.space RibbonGen₁.m (i, j) x)
      (w : S.space RibbonGen₁.m (x, l) y),
    R i j l y (S.act assocCell ((i, j), l) y (S.leftTree v w)) =
      (γ l / γ i) • (Φ x l y w ≫ z y ◁ (bendEquiv k (z x) _ (Φ i j x v) ▷
        (HasRightDual.rightDual (z l) : C) ≫ (α_ _ _ _).hom)))

include hR hRα in
/-- **The associator on pants followed by pants with a unit leg.** -/
theorem act_leftTree_unitVec (hS : S.IsSpanned) {i j x : I} (u : S.space RibbonGen₁.m (i, j) x) :
    S.act assocCell ((i, j), o) x (S.leftTree u (unitVec z o ι Φ x)) =
      S.rightTree (unitVec z o ι Φ j) ((γ o / γ i) • u) := by
  obtain ⟨w, hw⟩ := exists_eq_rightTree z hW o ι Φ hS
    (S.act assocCell ((i, j), o) x (S.leftTree u (unitVec z o ι Φ x)))
  rw [hw]
  refine congrArg (S.rightTree (unitVec z o ι Φ j)) ((Φ i j x).injective
    ((bendEquiv k (z x) _).injective ?_))
  have h := congrArg (bendEquiv k (z x) _) ((hRα i j o x x u (unitVec z o ι Φ x)).symm.trans
    ((congrArg (R i j o x) hw).trans (hR i j o j x _ w)))
  rw [map_smul, bendEquiv_comp_whiskerLeft, bendEquiv_comp_whiskerLeft, bendEquiv_unitVec,
    bendEquiv_unitVec, unitLeg_comp, ← Linear.smul_comp] at h
  rw [map_smul, map_smul, ← cancel_mono ((HasRightDual.rightDual (z i) : C) ◁
    (unitLeg z o ι j).hom), h]

include ι hR hRα in
/-- **The scalars of the associator are multiplicative.** -/
theorem mul_eq_mul_of_ne_zero (hS : S.IsSpanned) (hS' : S.IsCoherent)
    (hS₀ : ∀ {b c : FreeMonoidalCategory PUnit.{u + 1}}
      (x : Bicategory.BinaryWord₁.Symbol PUnit.{u + 1} b c) (X : WordColour I b), S.symVec x X ≠ 0)
    (hpent : ∀ X Y v, S.act pentagonLeft X Y v = S.act pentagonRight X Y v) (hγ : ∀ i, γ i ≠ 0)
    {i j x : I} {u : S.space RibbonGen₁.m (i, j) x} (hu : u ≠ 0) : γ i * γ j = γ o * γ x := by
  have h₀ : ∀ {i j x : I} (u : S.space RibbonGen₁.m (i, j) x),
      S.act assocCell ((i, j), o) x (S.leftTree u (unitVec z o ι Φ x)) =
        S.rightTree (unitVec z o ι Φ j) ((γ o / γ i) • u) :=
    fun u => act_leftTree_unitVec z hW o ι Φ hR hRα hS u
  have h : ∀ {i j x : I} (u : S.space RibbonGen₁.m (i, j) x) (c : k),
      S.act assocCell ((i, j), o) x (S.leftTree u (c • unitVec z o ι Φ x)) =
        S.rightTree (unitVec z o ι Φ j) ((c * (γ o / γ i)) • u) := fun {i j x} u c => by
    simpa only [leftTree, rightTree, map_smul, smul_smul] using congrArg (c • ·) (h₀ u)
  have h₁ := hS'.act_pentagonRight (h₀ (unitVec z o ι Φ x)) (h u _)
  have h₂ := hS'.act_pentagonLeft (h₀ u) (h₀ _) (h₀ (unitVec z o ι Φ j))
  have h₃ := (h₁.symm.trans (hpent _ _ _).symm).trans h₂
  have hne : S.combTree (unitVec z o ι Φ o) (unitVec z o ι Φ j) u ≠ 0 :=
    S.glue_ne_zero (hS₀ _ _) (S.glue_ne_zero (hS₀ _ _) (S.glue_ne_zero
      (S.union_ne_zero (hS₀ _ _) (S.union_ne_zero (hS₀ _ _) (unitVec_ne_zero z hW o ι Φ o)))
      (S.glue_ne_zero (S.union_ne_zero (hS₀ _ _) (unitVec_ne_zero z hW o ι Φ j)) hu)))
  simp only [combTree, map_smul, LinearMap.smul_apply, smul_smul] at h₃
  have h₄ := smul_left_injective k hne h₃
  have hi := hγ i
  have hj := hγ j
  have hx := hγ x
  have ho := hγ o
  field_simp at h₄
  exact h₄

end PieceSystem

end ShortProofs.TuraevViroExtended.Pieces

end
