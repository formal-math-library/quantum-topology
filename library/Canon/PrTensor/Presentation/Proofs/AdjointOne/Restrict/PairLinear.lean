/-
Linearity over a composite of central algebras from linearity over its two factors.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositionLinear

/-!
# Linearity over pairs and over composites

A functor between categories acted on by pairs is linear over pairs as soon as it is linear over
each factor and the comparisons commute with exchanging the two factors. Over a composite of
central algebras, linearity over pairs is linearity over the composite as soon as the comparisons
commute with the middle isomorphism.

* `BraidedDualizability.AdjointOne.exists_rightLinear_pairs`: from the factors to the pairs.
* `BraidedDualizability.AdjointOne.exists_rightLinear_composite`: from the pairs to the composite.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

section Comparison

variable {X : Type*} [Category X] [MonoidalCategory X] {Z : Type*} [Category Z] {Z' : Type*}
  [Category Z'] [MonoidalRightAction X Z] [MonoidalRightAction X Z'] {H : Z ⥤ Z'}

/-- The comparison at a tensor product is natural when those at the factors are. -/
theorem rightTensorComparison_naturality {x y : X} {J : ∀ z, H.obj z ⊙ᵣ x ⟶ H.obj (z ⊙ᵣ x)}
    {J' : ∀ z, H.obj z ⊙ᵣ y ⟶ H.obj (z ⊙ᵣ y)}
    (hJ : ∀ {z z' : Z} (g : z ⟶ z'), H.map g ⊵ᵣ x ≫ J z' = J z ≫ H.map (g ⊵ᵣ x))
    (hJ' : ∀ {z z' : Z} (g : z ⟶ z'), H.map g ⊵ᵣ y ≫ J' z' = J' z ≫ H.map (g ⊵ᵣ y))
    {z z' : Z} (g : z ⟶ z') :
    H.map g ⊵ᵣ (x ⊗ y) ≫ rightTensorComparison J J' z' =
      rightTensorComparison J J' z ≫ H.map (g ⊵ᵣ (x ⊗ y)) := by
  simp only [rightTensorComparison, MonoidalRightAction.actionHomLeft_tensor, Category.assoc,
    Iso.inv_hom_id_assoc, H.map_comp, Iso.map_inv_hom_id_assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hJ,
    MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hJ']

omit [MonoidalRightAction X Z'] in
/-- Acting by the inverse right unitor. -/
theorem actionHomRight_rightUnitor_inv (w : Z) (x : X) :
    w ⊴ᵣ (ρ_ x).inv = (ρᵣ (w ⊙ᵣ x)).inv ≫ (αᵣ w x (𝟙_ X)).inv := by
  rw [← cancel_mono (w ⊴ᵣ (ρ_ x).hom), ← MonoidalRightAction.actionHomRight_comp,
    Iso.inv_hom_id, MonoidalRightAction.actionHom_rightUnitor]
  simp

omit [MonoidalRightAction X Z'] in
/-- Acting by the inverse left unitor. -/
theorem actionHomRight_leftUnitor_inv (w : Z) (x : X) :
    w ⊴ᵣ (λ_ x).inv = (ρᵣ w).inv ⊵ᵣ x ≫ (αᵣ w (𝟙_ X) x).inv := by
  rw [← cancel_mono (w ⊴ᵣ (λ_ x).hom), ← MonoidalRightAction.actionHomRight_comp,
    Iso.inv_hom_id, MonoidalRightAction.actionHom_leftUnitor]
  simp [← MonoidalRightAction.comp_actionHomLeft]

end Comparison

section Pairs

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {Z : Type*} [Category Z] {Z' : Type*} [Category Z']
  [MonoidalRightAction (C × D) Z] [MonoidalRightAction (C × D) Z'] {H : Z ⥤ Z'}

/-- A pair is the product of a pair with unit second component and one with unit first
component. -/
def pairSplit (p : C × D) : p ≅ (p.1, 𝟙_ D) ⊗ (𝟙_ C, p.2) :=
  (ρ_ p.1).symm.prod (λ_ p.2).symm

/-- The exchange of a pair with unit second component and one with unit first component. -/
def pairSwap (c : C) (d : D) :
    ((𝟙_ C, d) : C × D) ⊗ (c, 𝟙_ D) ≅ ((c, 𝟙_ D) : C × D) ⊗ (𝟙_ C, d) :=
  (λ_ c ≪≫ (ρ_ c).symm).prod (ρ_ d ≪≫ (λ_ d).symm)

/-- Comparisons at the pairs with a unit component, natural, compatible with tensor products and
with the exchange, give a linear structure over pairs. -/
theorem exists_rightLinear_pairs
    (J₁ : ∀ (c : C) (z : Z),
      H.obj z ⊙ᵣ ((c, 𝟙_ D) : C × D) ≅ H.obj (z ⊙ᵣ ((c, 𝟙_ D) : C × D)))
    (J₂ : ∀ (d : D) (z : Z),
      H.obj z ⊙ᵣ ((𝟙_ C, d) : C × D) ≅ H.obj (z ⊙ᵣ ((𝟙_ C, d) : C × D)))
    (n₁ : ∀ (c : C) {z z' : Z} (g : z ⟶ z'),
      H.map g ⊵ᵣ ((c, 𝟙_ D) : C × D) ≫ (J₁ c z').hom =
        (J₁ c z).hom ≫ H.map (g ⊵ᵣ ((c, 𝟙_ D) : C × D)))
    (n₂ : ∀ (d : D) {z z' : Z} (g : z ⟶ z'),
      H.map g ⊵ᵣ ((𝟙_ C, d) : C × D) ≫ (J₂ d z').hom =
        (J₂ d z).hom ≫ H.map (g ⊵ᵣ ((𝟙_ C, d) : C × D)))
    (m₁ : ∀ {c c' : C} (f : c ⟶ c'), IsRightCompatible (fun z ↦ (J₁ c z).hom)
      (fun z ↦ (J₁ c' z).hom) ((f ×ₘ 𝟙 (𝟙_ D)) : (c, 𝟙_ D) ⟶ (c', 𝟙_ D)))
    (m₂ : ∀ {d d' : D} (g : d ⟶ d'), IsRightCompatible (fun z ↦ (J₂ d z).hom)
      (fun z ↦ (J₂ d' z).hom) ((𝟙 (𝟙_ C) ×ₘ g) : (𝟙_ C, d) ⟶ (𝟙_ C, d')))
    (t₁ : ∀ c c', IsRightCompatible (fun z ↦ (J₁ (c ⊗ c') z).hom)
      (rightTensorComparison (fun z ↦ (J₁ c z).hom) (fun z ↦ (J₁ c' z).hom))
      ((𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D)).inv) :
        ((c ⊗ c', 𝟙_ D) : C × D) ⟶ (c, 𝟙_ D) ⊗ (c', 𝟙_ D)))
    (t₂ : ∀ d d', IsRightCompatible (fun z ↦ (J₂ (d ⊗ d') z).hom)
      (rightTensorComparison (fun z ↦ (J₂ d z).hom) (fun z ↦ (J₂ d' z).hom))
      (((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (d ⊗ d')) :
        ((𝟙_ C, d ⊗ d') : C × D) ⟶ (𝟙_ C, d) ⊗ (𝟙_ C, d')))
    (u₁ : ∀ z, (J₁ (𝟙_ C) z).hom = (ρᵣ (H.obj z)).hom ≫ H.map (ρᵣ z).inv)
    (u₂ : ∀ z, (J₂ (𝟙_ D) z).hom = (ρᵣ (H.obj z)).hom ≫ H.map (ρᵣ z).inv)
    (hswap : ∀ c d, IsRightCompatible
      (rightTensorComparison (fun z ↦ (J₂ d z).hom) (fun z ↦ (J₁ c z).hom))
      (rightTensorComparison (fun z ↦ (J₁ c z).hom) (fun z ↦ (J₂ d z).hom))
      (pairSwap c d).hom) :
    ∃ μ : H.RightLinear (C × D),
      (∀ c z, letI := μ
        Functor.LaxRightLinear.μᵣ H z ((c, 𝟙_ D) : C × D) = (J₁ c z).hom) ∧
      ∀ d z, letI := μ
        Functor.LaxRightLinear.μᵣ H z ((𝟙_ C, d) : C × D) = (J₂ d z).hom := by
  let φ : ∀ (z : Z) (p : C × D), H.obj z ⊙ᵣ p ⟶ H.obj (z ⊙ᵣ p) := fun z p ↦
    H.obj z ⊴ᵣ (pairSplit p).hom ≫ (αᵣ (H.obj z) _ _).hom ≫
      (J₁ p.1 z).hom ⊵ᵣ ((𝟙_ C, p.2) : C × D) ≫ (J₂ p.2 _).hom ≫
        H.map ((αᵣ z _ _).inv ≫ z ⊴ᵣ (pairSplit p).inv)
  have : ∀ z p, IsIso (φ z p) := fun z p ↦ by
    dsimp only [φ]
    infer_instance
  let K : ∀ (z : Z) (p : C × D), H.obj z ⊙ᵣ p ≅ H.obj (z ⊙ᵣ p) := fun z p ↦ asIso (φ z p)
  have hK : ∀ p, IsRightCompatible (fun z ↦ (K z p).hom)
      (rightTensorComparison (fun z ↦ (J₁ p.1 z).hom) (fun z ↦ (J₂ p.2 z).hom))
      (pairSplit p).hom := fun p z ↦ by
    simp only [K, φ, asIso_hom, rightTensorComparison, Category.assoc, ← H.map_comp,
      ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalRightAction.actionHomRight_id, Category.comp_id]
  have hnat : ∀ {p q : C × D} (f : p ⟶ q),
      IsRightCompatible (fun z ↦ (K z p).hom) (fun z ↦ (K z q).hom) f := by
    intro p q f
    have e : f = (pairSplit p).hom ≫
        ((f.1 ×ₘ 𝟙 (𝟙_ D)) ▷ (𝟙_ C, p.2) ≫ (q.1, 𝟙_ D) ◁ (𝟙 (𝟙_ C) ×ₘ f.2)) ≫
          (pairSplit q).inv := by
      ext <;> simp [pairSplit, Iso.prod]
    rw [e]
    exact (hK p).comp ((((m₁ f.1).whiskerRight (n₂ p.2)).comp (m₂ f.2).whiskerLeft).comp
      (hK q).inv)
  have htensor : ∀ p q, IsRightCompatible (fun z ↦ (K z (p ⊗ q)).hom)
      (rightTensorComparison (fun z ↦ (K z p).hom) (fun z ↦ (K z q).hom)) (𝟙 (p ⊗ q)) := by
    rintro ⟨c, d⟩ ⟨c', d'⟩
    let P : C × D := (c, 𝟙_ D)
    let P' : C × D := (c', 𝟙_ D)
    let Q : C × D := (𝟙_ C, d)
    let Q' : C × D := (𝟙_ C, d')
    let a : ((c ⊗ c', 𝟙_ D) : C × D) ⟶ P ⊗ P' := 𝟙 _ ×ₘ (λ_ (𝟙_ D)).inv
    let b : ((𝟙_ C, d ⊗ d') : C × D) ⟶ Q ⊗ Q' := (λ_ (𝟙_ C)).inv ×ₘ 𝟙 _
    have e : 𝟙 ((c, d) ⊗ (c', d')) =
        (pairSplit ((c ⊗ c', d ⊗ d') : C × D)).hom ≫
          (a ▷ _ ≫ (P ⊗ P') ◁ b) ≫
          ((α_ P P' (Q ⊗ Q')).hom ≫
            P ◁ ((α_ P' Q Q').inv ≫ (pairSwap c' d).inv ▷ Q' ≫ (α_ Q P' Q').hom) ≫
            (α_ P Q (P' ⊗ Q')).inv) ≫
          ((pairSplit ((c, d) : C × D)).inv ▷ (P' ⊗ Q') ≫
            ((c, d) : C × D) ◁ (pairSplit ((c', d') : C × D)).inv) := by
      ext
      · dsimp [pairSplit, pairSwap, Iso.prod, a, b, P, P', Q, Q']
        monoidal
      · dsimp [pairSplit, pairSwap, Iso.prod, a, b, P, P', Q, Q']
        monoidal
    rw [e]
    refine (hK _).comp (((((t₁ c c').whiskerRight (n₂ _)).comp (t₂ d d').whiskerLeft)).comp ?_)
    refine ((IsRightCompatible.associator fun g ↦
        rightTensorComparison_naturality (n₂ d) (n₂ d') g).comp
      ((IsRightCompatible.whiskerLeft ((IsRightCompatible.inv
          (IsRightCompatible.associator fun g ↦ n₂ d' g)).comp
        ((IsRightCompatible.whiskerRight (n₂ d') (hswap c' d).inv).comp
          (IsRightCompatible.associator fun g ↦ n₂ d' g)))).comp
        (IsRightCompatible.inv (IsRightCompatible.associator fun g ↦
          rightTensorComparison_naturality (n₁ c') (n₂ d') g)))).comp ?_
    exact (IsRightCompatible.whiskerRight
      (fun g ↦ rightTensorComparison_naturality (n₁ c') (n₂ d') g)
      (hK (c, d)).inv).comp (hK (c', d')).inv.whiskerLeft
  have hfst : ∀ c z, (K z ((c, 𝟙_ D) : C × D)).hom = (J₁ c z).hom := by
    intro c z
    have e : (pairSplit ((c, 𝟙_ D) : C × D)).hom = (ρ_ ((c, 𝟙_ D) : C × D)).inv := by
      ext <;> simp [pairSplit, Iso.prod, MonoidalCategory.unitors_inv_equal]
    have h := hK ((c, 𝟙_ D) : C × D) z
    simp only [e, rightTensorComparison] at h
    rw [← cancel_mono (H.map (z ⊴ᵣ (ρ_ ((c, 𝟙_ D) : C × D)).inv)), ← h, u₂]
    simp only [actionHomRight_rightUnitor_inv, H.map_comp, Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    erw [MonoidalRightAction.actionUnitIso_hom_naturality_assoc]
    erw [← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rfl
  have hsnd : ∀ d z, (K z ((𝟙_ C, d) : C × D)).hom = (J₂ d z).hom := by
    intro d z
    have e : (pairSplit ((𝟙_ C, d) : C × D)).hom = (λ_ ((𝟙_ C, d) : C × D)).inv := by
      ext <;> simp [pairSplit, Iso.prod, MonoidalCategory.unitors_inv_equal]
    have h := hK ((𝟙_ C, d) : C × D) z
    simp only [e, rightTensorComparison] at h
    rw [← cancel_mono (H.map (z ⊴ᵣ (λ_ ((𝟙_ C, d) : C × D)).inv)), ← h, u₁]
    simp only [actionHomRight_leftUnitor_inv, H.map_comp, MonoidalRightAction.comp_actionHomLeft,
      Category.assoc]
    erw [Iso.inv_hom_id_assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc,
      reassoc_of% (n₂ d (ρᵣ z).inv)]
    rfl
  have hunit : ∀ z, (K z (𝟙_ (C × D))).hom = (ρᵣ (H.obj z)).hom ≫ H.map (ρᵣ z).inv :=
    fun z ↦ (hfst (𝟙_ C) z).trans (u₁ z)
  refine ⟨rightLinearOfIso K (fun z _ _ f ↦ hnat f z) (fun {z z'} g p ↦ ?_) (fun z p q ↦ ?_)
    (fun z ↦ ?_), hfst, hsnd⟩
  · rw [← cancel_mono (H.map (z' ⊴ᵣ (pairSplit p).hom))]
    rw [Category.assoc, ← hK p z', ← MonoidalRightAction.action_exchange_assoc,
      rightTensorComparison_naturality (n₁ p.1) (n₂ p.2), reassoc_of% (hK p z),
      ← H.map_comp, MonoidalRightAction.action_exchange, Category.assoc, ← H.map_comp]
  · have h := htensor p q z
    simp only [rightTensorComparison, MonoidalRightAction.actionHomRight_id, Category.id_comp,
      H.map_id, Category.comp_id] at h
    rw [← h]
    simp [← Functor.map_comp]
  · rw [hunit]
    simp [← Functor.map_comp]

end Pairs

section Composite

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}
  (γ : CentralAlgebraComposition C D T)
  {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]
  {Z' : Type u} [Category.{v} Z'] [Preadditive Z'] [Linear k Z'] [IsLocallyPresentable.{v} Z']
  [MonoidalRightAction T.carrier Z] [MonoidalRightAction T.carrier Z'] {H : Z ⥤ Z'}

/-- A functor linear over the pairs, whose comparisons commute with the middle isomorphism, is
linear over the composite, with the same comparisons on pairs. -/
theorem exists_rightLinear_composite (hH : IsCocontinuousLinear k H)
    (hZ : ∀ z : Z, IsCocontinuousLinear k (MonoidalRightAction.actionLeft T.carrier z))
    (hZ' : ∀ z : Z', IsCocontinuousLinear k (MonoidalRightAction.actionLeft T.carrier z))
    (r : letI := restrictRightAction γ.proj Z
      letI := restrictRightAction γ.proj Z'
      H.RightLinear (C.carrier × D.carrier))
    (hmid : letI := restrictRightAction γ.proj Z
      letI := restrictRightAction γ.proj Z'
      letI := r
      ∀ b, IsRightCompatible (X := T.carrier)
        (fun z ↦ Functor.LaxRightLinear.μᵣ H z (C.rightFunctor.obj b, 𝟙_ D.carrier))
        (fun z ↦ Functor.LaxRightLinear.μᵣ H z (𝟙_ C.carrier, D.leftFunctor.obj b))
        (γ.middle.hom.app b)) :
    ∃ μ : H.RightLinear T.carrier, ∀ p z,
      letI := μ
      Functor.LaxRightLinear.μᵣ H z (γ.proj.obj p) =
        letI := restrictRightAction γ.proj Z
        letI := restrictRightAction γ.proj Z'
        letI := r
        Functor.LaxRightLinear.μᵣ H z p := by
  let _ := restrictRightAction γ.proj Z
  let _ := restrictRightAction γ.proj Z'
  let _ := r
  let J : ∀ p : C.carrier × D.carrier,
      H ⋙ MonoidalRightAction.actionRight Z' (γ.proj.obj p) ≅
        MonoidalRightAction.actionRight Z (γ.proj.obj p) ⋙ H := fun p ↦
    NatIso.ofComponents (fun z ↦ Functor.RightLinear.μᵣIso H z p)
      fun g ↦ Functor.LaxRightLinear.μᵣ_naturality_left H g p
  refine γ.exists_rightLinear hH hZ hZ' J
    (fun {p p'} f z ↦ Functor.LaxRightLinear.μᵣ_naturality_right H z f) (fun p p' z ↦ ?_)
    (fun z ↦ ?_) hmid
  · change MonoidalRightAction.actionHomRight (C := T.carrier) (H.obj z) (δ γ.proj p p') ≫
        rightTensorComparison (fun z ↦ (J p).hom.app z) (fun z ↦ (J p').hom.app z) z =
      Functor.LaxRightLinear.μᵣ H z (p ⊗ p') ≫
        H.map (MonoidalRightAction.actionHomRight (C := T.carrier) z (δ γ.proj p p'))
    have h : Functor.LaxRightLinear.μᵣ H z (p ⊗ p') ≫
        H.map (MonoidalRightAction.actionHomRight (C := T.carrier) z (δ γ.proj p p') ≫
          (αᵣ z (γ.proj.obj p) (γ.proj.obj p')).hom) =
      (MonoidalRightAction.actionHomRight (C := T.carrier) (H.obj z) (δ γ.proj p p') ≫
          (αᵣ (H.obj z) (γ.proj.obj p) (γ.proj.obj p')).hom) ≫
        Functor.LaxRightLinear.μᵣ H z p ⊵ᵣ γ.proj.obj p' ≫
          Functor.LaxRightLinear.μᵣ H (z ⊙ᵣ γ.proj.obj p) p' :=
      Functor.LaxRightLinear.μᵣ_associativity H z p p'
    rw [H.map_comp, Category.assoc] at h
    rw [← Category.assoc, ← Category.assoc] at h
    rw [← cancel_mono (H.map (αᵣ z (γ.proj.obj p) (γ.proj.obj p')).hom)]
    refine Eq.trans ?_ h.symm
    simp only [rightTensorComparison, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (Iso.map_inv_hom_id
      (MonoidalRightAction.actionAssocIso (C := T.carrier) z _ _) H)).trans (Category.comp_id _)
  · change MonoidalRightAction.actionHomRight (C := T.carrier) (H.obj z) (η γ.proj) ≫
        (ρᵣ (H.obj z)).hom ≫ H.map (ρᵣ z).inv =
      Functor.LaxRightLinear.μᵣ H z (𝟙_ (C.carrier × D.carrier)) ≫
        H.map (MonoidalRightAction.actionHomRight (C := T.carrier) z (η γ.proj))
    have h : MonoidalRightAction.actionHomRight (C := T.carrier) (H.obj z) (η γ.proj) ≫
          (ρᵣ (H.obj z)).hom =
        Functor.LaxRightLinear.μᵣ H z (𝟙_ (C.carrier × D.carrier)) ≫
          H.map (MonoidalRightAction.actionHomRight (C := T.carrier) z (η γ.proj) ≫ (ρᵣ z).hom) :=
      Functor.LaxRightLinear.μᵣ_unitality (C := C.carrier × D.carrier) H z
    rw [← Category.assoc, h, Category.assoc, ← H.map_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end Composite

end BraidedDualizability.AdjointOne
