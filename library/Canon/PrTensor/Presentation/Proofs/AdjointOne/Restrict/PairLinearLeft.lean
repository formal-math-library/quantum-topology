/-
Linearity over a composite of central algebras from left linearity over its two factors.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.PairLinear

/-!
# Left linearity over pairs and over composites

The same as for right actions: a functor between categories acted on from the left by pairs is
linear over pairs when it is linear over each factor compatibly with their exchange, and linearity
over pairs compatible with the middle isomorphism is linearity over a composite of central
algebras.

* `BraidedDualizability.AdjointOne.exists_leftLinear_pairs`: from the factors to the pairs.
* `BraidedDualizability.AdjointOne.exists_leftLinear_composite`: from the pairs to the composite.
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
  [Category Z'] [MonoidalLeftAction X Z] [MonoidalLeftAction X Z'] {H : Z ⥤ Z'}

/-- The comparison at a tensor product is natural when those at the factors are. -/
theorem leftTensorComparison_naturality {x y : X} {J : ∀ z, x ⊙ₗ H.obj z ⟶ H.obj (x ⊙ₗ z)}
    {J' : ∀ z, y ⊙ₗ H.obj z ⟶ H.obj (y ⊙ₗ z)}
    (hJ : ∀ {z z' : Z} (g : z ⟶ z'), x ⊴ₗ H.map g ≫ J z' = J z ≫ H.map (x ⊴ₗ g))
    (hJ' : ∀ {z z' : Z} (g : z ⟶ z'), y ⊴ₗ H.map g ≫ J' z' = J' z ≫ H.map (y ⊴ₗ g))
    {z z' : Z} (g : z ⟶ z') :
    (x ⊗ y) ⊴ₗ H.map g ≫ leftTensorComparison J J' z' =
      leftTensorComparison J J' z ≫ H.map ((x ⊗ y) ⊴ₗ g) := by
  simp only [leftTensorComparison, MonoidalLeftAction.tensor_actionHomRight, Category.assoc,
    Iso.inv_hom_id_assoc, H.map_comp, Iso.map_inv_hom_id_assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc x, hJ',
    MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% hJ]

omit [MonoidalLeftAction X Z'] in
/-- Acting by the inverse right unitor. -/
theorem actionHomLeft_rightUnitor_inv (x : X) (w : Z) :
    (ρ_ x).inv ⊵ₗ w = x ⊴ₗ (λₗ w).inv ≫ (αₗ x (𝟙_ X) w).inv := by
  rw [← cancel_mono ((ρ_ x).hom ⊵ₗ w), ← MonoidalLeftAction.comp_actionHomLeft,
    Iso.inv_hom_id, MonoidalLeftAction.rightUnitor_actionHom]
  simp [← MonoidalLeftAction.actionHomRight_comp]

omit [MonoidalLeftAction X Z'] in
/-- Acting by the inverse left unitor. -/
theorem actionHomLeft_leftUnitor_inv (x : X) (w : Z) :
    (λ_ x).inv ⊵ₗ w = (λₗ (x ⊙ₗ w)).inv ≫ (αₗ (𝟙_ X) x w).inv := by
  rw [← cancel_mono ((λ_ x).hom ⊵ₗ w), ← MonoidalLeftAction.comp_actionHomLeft,
    Iso.inv_hom_id, MonoidalLeftAction.leftUnitor_actionHom]
  simp

end Comparison

section Pairs

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {Z : Type*} [Category Z] {Z' : Type*} [Category Z']
  [MonoidalLeftAction (C × D) Z] [MonoidalLeftAction (C × D) Z'] {H : Z ⥤ Z'}

/-- Comparisons at the pairs with a unit component, natural, compatible with tensor products and
with the exchange, give a left linear structure over pairs. -/
theorem exists_leftLinear_pairs
    (J₁ : ∀ (c : C) (z : Z),
      ((c, 𝟙_ D) : C × D) ⊙ₗ H.obj z ≅ H.obj (((c, 𝟙_ D) : C × D) ⊙ₗ z))
    (J₂ : ∀ (d : D) (z : Z),
      ((𝟙_ C, d) : C × D) ⊙ₗ H.obj z ≅ H.obj (((𝟙_ C, d) : C × D) ⊙ₗ z))
    (n₁ : ∀ (c : C) {z z' : Z} (g : z ⟶ z'),
      ((c, 𝟙_ D) : C × D) ⊴ₗ H.map g ≫ (J₁ c z').hom =
        (J₁ c z).hom ≫ H.map (((c, 𝟙_ D) : C × D) ⊴ₗ g))
    (n₂ : ∀ (d : D) {z z' : Z} (g : z ⟶ z'),
      ((𝟙_ C, d) : C × D) ⊴ₗ H.map g ≫ (J₂ d z').hom =
        (J₂ d z).hom ≫ H.map (((𝟙_ C, d) : C × D) ⊴ₗ g))
    (m₁ : ∀ {c c' : C} (f : c ⟶ c'), IsLeftCompatible (fun z ↦ (J₁ c z).hom)
      (fun z ↦ (J₁ c' z).hom) ((f ×ₘ 𝟙 (𝟙_ D)) : (c, 𝟙_ D) ⟶ (c', 𝟙_ D)))
    (m₂ : ∀ {d d' : D} (g : d ⟶ d'), IsLeftCompatible (fun z ↦ (J₂ d z).hom)
      (fun z ↦ (J₂ d' z).hom) ((𝟙 (𝟙_ C) ×ₘ g) : (𝟙_ C, d) ⟶ (𝟙_ C, d')))
    (t₁ : ∀ c c', IsLeftCompatible (fun z ↦ (J₁ (c ⊗ c') z).hom)
      (leftTensorComparison (fun z ↦ (J₁ c z).hom) (fun z ↦ (J₁ c' z).hom))
      ((𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ D)).inv) :
        ((c ⊗ c', 𝟙_ D) : C × D) ⟶ (c, 𝟙_ D) ⊗ (c', 𝟙_ D)))
    (t₂ : ∀ d d', IsLeftCompatible (fun z ↦ (J₂ (d ⊗ d') z).hom)
      (leftTensorComparison (fun z ↦ (J₂ d z).hom) (fun z ↦ (J₂ d' z).hom))
      (((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (d ⊗ d')) :
        ((𝟙_ C, d ⊗ d') : C × D) ⟶ (𝟙_ C, d) ⊗ (𝟙_ C, d')))
    (u₁ : ∀ z, (J₁ (𝟙_ C) z).hom = (λₗ (H.obj z)).hom ≫ H.map (λₗ z).inv)
    (u₂ : ∀ z, (J₂ (𝟙_ D) z).hom = (λₗ (H.obj z)).hom ≫ H.map (λₗ z).inv)
    (hswap : ∀ c d, IsLeftCompatible
      (leftTensorComparison (fun z ↦ (J₂ d z).hom) (fun z ↦ (J₁ c z).hom))
      (leftTensorComparison (fun z ↦ (J₁ c z).hom) (fun z ↦ (J₂ d z).hom))
      (pairSwap c d).hom) :
    ∃ μ : H.LeftLinear (C × D),
      (∀ c z, letI := μ
        Functor.LaxLeftLinear.μₗ H ((c, 𝟙_ D) : C × D) z = (J₁ c z).hom) ∧
      ∀ d z, letI := μ
        Functor.LaxLeftLinear.μₗ H ((𝟙_ C, d) : C × D) z = (J₂ d z).hom := by
  let φ : ∀ (p : C × D) (z : Z), p ⊙ₗ H.obj z ⟶ H.obj (p ⊙ₗ z) := fun p z ↦
    (pairSplit p).hom ⊵ₗ H.obj z ≫ (αₗ _ _ (H.obj z)).hom ≫
      ((p.1, 𝟙_ D) : C × D) ⊴ₗ (J₂ p.2 z).hom ≫ (J₁ p.1 _).hom ≫
        H.map ((αₗ _ _ z).inv ≫ (pairSplit p).inv ⊵ₗ z)
  have : ∀ p z, IsIso (φ p z) := fun p z ↦ by
    dsimp only [φ]
    infer_instance
  let K : ∀ (p : C × D) (z : Z), p ⊙ₗ H.obj z ≅ H.obj (p ⊙ₗ z) := fun p z ↦ asIso (φ p z)
  have hK : ∀ p, IsLeftCompatible (fun z ↦ (K p z).hom)
      (leftTensorComparison (fun z ↦ (J₁ p.1 z).hom) (fun z ↦ (J₂ p.2 z).hom))
      (pairSplit p).hom := fun p z ↦ by
    simp only [K, φ, asIso_hom, leftTensorComparison, Category.assoc, ← H.map_comp,
      ← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
  have hnat : ∀ {p q : C × D} (f : p ⟶ q),
      IsLeftCompatible (fun z ↦ (K p z).hom) (fun z ↦ (K q z).hom) f := by
    intro p q f
    have e : f = (pairSplit p).hom ≫
        ((f.1 ×ₘ 𝟙 (𝟙_ D)) ▷ (𝟙_ C, p.2) ≫ (q.1, 𝟙_ D) ◁ (𝟙 (𝟙_ C) ×ₘ f.2)) ≫
          (pairSplit q).inv := by
      ext <;> simp [pairSplit, Iso.prod]
    rw [e]
    exact (hK p).comp (((m₁ f.1).whiskerRight.comp ((m₂ f.2).whiskerLeft (n₁ q.1))).comp
      (hK q).inv)
  have htensor : ∀ p q, IsLeftCompatible (fun z ↦ (K (p ⊗ q) z).hom)
      (leftTensorComparison (fun z ↦ (K p z).hom) (fun z ↦ (K q z).hom)) (𝟙 (p ⊗ q)) := by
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
    have nP : ∀ {z z' : Z} (g : z ⟶ z'), (P ⊗ P') ⊴ₗ H.map g ≫
        leftTensorComparison (fun z ↦ (J₁ c z).hom) (fun z ↦ (J₁ c' z).hom) z' =
          leftTensorComparison (fun z ↦ (J₁ c z).hom) (fun z ↦ (J₁ c' z).hom) z ≫
            H.map ((P ⊗ P') ⊴ₗ g) :=
      fun g ↦ leftTensorComparison_naturality (n₁ c) (n₁ c') g
    refine (hK _).comp ((((t₁ c c').whiskerRight).comp ((t₂ d d').whiskerLeft nP)).comp ?_)
    refine ((IsLeftCompatible.associator fun g ↦ n₁ c g).comp
      ((IsLeftCompatible.whiskerLeft (fun g ↦ n₁ c g) ((IsLeftCompatible.inv
          (IsLeftCompatible.associator fun g ↦ n₁ c' g)).comp
        ((hswap c' d).inv.whiskerRight.comp
          (IsLeftCompatible.associator fun g ↦ n₂ d g)))).comp
        (IsLeftCompatible.inv (IsLeftCompatible.associator fun g ↦ n₁ c g)))).comp ?_
    refine (hK (c, d)).inv.whiskerRight.comp ((hK (c', d')).inv.whiskerLeft fun g ↦ ?_)
    have h := leftTensorComparison_naturality (n₁ c) (n₂ d) g
    rw [← cancel_mono (H.map ((pairSplit ((c, d) : C × D)).hom ⊵ₗ _)), Category.assoc,
      ← hK _ _, MonoidalLeftAction.action_exchange_assoc, h, reassoc_of% (hK ((c, d) : C × D) _),
      ← H.map_comp, ← MonoidalLeftAction.action_exchange, Category.assoc, ← H.map_comp]
  have hfst : ∀ c z, (K ((c, 𝟙_ D) : C × D) z).hom = (J₁ c z).hom := by
    intro c z
    have e : (pairSplit ((c, 𝟙_ D) : C × D)).hom = (ρ_ ((c, 𝟙_ D) : C × D)).inv := by
      ext <;> simp [pairSplit, Iso.prod, MonoidalCategory.unitors_inv_equal]
    have h := hK ((c, 𝟙_ D) : C × D) z
    simp only [e, leftTensorComparison] at h
    rw [← cancel_mono (H.map ((ρ_ ((c, 𝟙_ D) : C × D)).inv ⊵ₗ z)), ← h, u₂]
    simp only [actionHomLeft_rightUnitor_inv, H.map_comp, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    erw [Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom_assoc,
      reassoc_of% (n₁ c (λₗ z).inv)]
    rfl
  have hsnd : ∀ d z, (K ((𝟙_ C, d) : C × D) z).hom = (J₂ d z).hom := by
    intro d z
    have e : (pairSplit ((𝟙_ C, d) : C × D)).hom = (λ_ ((𝟙_ C, d) : C × D)).inv := by
      ext <;> simp [pairSplit, Iso.prod, MonoidalCategory.unitors_inv_equal]
    have h := hK ((𝟙_ C, d) : C × D) z
    simp only [e, leftTensorComparison] at h
    rw [← cancel_mono (H.map ((λ_ ((𝟙_ C, d) : C × D)).inv ⊵ₗ z)), ← h, u₁]
    simp only [actionHomLeft_leftUnitor_inv, H.map_comp, Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    erw [MonoidalLeftAction.actionUnitIso_hom_naturality_assoc]
    erw [← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, Iso.inv_hom_id_assoc]
    simp only [Category.assoc]
    rfl
  have hunit : ∀ z, (K (𝟙_ (C × D)) z).hom = (λₗ (H.obj z)).hom ≫ H.map (λₗ z).inv :=
    fun z ↦ (hfst (𝟙_ C) z).trans (u₁ z)
  refine ⟨leftLinearOfIso K (fun f z ↦ hnat f z) (fun p {z z'} g ↦ ?_) (fun p q z ↦ ?_)
    (fun z ↦ ?_), hfst, hsnd⟩
  · rw [← cancel_mono (H.map ((pairSplit p).hom ⊵ₗ z'))]
    rw [Category.assoc, ← hK p z', MonoidalLeftAction.action_exchange_assoc,
      leftTensorComparison_naturality (n₁ p.1) (n₂ p.2), reassoc_of% (hK p z),
      ← H.map_comp, ← MonoidalLeftAction.action_exchange, Category.assoc, ← H.map_comp]
  · have h := htensor p q z
    simp only [leftTensorComparison, MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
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
  [MonoidalLeftAction T.carrier Z] [MonoidalLeftAction T.carrier Z'] {H : Z ⥤ Z'}

/-- A functor linear over the pairs, whose comparisons commute with the middle isomorphism, is
linear over the composite, with the same comparisons on pairs. -/
theorem exists_leftLinear_composite (hH : IsCocontinuousLinear k H)
    (hZ : ∀ z : Z, IsCocontinuousLinear k (MonoidalLeftAction.actionRight T.carrier z))
    (hZ' : ∀ z : Z', IsCocontinuousLinear k (MonoidalLeftAction.actionRight T.carrier z))
    (r : letI := restrictLeftAction γ.proj Z
      letI := restrictLeftAction γ.proj Z'
      H.LeftLinear (C.carrier × D.carrier))
    (hmid : letI := restrictLeftAction γ.proj Z
      letI := restrictLeftAction γ.proj Z'
      letI := r
      ∀ b, IsLeftCompatible (X := T.carrier)
        (fun z ↦ Functor.LaxLeftLinear.μₗ H (C.rightFunctor.obj b, 𝟙_ D.carrier) z)
        (fun z ↦ Functor.LaxLeftLinear.μₗ H (𝟙_ C.carrier, D.leftFunctor.obj b) z)
        (γ.middle.hom.app b)) :
    ∃ μ : H.LeftLinear T.carrier, ∀ p z,
      letI := μ
      Functor.LaxLeftLinear.μₗ H (γ.proj.obj p) z =
        letI := restrictLeftAction γ.proj Z
        letI := restrictLeftAction γ.proj Z'
        letI := r
        Functor.LaxLeftLinear.μₗ H p z := by
  let _ := restrictLeftAction γ.proj Z
  let _ := restrictLeftAction γ.proj Z'
  let _ := r
  let J : ∀ p : C.carrier × D.carrier,
      H ⋙ MonoidalLeftAction.actionLeft Z' (γ.proj.obj p) ≅
        MonoidalLeftAction.actionLeft Z (γ.proj.obj p) ⋙ H := fun p ↦
    NatIso.ofComponents (fun z ↦ Functor.LeftLinear.μₗIso H p z)
      fun g ↦ Functor.LaxLeftLinear.μₗ_naturality_right H p g
  refine γ.exists_leftLinear hH hZ hZ' J
    (fun {p p'} f z ↦ Functor.LaxLeftLinear.μₗ_naturality_left H f z) (fun p p' z ↦ ?_)
    (fun z ↦ ?_) hmid
  · change MonoidalLeftAction.actionHomLeft (C := T.carrier) (δ γ.proj p p') (H.obj z) ≫
        leftTensorComparison (fun z ↦ (J p).hom.app z) (fun z ↦ (J p').hom.app z) z =
      Functor.LaxLeftLinear.μₗ H (p ⊗ p') z ≫
        H.map (MonoidalLeftAction.actionHomLeft (C := T.carrier) (δ γ.proj p p') z)
    have h : Functor.LaxLeftLinear.μₗ H (p ⊗ p') z ≫
        H.map (MonoidalLeftAction.actionHomLeft (C := T.carrier) (δ γ.proj p p') z ≫
          (αₗ (γ.proj.obj p) (γ.proj.obj p') z).hom) =
      (MonoidalLeftAction.actionHomLeft (C := T.carrier) (δ γ.proj p p') (H.obj z) ≫
          (αₗ (γ.proj.obj p) (γ.proj.obj p') (H.obj z)).hom) ≫
        γ.proj.obj p ⊴ₗ Functor.LaxLeftLinear.μₗ H p' z ≫
          Functor.LaxLeftLinear.μₗ H p (γ.proj.obj p' ⊙ₗ z) :=
      Functor.LaxLeftLinear.μₗ_associativity H p p' z
    rw [H.map_comp, Category.assoc] at h
    rw [← Category.assoc, ← Category.assoc] at h
    rw [← cancel_mono (H.map (αₗ (γ.proj.obj p) (γ.proj.obj p') z).hom)]
    refine Eq.trans ?_ h.symm
    simp only [leftTensorComparison, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) (Iso.map_inv_hom_id
      (MonoidalLeftAction.actionAssocIso (C := T.carrier) _ _ z) H)).trans (Category.comp_id _)
  · change MonoidalLeftAction.actionHomLeft (C := T.carrier) (η γ.proj) (H.obj z) ≫
        (λₗ (H.obj z)).hom ≫ H.map (λₗ z).inv =
      Functor.LaxLeftLinear.μₗ H (𝟙_ (C.carrier × D.carrier)) z ≫
        H.map (MonoidalLeftAction.actionHomLeft (C := T.carrier) (η γ.proj) z)
    have h : MonoidalLeftAction.actionHomLeft (C := T.carrier) (η γ.proj) (H.obj z) ≫
          (λₗ (H.obj z)).hom =
        Functor.LaxLeftLinear.μₗ H (𝟙_ (C.carrier × D.carrier)) z ≫
          H.map (MonoidalLeftAction.actionHomLeft (C := T.carrier) (η γ.proj) z ≫ (λₗ z).hom) :=
      Functor.LaxLeftLinear.μₗ_unitality (C := C.carrier × D.carrier) H z
    rw [← Category.assoc, h, Category.assoc, ← H.map_comp, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end Composite

end BraidedDualizability.AdjointOne
