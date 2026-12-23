/-
Horizontal composites with an identity on the left, as induced right modules over the target.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.InducedModuleRight
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Induced
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso

/-!
# Horizontal composites with an identity as induced right modules

For a centred bimodule `N` from `C₂` to `D₂`, a horizontal composite of the identity bimodule of
`C₁` with `N` is, as a right module category over the composite of `C₁` and `D₂`, induced from `N`
along the inclusion of `D₂`.

* `BraidedDualizability.AdjointOne.objRightLinear`: fixing an object of the first factor.
* `BraidedDualizability.AdjointOne.inducedTarget_balance`: the balancing read on the target.
* `BraidedDualizability.AdjointOne.isBalancedDeligneKellyProduct_inducedTarget`: the induced module.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

section Monoidal

variable {X : Type*} [Category X] [MonoidalCategory X] {C : Type*} [Category C]
  [MonoidalCategory C] {D : Type*} [Category D] [MonoidalCategory D] {A : Type*} [Category A]
  [MonoidalCategory A] {h : A ⥤ C} [h.Monoidal] {g : C ⥤ X} [g.Monoidal] {L : A ⥤ D} [L.Monoidal]
  (R : D ⥤ X) [R.Monoidal] (θ : h ⋙ g ≅ L ⋙ R) [NatTrans.IsMonoidal θ.hom]

/-- A monoidal functor is linear for the left actions through two monoidal functors identified
monoidally along it. -/
@[instance_reducible]
def leftLinearOfMonoidal :
    letI := MonoidalCategory.selfLeftAction X
    letI := MonoidalCategory.selfLeftAction D
    letI := restrictLeftAction g X
    letI := restrictLeftAction h X
    letI := restrictLeftAction L D
    R.LeftLinear A :=
  letI := MonoidalCategory.selfLeftAction X
  letI := MonoidalCategory.selfLeftAction D
  letI := restrictLeftAction g X
  letI := restrictLeftAction h X
  letI := restrictLeftAction L D
  leftLinearOfIso (fun a d ↦ whiskerRightIso (θ.app a) (R.obj d) ≪≫
      Functor.Monoidal.μIso R (L.obj a) d)
    (fun {a a'} f d ↦ by
      change g.map (h.map f) ▷ R.obj d ≫ θ.hom.app a' ▷ R.obj d ≫ μ R (L.obj a') d =
        (θ.hom.app a ▷ R.obj d ≫ μ R (L.obj a) d) ≫ R.map (L.map f ▷ d)
      have h' := θ.hom.naturality f
      dsimp at h'
      rw [← comp_whiskerRight_assoc, h', comp_whiskerRight_assoc, μ_natural_left, Category.assoc])
    (fun a {d d'} f ↦ by
      change g.obj (h.obj a) ◁ R.map f ≫ θ.hom.app a ▷ R.obj d' ≫ μ R (L.obj a) d' =
        (θ.hom.app a ▷ R.obj d ≫ μ R (L.obj a) d) ≫ R.map (L.obj a ◁ f)
      erw [whisker_exchange_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (μ_natural_right R _ _))
    (fun a b d ↦ by
      have ht := NatTrans.IsMonoidal.tensor (τ := θ.hom) a b
      simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj] at ht
      change (θ.hom.app (a ⊗ b) ▷ R.obj d ≫ μ R (L.obj (a ⊗ b)) d) ≫
          R.map (δ L a b ▷ d ≫ (α_ (L.obj a) (L.obj b) d).hom) =
        (g.map (δ h a b) ▷ R.obj d ≫ δ g (h.obj a) (h.obj b) ▷ R.obj d ≫ (α_ _ _ _).hom) ≫
          g.obj (h.obj a) ◁ (θ.hom.app b ▷ R.obj d ≫ μ R (L.obj b) d) ≫
            θ.hom.app a ▷ R.obj (L.obj b ⊗ d) ≫ μ R (L.obj a) (L.obj b ⊗ d)
      have e : θ.hom.app (a ⊗ b) = g.map (δ h a b) ≫ δ g (h.obj a) (h.obj b) ≫
          (θ.hom.app a ⊗ₘ θ.hom.app b) ≫ μ R (L.obj a) (L.obj b) ≫ R.map (μ L a b) := by
        rw [← ht]; simp [← Functor.map_comp_assoc]
      rw [e]
      have hL : R.map (μ L a b ▷ d) ≫ R.map (δ L a b ▷ d) = 𝟙 _ := by
        simp [← Functor.map_comp, ← comp_whiskerRight]
      simp [tensorHom_def', reassoc_of% hL]
      simp only [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc])
    (fun d ↦ by
      have hu := NatTrans.IsMonoidal.unit (τ := θ.hom)
      simp only [Functor.LaxMonoidal.comp_ε] at hu
      have e : θ.hom.app (𝟙_ A) = g.map (η h) ≫ η g ≫ ε R ≫ R.map (ε L) := by
        rw [← hu]; simp [← Functor.map_comp_assoc]
      change g.map (η h) ▷ R.obj d ≫ η g ▷ R.obj d ≫ (λ_ (R.obj d)).hom =
        (θ.hom.app (𝟙_ A) ▷ R.obj d ≫ μ R (L.obj (𝟙_ A)) d) ≫
          R.map (η L ▷ d ≫ (λ_ d).hom)
      rw [e]
      have hL : R.map (ε L ▷ d) ≫ R.map (η L ▷ d) = 𝟙 _ := by
        simp [← Functor.map_comp, ← comp_whiskerRight]
      simp [reassoc_of% hL])

end Monoidal

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}
  (n : HorizontalComposition γ γ' M N Z)

/-- Pairing with an object of the first factor carries the action of the second algebra to that of
its image in the composite. -/
def objRightIso (m : M.carrier) (x : N.carrier) (d : D₂.carrier) :
    (n.toFunctor.obj m).obj x ⊙ᵣ γ'.proj.obj (𝟙_ D₁.carrier, d) ≅
      (n.toFunctor.obj m).obj (x ⊙ᵣ d) :=
  n.rightIso m x (𝟙_ D₁.carrier, d) ≪≫ (n.toFunctor.mapIso (ρᵣ m)).app _

/-- The action of the second target algebra on a pairing, unfolded. -/
theorem objRightIso_hom (m : M.carrier) (x : N.carrier) (d : D₂.carrier) :
    (objRightIso n m x d).hom =
      (n.rightIso m x (𝟙_ D₁.carrier, d)).hom ≫ (n.toFunctor.map (ρᵣ m).hom).app _ :=
  rfl

/-- The action of the second target algebra is natural in the algebra. -/
theorem objRightIso_naturality_right (m : M.carrier) (x : N.carrier) {d d' : D₂.carrier}
    (f : d ⟶ d') :
    (n.toFunctor.obj m).obj x ⊴ᵣ γ'.proj.map ((𝟙 (𝟙_ D₁.carrier) ×ₘ f) :
          (𝟙_ D₁.carrier, d) ⟶ (𝟙_ D₁.carrier, d')) ≫ (objRightIso n m x d').hom =
      (objRightIso n m x d).hom ≫ (n.toFunctor.obj m).map (x ⊴ᵣ f) := by
  have h := n.rightIso_naturality (𝟙 m) (𝟙 x) ((𝟙 (𝟙_ D₁.carrier) ×ₘ f) :
    (𝟙_ D₁.carrier, d) ⟶ (𝟙_ D₁.carrier, d'))
  simp at h
  rw [objRightIso_hom, objRightIso_hom, reassoc_of% h, Category.assoc, NatTrans.naturality]

/-- The action of the second target algebra is natural in the paired object. -/
theorem objRightIso_naturality_left (m : M.carrier) {x x' : N.carrier} (g : x ⟶ x')
    (d : D₂.carrier) :
    (n.toFunctor.obj m).map g ⊵ᵣ γ'.proj.obj (𝟙_ D₁.carrier, d) ≫ (objRightIso n m x' d).hom =
      (objRightIso n m x d).hom ≫ (n.toFunctor.obj m).map (g ⊵ᵣ d) := by
  have h := n.rightIso_naturality (𝟙 m) g (𝟙 ((𝟙_ D₁.carrier, d) : D₁.carrier × D₂.carrier))
  simp at h
  rw [objRightIso_hom, objRightIso_hom, reassoc_of% h, Category.assoc, NatTrans.naturality]

/-- The action of the second target algebra respects products. -/
theorem objRightIso_assoc (m : M.carrier) (x : N.carrier) (d d' : D₂.carrier) :
    (objRightIso n m x (d ⊗ d')).hom ≫ (n.toFunctor.obj m).map (αᵣ x d d').hom =
      ((n.toFunctor.obj m).obj x ⊴ᵣ δ (inclRight D₁.carrier D₂.carrier ⋙ γ'.proj) d d' ≫
          (αᵣ _ _ _).hom) ≫
        (objRightIso n m x d).hom ⊵ᵣ γ'.proj.obj (𝟙_ D₁.carrier, d') ≫
          (objRightIso n m (x ⊙ᵣ d) d').hom := by
  let p : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, d)
  let p' : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, d')
  let e₀ : ((𝟙_ D₁.carrier, d ⊗ d') : D₁.carrier × D₂.carrier) ⟶ p ⊗ p' :=
    (λ_ (𝟙_ D₁.carrier)).inv ×ₘ 𝟙 _
  have hδ : δ (inclRight D₁.carrier D₂.carrier ⋙ γ'.proj) d d' =
      γ'.proj.map e₀ ≫ δ γ'.proj p p' := by
    rw [comp_δ]
    exact congrArg (γ'.proj.map · ≫ _) (Prod.ext (by simp [e₀]; rfl) (by simp [e₀]))
  have hn := n.rightIso_naturality (𝟙 m) (𝟙 x) e₀
  simp [e₀] at hn
  have hm := n.rightIso_naturality (MonoidalRightAction.actionUnitIso (C := D₁.carrier) m).hom
    (𝟙 (x ⊙ᵣ d)) (𝟙 p')
  simp at hm
  rw [hδ, objRightIso_hom, objRightIso_hom, objRightIso_hom]
  let z := (n.toFunctor.obj m).obj x
  let ρ' := (n.toFunctor.map (MonoidalRightAction.actionUnitIso (C := D₁.carrier) m).hom)
  change _ = (z ⊴ᵣ (γ'.proj.map e₀ ≫ δ γ'.proj p p') ≫
      (αᵣ z (γ'.proj.obj p) (γ'.proj.obj p')).hom) ≫
    ((n.rightIso m x p).hom ≫ ρ'.app (x ⊙ᵣ d)) ⊵ᵣ γ'.proj.obj p' ≫
      (n.rightIso m (x ⊙ᵣ d) p').hom ≫ ρ'.app ((x ⊙ᵣ d) ⊙ᵣ d')
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.actionHomRight_comp]
  rw [reassoc_of% hm, ← reassoc_of% (n.rightIso_assoc m x p p')]
  erw [reassoc_of% hn]
  refine congrArg (_ ≫ ·) ?_
  have key : ∀ {F₀ F₁ F₂ F₃ F₄ : N.carrier ⥤ Z.carrier} (t₁ : F₀ ⟶ F₁) (t₂ : F₁ ⟶ F₂)
      (t₃ : F₂ ⟶ F₃) (t₄ : F₃ ⟶ F₄) {t : F₀ ⟶ F₄} {a c : N.carrier} (f : a ⟶ c),
      t₁ ≫ t₂ ≫ t₃ ≫ t₄ = t →
      t.app a ≫ F₄.map f = t₁.app a ≫ t₂.app a ≫ F₂.map f ≫ t₃.app c ≫ t₄.app c := by
    intro F₀ F₁ F₂ F₃ F₄ t₁ t₂ t₃ t₄ t a c f h
    subst h
    simp
  refine key _ _ _ _ _ ?_
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg n.toFunctor.map ?_
  change _ ≫ (αᵣ m (𝟙_ D₁.carrier) (𝟙_ D₁.carrier)).hom ≫ (ρᵣ m).hom ⊵ᵣ 𝟙_ D₁.carrier ≫ _ = _
  rw [← MonoidalRightAction.actionUnitIso_hom_naturality,
    ← MonoidalRightAction.actionHom_rightUnitor_assoc,
    ← MonoidalRightAction.actionHomRight_comp_assoc,
    ← unitors_equal, Iso.inv_hom_id]
  simp

/-- The unit of the second target algebra acts trivially on pairings. -/
theorem objRightIso_unit (m : M.carrier) (x : N.carrier) :
    (objRightIso n m x (𝟙_ D₂.carrier)).hom ≫ (n.toFunctor.obj m).map (ρᵣ x).hom =
      (n.toFunctor.obj m).obj x ⊴ᵣ η (inclRight D₁.carrier D₂.carrier ⋙ γ'.proj) ≫
        (ρᵣ _).hom := by
  have hη : η (inclRight D₁.carrier D₂.carrier) = 𝟙 _ := Prod.ext (by simp; rfl) (by simp)
  rw [comp_η, hη]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, ← n.rightIso_unit m x]
  rw [objRightIso_hom, Category.assoc]
  rfl

private theorem rightIso_naturality_inclLeft (m : M.carrier) (x : N.carrier) {c c' : D₁.carrier}
    (f : c ⟶ c') :
    (n.toFunctor.obj m).obj x ⊴ᵣ γ'.proj.map ((f ×ₘ 𝟙 (𝟙_ D₂.carrier)) :
          (c, 𝟙_ D₂.carrier) ⟶ (c', 𝟙_ D₂.carrier)) ≫
        (n.rightIso m x (c', 𝟙_ D₂.carrier)).hom =
      (n.rightIso m x (c, 𝟙_ D₂.carrier)).hom ≫ (n.toFunctor.map (m ⊴ᵣ f)).app _ := by
  have h := n.rightIso_naturality (𝟙 m) (𝟙 x) ((f ×ₘ 𝟙 (𝟙_ D₂.carrier)) :
    (c, 𝟙_ D₂.carrier) ⟶ (c', 𝟙_ D₂.carrier))
  simp at h
  exact h

private theorem rightIso_naturality_middle (m : M.carrier) {x x' : N.carrier} (g : x ⟶ x')
    (q : D₁.carrier × D₂.carrier) :
    (n.toFunctor.obj m).map g ⊵ᵣ γ'.proj.obj q ≫ (n.rightIso m x' q).hom =
      (n.rightIso m x q).hom ≫ (n.toFunctor.obj _).map (g ⊵ᵣ q.2) := by
  have h := n.rightIso_naturality (𝟙 m) g (𝟙 q)
  simp at h
  exact h

/-- Fixing an object of the first factor is linear over the second algebra on the target side. -/
@[instance_reducible]
def objRightLinear (m : M.carrier) :
    letI := restrictRightAction (inclRight D₁.carrier D₂.carrier ⋙ γ'.proj) Z.carrier
    (n.toFunctor.obj m).RightLinear D₂.carrier :=
  letI := restrictRightAction (inclRight D₁.carrier D₂.carrier ⋙ γ'.proj) Z.carrier
  rightLinearOfIso (objRightIso n m)
    (fun x _ _ f ↦ objRightIso_naturality_right n m x f)
    (fun g d ↦ objRightIso_naturality_left n m g d)
    (objRightIso_assoc n m) (fun x ↦ (objRightIso_unit n m x).symm)

/-- Acting by the images of the first algebra on the image of a balancing agrees with the
balancing, read along the centred structures. -/
theorem inducedTarget_balance (m : M.carrier) (x : N.carrier) (b : A₂.carrier)
    (c : D₁.carrier) :
    (objRightIso n m x (D₂.central.left.obj b).1).hom ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≫
        (n.rightIso m (x ⊙ᵣ (D₂.central.left.obj b).1) (c, 𝟙_ D₂.carrier)).hom ≫
          (n.toFunctor.obj _).map (ρᵣ (x ⊙ᵣ (D₂.central.left.obj b).1)).hom =
      (αᵣ _ _ _).inv ≫ (n.toFunctor.obj m).obj x ⊴ᵣ
          (γ'.middle.inv.app b ▷ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≫
            μ (inclLeft D₁.carrier D₂.carrier ⋙ γ'.proj) (D₁.rightFunctor.obj b) c) ≫
        (n.rightIso m x ((D₁.central.right.obj b).1 ⊗ c, 𝟙_ D₂.carrier)).hom ≫
          (n.toFunctor.obj _).map (ρᵣ x).hom ≫
          (n.toFunctor.map (m ⊴ᵣ ((D₁.central.right.obj b).2.β c).hom ≫ (αᵣ m c _).hom)).app x ≫
            (n.balance (m ⊙ᵣ c) b x).hom ≫
              (n.toFunctor.obj _).map (N.centeredLeft.iso b x).hom := by
  let L := (D₂.central.left.obj b).1
  let R := (D₁.central.right.obj b).1
  let q : D₁.carrier × D₂.carrier := (R, 𝟙_ D₂.carrier)
  let q' : D₁.carrier × D₂.carrier := (c, 𝟙_ D₂.carrier)
  let z := (n.toFunctor.obj m).obj x
  let mid : γ'.proj.obj (𝟙_ D₁.carrier, L) ⟶ γ'.proj.obj q := γ'.middle.inv.app b
  let e₁ : q ⊗ q' ⟶ ((R ⊗ c, 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier) :=
    𝟙 _ ×ₘ (λ_ (𝟙_ D₂.carrier)).hom
  let cent := (N.centeredLeft.iso b x).hom
  -- the middle isomorphism acts by the balancing and the centred structure
  have h₁ : (objRightIso n m x L).hom =
      z ⊴ᵣ mid ≫ (n.rightIso m x q).hom ≫ (n.toFunctor.obj _).map (ρᵣ x).hom ≫
        (n.balance m b x).hom ≫ (n.toFunctor.obj m).map cent := by
    have h : (n.rightIso m x q).hom ≫ (n.toFunctor.obj _).map (ρᵣ x).hom ≫
        (n.balance m b x).hom ≫ (n.toFunctor.obj m).map cent =
        z ⊴ᵣ γ'.middle.hom.app b ≫ (objRightIso n m x L).hom := n.rightIso_middle b m x
    rw [h]
    exact (((MonoidalRightAction.actionLeft _ z).mapIso
      (γ'.middle.app b)).inv_hom_id_assoc _).symm
  have hμ : μ (inclLeft D₁.carrier D₂.carrier ⋙ γ'.proj) (D₁.rightFunctor.obj b) c =
      μ γ'.proj q q' ≫ γ'.proj.map e₁ := by
    rw [comp_μ]
    refine congrArg (_ ≫ γ'.proj.map ·) (Prod.ext ?_ ?_) <;> simp [e₁] <;> rfl
  have hn := n.rightIso_naturality (𝟙 m) (𝟙 x) e₁
  simp [e₁] at hn
  change (objRightIso n m x L).hom ⊵ᵣ γ'.proj.obj q' ≫ (n.rightIso m (x ⊙ᵣ L) q').hom ≫ _ =
    (αᵣ z _ (γ'.proj.obj q')).inv ≫ z ⊴ᵣ (mid ▷ γ'.proj.obj q' ≫ _) ≫ _
  rw [hμ, h₁]
  have hassoc : z ⊴ᵣ μ γ'.proj q q' ≫ (n.rightIso m x (q ⊗ q')).hom =
      (αᵣ z _ _).hom ≫ (n.rightIso m x q).hom ⊵ᵣ γ'.proj.obj q' ≫
        (n.rightIso (m ⊙ᵣ R) (x ⊙ᵣ 𝟙_ D₂.carrier) q').hom ≫
          (n.toFunctor.obj _).map (αᵣ x (𝟙_ D₂.carrier) (𝟙_ D₂.carrier)).inv ≫
            (n.toFunctor.map (αᵣ m R c).inv).app _ := by
    rw [← cancel_mono ((n.toFunctor.map (αᵣ m R c).hom).app _),
      ← cancel_mono ((n.toFunctor.obj _).map (αᵣ x (𝟙_ D₂.carrier) (𝟙_ D₂.carrier)).hom)]
    simp only [Category.assoc]
    erw [n.rightIso_assoc m x q q']
    rw [← Category.assoc, ← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.μ_δ]
    simp
    rfl
  have hz : ∀ {W : Z.carrier} (r : z ⊙ᵣ γ'.proj.obj (R ⊗ c, 𝟙_ D₂.carrier) ⟶ W),
      (αᵣ z _ _).inv ≫ z ⊴ᵣ (mid ▷ γ'.proj.obj q' ≫ μ γ'.proj q q' ≫ γ'.proj.map e₁) ≫ r =
        (z ⊴ᵣ mid) ⊵ᵣ γ'.proj.obj q' ≫ (αᵣ z _ _).inv ≫
          z ⊴ᵣ μ γ'.proj q q' ≫ z ⊴ᵣ γ'.proj.map e₁ ≫ r := by
    intro W r
    rw [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_whiskerRight]
    simp
  erw [hz]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  erw [reassoc_of% hn, reassoc_of% hassoc, Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  have key : ∀ {F₀ F₁ F₂ : N.carrier ⥤ Z.carrier} (t : F₀ ⟶ F₁) (u : F₁ ⟶ F₂)
      {a₀ a₁ a₂ a₃ : N.carrier} (f : a₁ ≅ a₀) (p : a₀ ⟶ a₂) (p' : a₂ ⟶ a₃) {W : Z.carrier}
      (r : F₂.obj a₃ ⟶ W),
      F₀.map f.inv ≫ t.app a₁ ≫ F₁.map f.hom ≫ F₁.map p ≫ F₁.map p' ≫ u.app a₃ ≫ r =
      F₀.map p ≫ F₀.map p' ≫ (t ≫ u).app a₃ ≫ r := by
    intro F₀ F₁ F₂ t u a₀ a₁ a₂ a₃ f p p' W r
    rw [← NatTrans.naturality_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    simp
  erw [key]
  erw [← Functor.map_comp_assoc]
  rw [MonoidalRightAction.actionUnitIso_hom_naturality]
  simp only [Functor.map_comp, Category.assoc]
  have hρ := n.rightIso_naturality (𝟙 (m ⊙ᵣ R))
    (MonoidalRightAction.actionUnitIso (C := D₂.carrier) x).hom (𝟙 q')
  simp at hρ
  erw [← reassoc_of% hρ]
  refine congrArg (_ ≫ ·) ?_
  let v : D₁.carrier := c ⊗ R
  let κ : (m ⊙ᵣ R) ⊙ᵣ c ⟶ (m ⊙ᵣ c) ⊙ᵣ R := (αᵣ m R c).inv ≫
    m ⊴ᵣ ((D₁.central.right.obj b).2.β c).hom ≫ (αᵣ m c R).hom
  have hκ : n.toFunctor.map (αᵣ m R c).inv ≫
      n.toFunctor.map (m ⊴ᵣ ((D₁.central.right.obj b).2.β c).hom) ≫
        n.toFunctor.map (αᵣ m c R).hom = n.toFunctor.map κ := by
    simp [κ]
  erw [hκ, NatTrans.naturality_assoc,
    reassoc_of% (n.balance_naturality_right (m ⊙ᵣ c) b
      (MonoidalRightAction.actionUnitIso (C := D₂.carrier) x).hom)]
  have hb := n.rightIso_balance m b x q'
  refine Eq.trans ?_ ((congrArg (· ≫ (n.toFunctor.obj _).map
      ((C₂.central.left.obj b).1 ⊴ₗ (ρᵣ x).hom) ≫ (n.toFunctor.obj (m ⊙ᵣ c)).map cent) hb).trans
    ?_)
  swap
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  have hc := n.rightIso_naturality (𝟙 m) cent (𝟙 q')
  simp at hc
  refine (congrArg (· ≫ _) (MonoidalRightAction.comp_actionHomLeft _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  erw [reassoc_of% hc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have ht : cent ⊵ᵣ 𝟙_ D₂.carrier ≫ (ρᵣ _).hom =
      (BimoduleCategory.middle k (C₂.central.left.obj b).1 x (𝟙_ D₂.carrier)).hom ≫
        (C₂.central.left.obj b).1 ⊴ₗ (ρᵣ x).hom ≫ cent := by
    rw [← MonoidalRightAction.actionUnitIso_hom_naturality, ← Category.assoc]
    exact congrArg (· ≫ cent) (BimoduleCategory.triangle_right (k := k) _ x).symm
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ ht).trans
    ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))))

section Identity

private theorem square {V : Type*} [Category V] {a a' b b' d d' : V} {t : a ⟶ a'} {r : a ⟶ b}
    {r' : a' ⟶ b'} {u : b ⟶ b'} {s : b ⟶ d} {s' : b' ⟶ d'} {t' : d ⟶ d'}
    (h₁ : t ≫ r' = r ≫ u) (h₂ : u ≫ s' = s ≫ t') : t ≫ r' ≫ s' = (r ≫ s) ≫ t' := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

private theorem natTrans_square {U : Type*} [Category U] {V : Type*} [Category V] {W : Type*}
    [Category W]
    (T : U ⥤ V ⥤ W) {u u' v v' : U} {f : u ⟶ u'} {g : v ⟶ v'} {l : u ⟶ v} {l' : u' ⟶ v'}
    (h : f ≫ l' = l ≫ g) {y y' : V} (p : y ⟶ y') :
    (T.map f).app y ≫ (T.obj u').map p ≫ (T.map l').app y' =
      ((T.obj u).map p ≫ (T.map l).app y') ≫ (T.map g).app y' := by
  have h' : (T.map f).app y' ≫ (T.map l').app y' = (T.map l).app y' ≫ (T.map g).app y' := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, h]
  rw [← NatTrans.naturality_assoc, h', Category.assoc]

private theorem functor_square {U : Type*} [Category U] {V : Type*} [Category V] {W : Type*}
    [Category W]
    (T : U ⥤ V ⥤ W) {u v : U} (l : u ⟶ v) {y y' z z' : V} {f : y ⟶ y'} {p : y ⟶ z}
    {p' : y' ⟶ z'} {g : z ⟶ z'} (h : f ≫ p' = p ≫ g) :
    (T.obj u).map f ≫ (T.obj u).map p' ≫ (T.map l).app z' =
      ((T.obj u).map p ≫ (T.map l).app z) ≫ (T.obj v).map g := by
  rw [← Functor.map_comp_assoc, h]
  simp

variable {C₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition C₁ D₂ Y}
  {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}
  (n : HorizontalComposition γ γ' C₁.identityBimodule N Z)

/-- A horizontal composite with an identity bimodule on the left is, as a right module category
over the composite of the targets, induced from the other bimodule. -/
theorem isBalancedDeligneKellyProduct_inducedTarget :
    letI := MonoidalCategory.selfLeftAction Y.carrier
    letI := restrictLeftAction (inclRight C₁.carrier D₂.carrier ⋙ γ'.proj) Y.carrier
    (BalancedFunctor.inducedBalanced (inclRight C₁.carrier D₂.carrier ⋙ γ'.proj)
      (n.toFunctor.obj (𝟙_ C₁.carrier)) (objRightLinear n (𝟙_ C₁.carrier))
      (fun y ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_right y).isRightExactLinear)
      (fun z ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_right' z).isRightExactLinear)
      (n.rightExactLinear_left (𝟙_ C₁.carrier))).IsBalancedDeligneKellyProduct := by
  let := MonoidalCategory.selfLeftAction Y.carrier
  let := MonoidalCategory.selRightfAction Y.carrier
  let := MonoidalCategory.selfLeftAction C₁.carrier
  let := MonoidalCategory.selRightfAction C₁.carrier
  let := MonoidalCategory.selfLeftAction D₂.carrier
  let := MonoidalCategory.selRightfAction D₂.carrier
  let g := inclRight C₁.carrier D₂.carrier ⋙ γ'.proj
  let := restrictLeftAction g Y.carrier
  let := restrictLeftAction C₁.rightFunctor C₁.carrier
  let := restrictRightAction C₁.rightFunctor C₁.carrier
  let := restrictRightAction D₂.leftFunctor D₂.carrier
  let := restrictRightAction D₂.leftFunctor N.carrier
  let := γ'.middle_isMonoidal
  have : NatTrans.IsMonoidal γ'.middle.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal γ'.middle.inv)
  let YY := Y.toTensorCat.regularBimodule
  have := Y.toPresentableLinearCategory.isLocallyPresentable
  have := n.universal.isLocallyPresentable
  let F : N.carrier ⥤ Z.carrier := n.toFunctor.obj (𝟙_ C₁.carrier)
  have hF : IsCocontinuousLinear k F :=
    n.universal.isCocontinuousBilinear.cocontinuousLinear_left (𝟙_ C₁.carrier)
  have h₁ : ∀ d : D₂.carrier,
      IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Y.carrier d) :=
    fun d ↦ YY.isCocontinuousLinear_left (g.obj d)
  have h₂ : ∀ y : Y.carrier, IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight D₂.carrier y : D₂.carrier ⥤ Y.carrier) :=
    fun y ↦ γ'.isCocontinuousLinear_inclRight.comp (YY.isCocontinuousLinear_left' y)
  let B := BalancedFunctor.inducedBalanced g F (objRightLinear n (𝟙_ C₁.carrier))
      (fun y ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_right y).isRightExactLinear)
      (fun z ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_right' z).isRightExactLinear)
      (n.rightExactLinear_left (𝟙_ C₁.carrier))
  let B' : CocontinuousBalancedFunctor k D₂.carrier N.carrier Y.carrier Z.carrier :=
    ⟨B, fun x ↦ Z.toTensorCatBimodule.isCocontinuousLinear_right' (F.obj x),
      fun y ↦ hF.comp (Z.toTensorCatBimodule.isCocontinuousLinear_right y)⟩
  let j : C₁.carrier ⥤ Y.carrier := inclLeft C₁.carrier D₂.carrier ⋙ γ'.proj
  have hj : IsCocontinuousLinear k j := γ'.isCocontinuousLinear_inclLeft
  let lj : letI := restrictLeftAction D₂.leftFunctor Y.carrier; j.LeftLinear A₂.carrier :=
    leftLinearOfMonoidal (h := D₂.leftFunctor) (g := g) (L := C₁.rightFunctor) j γ'.middle.symm
  have hI := γ'.isBalancedDeligneKellyProduct_inducedRight
    (fun c ↦ (YY.isCocontinuousLinear_right (j.obj c)).isRightExactLinear)
    fun y ↦ (hj.comp (YY.isCocontinuousLinear_right' y)).isRightExactLinear
  have hG : ((BalancedFunctor.ofLeftAction (fun d ↦ (h₁ d).isRightExactLinear)
      fun y ↦ (h₂ y).isRightExactLinear).restrictAlongRight D₂.leftFunctor j lj
        hj.isRightExactLinear).IsBalancedDeligneKellyProduct := by
    refine hI.of_iso ?_ ?_
    · refine
        { hom := { toNatTrans := 𝟙 _
                   comm := fun d b c ↦ (Category.comp_id _).trans
                     (Eq.trans ?hb (Category.id_comp _).symm) }
          inv := { toNatTrans := 𝟙 _
                   comm := fun d b c ↦ (Category.comp_id _).trans
                     (Eq.trans ?hb' (Category.id_comp _).symm) }
          hom_inv_id := BalancedFunctor.hom_ext (Category.id_comp _)
          inv_hom_id := BalancedFunctor.hom_ext (Category.id_comp _) }
      case' hb' => symm
      all_goals
        let L := (D₂.central.left.obj b).1
        let R := (C₁.central.right.obj b).1
        let mid : g.obj L ⟶ j.obj R := γ'.middle.inv.app b
        change (δ g d L ≫ g.obj d ◁ mid) ▷ j.obj c ≫ (α_ _ _ _).hom ≫ g.obj d ◁ μ j R c =
          (δ g d L ▷ j.obj c ≫ (α_ _ _ _).hom) ≫ g.obj d ◁ (mid ▷ j.obj c ≫ μ j R c)
        simp
    · exact ⟨fun d ↦ hj.comp (h₁ d), fun c ↦ h₂ (j.obj c)⟩
  refine (BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlongRight_iff
    (g := D₂.leftFunctor) (j := j) (hj := lj) hj h₁ h₂ hG
    (fun d ↦ N.toTensorCatBimodule.isCocontinuousLinear_right d)
    (fun x ↦ N.toTensorCatBimodule.isCocontinuousLinear_right' x) B').1 ?_
  let T : BalancedFunctor k A₂.carrier C₁.carrier N.carrier Z.carrier := n.toBalancedFunctor
  let τ : ActionSwap (fun a b : A₂.carrier ↦ ((β_ a b).symm).symm) N.carrier :=
    ActionSwap.ofCentered N.centeredLeft _ fun a b ↦ congrArg Center.Hom.f
      (show (β_ (D₂.central.left.obj a) (D₂.central.left.obj b)).hom =
        μ D₂.central.left a b ≫ D₂.central.left.map (β_ a b).hom ≫ δ D₂.central.left b a by
        rw [reassoc_of% (Functor.LaxBraided.braided (F := D₂.central.left) a b),
          Functor.Monoidal.μ_δ, Category.comp_id])
  have hT : T.IsBalancedDeligneKellyProduct := n.universal
  have hE := hT.exchange C₁.rightSwap τ
  let R := B.restrictAlongRight D₂.leftFunctor j lj hj.isRightExactLinear
  let E := BalancedFunctor.exchange T C₁.rightSwap τ
  let comp (x : N.carrier) (c : C₁.carrier) :
      (R.toFunctor.obj x).obj c ≅ (E.toFunctor.obj x).obj c :=
    n.rightIso (𝟙_ C₁.carrier) x (c, 𝟙_ D₂.carrier) ≪≫ (T.toFunctor.obj _).mapIso (ρᵣ x) ≪≫
      (T.toFunctor.mapIso (λ_ c)).app x
  let ψ : R.toFunctor ≅ E.toFunctor := NatIso.ofComponents
    (fun x ↦ NatIso.ofComponents (comp x) fun {c c'} f ↦ by
      refine square (rightIso_naturality_inclLeft n (𝟙_ C₁.carrier) x f) ?_
      exact natTrans_square n.toFunctor (leftUnitor_naturality f) (ρᵣ x).hom)
    fun {x x'} f ↦ NatTrans.ext (funext fun c ↦ by
      refine square (rightIso_naturality_middle n (𝟙_ C₁.carrier) f (c, 𝟙_ D₂.carrier)) ?_
      exact functor_square n.toFunctor (λ_ c).hom
        (MonoidalRightAction.actionUnitIso_hom_naturality (C := D₂.carrier) f).symm)
  have key : ∀ x b c, (R.balance x b c).hom ≫ (ψ.hom.app x).app (b ⊙ₗ c) =
      (ψ.hom.app (x ⊙ᵣ b)).app c ≫ (E.balance x b c).hom := fun x b c ↦ by
    refine (cancel_mono (E.balance x b c).inv).1 ?_
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let Rb := (C₁.central.right.obj b).1
    let L := (D₂.central.left.obj b).1
    let β := ((C₁.central.right.obj b).2.β c).hom
    let cent := (N.centeredLeft.iso b x).hom
    change (((objRightIso n (𝟙_ C₁.carrier) x L).inv ⊵ᵣ j.obj c ≫ (αᵣ _ _ _).inv) ≫
        F.obj x ⊴ᵣ (γ'.middle.inv.app b ▷ j.obj c ≫ μ j (C₁.rightFunctor.obj b) c)) ≫
      ((n.rightIso (𝟙_ C₁.carrier) x (Rb ⊗ c, 𝟙_ D₂.carrier)).hom ≫
        (T.toFunctor.obj _).map (ρᵣ x).hom ≫ (T.toFunctor.map (λ_ (Rb ⊗ c)).hom).app x) ≫
        (T.toFunctor.map β).app x ≫ (n.balance c b x).hom ≫ (T.toFunctor.obj c).map cent =
      (n.rightIso (𝟙_ C₁.carrier) (x ⊙ᵣ L) (c, 𝟙_ D₂.carrier)).hom ≫
        (T.toFunctor.obj _).map (ρᵣ (x ⊙ᵣ L)).hom ≫ (T.toFunctor.map (λ_ c).hom).app _
    have h := inducedTarget_balance n (𝟙_ C₁.carrier) x b c
    have h₁ := (Iso.eq_inv_comp ((MonoidalRightAction.actionRight Z.carrier (j.obj c)).mapIso
        (objRightIso n (𝟙_ C₁.carrier) x L))).2 h
    refine Eq.trans ?_ ((congrArg (· ≫ (T.toFunctor.map (λ_ c).hom).app (x ⊙ᵣ L)) h₁.symm).trans
      (Category.assoc _ _ _))
    have aux : ∀ {o₀ o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ p₁ p₂ : Z.carrier} {a : o₀ ⟶ o₁} {s : o₁ ⟶ o₂}
        {z : o₂ ⟶ o₃} {r : o₃ ⟶ o₄} {p : o₄ ⟶ o₅} {q : o₅ ⟶ o₆} {u : o₆ ⟶ o₇} {v : o₇ ⟶ o₈}
        {w : o₈ ⟶ o₉} {M : o₅ ⟶ p₁} {V : p₁ ⟶ p₂} {o₁₀ : Z.carrier} {W : p₂ ⟶ o₁₀}
        {t : o₁₀ ⟶ o₉}, q ≫ u ≫ v ≫ w = M ≫ V ≫ W ≫ t →
        ((a ≫ s) ≫ z) ≫ (r ≫ p ≫ q) ≫ u ≫ v ≫ w =
          (a ≫ s ≫ z ≫ r ≫ p ≫ M ≫ V ≫ W) ≫ t := by
      intros
      simp only [Category.assoc, *]
    refine aux ?_
    have hcoh : (λ_ (Rb ⊗ c)).hom ≫ β =
        (𝟙_ C₁.carrier ◁ β ≫ (α_ (𝟙_ C₁.carrier) c Rb).inv) ≫ (λ_ c).hom ▷ Rb := by
      simp [Rb]
    have key : ∀ {F₁ F₂ F₃ F₄ G G' : N.carrier ⥤ Z.carrier} {l : F₁ ⟶ F₂} {b₀ : F₂ ⟶ F₃}
        {M : F₁ ⟶ F₄} {r : F₄ ⟶ F₃} {t : G ⟶ G'} {y y' z : N.carrier} {bal : F₃.obj y ⟶ G'.obj y'}
        {bal' : F₄.obj y ⟶ G.obj y'} {f : y' ⟶ z}, l ≫ b₀ = M ≫ r →
        r.app y ≫ bal = bal' ≫ t.app y' →
        l.app y ≫ b₀.app y ≫ bal ≫ G'.map f = M.app y ≫ bal' ≫ G.map f ≫ t.app z := by
      intro F₁ F₂ F₃ F₄ G G' l b₀ M r t y y' z bal bal' f h h'
      rw [t.naturality, ← reassoc_of% h', ← NatTrans.comp_app_assoc, h, NatTrans.comp_app_assoc]
    refine key (r := T.toFunctor.map ((λ_ c).hom ▷ Rb)) ?_
      (n.balance_naturality_left (M := C₁.identityBimodule.carrier) (λ_ c).hom b x)
    rw [← Functor.map_comp, hcoh, Functor.map_comp]
    rfl
  refine hE.of_iso
    { hom := { toNatTrans := ψ.inv
               comm := fun x b c ↦ (CommSq.horiz_inv (f := (ψ.app (x ⊙ᵣ b)).app c)
                 (i := (ψ.app x).app (b ⊙ₗ c)) ⟨(key x b c).symm⟩).w.symm }
      inv := { toNatTrans := ψ.hom, comm := key }
      hom_inv_id := BalancedFunctor.hom_ext ψ.inv_hom_id
      inv_hom_id := BalancedFunctor.hom_ext ψ.hom_inv_id } ?_
  exact ⟨fun x ↦ hj.comp (Z.toTensorCatBimodule.isCocontinuousLinear_right' (F.obj x)),
    fun c ↦ hF.comp (Z.toTensorCatBimodule.isCocontinuousLinear_right (j.obj c))⟩

end Identity

end BraidedDualizability.AdjointOne

end
