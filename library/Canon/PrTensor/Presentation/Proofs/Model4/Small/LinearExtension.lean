import Canon.PrTensor.Presentation.Proofs.Model4.Small.DenseAgreement
import Canon.PrTensor.Bimodule

/-!
# Lineators from compact dense subcategories

Natural isomorphisms of functors of two variables that preserve colimits in each variable extend
from compact dense subcategories, and a family of lineators is coherent as soon as it is coherent
there.

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_natIso₂`
* `BraidedDualizability.BrTensModel.Small.exists_leftLinear`
* `BraidedDualizability.BrTensModel.Small.exists_rightLinear`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.OplaxLeftLinear Functor.OplaxRightLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u u₁ u₂ u₃

namespace BraidedDualizability.BrTensModel.Small

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- An isomorphism of functors of two variables along compact dense subcategories extends. -/
theorem exists_natIso₂ {ℬ₁ : Type u} [SmallCategory ℬ₁] {ℬ₂ : Type u} [SmallCategory ℬ₂]
    {M₁ : Type u₁} [Category.{u} M₁] {M₂ : Type u₃} [Category.{u} M₂] {L : Type u₂}
    [Category.{u} L] {j₁ : ℬ₁ ⥤ M₁} {j₂ : ℬ₂ ⥤ M₂} (hj₁ : IsCompactDense j₁)
    (hj₂ : IsCompactDense j₂) (F F' : M₁ ⥤ M₂ ⥤ L)
    (h₂ : ∀ x, PreservesColimitsOfSize.{u, u} (F.obj x))
    (h₁ : ∀ y, PreservesColimitsOfSize.{u, u} (F.flip.obj y))
    (h₂' : ∀ x, PreservesColimitsOfSize.{u, u} (F'.obj x))
    (h₁' : ∀ y, PreservesColimitsOfSize.{u, u} (F'.flip.obj y))
    (θ : ∀ a b, (F.obj (j₁.obj a)).obj (j₂.obj b) ≅ (F'.obj (j₁.obj a)).obj (j₂.obj b))
    (n₁ : ∀ {a a'} (f : a ⟶ a') b, (F.map (j₁.map f)).app _ ≫ (θ a' b).hom =
      (θ a b).hom ≫ (F'.map (j₁.map f)).app _)
    (n₂ : ∀ a {b b'} (f : b ⟶ b'), (F.obj _).map (j₂.map f) ≫ (θ a b').hom =
      (θ a b).hom ≫ (F'.obj _).map (j₂.map f)) :
    ∃ η : F ≅ F', ∀ a b, (η.hom.app (j₁.obj a)).app (j₂.obj b) = (θ a b).hom := by
  have pf : ∀ {M : Type u₁} [Category.{u} M] (G : M ⥤ L), PreservesColimitsOfSize.{u, u} G →
      PreservesFilteredColimitsOfSize.{u, u} G := fun G _ => ⟨fun J _ _ ↦ inferInstance⟩
  have pf' : ∀ {M : Type u₃} [Category.{u} M] (G : M ⥤ L), PreservesColimitsOfSize.{u, u} G →
      PreservesFilteredColimitsOfSize.{u, u} G := fun G _ => ⟨fun J _ _ ↦ inferInstance⟩
  have h (b : ℬ₂) : ∃ ζ : F.flip.obj (j₂.obj b) ≅ F'.flip.obj (j₂.obj b),
      ∀ a, ζ.hom.app (j₁.obj a) = (θ a b).hom := by
    have := pf _ (h₁ (j₂.obj b))
    have := pf _ (h₁' (j₂.obj b))
    obtain ⟨ζ, hζ⟩ := exists_natIso hj₁ (F.flip.obj (j₂.obj b)) (F'.flip.obj (j₂.obj b))
      (NatIso.ofComponents (fun a => θ a b) fun f => n₁ f b)
    exact ⟨ζ, fun a => congr_app hζ a⟩
  choose ζ hζ using h
  have nb {b b'} (f : b ⟶ b') (x : M₁) : (F.obj x).map (j₂.map f) ≫ (ζ b').hom.app x =
      (ζ b).hom.app x ≫ (F'.obj x).map (j₂.map f) := by
    have := pf _ (h₁ (j₂.obj b))
    exact family_ext hj₁ (F.flip.obj (j₂.obj b)) (F'.flip.obj (j₂.obj b'))
      (fun x => (F.obj x).map (j₂.map f) ≫ (ζ b').hom.app x)
      (fun x => (ζ b).hom.app x ≫ (F'.obj x).map (j₂.map f))
      (fun {m m'} g => by
        have := (ζ b').hom.naturality g
        dsimp at this ⊢
        rw [← NatTrans.naturality_assoc, this, Category.assoc])
      (fun {m m'} g => by
        have := (ζ b).hom.naturality g
        dsimp at this ⊢
        rw [reassoc_of% this, Category.assoc, NatTrans.naturality])
      (fun a => by simpa [hζ] using n₂ a f) x
  have h' (x : M₁) : ∃ η : F.obj x ≅ F'.obj x, ∀ b, η.hom.app (j₂.obj b) = (ζ b).hom.app x := by
    have := pf' _ (h₂ x)
    have := pf' _ (h₂' x)
    obtain ⟨η, hη⟩ := exists_natIso hj₂ (F.obj x) (F'.obj x)
      (NatIso.ofComponents (fun b => (ζ b).app x) fun f => nb f x)
    exact ⟨η, fun b => congr_app hη b⟩
  choose η hη using h'
  refine ⟨NatIso.ofComponents η fun {x x'} g => NatTrans.ext (funext fun y => ?_),
    fun a b => (hη _ b).trans (hζ b a)⟩
  have := pf' _ (h₂ x)
  exact family_ext hj₂ (F.obj x) (F'.obj x') (fun y => (F.map g).app y ≫ (η x').hom.app y)
    (fun y => (η x).hom.app y ≫ (F'.map g).app y)
    (fun {m m'} f => by simp [NatTrans.naturality_assoc])
    (fun {m m'} f => by simp [NatTrans.naturality_assoc])
    (fun b => by simpa [hη] using (ζ b).hom.naturality g) y

open PrTensor

variable {k : Type u} [Field k] {C D : TensCat k} {M N : BimodCatB C D} {ℰ ℬ : Type u}
  [SmallCategory ℰ] [SmallCategory ℬ] {j : ℬ ⥤ M.carrier} (hj : IsCompactDense j)
  (G : M.carrier ⥤ N.carrier) [PreservesColimitsOfSize.{u, u} G]
include hj

/-- Isomorphisms on generators which are natural there extend to left lineators, coherent as
soon as they are coherent on generators. -/
theorem exists_leftLinear [MonoidalCategory ℰ] {e : ℰ ⥤ C.carrier} [e.Monoidal]
    (he : IsCompactDense e)
    (θ : ∀ a b, G.obj (e.obj a ⊙ₗ j.obj b) ≅ e.obj a ⊙ₗ G.obj (j.obj b))
    (n₁ : ∀ {a a'} (f : a ⟶ a') b, G.map (e.map f ⊵ₗ j.obj b) ≫ (θ a' b).hom =
      (θ a b).hom ≫ (e.map f ⊵ₗ G.obj (j.obj b)))
    (n₂ : ∀ a {b b'} (f : b ⟶ b'), G.map (e.obj a ⊴ₗ j.map f) ≫ (θ a b').hom =
      (θ a b).hom ≫ (e.obj a ⊴ₗ G.map (j.map f)))
    (hassoc : ∀ δ' : ∀ (c : C.carrier) (m : M.carrier), G.obj (c ⊙ₗ m) ⟶ c ⊙ₗ G.obj m,
      (∀ {c c'} (f : c ⟶ c') m, G.map (f ⊵ₗ m) ≫ δ' c' m = δ' c m ≫ (f ⊵ₗ G.obj m)) →
      (∀ c {m m'} (f : m ⟶ m'), G.map (c ⊴ₗ f) ≫ δ' c m' = δ' c m ≫ (c ⊴ₗ G.map f)) →
      (∀ a b, δ' (e.obj a) (j.obj b) = (θ a b).hom) → ∀ a a' b,
        δ' (e.obj a ⊗ e.obj a') (j.obj b) ≫ (αₗ _ _ _).hom =
          G.map (αₗ (e.obj a) (e.obj a') (j.obj b)).hom ≫ δ' (e.obj a) (e.obj a' ⊙ₗ j.obj b) ≫
            (e.obj a ⊴ₗ δ' (e.obj a') (j.obj b)))
    (hunit : ∀ b, G.map (ε e ⊵ₗ j.obj b) ≫ (θ (𝟙_ ℰ) b).hom =
      G.map (λₗ (j.obj b)).hom ≫ (λₗ (G.obj (j.obj b))).inv ≫ (ε e ⊵ₗ G.obj (j.obj b))) :
    ∃ _ : G.LeftLinear C.carrier, ∀ a b, δₗ G (e.obj a) (j.obj b) = (θ a b).hom := by
  let A := MonoidalLeftAction.curriedAction C.carrier M.carrier
  let A' := MonoidalLeftAction.curriedAction C.carrier N.carrier
  have p₂ (x : C.carrier) : PreservesColimitsOfSize.{u, u} (A.obj x ⋙ G) :=
    have := (M.leftAction_bilinear.1 x).2.2
    inferInstance
  have p₁ (y : M.carrier) : PreservesColimitsOfSize.{u, u} (A.flip.obj y ⋙ G) :=
    have := (M.leftAction_bilinear.2 y).2.2
    inferInstance
  obtain ⟨η, hη⟩ := exists_natIso₂ he hj (A ⋙ (Functor.whiskeringRight _ _ _).obj G)
    (A' ⋙ (Functor.whiskeringLeft _ _ _).obj G) p₂ p₁
    (fun x => have := (N.leftAction_bilinear.1 x).2.2
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (G ⋙ A'.obj x)))
    (fun y => have := (N.leftAction_bilinear.2 (G.obj y)).2.2
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (A'.flip.obj (G.obj y))))
    θ n₁ n₂
  let δ' (c : C.carrier) (m : M.carrier) : G.obj (c ⊙ₗ m) ⟶ c ⊙ₗ G.obj m := (η.hom.app c).app m
  have nl {c c'} (f : c ⟶ c') m : G.map (f ⊵ₗ m) ≫ δ' c' m = δ' c m ≫ (f ⊵ₗ G.obj m) :=
    congr_app (η.hom.naturality f) m
  have nr c {m m'} (f : m ⟶ m') : G.map (c ⊴ₗ f) ≫ δ' c m' = δ' c m ≫ (c ⊴ₗ G.map f) :=
    (η.hom.app c).naturality f
  have hg (a b) : δ' (e.obj a) (j.obj b) = (θ a b).hom := hη a b
  have assoc (c c' : C.carrier) (m : M.carrier) : δ' (c ⊗ c') m ≫ (αₗ _ _ _).hom =
      G.map (αₗ c c' m).hom ≫ δ' c (c' ⊙ₗ m) ≫ (c ⊴ₗ δ' c' m) := by
    have := p₂ (c ⊗ c')
    have : PreservesFilteredColimitsOfSize.{u, u} (A.obj (c ⊗ c') ⋙ G) :=
      ⟨fun J _ _ ↦ inferInstance⟩
    refine family_ext hj (A.obj (c ⊗ c') ⋙ G) (G ⋙ A'.obj c' ⋙ A'.obj c)
      (fun m => δ' (c ⊗ c') m ≫ (αₗ _ _ _).hom)
      (fun m => G.map (αₗ c c' m).hom ≫ δ' c (c' ⊙ₗ m) ≫ (c ⊴ₗ δ' c' m))
      (fun {m m'} f => ?_) (fun {m m'} f => ?_) (fun b => ?_) m
    · change G.map ((c ⊗ c') ⊴ₗ f) ≫ δ' (c ⊗ c') m' ≫ (αₗ c c' (G.obj m')).hom =
        (δ' (c ⊗ c') m ≫ (αₗ c c' (G.obj m)).hom) ≫ (c ⊴ₗ c' ⊴ₗ G.map f)
      rw [reassoc_of% nr, MonoidalLeftAction.tensor_actionHomRight]
      simp
    · change G.map ((c ⊗ c') ⊴ₗ f) ≫ G.map (αₗ c c' m').hom ≫ δ' c (c' ⊙ₗ m') ≫
          (c ⊴ₗ δ' c' m') = (G.map (αₗ c c' m).hom ≫ δ' c (c' ⊙ₗ m) ≫ (c ⊴ₗ δ' c' m)) ≫
        (c ⊴ₗ c' ⊴ₗ G.map f)
      rw [← G.map_comp_assoc, MonoidalLeftAction.tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, G.map_comp,
        ← MonoidalLeftAction.actionHomRight_comp, ← nr]
      rw [reassoc_of% nr, MonoidalLeftAction.actionHomRight_comp]
    · have pb := p₁ (j.obj b)
      refine family_ext₂ he he
        (curriedTensor C.carrier ⋙ (Functor.whiskeringRight _ _ _).obj (A.flip.obj (j.obj b) ⋙ G))
        (A' ⋙ (Functor.whiskeringLeft _ _ _).obj (A'.flip.obj (G.obj (j.obj b))))
        (fun x => ?_) (fun y => ?_) (fun x y => δ' (x ⊗ y) (j.obj b) ≫ (αₗ _ _ _).hom)
        (fun x y => G.map (αₗ x y (j.obj b)).hom ≫ δ' x (y ⊙ₗ j.obj b) ≫
          (x ⊴ₗ δ' y (j.obj b)))
        (fun {x x'} f y => ?_) (fun x {y y'} f => ?_) (fun {x x'} f y => ?_)
        (fun x {y y'} f => ?_) (fun a a' => hassoc δ' nl nr hg a a' b) c c'
      · have := (C.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x).2.2
        exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
          ((curriedTensor C.carrier).obj x ⋙ A.flip.obj (j.obj b) ⋙ G))
      · have := (C.isPrTensor.isCocontinuousBilinear_curriedTensor.2 y).2.2
        exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
          ((curriedTensor C.carrier).flip.obj y ⋙ A.flip.obj (j.obj b) ⋙ G))
      · change G.map ((f ▷ y) ⊵ₗ j.obj b) ≫ δ' (x' ⊗ y) (j.obj b) ≫ (αₗ x' y _).hom =
          (δ' (x ⊗ y) (j.obj b) ≫ (αₗ x y _).hom) ≫ (f ⊵ₗ (y ⊙ₗ G.obj (j.obj b)))
        rw [reassoc_of% nl, MonoidalLeftAction.whiskerRight_actionHomLeft]
        simp
      · change G.map ((x ◁ f) ⊵ₗ j.obj b) ≫ δ' (x ⊗ y') (j.obj b) ≫ (αₗ x y' _).hom =
          (δ' (x ⊗ y) (j.obj b) ≫ (αₗ x y _).hom) ≫ (x ⊴ₗ f ⊵ₗ G.obj (j.obj b))
        rw [reassoc_of% nl, MonoidalLeftAction.whiskerLeft_actionHomLeft]
        simp
      · change G.map ((f ▷ y) ⊵ₗ j.obj b) ≫ G.map (αₗ x' y (j.obj b)).hom ≫
            δ' x' (y ⊙ₗ j.obj b) ≫ (x' ⊴ₗ δ' y (j.obj b)) =
          (G.map (αₗ x y (j.obj b)).hom ≫ δ' x (y ⊙ₗ j.obj b) ≫ (x ⊴ₗ δ' y (j.obj b))) ≫
            (f ⊵ₗ (y ⊙ₗ G.obj (j.obj b)))
        rw [← G.map_comp_assoc, MonoidalLeftAction.whiskerRight_actionHomLeft]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, G.map_comp,
          MonoidalLeftAction.action_exchange]
        rw [reassoc_of% nl]
      · change G.map ((x ◁ f) ⊵ₗ j.obj b) ≫ G.map (αₗ x y' (j.obj b)).hom ≫
            δ' x (y' ⊙ₗ j.obj b) ≫ (x ⊴ₗ δ' y' (j.obj b)) =
          (G.map (αₗ x y (j.obj b)).hom ≫ δ' x (y ⊙ₗ j.obj b) ≫ (x ⊴ₗ δ' y (j.obj b))) ≫
            (x ⊴ₗ f ⊵ₗ G.obj (j.obj b))
        rw [← G.map_comp_assoc, MonoidalLeftAction.whiskerLeft_actionHomLeft]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, G.map_comp,
          ← MonoidalLeftAction.actionHomRight_comp, ← nl]
        rw [reassoc_of% nr, MonoidalLeftAction.actionHomRight_comp]
  have unit (m : M.carrier) : (λₗ (G.obj m)).inv =
      G.map (λₗ m).inv ≫ δ' (𝟙_ C.carrier) m := by
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ ↦ inferInstance⟩
    refine family_ext hj G (G ⋙ A'.obj (𝟙_ C.carrier)) (fun m => (λₗ (G.obj m)).inv)
      (fun m => G.map (λₗ m).inv ≫ δ' (𝟙_ C.carrier) m) (fun {m m'} f => ?_)
      (fun {m m'} f => ?_) (fun b => ?_) m
    · change G.map f ≫ _ = _ ≫ (𝟙_ C.carrier ⊴ₗ G.map f)
      simp
    · change G.map f ≫ _ ≫ _ = (_ ≫ _) ≫ (𝟙_ C.carrier ⊴ₗ G.map f)
      rw [Category.assoc, ← nr, ← G.map_comp_assoc, ← G.map_comp_assoc]
      simp
    · have h := hunit b
      rw [← hg, nl, ← cancel_epi (G.map (λₗ (j.obj b)).inv), ← G.map_comp_assoc,
        Iso.inv_hom_id, G.map_id, Category.id_comp, ← Category.assoc, cancel_mono] at h
      exact h.symm
  have hi (c : C.carrier) (m : M.carrier) : IsIso (δ' c m) :=
    inferInstanceAs (IsIso ((η.app c).hom.app m))
  let inst : G.LeftLinear C.carrier :=
    { δₗ := δ'
      δₗ_naturality_left := nl
      δₗ_naturality_right := nr
      δₗ_associativity := assoc
      δₗ_unitality_inv := unit
      μₗ := fun c m => inv (δ' c m)
      μₗ_naturality_left := fun f d => by simp [← reassoc_of% nl f d]
      μₗ_naturality_right := fun c _ _ f => by simp [← reassoc_of% nr c f]
      μₗ_associativity := fun c c' d => by
        rw [← cancel_epi (δ' (c ⊗ c') d), IsIso.hom_inv_id_assoc, reassoc_of% assoc]
        simp
      μₗ_unitality := fun d => by
        rw [IsIso.eq_inv_comp, ← cancel_epi (G.map (λₗ d).inv), ← reassoc_of% (unit d)]
        simp [← Functor.map_comp]
      μₗ_comp_δₗ := fun c d => IsIso.inv_hom_id _
      δₗ_comp_μₗ := fun c d => IsIso.hom_inv_id _ }
  exact ⟨inst, hg⟩

/-- Isomorphisms on generators which are natural there extend to right lineators, coherent as
soon as they are coherent on generators. -/
theorem exists_rightLinear [MonoidalCategory ℰ] {e : ℰ ⥤ D.carrier} [e.Monoidal]
    (he : IsCompactDense e)
    (θ : ∀ a b, G.obj (j.obj b ⊙ᵣ e.obj a) ≅ G.obj (j.obj b) ⊙ᵣ e.obj a)
    (n₁ : ∀ {a a'} (f : a ⟶ a') b, G.map (j.obj b ⊴ᵣ e.map f) ≫ (θ a' b).hom =
      (θ a b).hom ≫ (G.obj (j.obj b) ⊴ᵣ e.map f))
    (n₂ : ∀ a {b b'} (f : b ⟶ b'), G.map (j.map f ⊵ᵣ e.obj a) ≫ (θ a b').hom =
      (θ a b).hom ≫ (G.map (j.map f) ⊵ᵣ e.obj a))
    (hassoc : ∀ δ' : ∀ (m : M.carrier) (c : D.carrier), G.obj (m ⊙ᵣ c) ⟶ G.obj m ⊙ᵣ c,
      (∀ m {c c'} (f : c ⟶ c'), G.map (m ⊴ᵣ f) ≫ δ' m c' = δ' m c ≫ (G.obj m ⊴ᵣ f)) →
      (∀ {m m'} (f : m ⟶ m') c, G.map (f ⊵ᵣ c) ≫ δ' m' c = δ' m c ≫ (G.map f ⊵ᵣ c)) →
      (∀ a b, δ' (j.obj b) (e.obj a) = (θ a b).hom) → ∀ a a' b,
        δ' (j.obj b) (e.obj a ⊗ e.obj a') ≫ (αᵣ _ _ _).hom =
          G.map (αᵣ (j.obj b) (e.obj a) (e.obj a')).hom ≫ δ' (j.obj b ⊙ᵣ e.obj a) (e.obj a') ≫
            (δ' (j.obj b) (e.obj a) ⊵ᵣ e.obj a'))
    (hunit : ∀ b, G.map (j.obj b ⊴ᵣ ε e) ≫ (θ (𝟙_ ℰ) b).hom =
      G.map (ρᵣ (j.obj b)).hom ≫ (ρᵣ (G.obj (j.obj b))).inv ≫ (G.obj (j.obj b) ⊴ᵣ ε e)) :
    ∃ _ : G.RightLinear D.carrier, ∀ a b, δᵣ G (j.obj b) (e.obj a) = (θ a b).hom := by
  let A := MonoidalRightAction.curriedAction D.carrier M.carrier
  let A' := MonoidalRightAction.curriedAction D.carrier N.carrier
  have p₂ (x : D.carrier) : PreservesColimitsOfSize.{u, u} (A.obj x ⋙ G) :=
    have := (M.rightAction_bilinear.1 x).2.2
    inferInstance
  have p₁ (y : M.carrier) : PreservesColimitsOfSize.{u, u} (A.flip.obj y ⋙ G) :=
    have := (M.rightAction_bilinear.2 y).2.2
    inferInstance
  obtain ⟨η, hη⟩ := exists_natIso₂ he hj (A ⋙ (Functor.whiskeringRight _ _ _).obj G)
    (A' ⋙ (Functor.whiskeringLeft _ _ _).obj G) p₂ p₁
    (fun x => have := (N.rightAction_bilinear.1 x).2.2
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (G ⋙ A'.obj x)))
    (fun y => have := (N.rightAction_bilinear.2 (G.obj y)).2.2
      inferInstanceAs (PreservesColimitsOfSize.{u, u} (A'.flip.obj (G.obj y))))
    θ n₁ n₂
  let δ' (m : M.carrier) (c : D.carrier) : G.obj (m ⊙ᵣ c) ⟶ G.obj m ⊙ᵣ c := (η.hom.app c).app m
  have nl m {c c'} (f : c ⟶ c') : G.map (m ⊴ᵣ f) ≫ δ' m c' = δ' m c ≫ (G.obj m ⊴ᵣ f) :=
    congr_app (η.hom.naturality f) m
  have nr {m m'} (f : m ⟶ m') c : G.map (f ⊵ᵣ c) ≫ δ' m' c = δ' m c ≫ (G.map f ⊵ᵣ c) :=
    (η.hom.app c).naturality f
  have hg (a b) : δ' (j.obj b) (e.obj a) = (θ a b).hom := hη a b
  have assoc (m : M.carrier) (c c' : D.carrier) : δ' m (c ⊗ c') ≫ (αᵣ _ _ _).hom =
      G.map (αᵣ m c c').hom ≫ δ' (m ⊙ᵣ c) c' ≫ (δ' m c ⊵ᵣ c') := by
    have := p₂ (c ⊗ c')
    have : PreservesFilteredColimitsOfSize.{u, u} (A.obj (c ⊗ c') ⋙ G) :=
      ⟨fun J _ _ ↦ inferInstance⟩
    refine family_ext hj (A.obj (c ⊗ c') ⋙ G) (G ⋙ A'.obj c ⋙ A'.obj c')
      (fun m => δ' m (c ⊗ c') ≫ (αᵣ _ _ _).hom)
      (fun m => G.map (αᵣ m c c').hom ≫ δ' (m ⊙ᵣ c) c' ≫ (δ' m c ⊵ᵣ c'))
      (fun {m m'} f => ?_) (fun {m m'} f => ?_) (fun b => ?_) m
    · change G.map (f ⊵ᵣ (c ⊗ c')) ≫ δ' m' (c ⊗ c') ≫ (αᵣ (G.obj m') c c').hom =
        (δ' m (c ⊗ c') ≫ (αᵣ (G.obj m) c c').hom) ≫ ((G.map f ⊵ᵣ c) ⊵ᵣ c')
      rw [reassoc_of% nr, MonoidalRightAction.actionHomLeft_tensor]
      simp
    · change G.map (f ⊵ᵣ (c ⊗ c')) ≫ G.map (αᵣ m' c c').hom ≫ δ' (m' ⊙ᵣ c) c' ≫
          (δ' m' c ⊵ᵣ c') = (G.map (αᵣ m c c').hom ≫ δ' (m ⊙ᵣ c) c' ≫ (δ' m c ⊵ᵣ c')) ≫
        ((G.map f ⊵ᵣ c) ⊵ᵣ c')
      rw [← G.map_comp_assoc, MonoidalRightAction.actionHomLeft_tensor]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, G.map_comp,
        ← MonoidalRightAction.comp_actionHomLeft, ← nr]
      rw [reassoc_of% nr, MonoidalRightAction.comp_actionHomLeft]
    · have pb := p₁ (j.obj b)
      refine family_ext₂ he he
        (curriedTensor D.carrier ⋙ (Functor.whiskeringRight _ _ _).obj (A.flip.obj (j.obj b) ⋙ G))
        ((A'.flip.obj (G.obj (j.obj b))) ⋙ A'.flip)
        (fun x => ?_) (fun y => ?_) (fun x y => δ' (j.obj b) (x ⊗ y) ≫ (αᵣ _ _ _).hom)
        (fun x y => G.map (αᵣ (j.obj b) x y).hom ≫ δ' (j.obj b ⊙ᵣ x) y ≫
          (δ' (j.obj b) x ⊵ᵣ y))
        (fun {x x'} f y => ?_) (fun x {y y'} f => ?_) (fun {x x'} f y => ?_)
        (fun x {y y'} f => ?_) (fun a a' => hassoc δ' nl nr hg a a' b) c c'
      · have := (D.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x).2.2
        exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
          ((curriedTensor D.carrier).obj x ⋙ A.flip.obj (j.obj b) ⋙ G))
      · have := (D.isPrTensor.isCocontinuousBilinear_curriedTensor.2 y).2.2
        exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
          ((curriedTensor D.carrier).flip.obj y ⋙ A.flip.obj (j.obj b) ⋙ G))
      · change G.map (j.obj b ⊴ᵣ (f ▷ y)) ≫ δ' (j.obj b) (x' ⊗ y) ≫ (αᵣ _ x' y).hom =
          (δ' (j.obj b) (x ⊗ y) ≫ (αᵣ _ x y).hom) ≫ ((G.obj (j.obj b) ⊴ᵣ f) ⊵ᵣ y)
        rw [reassoc_of% nl, MonoidalRightAction.actionHomRight_whiskerRight]
        simp
      · change G.map (j.obj b ⊴ᵣ (x ◁ f)) ≫ δ' (j.obj b) (x ⊗ y') ≫ (αᵣ _ x y').hom =
          (δ' (j.obj b) (x ⊗ y) ≫ (αᵣ _ x y).hom) ≫ ((G.obj (j.obj b) ⊙ᵣ x) ⊴ᵣ f)
        rw [reassoc_of% nl, MonoidalRightAction.whiskerRight_actionHomLeft]
        simp
      · change G.map (j.obj b ⊴ᵣ (f ▷ y)) ≫ G.map (αᵣ (j.obj b) x' y).hom ≫
            δ' (j.obj b ⊙ᵣ x') y ≫ (δ' (j.obj b) x' ⊵ᵣ y) =
          (G.map (αᵣ (j.obj b) x y).hom ≫ δ' (j.obj b ⊙ᵣ x) y ≫ (δ' (j.obj b) x ⊵ᵣ y)) ≫
            ((G.obj (j.obj b) ⊴ᵣ f) ⊵ᵣ y)
        rw [← G.map_comp_assoc, MonoidalRightAction.actionHomRight_whiskerRight]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, G.map_comp,
          ← MonoidalRightAction.comp_actionHomLeft, ← nl]
        rw [reassoc_of% nr, MonoidalRightAction.comp_actionHomLeft]
      · change G.map (j.obj b ⊴ᵣ (x ◁ f)) ≫ G.map (αᵣ (j.obj b) x y').hom ≫
            δ' (j.obj b ⊙ᵣ x) y' ≫ (δ' (j.obj b) x ⊵ᵣ y') =
          (G.map (αᵣ (j.obj b) x y).hom ≫ δ' (j.obj b ⊙ᵣ x) y ≫ (δ' (j.obj b) x ⊵ᵣ y)) ≫
            ((G.obj (j.obj b) ⊙ᵣ x) ⊴ᵣ f)
        rw [← G.map_comp_assoc, MonoidalRightAction.whiskerRight_actionHomLeft]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, G.map_comp]
        rw [reassoc_of% nl, MonoidalRightAction.action_exchange]
  have unit (m : M.carrier) : (ρᵣ (G.obj m)).inv =
      G.map (ρᵣ m).inv ≫ δ' m (𝟙_ D.carrier) := by
    have : PreservesFilteredColimitsOfSize.{u, u} G := ⟨fun J _ _ ↦ inferInstance⟩
    refine family_ext hj G (G ⋙ A'.obj (𝟙_ D.carrier)) (fun m => (ρᵣ (G.obj m)).inv)
      (fun m => G.map (ρᵣ m).inv ≫ δ' m (𝟙_ D.carrier)) (fun {m m'} f => ?_)
      (fun {m m'} f => ?_) (fun b => ?_) m
    · change G.map f ≫ _ = _ ≫ (G.map f ⊵ᵣ 𝟙_ D.carrier)
      simp
    · change G.map f ≫ _ ≫ _ = (_ ≫ _) ≫ (G.map f ⊵ᵣ 𝟙_ D.carrier)
      rw [Category.assoc, ← nr, ← G.map_comp_assoc, ← G.map_comp_assoc]
      simp
    · have h := hunit b
      rw [← hg, nl, ← cancel_epi (G.map (ρᵣ (j.obj b)).inv), ← G.map_comp_assoc,
        Iso.inv_hom_id, G.map_id, Category.id_comp, ← Category.assoc, cancel_mono] at h
      exact h.symm
  have hi (m : M.carrier) (c : D.carrier) : IsIso (δ' m c) :=
    inferInstanceAs (IsIso ((η.app c).hom.app m))
  let inst : G.RightLinear D.carrier :=
    { δᵣ := δ'
      δᵣ_naturality_right := nl
      δᵣ_naturality_left := nr
      δᵣ_associativity := assoc
      δᵣ_unitality_inv := unit
      μᵣ := fun m c => inv (δ' m c)
      μᵣ_naturality_right := fun d _ _ f => by simp [← reassoc_of% nl d f]
      μᵣ_naturality_left := fun f c => by simp [← reassoc_of% nr f c]
      μᵣ_associativity := fun d c c' => by
        rw [← cancel_epi (δ' d (c ⊗ c')), IsIso.hom_inv_id_assoc, reassoc_of% assoc]
        simp
      μᵣ_unitality := fun d => by
        rw [IsIso.eq_inv_comp, ← cancel_epi (G.map (ρᵣ d).inv), ← reassoc_of% (unit d)]
        simp [← Functor.map_comp]
      μᵣ_comp_δᵣ := fun d c => IsIso.inv_hom_id _
      δᵣ_comp_μᵣ := fun d c => IsIso.hom_inv_id _ }
  exact ⟨inst, hg⟩

end BraidedDualizability.BrTensModel.Small
