/-
Two module categories with a common restriction are equivalent.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Restriction
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.PairLinearLeft
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.Transported

/-!
# Restrictions reflect equivalences

* `BraidedDualizability.AdjointOne.exists_leftLinear_of_restriction`: left module categories over
  a composite with restrictions to the same bimodule are linearly equivalent.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} {G : CentralAlgebra B A} {K : CentralAlgebra B B}
  {h : CentralAlgebra.MopPairing C G} {γ : CentralAlgebraComposition G D K}
  {J : CenteredBimodule D C}
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction K.carrier N]
  {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction K.carrier N']

/-- Left module categories over a composite with restrictions to the same bimodule are equivalent,
linearly over the composite. -/
theorem exists_leftLinear_of_restriction [IsLocallyPresentable.{v} N']
    (r : Restriction h γ J N) (r' : Restriction h γ J N')
    (hN : ∀ n : N, IsCocontinuousLinear k (MonoidalLeftAction.actionRight K.carrier n))
    (hN' : ∀ n : N', IsCocontinuousLinear k (MonoidalLeftAction.actionRight K.carrier n)) :
    ∃ Ψ : N ⥤ N', Ψ.IsEquivalence ∧ IsCocontinuousLinear k Ψ ∧
      Nonempty (Ψ.LeftLinear K.carrier) := by
  let Φ := r.functor
  let Φ' := r'.functor
  let Ψ := Φ.asEquivalence.inverse ⋙ Φ'
  have hΨ : IsCocontinuousLinear k Ψ := by
    obtain ⟨_, _, _⟩ := r.cocontinuous
    obtain ⟨_, _, _⟩ := r'.cocontinuous
    have : Φ.asEquivalence.functor.Additive := r.cocontinuous.additive
    have : Φ.asEquivalence.functor.Linear k := r.cocontinuous.linear
    have : Φ.asEquivalence.inverse.Additive := Φ.asEquivalence.inverse_additive
    exact ⟨inferInstanceAs (Φ.asEquivalence.inverse ⋙ Φ').Additive,
      inferInstanceAs ((Φ.asEquivalence.inverse ⋙ Φ').Linear k),
      inferInstanceAs (Limits.PreservesColimitsOfSize.{v, v} (Φ.asEquivalence.inverse ⋙ Φ'))⟩
  refine ⟨Ψ, inferInstance, hΨ, ?_⟩
  let _ := restrictLeftAction h.functor J.carrier
  let _ := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N
  let _ := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N'
  let _ := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N
  let _ := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N'
  obtain ⟨μg, hg⟩ := exists_leftLinear_transported Φ Φ' r.fstLinear r'.fstLinear
  obtain ⟨μd, hd⟩ := exists_leftLinear_transported Φ Φ' r.sndLinear r'.sndLinear
  let _ := μg
  let _ := μd
  let _ := r.fstLinear
  let _ := r.sndLinear
  let _ := r'.fstLinear
  let _ := r'.sndLinear
  let P (g : G.carrier) : K.carrier := γ.proj.obj (g, 𝟙_ D.carrier)
  let Q (d : D.carrier) : K.carrier := γ.proj.obj (𝟙_ G.carrier, d)
  let J₁ (g : G.carrier) (n : N) : P g ⊙ₗ Ψ.obj n ≅ Ψ.obj (P g ⊙ₗ n) :=
    Functor.LeftLinear.μₗIso Ψ g n
  let J₂ (d : D.carrier) (n : N) : Q d ⊙ₗ Ψ.obj n ≅ Ψ.obj (Q d ⊙ₗ n) :=
    Functor.LeftLinear.μₗIso Ψ d n
  have n₁ : ∀ (g : G.carrier) {n n' : N} (f : n ⟶ n'),
      P g ⊴ₗ Ψ.map f ≫ (J₁ g n').hom = (J₁ g n).hom ≫ Ψ.map (P g ⊴ₗ f) :=
    fun g _ _ f ↦ μₗ_naturality_right Ψ g f
  have n₂ : ∀ (d : D.carrier) {n n' : N} (f : n ⟶ n'),
      Q d ⊴ₗ Ψ.map f ≫ (J₂ d n').hom = (J₂ d n).hom ≫ Ψ.map (Q d ⊴ₗ f) :=
    fun d _ _ f ↦ μₗ_naturality_right Ψ d f
  have T₁ : ∀ g : G.carrier, IsTransported (X := K.carrier) (x := P g) (inverseCompIso Φ Φ')
      (a := fun z : J.carrier ↦ g ⊙ₗ z) (fun z ↦ μₗ Φ g z) (fun z ↦ μₗ Φ' g z)
      (fun n ↦ (J₁ g n).hom) := hg
  have T₂ : ∀ d : D.carrier, IsTransported (X := K.carrier) (x := Q d) (inverseCompIso Φ Φ')
      (a := fun z : J.carrier ↦ d ⊙ₗ z) (fun z ↦ μₗ Φ d z) (fun z ↦ μₗ Φ' d z)
      (fun n ↦ (J₂ d n).hom) := hd
  have hswap : ∀ (g : G.carrier) (d : D.carrier), IsLeftCompatible (X := K.carrier)
      (leftTensorComparison (fun n ↦ (J₁ g n).hom) (fun n ↦ (J₂ d n).hom))
      (leftTensorComparison (fun n ↦ (J₂ d n).hom) (fun n ↦ (J₁ g n).hom))
      (factorExchange γ g d).hom := fun g d ↦ by
    refine IsTransported.isLeftCompatible
      (ρ := fun z : J.carrier ↦ (MonoidalLeftAction.actionAssocIso (C := K.carrier) _ _
        (Φ.obj z)).hom ≫ MonoidalLeftAction.actionHomRight (C := K.carrier) (Q d) (μₗ Φ g z) ≫
          μₗ Φ d (g ⊙ₗ z : J.carrier))
      (w := fun z : J.carrier ↦ (BimoduleCategory.middle k d z (h.functor.obj g).unmop).hom)
      (fun z ↦ IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso'
        ((MonoidalLeftAction.actionLeft N (Q d)).mapIso
          (Functor.LeftLinear.μₗIso Φ g z)).isIso_hom
        (Functor.LeftLinear.μₗIso Φ d (g ⊙ₗ z : J.carrier)).isIso_hom))
      ((T₁ g).tensor (fun f ↦ n₁ g f) (T₂ d)) ((T₂ d).tensor (fun f ↦ n₂ d f) (T₁ g))
      (fun f ↦ leftTensorComparison_naturality (n₁ g) (n₂ d) f)
      (fun f ↦ leftTensorComparison_naturality (n₂ d) (n₁ g) f) (fun z ↦ ?_) (fun z ↦ ?_)
    · refine (Eq.symm ((congrArg (_ ≫ ·) (r.exchange g d z)).trans
        (Iso.hom_inv_id_assoc _ _))).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    · refine (Eq.symm ((congrArg (_ ≫ ·) (r'.exchange g d z)).trans
        (Iso.hom_inv_id_assoc _ _))).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  have hmid : ∀ a, IsLeftCompatible (X := K.carrier)
      (fun n ↦ (J₁ (G.rightFunctor.obj a) n).hom) (fun n ↦ (J₂ (D.leftFunctor.obj a) n).hom)
      (γ.middle.hom.app a) := fun a ↦
    IsTransported.isLeftCompatible (u := γ.middle.hom.app a)
      (J := fun n ↦ (J₁ (G.rightFunctor.obj a) n).hom)
      (J' := fun n ↦ (J₂ (D.leftFunctor.obj a) n).hom)
      (w := fun z : J.carrier ↦ z ⊴ᵣ (h.rightIso.hom.app a).unmop ≫
        (J.centeredLeft.iso a z).inv)
      (fun z ↦ (Functor.LeftLinear.μₗIso Φ (D.leftFunctor.obj a) z).isIso_hom)
      (T₁ (G.rightFunctor.obj a)) (T₂ (D.leftFunctor.obj a))
      (fun f ↦ n₁ (G.rightFunctor.obj a) f) (fun f ↦ n₂ (D.leftFunctor.obj a) f)
      (fun z ↦ r.middle a z) (fun z ↦ r'.middle a z)
  -- the tensor comparisons for the pairs, read over the composite
  let _ := restrictLeftAction γ.proj N
  let _ := restrictLeftAction γ.proj N'
  have hT : ∀ (p q : G.carrier × D.carrier) (I : ∀ n, γ.proj.obj p ⊙ₗ Ψ.obj n ⟶
        Ψ.obj (γ.proj.obj p ⊙ₗ n)) (I' : ∀ n, γ.proj.obj q ⊙ₗ Ψ.obj n ⟶
        Ψ.obj (γ.proj.obj q ⊙ₗ n)),
      IsLeftCompatible (X := K.carrier)
        (leftTensorComparison (X := G.carrier × D.carrier) (x := p) (y := q) I I')
        (leftTensorComparison (X := K.carrier) I I') (δ γ.proj p q) := fun p q I I' n ↦ by
    simp only [leftTensorComparison, Category.assoc]
    change _ = (MonoidalLeftAction.actionHomLeft (C := K.carrier) (δ γ.proj p q) (Ψ.obj n) ≫
      (MonoidalLeftAction.actionAssocIso (C := K.carrier) _ _ (Ψ.obj n)).hom) ≫ _
    simp [← Functor.map_comp]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg Ψ.map ?_))))
    change _ = ((MonoidalLeftAction.actionAssocIso (C := K.carrier) _ _ n).inv ≫
      MonoidalLeftAction.actionHomLeft (C := K.carrier) (μ γ.proj p q) n) ≫ _
    simp [← MonoidalLeftAction.comp_actionHomLeft]
  have hp := exists_leftLinear_pairs (C := G.carrier) (D := D.carrier) (Z := N)
    (Z' := N') (H := Ψ) J₁ J₂ (fun g {n n'} f ↦ n₁ g f) (fun d {n n'} f ↦ n₂ d f)
    (fun {g g'} f n ↦ μₗ_naturality_left Ψ f n) (fun {d d'} f n ↦ μₗ_naturality_left Ψ f n)
  specialize hp (fun g g' ↦ by
    have e : δ (inclLeft G.carrier D.carrier ⋙ γ.proj) g g' =
        γ.proj.map (𝟙 (g ⊗ g') ×ₘ (λ_ (𝟙_ D.carrier)).inv) ≫
          δ γ.proj (g, 𝟙_ D.carrier) (g', 𝟙_ D.carrier) := by
      rw [Functor.OplaxMonoidal.comp_δ]
      exact congrArg (fun q ↦ γ.proj.map q ≫ _)
        (Prod.hom_ext (Functor.prod'_δ_fst _ _ _ _) (Functor.prod'_δ_snd _ _ _ _))
    have := (isLeftCompatible_δ _ μg g g').comp
      (IsLeftCompatible.inv (e := (Functor.Monoidal.μIso γ.proj _ _).symm)
        (hT (g, 𝟙_ D.carrier) (g', 𝟙_ D.carrier) (fun n ↦ (J₁ g n).hom) fun n ↦ (J₁ g' n).hom))
    refine (congrArg (IsLeftCompatible (X := K.carrier) _ _) ?_).mp this
    refine (congrArg (· ≫ μ γ.proj _ _) e).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    erw [Functor.Monoidal.δ_μ, Category.comp_id])
  specialize hp (fun d d' ↦ by
    have e : δ (inclRight G.carrier D.carrier ⋙ γ.proj) d d' =
        γ.proj.map ((λ_ (𝟙_ G.carrier)).inv ×ₘ 𝟙 (d ⊗ d')) ≫
          δ γ.proj (𝟙_ G.carrier, d) (𝟙_ G.carrier, d') := by
      rw [Functor.OplaxMonoidal.comp_δ]
      exact congrArg (fun q ↦ γ.proj.map q ≫ _)
        (Prod.hom_ext (Functor.prod'_δ_fst _ _ _ _) (Functor.prod'_δ_snd _ _ _ _))
    have := (isLeftCompatible_δ _ μd d d').comp
      (IsLeftCompatible.inv (e := (Functor.Monoidal.μIso γ.proj _ _).symm)
        (hT (𝟙_ G.carrier, d) (𝟙_ G.carrier, d') (fun n ↦ (J₂ d n).hom) fun n ↦ (J₂ d' n).hom))
    refine (congrArg (IsLeftCompatible (X := K.carrier) _ _) ?_).mp this
    refine (congrArg (· ≫ μ γ.proj _ _) e).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    erw [Functor.Monoidal.δ_μ, Category.comp_id])
  specialize hp (fun n ↦ by
    have e : η (inclLeft G.carrier D.carrier ⋙ γ.proj) = η γ.proj :=
      ((Functor.OplaxMonoidal.comp_η _ _).trans (congrArg (fun q ↦ γ.proj.map q ≫ _)
        (show η (inclLeft G.carrier D.carrier) = 𝟙 _ from
          Prod.hom_ext (Functor.prod'_η_fst _ _) (Functor.prod'_η_snd _ _)))).trans
        ((congrArg (· ≫ η γ.proj) (γ.proj.map_id _)).trans (Category.id_comp _))
    have hu := (congrArg (IsLeftCompatible (X := K.carrier) _ _) e).mp
      (isLeftCompatible_η _ μg) n
    change μₗ Ψ (𝟙_ G.carrier) n =
      (MonoidalLeftAction.actionHomLeft (C := K.carrier) (η γ.proj) (Ψ.obj n) ≫
        (MonoidalLeftAction.actionUnitIso (C := K.carrier) (Ψ.obj n)).hom) ≫
          Ψ.map ((MonoidalLeftAction.actionUnitIso (C := K.carrier) n).inv ≫
            MonoidalLeftAction.actionHomLeft (C := K.carrier) (ε γ.proj) n)
    refine (cancel_mono
      (Ψ.map (MonoidalLeftAction.actionHomLeft (C := K.carrier) (η γ.proj) n))).1 ?_
    refine hu.symm.trans (Eq.trans ?_ (Eq.symm ((Category.assoc _ _ _).trans
      (Category.assoc _ _ _))))
    refine congrArg (fun q ↦ _ ≫ q) (congrArg (fun q ↦ _ ≫ q) ?_)
    change Ψ.map _ = Ψ.map _ ≫ Ψ.map _
    rw [← Ψ.map_comp, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft,
      Functor.Monoidal.ε_η, MonoidalLeftAction.id_actionHomLeft, Category.comp_id])
  specialize hp (fun n ↦ by
    have e : η (inclRight G.carrier D.carrier ⋙ γ.proj) = η γ.proj :=
      ((Functor.OplaxMonoidal.comp_η _ _).trans (congrArg (fun q ↦ γ.proj.map q ≫ _)
        (show η (inclRight G.carrier D.carrier) = 𝟙 _ from
          Prod.hom_ext (Functor.prod'_η_fst _ _) (Functor.prod'_η_snd _ _)))).trans
        ((congrArg (· ≫ η γ.proj) (γ.proj.map_id _)).trans (Category.id_comp _))
    have hu := (congrArg (IsLeftCompatible (X := K.carrier) _ _) e).mp
      (isLeftCompatible_η _ μd) n
    change μₗ Ψ (𝟙_ D.carrier) n =
      (MonoidalLeftAction.actionHomLeft (C := K.carrier) (η γ.proj) (Ψ.obj n) ≫
        (MonoidalLeftAction.actionUnitIso (C := K.carrier) (Ψ.obj n)).hom) ≫
          Ψ.map ((MonoidalLeftAction.actionUnitIso (C := K.carrier) n).inv ≫
            MonoidalLeftAction.actionHomLeft (C := K.carrier) (ε γ.proj) n)
    refine (cancel_mono
      (Ψ.map (MonoidalLeftAction.actionHomLeft (C := K.carrier) (η γ.proj) n))).1 ?_
    refine hu.symm.trans (Eq.trans ?_ (Eq.symm ((Category.assoc _ _ _).trans
      (Category.assoc _ _ _))))
    refine congrArg (fun q ↦ _ ≫ q) (congrArg (fun q ↦ _ ≫ q) ?_)
    change Ψ.map _ = Ψ.map _ ≫ Ψ.map _
    rw [← Ψ.map_comp, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft,
      Functor.Monoidal.ε_η, MonoidalLeftAction.id_actionHomLeft, Category.comp_id])
  specialize hp (fun g d ↦ by
    have e : γ.proj.map (pairSwap g d).hom ≫ δ γ.proj (g, 𝟙_ D.carrier) (𝟙_ G.carrier, d) =
        δ γ.proj (𝟙_ G.carrier, d) (g, 𝟙_ D.carrier) ≫ (factorExchange γ g d).inv := by
      simp [factorExchange]
    have := (hT (𝟙_ G.carrier, d) (g, 𝟙_ D.carrier) (fun n ↦ (J₂ d n).hom)
      fun n ↦ (J₁ g n).hom).comp (hswap g d).inv
    rw [← e] at this
    have := this.comp (IsLeftCompatible.inv (e := (Functor.Monoidal.μIso γ.proj _ _).symm)
      (hT (g, 𝟙_ D.carrier) (𝟙_ G.carrier, d) (fun n ↦ (J₁ g n).hom) fun n ↦ (J₂ d n).hom))
    simp only [Category.assoc, Iso.symm_inv, Functor.Monoidal.μIso_hom, Functor.Monoidal.δ_μ,
      Category.comp_id] at this
    exact fun n ↦ this n)
  obtain ⟨μp, hp₁, hp₂⟩ := hp
  refine ⟨(exists_leftLinear_composite γ hΨ hN hN' μp fun a ↦ ?_).choose⟩
  simpa [hp₁, hp₂] using hmid a

end BraidedDualizability.AdjointOne

end
