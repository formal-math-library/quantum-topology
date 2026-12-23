/-
Two right module categories with a common restriction are equivalent.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Restriction
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.Transported
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.Unrestrict
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction

/-!
# Right restrictions reflect equivalences

* `BraidedDualizability.AdjointOne.exists_rightLinear_of_rightRestriction`: right module
  categories over a composite with restrictions to the same bimodule are linearly equivalent, when
  the pairing is an equivalence.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

section Restrict

/-- A functor linear over a restriction along a composite is linear over the iterated
restriction, with the same comparisons. -/
theorem exists_leftLinear_restrict_comp {E X Y : Type*} [Category E] [MonoidalCategory E]
    [Category X] [MonoidalCategory X] [Category Y] [MonoidalCategory Y] (F : E ⥤ X) [F.Monoidal]
    (R : X ⥤ Y) [R.Monoidal] {Z Z' : Type*} [Category Z] [Category Z'] [MonoidalLeftAction Y Z]
    [MonoidalLeftAction Y Z'] {H : Z ⥤ Z'}
    (r : letI := restrictLeftAction (F ⋙ R) Z
      letI := restrictLeftAction (F ⋙ R) Z'
      H.LeftLinear E) :
    letI := restrictLeftAction R Z
    letI := restrictLeftAction R Z'
    letI := restrictLeftAction F Z
    letI := restrictLeftAction F Z'
    ∃ μ : H.LeftLinear E, ∀ (a : E) (z : Z),
      (letI := μ; μₗ H a z) =
        letI := restrictLeftAction (F ⋙ R) Z
        letI := restrictLeftAction (F ⋙ R) Z'
        letI := r
        μₗ H a z := by
  let e (a : E) (z : Z) :=
    letI := restrictLeftAction (F ⋙ R) Z
    letI := restrictLeftAction (F ⋙ R) Z'
    letI := r
    Functor.LeftLinear.μₗIso H a z
  have hn₁ {a a' : E} (f : a ⟶ a') (z : Z) :=
    letI := restrictLeftAction (F ⋙ R) Z
    letI := restrictLeftAction (F ⋙ R) Z'
    letI := r
    μₗ_naturality_left H f z
  have hn₂ (a : E) {z z' : Z} (f : z ⟶ z') :=
    letI := restrictLeftAction (F ⋙ R) Z
    letI := restrictLeftAction (F ⋙ R) Z'
    letI := r
    μₗ_naturality_right H a f
  have hd : ∀ a b : E, R.map (δ F a b) ≫ δ R (F.obj a) (F.obj b) = δ (F ⋙ R) a b :=
    fun a b ↦ (Functor.OplaxMonoidal.comp_δ F R a b).symm
  let _ := restrictLeftAction R Z
  let _ := restrictLeftAction R Z'
  let _ := restrictLeftAction F Z
  let _ := restrictLeftAction F Z'
  refine ⟨leftLinearOfIso e hn₁ hn₂ (fun a b z ↦ ?_) (fun z ↦ ?_), fun _ _ ↦ rfl⟩
  · have h := letI := restrictLeftAction (F ⋙ R) Z
      letI := restrictLeftAction (F ⋙ R) Z'
      letI := r
      μₗ_associativity H a b z
    refine Eq.trans (congrArg (fun q ↦ _ ≫ H.map q) ?_) (h.trans (congrArg (· ≫ _) ?_))
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((MonoidalLeftAction.comp_actionHomLeft (C := Y) _ _ z).symm.trans
          (congrArg (fun q ↦ MonoidalLeftAction.actionHomLeft (C := Y) q z) (hd a b))))
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((MonoidalLeftAction.comp_actionHomLeft (C := Y) _ _ (H.obj z)).symm.trans
          (congrArg (fun q ↦ MonoidalLeftAction.actionHomLeft (C := Y) q (H.obj z))
            (hd a b))))).symm
  · have h := letI := restrictLeftAction (F ⋙ R) Z
      letI := restrictLeftAction (F ⋙ R) Z'
      letI := r
      μₗ_unitality (C := E) H z
    refine Eq.trans ?_ (h.trans (congrArg (fun q ↦ _ ≫ H.map q) ?_))
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((MonoidalLeftAction.comp_actionHomLeft (C := Y) _ _ (H.obj z)).symm.trans
          (congrArg (fun q ↦ MonoidalLeftAction.actionHomLeft (C := Y) q (H.obj z))
            (Functor.OplaxMonoidal.comp_η F R).symm)))
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((MonoidalLeftAction.comp_actionHomLeft (C := Y) _ _ z).symm.trans
          (congrArg (fun q ↦ MonoidalLeftAction.actionHomLeft (C := Y) q z)
            (Functor.OplaxMonoidal.comp_η F R).symm)))).symm

end Restrict

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {G D : CentralAlgebra B A} {K : CentralAlgebra A A}
  {h : CentralAlgebra.MopPairing C G} {γ : CentralAlgebraComposition C D K}
  {J : CenteredBimodule G D}
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalRightAction K.carrier N]
  {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalRightAction K.carrier N']

/-- Right module categories over a composite with restrictions to the same bimodule are
equivalent, linearly over the composite. -/
theorem exists_rightLinear_of_rightRestriction [h.functor.IsEquivalence]
    [IsLocallyPresentable.{v} N'] (r : RightRestriction h γ J N) (r' : RightRestriction h γ J N')
    (hN : ∀ n : N, IsCocontinuousLinear k (MonoidalRightAction.actionLeft K.carrier n))
    (hN' : ∀ n : N', IsCocontinuousLinear k (MonoidalRightAction.actionLeft K.carrier n)) :
    ∃ Ψ : N ⥤ N', Ψ.IsEquivalence ∧ IsCocontinuousLinear k Ψ ∧
      Nonempty (Ψ.RightLinear K.carrier) := by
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
  let W := C.carrier × D.carrier
  let _ := restrictRightAction γ.proj N
  let _ := restrictRightAction γ.proj N'
  let _ := pairLeftAction (D := D.carrier) h.functor N
  let _ := pairLeftAction (D := D.carrier) h.functor N'
  let _ := pairRightAction (C := C.carrier) (D := D.carrier) N
  let _ := pairRightAction (C := C.carrier) (D := D.carrier) N'
  let _ := r.sndLinear
  let _ := r'.sndLinear
  obtain ⟨μg, hg⟩ := exists_leftLinear_transported (C := G.carrier) Φ Φ' r.fstLinear r'.fstLinear
  obtain ⟨μd, hd⟩ := exists_leftLinear_transported (C := D.carrierᴹᵒᵖ) Φ Φ'
    (TensorCat.leftLinearMopOfRightLinear Φ) (TensorCat.leftLinearMopOfRightLinear Φ')
  obtain ⟨μg', hg'⟩ := exists_leftLinear_restrict_comp h.functor
    (mopMap (inclLeft C.carrier D.carrier)) μg
  let _ := restrictLeftAction (mopMap (inclLeft C.carrier D.carrier)) N
  let _ := restrictLeftAction (mopMap (inclLeft C.carrier D.carrier)) N'
  obtain ⟨μc, hc⟩ := exists_leftLinear_of_restrict (H := Ψ) h.functor μg'
  let _ := r.fstLinear
  let _ := r'.fstLinear
  let _ : Ψ.LeftLinear C.carrierᴹᵒᵖ := μc
  let _ : Ψ.LeftLinear D.carrierᴹᵒᵖ := μd
  let p₁ (c : C.carrier) : W := (c, 𝟙_ D.carrier)
  let p₂ (d : D.carrier) : W := (𝟙_ C.carrier, d)
  let J₁ (c : C.carrier) (n : N) : Ψ.obj n ⊙ᵣ p₁ c ≅ Ψ.obj (n ⊙ᵣ p₁ c) :=
    Functor.LeftLinear.μₗIso Ψ (mop c) n
  let J₂ (d : D.carrier) (n : N) : Ψ.obj n ⊙ᵣ p₂ d ≅ Ψ.obj (n ⊙ᵣ p₂ d) :=
    Functor.LeftLinear.μₗIso Ψ (mop d) n
  have n₁ : ∀ (c : C.carrier) {n n' : N} (f : n ⟶ n'),
      Ψ.map f ⊵ᵣ p₁ c ≫ (J₁ c n').hom = (J₁ c n).hom ≫ Ψ.map (f ⊵ᵣ p₁ c) :=
    fun c _ _ f ↦ μₗ_naturality_right Ψ (mop c) f
  have n₂ : ∀ (d : D.carrier) {n n' : N} (f : n ⟶ n'),
      Ψ.map f ⊵ᵣ p₂ d ≫ (J₂ d n').hom = (J₂ d n).hom ≫ Ψ.map (f ⊵ᵣ p₂ d) :=
    fun d _ _ f ↦ μₗ_naturality_right Ψ (mop d) f
  have m₁ : ∀ {c c' : C.carrier} (f : c ⟶ c'),
      IsRightCompatible (X := W) (fun n ↦ (J₁ c n).hom) (fun n ↦ (J₁ c' n).hom)
        ((f ×ₘ 𝟙 (𝟙_ D.carrier)) : p₁ c ⟶ p₁ c') := fun f n ↦ μₗ_naturality_left Ψ f.mop n
  have m₂ : ∀ {d d' : D.carrier} (f : d ⟶ d'),
      IsRightCompatible (X := W) (fun n ↦ (J₂ d n).hom) (fun n ↦ (J₂ d' n).hom)
        ((𝟙 (𝟙_ C.carrier) ×ₘ f) : p₂ d ⟶ p₂ d') := fun f n ↦ μₗ_naturality_left Ψ f.mop n
  have T₁ : ∀ g : G.carrier, IsTransported (X := Wᴹᵒᵖ) (x := mop (p₁ (h.functor.obj g).unmop))
      (inverseCompIso Φ Φ') (a := fun z : J.carrier ↦ g ⊙ₗ z) (fun z ↦ μₗ Φ g z)
      (fun z ↦ μₗ Φ' g z) (fun n ↦ (J₁ (h.functor.obj g).unmop n).hom) := fun g z ↦
    (hg g z).trans (congrArg (fun q ↦ q ≫ _) ((hg' g _).symm.trans (hc g _).symm))
  have T₂ : ∀ d : D.carrier, IsTransported (X := Wᴹᵒᵖ) (x := mop (p₂ d))
      (inverseCompIso Φ Φ') (a := fun z : J.carrier ↦ z ⊙ᵣ d)
      (fun z ↦ Functor.LaxRightLinear.μᵣ Φ z d) (fun z ↦ Functor.LaxRightLinear.μᵣ Φ' z d)
      (fun n ↦ (J₂ d n).hom) := fun d ↦ hd (mop d)
  -- the exchange on images of the pairing
  have hσ : ∀ (g : G.carrier) (d : D.carrier), IsRightCompatible (X := W)
      (rightTensorComparison (fun n ↦ (J₁ (h.functor.obj g).unmop n).hom) fun n ↦ (J₂ d n).hom)
      (rightTensorComparison (fun n ↦ (J₂ d n).hom) fun n ↦ (J₁ (h.functor.obj g).unmop n).hom)
      (pairSwap (h.functor.obj g).unmop d).symm.hom := fun g d ↦ by
    refine IsTransported.isLeftCompatible (X := Wᴹᵒᵖ)
      (u := (pairSwap (h.functor.obj g).unmop d).symm.hom.mop)
      (ρ := fun z : J.carrier ↦ (MonoidalRightAction.actionAssocIso (C := W) (Φ.obj z)
        (p₂ d) (p₁ (h.functor.obj g).unmop)).hom ≫
          Functor.LaxRightLinear.μᵣ Φ z d ⊵ᵣ p₁ (h.functor.obj g).unmop ≫ μₗ Φ g (z ⊙ᵣ d))
      (w := fun z : J.carrier ↦ (BimoduleCategory.middle k g z d).hom)
      (fun z ↦ IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso'
        ((MonoidalRightAction.actionRight N (p₁ (h.functor.obj g).unmop)).mapIso
          (Functor.RightLinear.μᵣIso Φ z d)).isIso_hom
        (Functor.LeftLinear.μₗIso Φ g (z ⊙ᵣ d : J.carrier)).isIso_hom))
      ((T₂ d).tensor (fun f ↦ n₂ d f) (T₁ g))
      ((T₁ g).tensor (fun f ↦ n₁ _ f) (T₂ d))
      (fun f ↦ rightTensorComparison_naturality (n₁ _) (n₂ d) f)
      (fun f ↦ rightTensorComparison_naturality (n₂ d) (n₁ _) f) (fun z ↦ ?_) (fun z ↦ ?_)
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (r.exchange g z d)).symm
      simp only [pairMiddle, actExchange, Category.assoc]
      exact (Iso.hom_inv_id_assoc _ _).symm
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (r'.exchange g z d)).symm
      simp only [pairMiddle, actExchange, Category.assoc]
      exact (Iso.hom_inv_id_assoc _ _).symm
  have hswap : ∀ (c : C.carrier) (d : D.carrier), IsRightCompatible (X := W)
      (rightTensorComparison (fun n ↦ (J₂ d n).hom) fun n ↦ (J₁ c n).hom)
      (rightTensorComparison (fun n ↦ (J₁ c n).hom) fun n ↦ (J₂ d n).hom)
      (pairSwap c d).hom := fun c d ↦ by
    let g := h.functor.asEquivalence.inverse.obj (mop c)
    let f : (h.functor.obj g).unmop ≅ c := (h.functor.asEquivalence.counitIso.app (mop c)).unmop
    let e : p₁ (h.functor.obj g).unmop ≅ p₁ c := f.prod (Iso.refl _)
    have hm : IsRightCompatible (X := W) (fun n ↦ (J₁ (h.functor.obj g).unmop n).hom)
        (fun n ↦ (J₁ c n).hom) e.hom := m₁ f.hom
    have := ((IsRightCompatible.inv (e := whiskerLeftIso (p₂ d) e)
      (hm.whiskerLeft (K := fun n ↦ (J₂ d n).hom))).comp (hσ g d).inv).comp
        (hm.whiskerRight (K := fun n ↦ (J₂ d n).hom) fun k ↦ n₂ d k)
    refine (congrArg (IsRightCompatible (X := W) _ _) (Prod.ext ?_ ?_)).mp this
    · change ((𝟙_ C.carrier ◁ f.inv) ≫ (λ_ _).hom ≫ (ρ_ _).inv) ≫ f.hom ▷ 𝟙_ C.carrier =
        (λ_ c).hom ≫ (ρ_ c).inv
      simp
    · change ((d ◁ 𝟙 (𝟙_ D.carrier)) ≫ (ρ_ d).hom ≫ (λ_ d).inv) ≫ 𝟙 (𝟙_ D.carrier) ▷ d =
        (ρ_ d).hom ≫ (λ_ d).inv
      simp
  obtain ⟨μp, hp₁, hp₂⟩ := exists_rightLinear_pairs (C := C.carrier) (D := D.carrier) (Z := N)
    (Z' := N') (H := Ψ) J₁ J₂ (fun c {n n'} f ↦ n₁ c f) (fun d {n n'} f ↦ n₂ d f)
    (fun {c c'} f ↦ m₁ f) (fun {d d'} f ↦ m₂ f)
    (fun c c' ↦ by
      have := isLeftCompatible_δ (mopMap (inclLeft C.carrier D.carrier)) μc (mop c') (mop c)
      rw [← (incl_δ (C := C.carrier) (D := D.carrier) c c' (𝟙_ _) (𝟙_ _)).1]
      exact this)
    (fun d d' ↦ by
      have := isLeftCompatible_δ (mopMap (inclRight C.carrier D.carrier)) μd (mop d') (mop d)
      rw [← (incl_δ (C := C.carrier) (D := D.carrier) (𝟙_ _) (𝟙_ _) d d').2]
      exact this)
    (fun n ↦ by
      have hu : IsRightCompatible (X := W) (fun n ↦ (J₁ (𝟙_ C.carrier) n).hom)
          (fun n ↦ (ρᵣ (Ψ.obj n)).hom ≫ Ψ.map (ρᵣ n).inv) (η (inclLeft C.carrier D.carrier)) :=
        isLeftCompatible_η (mopMap (inclLeft C.carrier D.carrier)) μc
      rw [(incl_η (C := C.carrier) (D := D.carrier)).1] at hu
      have hn := hu n
      erw [MonoidalRightAction.actionHomRight_id, Category.id_comp,
        MonoidalRightAction.actionHomRight_id, Ψ.map_id, Category.comp_id] at hn
      exact hn.symm)
    (fun n ↦ by
      have hu : IsRightCompatible (X := W) (fun n ↦ (J₂ (𝟙_ D.carrier) n).hom)
          (fun n ↦ (ρᵣ (Ψ.obj n)).hom ≫ Ψ.map (ρᵣ n).inv) (η (inclRight C.carrier D.carrier)) :=
        isLeftCompatible_η (mopMap (inclRight C.carrier D.carrier)) μd
      rw [(incl_η (C := C.carrier) (D := D.carrier)).2] at hu
      have hn := hu n
      erw [MonoidalRightAction.actionHomRight_id, Category.id_comp,
        MonoidalRightAction.actionHomRight_id, Ψ.map_id, Category.comp_id] at hn
      exact hn.symm)
    hswap
  refine ⟨(exists_rightLinear_composite γ hΨ hN hN' μp fun b ↦ ?_).choose⟩
  simp only [hp₁, hp₂]
  let e := γ.proj.mapIso ((inclLeft C.carrier D.carrier).mapIso (h.leftIso.app b).unmop)
  have hm : IsRightCompatible (X := K.carrier)
      (fun n ↦ (J₁ (h.functor.obj (G.leftFunctor.obj b)).unmop n).hom)
      (fun n ↦ (J₁ (C.rightFunctor.obj b) n).hom) e.hom := m₁ (h.leftIso.app b).unmop.hom
  have hf : IsRightCompatible (X := K.carrier)
      (fun n ↦ (J₁ (h.functor.obj (G.leftFunctor.obj b)).unmop n).hom)
      (fun n ↦ (J₂ (D.leftFunctor.obj b) n).hom) (e.hom ≫ γ.middle.hom.app b) :=
    IsTransported.isLeftCompatible (X := K.carrierᴹᵒᵖ) (u := (e.hom ≫ γ.middle.hom.app b).mop)
      (w := fun z : J.carrier ↦ (J.centeredLeft.iso b z).hom)
      (fun z ↦ (Functor.RightLinear.μᵣIso Φ z (D.leftFunctor.obj b)).isIso_hom)
      (T₁ (G.leftFunctor.obj b)) (T₂ (D.leftFunctor.obj b))
      (fun f ↦ n₁ _ f) (fun f ↦ n₂ _ f)
      (fun z ↦ (r.middle b z).symm) (fun z ↦ (r'.middle b z).symm)
  exact (congrArg (IsRightCompatible (X := K.carrier) _ _) (Iso.inv_hom_id_assoc e _)).mp
    (hm.inv.comp hf)

end BraidedDualizability.AdjointOne

end
