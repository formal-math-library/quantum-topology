import Canon.PrTensor.Presentation.Proofs.Model4.CompA.RestrictedRight

/-!
# Functors linear along compatible restrictions of left actions

Let a monoidal category `A` map to the two monoidal categories of a square that commutes up to a
monoidal isomorphism. A functor linear over the other side of the square, between left modules of
its two ends, is linear over `A` for the restricted actions, in either direction, and so are
comparisons of two such functors.

## Main definitions

* `BraidedDualizability.BrTensModel.leftLinearAlong`,
  `BraidedDualizability.BrTensModel.leftLinearBack`: the two directions.

## Main results

* `BraidedDualizability.BrTensModel.leftLinearAlong_unit`,
  `BraidedDualizability.BrTensModel.leftLinearAlong_counit`: comparisons stay linear.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
open Canon

namespace BraidedDualizability.BrTensModel

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {C' : Type u₂} [Category.{v₂} C'] [MonoidalCategory C']
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {M' : Type u₄} [Category.{v₄} M'] [MonoidalLeftAction C' M']
  {M : Type u₅} [Category.{v₅} M] [MonoidalLeftAction C M]
  {J : A ⥤ C'} [J.Monoidal] {K : C' ⥤ C} [K.Monoidal] {L : A ⥤ C} [L.Monoidal]
  (θ : J ⋙ K ≅ L) [NatTrans.IsMonoidal θ.hom]

omit [MonoidalLeftAction C' M'] in
/-- Acting by a tensor product of morphisms is acting by one and then by the other. -/
theorem actionHomLeft_tensor (x : M) {c c' d d' : C} (f : c ⟶ c') (g : d ⟶ d') :
    (f ⊗ₘ g) ⊵ₗ x ≫ (αₗ c' d' x).hom =
      (αₗ c d x).hom ≫ c ⊴ₗ (g ⊵ₗ x) ≫ f ⊵ₗ (d' ⊙ₗ x) := by
  rw [← MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionAssocIso_hom_naturality,
    MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_def]
  exact congrArg (_ ≫ ·) (MonoidalLeftAction.action_exchange _ _).symm

variable (F : M' ⥤ M)

/-- A functor linear over `C'` for the action restricted along `K` is linear over `A`. -/
@[instance_reducible]
def leftLinearAlong (hF : letI := restrictLeftAction K M; F.LeftLinear C') :
    letI := restrictLeftAction J M'
    letI := restrictLeftAction L M
    F.LeftLinear A :=
  letI := restrictLeftAction K M
  letI := hF
  letI := restrictLeftAction J M'
  letI := restrictLeftAction L M
  leftLinearOfIso
    (fun a m ↦ ((MonoidalLeftAction.actionRight C (F.obj m)).mapIso (θ.app a)).symm ≪≫
      Functor.LeftLinear.μₗIso F (J.obj a) m)
    (fun {a a'} f m ↦ by
      change L.map f ⊵ₗ F.obj m ≫ θ.inv.app a' ⊵ₗ F.obj m ≫ μₗ F (J.obj a') m =
        (θ.inv.app a ⊵ₗ F.obj m ≫ μₗ F (J.obj a) m) ≫ F.map (J.map f ⊵ₗ m)
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, θ.inv.naturality,
        MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc,
        ← μₗ_naturality_left F (J.map f) m]
      rfl)
    (fun a {m m'} f ↦ by
      change L.obj a ⊴ₗ F.map f ≫ θ.inv.app a ⊵ₗ F.obj m' ≫ μₗ F (J.obj a) m' =
        (θ.inv.app a ⊵ₗ F.obj m ≫ μₗ F (J.obj a) m) ≫ F.map (J.obj a ⊴ₗ f)
      rw [Category.assoc, ← μₗ_naturality_right F (J.obj a) f]
      exact (MonoidalLeftAction.action_exchange_assoc _ _ _).trans rfl)
    (fun a b m ↦ by
      change (θ.inv.app (a ⊗ b) ⊵ₗ F.obj m ≫ μₗ F (J.obj (a ⊗ b)) m) ≫
          F.map (δ J a b ⊵ₗ m ≫ (αₗ (J.obj a) (J.obj b) m).hom) =
        (δ L a b ⊵ₗ F.obj m ≫ (αₗ (L.obj a) (L.obj b) (F.obj m)).hom) ≫
          L.obj a ⊴ₗ (θ.inv.app b ⊵ₗ F.obj m ≫ μₗ F (J.obj b) m) ≫
            θ.inv.app a ⊵ₗ F.obj (J.obj b ⊙ₗ m) ≫ μₗ F (J.obj a) (J.obj b ⊙ₗ m)
      rw [F.map_comp, Category.assoc, ← reassoc_of% (μₗ_naturality_left F (δ J a b) m),
        μₗ_associativity]
      change θ.inv.app (a ⊗ b) ⊵ₗ F.obj m ≫ K.map (δ J a b) ⊵ₗ F.obj m ≫
          (δ K (J.obj a) (J.obj b) ⊵ₗ F.obj m ≫
              (αₗ (K.obj (J.obj a)) (K.obj (J.obj b)) (F.obj m)).hom) ≫
            K.obj (J.obj a) ⊴ₗ μₗ F (J.obj b) m ≫ μₗ F (J.obj a) (J.obj b ⊙ₗ m) = _
      simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, inv_app_δ,
        MonoidalLeftAction.comp_actionHomLeft_assoc]
      refine congrArg (_ ≫ ·) ?_
      rw [reassoc_of% (actionHomLeft_tensor (F.obj m) (θ.inv.app a) (θ.inv.app b))]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact (MonoidalLeftAction.action_exchange_assoc _ _ _).symm)
    (fun m ↦ by
      change η L ⊵ₗ F.obj m ≫ (λₗ (F.obj m)).hom =
        (θ.inv.app (𝟙_ A) ⊵ₗ F.obj m ≫ μₗ F (J.obj (𝟙_ A)) m) ≫
          F.map (η J ⊵ₗ m ≫ (λₗ m).hom)
      rw [F.map_comp, Category.assoc, ← reassoc_of% (μₗ_naturality_left F (η J) m),
        ← μₗ_unitality]
      change _ = θ.inv.app (𝟙_ A) ⊵ₗ F.obj m ≫ K.map (η J) ⊵ₗ F.obj m ≫
        η K ⊵ₗ F.obj m ≫ (λₗ (F.obj m)).hom
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, Category.assoc, inv_app_η])

variable (G : M ⥤ M')

/-- A functor back, linear over `C'` from the action restricted along `K`, is linear over
`A`. -/
@[instance_reducible]
def leftLinearBack (hG : letI := restrictLeftAction K M; G.LeftLinear C') :
    letI := restrictLeftAction L M
    letI := restrictLeftAction J M'
    G.LeftLinear A :=
  letI := restrictLeftAction K M
  letI := hG
  letI := restrictLeftAction J M'
  letI := restrictLeftAction L M
  leftLinearOfIso
    (fun a x ↦ Functor.LeftLinear.μₗIso G (J.obj a) x ≪≫
      G.mapIso ((MonoidalLeftAction.actionRight C x).mapIso (θ.app a)))
    (fun {a a'} f x ↦ by
      change J.map f ⊵ₗ G.obj x ≫ μₗ G (J.obj a') x ≫
          G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a') x) =
        (μₗ G (J.obj a) x ≫
          G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) x)) ≫
            G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (L.map f) x)
      rw [μₗ_naturality_left_assoc, Category.assoc, ← G.map_comp, ← G.map_comp]
      change μₗ G (J.obj a) x ≫ G.map
        (MonoidalLeftActionStruct.actionHomLeft (C := C) (K.map (J.map f)) x ≫
          MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a') x) = _
      rw [← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft]
      exact congrArg (fun t ↦ μₗ G (J.obj a) x ≫
        G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) t x)) (θ.hom.naturality f))
    (fun a {x x'} f ↦ by
      change J.obj a ⊴ₗ G.map f ≫ μₗ G (J.obj a) x' ≫
          G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) x') =
        (μₗ G (J.obj a) x ≫
          G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) x)) ≫
            G.map (MonoidalLeftActionStruct.actionHomRight (C := C) (L.obj a) f)
      rw [μₗ_naturality_right_assoc, Category.assoc, ← G.map_comp, ← G.map_comp]
      exact congrArg (fun t ↦ _ ≫ G.map t)
        (MonoidalLeftAction.action_exchange (C := C) (θ.hom.app a) f))
    (fun a b x ↦ by
      change (μₗ G (J.obj (a ⊗ b)) x ≫
            G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app (a ⊗ b)) x)) ≫
          G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (δ L a b) x ≫
            (MonoidalLeftActionStruct.actionAssocIso (C := C) (L.obj a) (L.obj b) x).hom) =
        (δ J a b ⊵ₗ G.obj x ≫ (αₗ (J.obj a) (J.obj b) (G.obj x)).hom) ≫
          J.obj a ⊴ₗ (μₗ G (J.obj b) x ≫
              G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app b) x)) ≫
            μₗ G (J.obj a) (MonoidalLeftActionStruct.actionObj (C := C) (L.obj b) x) ≫
              G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a)
                (MonoidalLeftActionStruct.actionObj (C := C) (L.obj b) x))
      simp only [Category.assoc, ← G.map_comp, MonoidalLeftAction.actionHomRight_comp,
        μₗ_naturality_right_assoc]
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hom_app_δ,
        MonoidalLeftAction.comp_actionHomLeft_assoc, G.map_comp,
        MonoidalLeftAction.comp_actionHomLeft_assoc]
      refine (comp_eq_comp (μₗ_naturality_left G (δ J a b) x) _).symm.trans
        (congrArg (_ ≫ ·) ?_)
      rw [actionHomLeft_tensor, ← Category.assoc (δ K _ _ ⊵ₗ x), G.map_comp]
      exact comp_eq_three (μₗ_associativity G (J.obj a) (J.obj b) x) _)
    (fun x ↦ by
      change η J ⊵ₗ G.obj x ≫ (λₗ (G.obj x)).hom =
        (μₗ G (J.obj (𝟙_ A)) x ≫
          G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app (𝟙_ A)) x)) ≫
          G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (η L) x ≫ (λₗ[C] x).hom)
      rw [Category.assoc, ← G.map_comp, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
        hom_app_η, MonoidalLeftAction.comp_actionHomLeft_assoc, G.map_comp, μₗ_unitality]
      exact comp_eq_comp (μₗ_naturality_left G (η J) x) _)

variable (hF : letI := restrictLeftAction K M; F.LeftLinear C')
  (hG : letI := restrictLeftAction K M; G.LeftLinear C')

/-- A linear comparison of a composite with the identity stays linear. -/
theorem leftLinearAlong_unit (τ : F ⋙ G ≅ 𝟭 M')
    (hτ : letI := restrictLeftAction K M; letI := hF; letI := hG
      ∀ (c : C') m, μₗ G c (F.obj m) ≫ G.map (μₗ F c m) ≫ τ.hom.app (c ⊙ₗ m) =
        c ⊴ₗ τ.hom.app m) :
    letI := restrictLeftAction J M'
    letI := restrictLeftAction L M
    letI := leftLinearAlong θ F hF
    letI := leftLinearBack θ G hG
    ∀ (a : A) m, μₗ G a (F.obj m) ≫ G.map (μₗ F a m) ≫ τ.hom.app (a ⊙ₗ m) =
      a ⊴ₗ τ.hom.app m := by
  let _ := restrictLeftAction K M
  let _ := hF
  let _ := hG
  intro a m
  change (μₗ G (J.obj a) (F.obj m) ≫
        G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) (F.obj m))) ≫
      G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.inv.app a) (F.obj m) ≫
        μₗ F (J.obj a) m) ≫ τ.hom.app (J.obj a ⊙ₗ m) = J.obj a ⊴ₗ τ.hom.app m
  rw [← hτ (J.obj a) m, Category.assoc, ← G.map_comp_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.hom_inv_id_app,
    show MonoidalLeftActionStruct.actionHomLeft (C := C) (𝟙 ((J ⋙ K).obj a)) (F.obj m) = 𝟙 _
      from MonoidalLeftAction.id_actionHomLeft _ _]
  exact congrArg (fun t ↦ μₗ G (J.obj a) (F.obj m) ≫ G.map t ≫ _) (Category.id_comp _)

/-- A linear comparison of the other composite with the identity stays linear. -/
theorem leftLinearAlong_counit (τ : G ⋙ F ≅ 𝟭 M)
    (hτ : letI := restrictLeftAction K M; letI := hF; letI := hG
      ∀ (c : C') x, μₗ F c (G.obj x) ≫ F.map (μₗ G c x) ≫ τ.hom.app (c ⊙ₗ x) =
        c ⊴ₗ τ.hom.app x) :
    letI := restrictLeftAction J M'
    letI := restrictLeftAction L M
    letI := leftLinearAlong θ F hF
    letI := leftLinearBack θ G hG
    ∀ (a : A) x, μₗ F a (G.obj x) ≫ F.map (μₗ G a x) ≫ τ.hom.app (a ⊙ₗ x) =
      a ⊴ₗ τ.hom.app x := by
  let _ := restrictLeftAction K M
  let _ := hF
  let _ := hG
  intro a x
  change (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.inv.app a) (F.obj (G.obj x)) ≫
        μₗ F (J.obj a) (G.obj x)) ≫
      F.map (μₗ G (J.obj a) x ≫
        G.map (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) x)) ≫
      τ.hom.app (MonoidalLeftActionStruct.actionObj (C := C) (L.obj a) x) =
    MonoidalLeftActionStruct.actionHomRight (C := C) (L.obj a) (τ.hom.app x)
  have n := τ.hom.naturality (MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) x)
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at n
  rw [F.map_comp, Category.assoc, Category.assoc, n]
  refine (congrArg (_ ≫ ·) (three_comp (hτ (J.obj a) x) _)).trans ?_
  change MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.inv.app a) (F.obj (G.obj x)) ≫
    MonoidalLeftActionStruct.actionHomRight (C := C) (K.obj (J.obj a)) (τ.hom.app x) ≫
      MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) x = _
  rw [show MonoidalLeftActionStruct.actionHomRight (C := C) (K.obj (J.obj a)) (τ.hom.app x) ≫
      MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) x =
      MonoidalLeftActionStruct.actionHomLeft (C := C) (θ.hom.app a) (F.obj (G.obj x)) ≫
        MonoidalLeftActionStruct.actionHomRight (C := C) (L.obj a) (τ.hom.app x) from
      MonoidalLeftAction.action_exchange (C := C) (θ.hom.app a) (τ.hom.app x),
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id_app,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

end BraidedDualizability.BrTensModel

end
