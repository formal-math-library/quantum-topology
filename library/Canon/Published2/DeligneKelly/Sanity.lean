/-
Tests for the tensor product of finitely many linear categories.
-/
import Canon.Published2.DeligneKelly
import Canon.Lemmas.PrOperad.Multilinear
import Canon.Lemmas.PrTensor.VectProduct
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Tests for `Published2.DeligneKelly`

* For two factors the notion is that of the Deligne–Kelly product; so the category of vector spaces
  is its own tensor square.
* The tensor product of no factor is the category of vector spaces, with the ground field; the zero
  vector space does not do instead.
* Tensor products are unique up to equivalence, and have all small colimits.
-/

namespace Published2.DeligneKellySanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite PrTensor
open Published2.DeligneKelly

universe u

section TwoFactors

variable {k : Type u} [Field k] {C : Fin 2 → Type (u + 1)} [∀ i, Category.{u} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

variable (C) in
/-- A family of two objects as a pair. -/
def pairing : (∀ i, C i) ⥤ C 0 × C 1 :=
  (Pi.eval C 0).prod' (Pi.eval C 1)

instance : (pairing C).IsEquivalence where
  faithful := ⟨fun h => funext fun i => match i with
    | 0 => congrArg Prod.fst h
    | 1 => congrArg Prod.snd h⟩
  full := ⟨fun f => ⟨fun i => match i with | 0 => f.1 | 1 => f.2, rfl⟩⟩
  essSurj := ⟨fun x => ⟨fun i => match i with | 0 => x.1 | 1 => x.2, ⟨Iso.refl _⟩⟩⟩

variable (C P) in
/-- Functors of two variables as functors out of the product of a family of two categories. -/
def twoVar : (C 0 ⥤ C 1 ⥤ P) ⥤ ((∀ i, C i) ⥤ P) :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (pairing C)

instance : (twoVar C P).IsEquivalence := by
  have : (Functor.uncurry : (C 0 ⥤ C 1 ⥤ P) ⥤ _).IsEquivalence :=
    Functor.currying.isEquivalence_functor
  unfold twoVar
  infer_instance

theorem isCocontinuousMultilinear_twoVar_iff [∀ i, Nonempty (C i)] (T : C 0 ⥤ C 1 ⥤ P) :
    IsCocontinuousMultilinear k ((twoVar C P).obj T) ↔ IsCocontinuousBilinear k T := by
  let e₀ (x : ∀ i, C i) : T.flip.obj (x 1) ≅ single x 0 ⋙ (twoVar C P).obj T :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => bifunctor_map_fst T f (x 1)
  let e₁ (x : ∀ i, C i) : T.obj (x 0) ≅ single x 1 ⋙ (twoVar C P).obj T :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => bifunctor_map_snd T (x 0) f
  let pair (a : C 0) (b : C 1) : ∀ i, C i := fun i => match i with | 0 => a | 1 => b
  constructor
  · refine fun h => ⟨fun a => ?_, fun b => ?_⟩
    · obtain ⟨b⟩ := (inferInstance : Nonempty (C 1))
      obtain ⟨h₁, h₂, h₃⟩ := h 1 (pair a b)
      have e := (e₁ (pair a b)).symm
      exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
    · obtain ⟨a⟩ := (inferInstance : Nonempty (C 0))
      obtain ⟨h₁, h₂, h₃⟩ := h 0 (pair a b)
      have e := (e₀ (pair a b)).symm
      exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
  · refine fun h => isCocontinuousMultilinear_of_forall_iso k _ fun i x => ?_
    match i with
    | 0 =>
      obtain ⟨h₁, h₂, h₃⟩ := h.2 (x 1)
      exact ⟨_, h₁, h₂, h₃, ⟨e₀ x⟩⟩
    | 1 =>
      obtain ⟨h₁, h₂, h₃⟩ := h.1 (x 0)
      exact ⟨_, h₁, h₂, h₃, ⟨e₁ x⟩⟩

/-- For two factors the notion is that of the Deligne–Kelly product. -/
theorem isTensorProduct_twoVar_iff [∀ i, Nonempty (C i)] (T : C 0 ⥤ C 1 ⥤ P) :
    IsTensorProduct k ((twoVar C P).obj T) ↔ IsDeligneKellyProduct k T := by
  have key (hT : IsCocontinuousBilinear k T)
      (hT' : IsCocontinuousMultilinear k ((twoVar C P).obj T))
      (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] :
      (composition k L ((twoVar C P).obj T) hT').IsEquivalence ↔
        (postcompBilinear k L T hT).IsEquivalence := by
    have : (multilinearFunctors k C L).IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso k e⟩
    let Ψ : (cocontinuousBilinear k (C 0) (C 1) L).FullSubcategory ≌
        (multilinearFunctors k C L).FullSubcategory :=
      (twoVar C L).asEquivalence.congrFullSubcategory
        (funext fun F => propext (isCocontinuousMultilinear_twoVar_iff F))
    let e : postcompBilinear k L T hT ⋙ Ψ.functor ≅ composition k L ((twoVar C P).obj T) hT' :=
      NatIso.ofComponents (fun G => ObjectProperty.isoMk _ (NatIso.ofComponents
        (fun _ => Iso.refl _) fun _ => (Category.comp_id _).trans
          ((G.obj.map_comp _ _).symm.trans (Category.id_comp _).symm)))
        fun _ => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm))
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : (postcompBilinear k L T hT ⋙ Ψ.functor).IsEquivalence :=
        @Functor.isEquivalence_of_iso _ _ _ _ _ _ e.symm h
      exact Functor.isEquivalence_of_comp_right _ Ψ.functor
    · have : (postcompBilinear k L T hT ⋙ Ψ.functor).IsEquivalence := inferInstance
      exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ e this
  constructor
  · intro h
    have hT := (isCocontinuousMultilinear_twoVar_iff T).1 h.isMultilinear
    exact ⟨h.isLocallyPresentable, hT, fun L _ _ _ _ =>
      (key hT h.isMultilinear L).1 (h.isEquivalence L)⟩
  · intro h
    have hT := (isCocontinuousMultilinear_twoVar_iff T).2 h.isCocontinuousBilinear
    exact ⟨h.isLocallyPresentable, hT, fun L _ _ _ _ => (key _ hT L).2 (h.isEquivalence L)⟩

end TwoFactors

/-- The tensor product of vector spaces exhibits the category of vector spaces as its own tensor
square. -/
theorem isTensorProduct_tensor (k : Type u) [Field k] :
    IsTensorProduct k ((twoVar (fun _ => ModuleCat.{u} k) (ModuleCat.{u} k)).obj
      (curriedTensor (ModuleCat.{u} k))) :=
  have := (isPrTensor_moduleCat k).locallyPresentable
  (isTensorProduct_twoVar_iff _).2 (PrTensorLemmas.isDeligneKellyProduct_of_unit k _
    (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
    (leftUnitorNatIso _))

section NoFactor

variable {k : Type u} [Field k]

/-- Every object of a linear category with coproducts is the value at `k` of a cocontinuous linear
functor on vector spaces. -/
theorem exists_functor_unit {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [HasCoproducts.{u} L] (x : L) : ∃ G : ModuleCat.{u} k ⥤ L,
      cocontFunctors k (ModuleCat.{u} k) L G ∧ Nonempty (G.obj (ModuleCat.of k k) ≅ x) := by
  let R : L ⥤ ModuleCat.{u} k := (linearCoyoneda k L).obj (op x)
  let b (V : ModuleCat.{u} k) := Module.Free.chooseBasis k V
  let e (V : ModuleCat.{u} k) (Y : L) :
      ((∐ fun _ : Module.Free.ChooseBasisIndex k V => x) ⟶ Y) ≃ (V ⟶ R.obj Y) :=
    { toFun f := ModuleCat.ofHom ((b V).constr k fun i => (Sigma.ι (fun _ => x) i ≫ f : x ⟶ Y))
      invFun g := Sigma.desc fun i => g.hom (b V i)
      left_inv f := Sigma.hom_ext _ _ fun i =>
        (colimit.ι_desc _ _).trans ((b V).constr_basis k _ i)
      right_inv g := ModuleCat.hom_ext ((b V).ext fun i =>
        ((b V).constr_basis k _ i).trans (colimit.ι_desc _ _)) }
  have he (V : ModuleCat.{u} k) (Y : L) (f) (i) : (e V Y f).hom (b V i) = Sigma.ι _ i ≫ f :=
    (b V).constr_basis k (M' := (x ⟶ Y)) _ i
  let adj := Adjunction.adjunctionOfEquivLeft (G := R) e fun V Y Y' g f =>
    ModuleCat.hom_ext ((b V).ext fun i => (he V Y' _ i).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (he V Y f i).symm)))
  have : R.Linear k :=
    ⟨fun f r => ModuleCat.hom_ext (LinearMap.ext fun g => Linear.comp_smul _ _ _ g r f)⟩
  refine ⟨_, ⟨adj.left_adjoint_additive, ⟨fun f r => (adj.homEquiv _ _).injective ?_⟩,
    adj.leftAdjoint_preservesColimits⟩, ?_⟩
  · rw [adj.homEquiv_unit, adj.homEquiv_unit, R.map_smul, Linear.comp_smul, adj.unit_naturality,
      adj.unit_naturality, Linear.smul_comp]
  · have : Unique (Module.Free.ChooseBasisIndex k (ModuleCat.of k k)) := by
      refine (Fintype.card_eq_one_iff_nonempty_unique.1 ?_).some
      rw [← Module.finrank_eq_card_chooseBasisIndex]
      exact Module.finrank_self k
    exact ⟨coproductUniqueIso _⟩

variable (C : Fin 0 → Type (u + 1)) [∀ i, Category.{u} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Linear k (C i)]

/-- The tensor product of no category is the category of vector spaces, with the ground field. -/
theorem isTensorProduct_unit :
    IsTensorProduct k ((Functor.const (∀ i, C i)).obj (ModuleCat.of k k)) where
  isLocallyPresentable := (isPrTensor_moduleCat k).locallyPresentable
  isMultilinear i := i.elim0
  isEquivalence L _ _ _ _ :=
    { faithful := ⟨fun {G G'} α β h => by
        have := G.property.2.2
        exact InducedCategory.hom_ext (PrTensorLemmas.natTrans_ext_of_app_unit
          (congrArg (fun γ => γ.hom.app fun i => i.elim0) h))⟩
      full := ⟨fun {G G'} α => by
        obtain ⟨h₁, h₂, h₃⟩ := G.property
        obtain ⟨h₁', h₂', h₃'⟩ := G'.property
        obtain ⟨β, hβ⟩ := PrTensorLemmas.exists_natTrans_app_unit G.obj G'.obj
          (α.hom.app fun i => i.elim0)
        exact ⟨ObjectProperty.homMk β, ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => by
          obtain rfl : x = fun i => i.elim0 := funext fun i => i.elim0
          exact hβ))⟩⟩
      essSurj := ⟨fun F => by
        obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} L
        obtain ⟨G, hG, ⟨e⟩⟩ := exists_functor_unit (k := k) (F.obj.obj fun i => i.elim0)
        let i (x : ∀ i, C i) : (fun i => i.elim0 : ∀ i, C i) ≅ x :=
          ⟨fun i => i.elim0, fun i => i.elim0, funext fun i => i.elim0, funext fun i => i.elim0⟩
        exact ⟨⟨G, hG⟩, ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
          (fun x => e ≪≫ F.obj.mapIso (i x)) fun {x y} f => by
            have h : F.obj.map (i y).hom = F.obj.map (i x).hom ≫ F.obj.map f :=
              (congrArg F.obj.map (funext fun i => i.elim0)).trans (F.obj.map_comp (i x).hom f)
            exact (congrArg (· ≫ _) (G.map_id _)).trans ((Category.id_comp _).trans
              ((congrArg (e.hom ≫ ·) h).trans (Category.assoc _ _ _).symm)))⟩⟩⟩ }

/-- The zero vector space does not make the category of vector spaces a tensor product of no
category. -/
theorem not_isTensorProduct_zero :
    ¬ IsTensorProduct k ((Functor.const (∀ i, C i)).obj (ModuleCat.of k PUnit.{u + 1})) := by
  intro h
  have := h.isLocallyPresentable
  have := h.isEquivalence (ModuleCat.{u} k)
  let F : (multilinearFunctors k C (ModuleCat.{u} k)).FullSubcategory :=
    ⟨(Functor.const _).obj (ModuleCat.of k k), fun i => i.elim0⟩
  let G := (composition k (ModuleCat.{u} k) _ h.isMultilinear).objPreimage F
  let e := (composition k (ModuleCat.{u} k) _ h.isMultilinear).objObjPreimageIso F
  have := G.property.1
  have h₀ : IsZero (ModuleCat.of k k) :=
    (G.obj.map_isZero (ModuleCat.isZero_of_subsingleton (ModuleCat.of k PUnit.{u + 1}))).of_iso
      (((ObjectProperty.ι _).mapIso e).app fun i => i.elim0).symm
  exact one_ne_zero (ModuleCat.subsingleton_of_isZero h₀ |>.elim (1 : k) 0)

end NoFactor

section Uniqueness

variable {k : Type u} [CommRing k] {I : Type} [DecidableEq I]
  {C : I → Type (u + 1)} [∀ i, Category.{u} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] {T : (∀ i, C i) ⥤ P}
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

/-- Functors that are cocontinuous and linear in each variable factor through the tensor product. -/
theorem exists_factor (h : IsTensorProduct k T) [IsLocallyPresentable.{u} L] {F : (∀ i, C i) ⥤ L}
    (hF : IsCocontinuousMultilinear k F) :
    ∃ G, cocontFunctors k P L G ∧ Nonempty (T ⋙ G ≅ F) := by
  have := h.isEquivalence L
  let G := (composition k L T h.isMultilinear).objPreimage ⟨F, hF⟩
  exact ⟨G.obj, G.property, ⟨(ObjectProperty.ι _).mapIso
    ((composition k L T h.isMultilinear).objObjPreimageIso ⟨F, hF⟩)⟩⟩

/-- The factor is unique. -/
theorem nonempty_iso (h : IsTensorProduct k T) [IsLocallyPresentable.{u} L] {G G' : P ⥤ L}
    (hG : cocontFunctors k P L G) (hG' : cocontFunctors k P L G') (e : T ⋙ G ≅ T ⋙ G') :
    Nonempty (G ≅ G') := by
  have := h.isEquivalence L
  exact ⟨(ObjectProperty.ι _).mapIso ((composition k L T h.isMultilinear).preimageIso
    (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) (ObjectProperty.isoMk _ e))⟩

/-- The tensor product is unique up to equivalence. -/
theorem exists_equivalence {T' : (∀ i, C i) ⥤ L} (h : IsTensorProduct k T)
    (h' : IsTensorProduct k T') : ∃ e : P ≌ L, Nonempty (T ⋙ e.functor ≅ T') := by
  have := h.isLocallyPresentable
  have := h'.isLocallyPresentable
  obtain ⟨F, hF, ⟨i⟩⟩ := exists_factor h h'.isMultilinear
  obtain ⟨G, hG, ⟨j⟩⟩ := exists_factor h' h.isMultilinear
  obtain ⟨η⟩ := nonempty_iso h (G := 𝟭 P) (G' := F ⋙ G)
    ⟨inferInstance, inferInstance, inferInstance⟩ (cocontFunctors_comp k P hF hG)
    (j.symm ≪≫ Functor.isoWhiskerRight i.symm G)
  obtain ⟨ε⟩ := nonempty_iso h' (G := G ⋙ F) (G' := 𝟭 L) (cocontFunctors_comp k L hG hF)
    ⟨inferInstance, inferInstance, inferInstance⟩ (Functor.isoWhiskerRight j F ≪≫ i)
  exact ⟨.mk F G η ε, ⟨i⟩⟩

/-- A tensor product has all small colimits. -/
theorem hasColimits (h : IsTensorProduct k T) : HasColimitsOfSize.{u, u} P := by
  have := h.isLocallyPresentable
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} P
  infer_instance

end Uniqueness

end Published2.DeligneKellySanity
