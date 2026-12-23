import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear.Family
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Family
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Bases of locally presentable linear categories

A functor `b : E ⥤ P` into a locally presentable linear category is a base when cocontinuous
linear functors out of `P` have the transformations of their restrictions along `b` and the
values of `b` generate `P` under small colimits. The pairs of a Deligne–Kelly product are a
base, and families of functors on bases extend to families of cocontinuous linear functors.

* `BraidedDualizability.TensModel.IsBase k b`: the property.
* `BraidedDualizability.TensModel.IsBase.exists_bifunctor`: bifunctors on two bases extend.
* `BraidedDualizability.TensModel.isBase_pairs`: pairs are a base of a Deligne–Kelly product.
-/

open CategoryTheory Limits
open Canon (IsCocontinuousLinear IsCocontinuousBilinear IsDeligneKellyProduct
  hasColimitsOfSize_of_isLocallyPresentable)

namespace BraidedDualizability.TensModel

universe u v₁ v₂ v₃ u₁ u₂ u₃

variable (k : Type u) [Field k] {E : Type u₁} [Category.{v₁} E]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A functor that determines the transformations of cocontinuous linear functors out of its
target with locally presentable values and whose values generate its target under small
colimits. -/
structure IsBase (b : E ⥤ P) : Prop where
  /-- Restriction along the functor is bijective on transformations. -/
  bijective : ∀ (A : Type (u + 1)) [Category.{u} A] [Preadditive A] [Linear k A]
    [IsLocallyPresentable.{u} A] (G G' : P ⥤ A),
    IsCocontinuousLinear k G → IsCocontinuousLinear k G' →
      Function.Bijective fun η : G ⟶ G' ↦ Functor.whiskerLeft b η
  /-- A property closed under small colimits that holds on the values holds everywhere. -/
  generates : ∀ Q : P → Prop,
    (∀ (J : Type u) [SmallCategory J] (K : J ⥤ P) (c : Cocone K),
      IsColimit c → (∀ j, Q (K.obj j)) → Q c.pt) →
    (∀ x, Q (b.obj x)) → ∀ Z, Q Z

omit [Preadditive P] in
/-- A property closed under small colimits is closed under isomorphisms. -/
theorem prop_of_iso_of_closed {Q : P → Prop}
    (hQ : ∀ (J : Type u) [SmallCategory J] (K : J ⥤ P) (c : Cocone K),
      IsColimit c → (∀ j, Q (K.obj j)) → Q c.pt) {Z Z' : P} (i : Z ≅ Z') (h : Q Z) : Q Z' :=
  hQ (Discrete PUnit.{u + 1}) (Discrete.functor fun _ ↦ Z)
    (Cofan.mk Z' fun _ ↦ i.hom)
    (Cofan.IsColimit.mk _ (fun s ↦ i.inv ≫ s.inj ⟨⟩) (fun s _ ↦ i.hom_inv_id_assoc _)
      fun s m hm ↦ by rw [← hm ⟨⟩]; exact (i.inv_hom_id_assoc m).symm)
    fun _ ↦ h

variable {k}

namespace IsBase

variable {b : E ⥤ P} (hb : IsBase k b)
  {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [IsLocallyPresentable.{u} A]
  {G G' : P ⥤ A}
include hb

/-- Transformations which agree on the base are equal. -/
theorem natTrans_ext (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    {η θ : G ⟶ G'} (h : ∀ x, η.app (b.obj x) = θ.app (b.obj x)) : η = θ :=
  (hb.bijective A G G' hG hG').1 (NatTrans.ext (funext h))

/-- Natural families which agree on the base are equal. -/
theorem app_eq (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (f g : ∀ p, G.obj p ⟶ G'.obj p)
    (hf : ∀ {p q} (u : p ⟶ q), G.map u ≫ f q = f p ≫ G'.map u)
    (hg : ∀ {p q} (u : p ⟶ q), G.map u ≫ g q = g p ≫ G'.map u)
    (h : ∀ x, f (b.obj x) = g (b.obj x)) (p : P) : f p = g p :=
  congr_app (hb.natTrans_ext hG hG' (η := ⟨f, fun _ _ u ↦ hf u⟩) (θ := ⟨g, fun _ _ u ↦ hg u⟩) h) p

/-- A transformation on the base extends. -/
theorem exists_natTrans (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (θ : b ⋙ G ⟶ b ⋙ G') : ∃ η : G ⟶ G', ∀ x, η.app (b.obj x) = θ.app x := by
  obtain ⟨η, hη⟩ := (hb.bijective A G G' hG hG').2 θ
  exact ⟨η, congr_app hη⟩

/-- An isomorphism on the base extends. -/
theorem exists_natIso (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (θ : b ⋙ G ≅ b ⋙ G') : ∃ η : G ≅ G', ∀ x, η.hom.app (b.obj x) = θ.hom.app x := by
  obtain ⟨η, hη⟩ := hb.exists_natTrans hG hG' θ.hom
  obtain ⟨η', hη'⟩ := hb.exists_natTrans hG' hG θ.inv
  refine ⟨⟨η, η', hb.natTrans_ext hG hG fun x ↦ ?_, hb.natTrans_ext hG' hG' fun x ↦ ?_⟩, hη⟩
  · rw [NatTrans.comp_app, hη, hη', Iso.hom_inv_id_app]
    rfl
  · rw [NatTrans.comp_app, hη, hη', Iso.inv_hom_id_app]
    rfl

/-- A transformation invertible on the base is invertible. -/
theorem isIso_of_isIso_app (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (φ : G ⟶ G') (hφ : ∀ x, IsIso (φ.app (b.obj x))) : IsIso φ := by
  have : ∀ x, IsIso ((Functor.whiskerLeft b φ).app x) := hφ
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft b φ)
  obtain ⟨η, hη⟩ := hb.exists_natIso hG hG' (asIso (Functor.whiskerLeft b φ))
  rw [show φ = η.hom from hb.natTrans_ext hG hG' fun x ↦ (hη x).symm]
  infer_instance

/-- A family of functors on the base, each the restriction of a cocontinuous linear functor, is
the restriction of a family of such functors. -/
theorem exists_parametrized {J : Type u₂} [Category.{v₂} J] (F : J ⥤ E ⥤ A)
    (hF : ∀ j, ∃ G : P ⥤ A, IsCocontinuousLinear k G ∧ Nonempty (b ⋙ G ≅ F.obj j)) :
    ∃ T : J ⥤ P ⥤ A, (∀ j, IsCocontinuousLinear k (T.obj j)) ∧
      Nonempty (T ⋙ (Functor.whiskeringLeft E P A).obj b ≅ F) := by
  choose G hG e using hF
  choose M hM using fun (j j' : J) (f : j ⟶ j') ↦
    hb.exists_natTrans (hG j) (hG j') ((e j).some.hom ≫ F.map f ≫ (e j').some.inv)
  let T : J ⥤ P ⥤ A :=
    { obj := G
      map := fun f ↦ M _ _ f
      map_id := fun j ↦ hb.natTrans_ext (hG j) (hG j) fun x ↦ by simp [hM]
      map_comp := fun f g ↦ hb.natTrans_ext (hG _) (hG _) fun x ↦ by simp [hM] }
  exact ⟨T, hG, ⟨NatIso.ofComponents (fun j ↦ (e j).some) fun {j j'} f ↦ by
    ext x
    simp [T, hM]⟩⟩

/-- A family of cocontinuous linear functors on the target is cocontinuous linear in the parameter
as soon as it is at the values of the base. -/
theorem isCocontinuousLinear_flip {J : Type u₂} [Category.{u} J] [Preadditive J] [Linear k J]
    (T : J ⥤ P ⥤ A) (hT : ∀ j, IsCocontinuousLinear k (T.obj j))
    (hTb : ∀ x, IsCocontinuousLinear k (T.flip.obj (b.obj x))) (Z : P) :
    IsCocontinuousLinear k (T.flip.obj Z) :=
  haveI := hasColimitsOfSize_of_isLocallyPresentable A
  Canon.isCocontinuousLinear_flip_obj hT (pts := b.obj)
    (fun hG hG' _ _ h ↦ hb.natTrans_ext hG hG' h)
    (fun hG hG' φ hφ ↦ hb.isIso_of_isIso_app hG hG' φ hφ) hTb Z

/-- If a family on a base, cocontinuous linear in the parameter, is the restriction of
cocontinuous linear functors at the values of another base, it is so at every parameter. -/
theorem exists_extension {E' : Type u₂} [Category.{v₂} E'] {P' : Type (u + 1)} [Category.{u} P']
    [Preadditive P'] [Linear k P'] {b' : E' ⥤ P'} (hb' : IsBase k b') (T : P ⥤ E' ⥤ A)
    (hT : ∀ y, IsCocontinuousLinear k (T.flip.obj y))
    (hTb : ∀ x, ∃ G : P' ⥤ A, IsCocontinuousLinear k G ∧ Nonempty (b' ⋙ G ≅ T.obj (b.obj x)))
    (Z : P) : ∃ G : P' ⥤ A, IsCocontinuousLinear k G ∧ Nonempty (b' ⋙ G ≅ T.obj Z) := by
  refine hb.generates (fun Z ↦ ∃ G : P' ⥤ A, IsCocontinuousLinear k G ∧
    Nonempty (b' ⋙ G ≅ T.obj Z)) (fun J _ K c hc hK ↦ ?_) hTb Z
  have := hasColimitsOfSize_of_isLocallyPresentable A
  obtain ⟨S, hS, ⟨e⟩⟩ := hb'.exists_parametrized (K ⋙ T) hK
  let R : (P' ⥤ A) ⥤ E' ⥤ A := (Functor.whiskeringLeft E' P' A).obj b'
  have : PreservesColimitsOfShape J T := preservesColimitsOfShape_of_evaluation T J fun y ↦
    have := (hT y).preservesColimits
    inferInstanceAs (PreservesColimitsOfShape J (T.flip.obj y))
  refine ⟨colimit S, (IsCocontinuousLinear.colim S hS).of_iso (colimitIsoFlipCompColim S).symm,
    ⟨preservesColimitIso R S ≪≫ HasColimit.isoOfNatIso e ≪≫
      (colimit.isColimit (K ⋙ T)).coconePointUniqueUpToIso (isColimitOfPreserves T hc)⟩⟩

/-- A family on two bases which in each variable is a restriction of cocontinuous linear functors
is the restriction of a bifunctor which is cocontinuous linear in each variable. -/
theorem exists_bifunctor {E' : Type u₂} [Category.{v₂} E'] {P' : Type (u + 1)}
    [Category.{u} P'] [Preadditive P'] [Linear k P'] {b' : E' ⥤ P'} (hb' : IsBase k b')
    (F : E ⥤ E' ⥤ A)
    (hl : ∀ x, ∃ G : P' ⥤ A, IsCocontinuousLinear k G ∧ Nonempty (b' ⋙ G ≅ F.obj x))
    (hr : ∀ y, ∃ G : P ⥤ A, IsCocontinuousLinear k G ∧ Nonempty (b ⋙ G ≅ F.flip.obj y)) :
    ∃ (T : P ⥤ P' ⥤ A), (∀ Z, IsCocontinuousLinear k (T.obj Z)) ∧
      (∀ Z', IsCocontinuousLinear k (T.flip.obj Z')) ∧
      ∃ e : ∀ x y, (T.obj (b.obj x)).obj (b'.obj y) ≅ (F.obj x).obj y,
        (∀ {x x'} (f : x ⟶ x') y,
          (T.map (b.map f)).app (b'.obj y) ≫ (e x' y).hom = (e x y).hom ≫ (F.map f).app y) ∧
        ∀ x {y y'} (g : y ⟶ y'),
          (T.obj (b.obj x)).map (b'.map g) ≫ (e x y').hom = (e x y).hom ≫ (F.obj x).map g := by
  obtain ⟨R, hR, ⟨eR⟩⟩ := hb.exists_parametrized F.flip hr
  let e₀ : ∀ x y, (R.obj y).obj (b.obj x) ≅ (F.obj x).obj y := fun x y ↦ (eR.app y).app x
  have e₁ : ∀ x, R.flip.obj (b.obj x) ≅ F.obj x := fun x ↦
    NatIso.ofComponents (fun y ↦ e₀ x y) fun g ↦ congr_app (eR.hom.naturality g) x
  have hext : ∀ Z, ∃ G : P' ⥤ A, IsCocontinuousLinear k G ∧ Nonempty (b' ⋙ G ≅ R.flip.obj Z) :=
    fun Z ↦ hb.exists_extension hb' R.flip (fun y ↦ hR y) (fun x ↦ by
      obtain ⟨G, hG, ⟨i⟩⟩ := hl x
      exact ⟨G, hG, ⟨i ≪≫ (e₁ x).symm⟩⟩) Z
  obtain ⟨T, hT, ⟨eT⟩⟩ := hb'.exists_parametrized R.flip hext
  refine ⟨T, hT, hb'.isCocontinuousLinear_flip T hT fun y ↦ ?_,
    fun x y ↦ (eT.app (b.obj x)).app y ≪≫ e₀ x y, fun {x x'} f y ↦ ?_, fun x {y y'} g ↦ ?_⟩
  · exact (hR y).of_iso (NatIso.ofComponents (fun Z ↦ ((eT.app Z).app y).symm)
      fun {Z Z'} w ↦ (congr_app (eT.inv.naturality w) y))
  · have h₁ : (T.map (b.map f)).app (b'.obj y) ≫ (eT.hom.app (b.obj x')).app y =
        (eT.hom.app (b.obj x)).app y ≫ (R.obj y).map (b.map f) :=
      congr_app (eT.hom.naturality (b.map f)) y
    have h₂ : (R.obj y).map (b.map f) ≫ (e₀ x' y).hom = (e₀ x y).hom ≫ (F.map f).app y :=
      (eR.hom.app y).naturality f
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, reassoc_of% h₁, h₂]
  · have h₁ : (T.obj (b.obj x)).map (b'.map g) ≫ (eT.hom.app (b.obj x)).app y' =
        (eT.hom.app (b.obj x)).app y ≫ (R.map g).app (b.obj x) :=
      (eT.hom.app (b.obj x)).naturality g
    have h₂ : (R.map g).app (b.obj x) ≫ (e₀ x y').hom = (e₀ x y).hom ≫ (F.obj x).map g :=
      congr_app (eR.hom.naturality g) x
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, reassoc_of% h₁, h₂]

omit [IsLocallyPresentable.{u} A] in
/-- A base precomposed with an equivalence is a base. -/
theorem equivalence_comp {E' : Type u₂} [Category.{v₂} E'] (F : E' ⥤ E) [F.IsEquivalence] :
    IsBase k (F ⋙ b) where
  bijective A _ _ _ _ G G' hG hG' :=
    ((Functor.FullyFaithful.ofFullyFaithful ((Functor.whiskeringLeft E' E A).obj
        F)).map_bijective _ _).comp (hb.bijective A G G' hG hG')
  generates Q hQ h := hb.generates Q hQ fun x ↦
    prop_of_iso_of_closed hQ (b.mapIso (F.objObjPreimageIso x)) (h (F.objPreimage x))

omit [IsLocallyPresentable.{u} A] in
/-- A functor isomorphic to a base is a base. -/
theorem of_iso {b' : E ⥤ P} (i : b ≅ b') : IsBase k b' where
  bijective A _ _ _ _ G G' hG hG' := by
    refine ⟨fun η θ h ↦ hb.natTrans_ext hG hG' fun x ↦ ?_, fun θ ↦ ?_⟩
    · rw [← cancel_mono (G'.map (i.hom.app x)), ← η.naturality, ← θ.naturality]
      exact congrArg (_ ≫ ·) (congr_app h x)
    · obtain ⟨η, hη⟩ := hb.exists_natTrans hG hG'
        (Functor.whiskerRight i.hom G ≫ θ ≫ Functor.whiskerRight i.inv G')
      refine ⟨η, NatTrans.ext (funext fun x ↦ ?_)⟩
      change η.app (b'.obj x) = θ.app x
      rw [← cancel_epi (G.map (i.hom.app x)), η.naturality, hη]
      simp
  generates Q hQ h := hb.generates Q hQ fun x ↦ prop_of_iso_of_closed hQ (i.app x).symm (h x)

end IsBase

/-- The identity functor is a base. -/
theorem isBase_id : IsBase k (𝟭 P) where
  bijective _ _ _ _ _ _ _ _ _ := ⟨fun _ _ h ↦ h, fun θ ↦ ⟨θ, rfl⟩⟩
  generates _ _ h := h

section Pairs

variable {C D : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C]
  [IsLocallyPresentable.{u} C] [Category.{u} D] [Preadditive D] [Linear k D]
  [IsLocallyPresentable.{u} D] {box : C × D ⥤ P}

open Canon.ContinuousLinear in
/-- Pairs are a base of a Deligne–Kelly product. -/
theorem isBase_pairs (h : IsDeligneKellyProduct k (Functor.curry.obj box)) : IsBase k box where
  bijective A _ _ _ _ G G' hG hG' :=
    ⟨fun _ _ e ↦ h.natTrans_ext_pairs hG hG' (congr_app e), fun θ ↦ by
      obtain ⟨η, hη⟩ := h.exists_natTrans_pairs hG hG' θ
      exact ⟨η, NatTrans.ext (funext hη)⟩⟩
  generates Q hQ hbox Z := by
    have := hasColimitsOfSize_of_isLocallyPresentable C
    have := hasColimitsOfSize_of_isLocallyPresentable D
    have := h.isLocallyPresentable
    obtain ⟨κ, _, _, ℬ, _, j, _, _, _, hj⟩ := Canon.exists_dense_generator D
    obtain ⟨_, _, _, 𝒜, _, i, _, _, _, -⟩ := Canon.exists_dense_generator C
    have := isRightAdjoint_ι k j (C := C) hj
    have hP := isLocallyPresentable k j (C := C) hj
    have := hasColimitsOfSize_of_isLocallyPresentable (Product k j C)
    have := hasColimitsOfSize_of_isLocallyPresentable P
    obtain ⟨G, hG, ⟨eG⟩⟩ := exists_factorization (j := j) (i := i) (L := P)
      h.isCocontinuousBilinear
    obtain ⟨H, hH, ⟨eH⟩⟩ := h.exists_functor (pureTensor k j (C := C))
      (isCocontinuousBilinear_pureTensor k j)
    obtain ⟨ε, -⟩ := h.exists_natIso_pairs (hH.comp hG)
      (G' := 𝟭 P) ⟨inferInstance, inferInstance, inferInstance⟩
      (NatIso.ofComponents
        (fun x ↦ G.mapIso ((eH.app x.1).app x.2) ≪≫ (eG.app x.1).app x.2)
        fun {x y} f ↦ by
          have h₁ (f : x.1 ⟶ y.1) := congr_app (eH.hom.naturality f) x.2
          have h₂ (g : x.2 ⟶ y.2) := (eH.hom.app y.1).naturality g
          have h₃ (f : x.1 ⟶ y.1) := congr_app (eG.hom.naturality f) x.2
          have h₄ (g : x.2 ⟶ y.2) := (eG.hom.app y.1).naturality g
          have hf : f = Prod.mkHom f.1 (𝟙 x.2) ≫ Prod.mkHom (𝟙 y.1) f.2 :=
            Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
          dsimp at h₁ h₂ h₃ h₄ ⊢
          rw [hf, box.map_comp, H.map_comp, ← G.map_comp_assoc, Category.assoc, h₂,
            G.map_comp_assoc, G.map_comp_assoc, h₄, ← G.map_comp_assoc, h₁,
            G.map_comp_assoc, reassoc_of% h₃, Category.assoc])
    let K := generators k j i
    have : K.IsDense := isDense_generators k j i
    let X := H.obj Z
    refine prop_of_iso_of_closed hQ (ε.app Z) ?_
    have := hG.preservesColimits
    exact hQ _ _ _ (isColimitOfPreserves G (K.denseAt X)) fun a ↦
      prop_of_iso_of_closed hQ
        ((eG.app (i.obj a.left.1)).app (j.obj a.left.2)).symm (hbox _)

end Pairs

end BraidedDualizability.TensModel
