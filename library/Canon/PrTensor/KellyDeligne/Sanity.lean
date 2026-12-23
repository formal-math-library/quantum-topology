/-
Tests for the Kelly–Deligne tensor product of locally finitely presentable categories.
-/
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.PrTensor.DeligneKelly.Sanity
import Canon.PrTensor.KellyDeligne

namespace PrTensor.KellyDeligneSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

/-- A locally finitely presentable category is locally presentable. -/
theorem isLocallyPresentable_of_isLocallyFinitelyPresentable (L : Type (u + 1))
    [Category.{u} L] [IsLocallyFinitelyPresentable.{u} L] : IsLocallyPresentable.{u} L :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩

section Field

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
variable {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- Over a field, the universal functor of a Kelly–Deligne product is cocontinuous and linear
in each variable in the sense of the Deligne–Kelly product of locally presentable
categories. -/
theorem isCocontinuousBilinear {S : A ⥤ B ⥤ P} (h : IsKellyDeligneProduct k S) :
    IsCocontinuousBilinear k S :=
  h.cocontBifunctor

/-- Over a field, a Deligne–Kelly product among all locally presentable categories whose
target is locally finitely presentable is a Kelly–Deligne product among the locally finitely
presentable ones. -/
theorem of_isDeligneKellyProduct {S : A ⥤ B ⥤ P} (h : IsDeligneKellyProduct k S)
    (hP : IsLocallyFinitelyPresentable.{u} P) : IsKellyDeligneProduct k S where
  isLocallyFinitelyPresentable := hP
  cocontBifunctor := h.isCocontinuousBilinear
  isEquivalence L _ _ _ _ := by
    have := isLocallyPresentable_of_isLocallyFinitelyPresentable L
    exact h.isEquivalence L

end Field

section General

variable {k : Type u} [CommRing k]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
variable {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']

/-- The target of a Kelly–Deligne product has all small colimits. -/
theorem hasColimits {S : A ⥤ B ⥤ P} (h : IsKellyDeligneProduct k S) :
    HasColimitsOfSize.{u, u} P := by
  have := h.isLocallyFinitelyPresentable
  infer_instance

/-- The factorization property: every functor of two variables into a locally finitely
presentable category that is cocontinuous and linear in each variable is, up to isomorphism,
the composite of the universal functor with a cocontinuous linear functor. -/
theorem exists_factorization {S : A ⥤ B ⥤ P} (h : IsKellyDeligneProduct k S)
    {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyFinitelyPresentable.{u} L] (F : A ⥤ B ⥤ L) (hF : cocontBifunctors k A B L F) :
    ∃ G : P ⥤ L, cocontFunctors k P L G ∧
      Nonempty (S ⋙ (Functor.whiskeringRight B P L).obj G ≅ F) := by
  have := h.isEquivalence L
  let Φ := restrictCocont k L S h.cocontBifunctor
  exact ⟨(Φ.objPreimage ⟨F, hF⟩).obj, (Φ.objPreimage ⟨F, hF⟩).property,
    ⟨(cocontBifunctors k A B L).ι.mapIso (Φ.objObjPreimageIso ⟨F, hF⟩)⟩⟩

/-- The objects `S (a, b)` detect natural transformations: two transformations between
cocontinuous linear functors out of a Kelly–Deligne product that agree at these objects are
equal. -/
theorem natTrans_ext {S : A ⥤ B ⥤ P} (h : IsKellyDeligneProduct k S) {L : Type (u + 1)}
    [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyFinitelyPresentable.{u} L]
    {G G' : P ⥤ L} (hG : cocontFunctors k P L G) (hG' : cocontFunctors k P L G')
    (θ θ' : G ⟶ G')
    (hθ : ∀ (a : A) (b : B), θ.app ((S.obj a).obj b) = θ'.app ((S.obj a).obj b)) :
    θ = θ' := by
  have := h.isEquivalence L
  let Φ := restrictCocont k L S h.cocontBifunctor
  let X : (cocontFunctors k P L).FullSubcategory := ⟨G, hG⟩
  let X' : (cocontFunctors k P L).FullSubcategory := ⟨G', hG'⟩
  let δ : X ⟶ X' := ObjectProperty.homMk θ
  let δ' : X ⟶ X' := ObjectProperty.homMk θ'
  have h1 : Φ.map δ = Φ.map δ' := by
    apply ObjectProperty.hom_ext
    ext a b
    exact hθ a b
  exact congrArg (fun t : X ⟶ X' => t.hom) (Φ.map_injective h1)

/-- Every natural transformation between the composites of the universal functor with two
cocontinuous linear functors is induced by exactly one natural transformation between these:
composition with the universal functor is fully faithful. -/
theorem existsUnique_natTrans {S : A ⥤ B ⥤ P} (h : IsKellyDeligneProduct k S)
    {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyFinitelyPresentable.{u} L] {G G' : P ⥤ L} (hG : cocontFunctors k P L G)
    (hG' : cocontFunctors k P L G')
    (β : S ⋙ (Functor.whiskeringRight B P L).obj G ⟶
      S ⋙ (Functor.whiskeringRight B P L).obj G') :
    ∃! θ : G ⟶ G', ∀ (a : A) (b : B), θ.app ((S.obj a).obj b) = (β.app a).app b := by
  have := h.isEquivalence L
  let Φ := restrictCocont k L S h.cocontBifunctor
  let X : (cocontFunctors k P L).FullSubcategory := ⟨G, hG⟩
  let X' : (cocontFunctors k P L).FullSubcategory := ⟨G', hG'⟩
  let g : Φ.obj X ⟶ Φ.obj X' := ObjectProperty.homMk β
  obtain ⟨f, hf⟩ := Φ.map_surjective g
  have e : ∀ (a : A) (b : B), f.hom.app ((S.obj a).obj b) = (β.app a).app b := fun a b =>
    congrArg (fun t : Φ.obj X ⟶ Φ.obj X' => (t.hom.app a).app b) hf
  exact ⟨f.hom, e, fun θ' hθ' => natTrans_ext h hG hG' θ' f.hom fun a b => by
    rw [hθ' a b, e a b]⟩

/-- The Kelly–Deligne product is unique up to equivalence: any two universal functors out of
`A × B` differ by an equivalence between their targets. -/
theorem exists_equivalence {S : A ⥤ B ⥤ P} {S' : A ⥤ B ⥤ P'}
    (h : IsKellyDeligneProduct k S) (h' : IsKellyDeligneProduct k S') :
    ∃ e : P ≌ P', cocontFunctors k P P' e.functor ∧
      Nonempty (S ⋙ (Functor.whiskeringRight B P P').obj e.functor ≅ S') := by
  have := h.isLocallyFinitelyPresentable
  have := h'.isLocallyFinitelyPresentable
  obtain ⟨G, hG, ⟨a⟩⟩ := exists_factorization h S' h'.cocontBifunctor
  obtain ⟨G', hG', ⟨a'⟩⟩ := exists_factorization h' S h.cocontBifunctor
  let e₁ : S ⋙ (Functor.whiskeringRight B P P).obj (G ⋙ G') ≅
      S ⋙ (Functor.whiskeringRight B P P).obj (𝟭 P) :=
    Functor.isoWhiskerRight a ((Functor.whiskeringRight B P' P).obj G') ≪≫ a'
  let e₂ : S' ⋙ (Functor.whiskeringRight B P' P').obj (G' ⋙ G) ≅
      S' ⋙ (Functor.whiskeringRight B P' P').obj (𝟭 P') :=
    Functor.isoWhiskerRight a' ((Functor.whiskeringRight B P P').obj G) ≪≫ a
  have key : ∀ {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q] {R : A ⥤ B ⥤ Q}
      (hR : IsKellyDeligneProduct k R) {H : Q ⥤ Q} (hH : cocontFunctors k Q Q H)
      (i : R ⋙ (Functor.whiskeringRight B Q Q).obj H ≅
        R ⋙ (Functor.whiskeringRight B Q Q).obj (𝟭 Q)), Nonempty (H ≅ 𝟭 Q) := by
    intro Q _ _ _ R hR H hH i
    have := hR.isLocallyFinitelyPresentable
    have hid : cocontFunctors k Q Q (𝟭 Q) := ⟨inferInstance, inferInstance, inferInstance⟩
    obtain ⟨f, hf, -⟩ := existsUnique_natTrans hR hH hid i.hom
    obtain ⟨g, hg, -⟩ := existsUnique_natTrans hR hid hH i.inv
    refine ⟨⟨f, g, ?_, ?_⟩⟩
    · refine natTrans_ext hR hH hH _ _ fun a b => ?_
      rw [NatTrans.comp_app, hf a b, hg a b, NatTrans.id_app]
      exact congrArg (fun t => (t.app a).app b) i.hom_inv_id
    · refine natTrans_ext hR hid hid _ _
        fun a b => ?_
      rw [NatTrans.comp_app, hf a b, hg a b, NatTrans.id_app]
      exact congrArg (fun t => (t.app a).app b) i.inv_hom_id
  obtain ⟨c⟩ := key h (cocontFunctors_comp k P hG hG') e₁
  obtain ⟨c'⟩ := key h' (cocontFunctors_comp k P' hG' hG) e₂
  exact ⟨CategoryTheory.Equivalence.mk G G' c.symm c', hG, ⟨a⟩⟩

end General

section Vect

variable (k : Type u) [Field k]

/-- The unit law: the category of vector spaces is a unit for the Kelly–Deligne product. A
functor `T` from vector spaces and a locally finitely presentable category `X` to `X`,
cocontinuous and linear in each variable, whose restriction `T (k, -)` is isomorphic to the
identity exhibits `X` as the Kelly–Deligne product of the category of vector spaces and
`X`. -/
theorem isKellyDeligneProduct_of_unit {X : Type (u + 1)} [Category.{u} X] [Preadditive X]
    [Linear k X] [IsLocallyFinitelyPresentable.{u} X] (T : ModuleCat.{u} k ⥤ X ⥤ X)
    (hT : cocontBifunctors k (ModuleCat.{u} k) X X T) (e : T.obj (ModuleCat.of k k) ≅ 𝟭 X) :
    IsKellyDeligneProduct k T := by
  have := isLocallyPresentable_of_isLocallyFinitelyPresentable X
  exact of_isDeligneKellyProduct (isDeligneKellyProduct_of_unit k T hT e) inferInstance

/-- The tensor product of vector spaces exhibits the category of vector spaces as the
Kelly–Deligne product of two copies of itself. -/
theorem isKellyDeligneProduct_curriedTensor_moduleCat :
    IsKellyDeligneProduct k (curriedTensor (ModuleCat.{u} k)) :=
  of_isDeligneKellyProduct (isDeligneKellyProduct_curriedTensor_moduleCat k)
    (PrTensorLemmas.isLocallyFinitelyPresentable_moduleCat k)

/-- Every Kelly–Deligne product of the category of vector spaces with itself is equivalent to
the category of vector spaces, by an equivalence that carries the tensor product to the
universal functor. -/
theorem exists_equivalence_moduleCat {P : Type (u + 1)} [Category.{u} P] [Preadditive P]
    [Linear k P] {S : ModuleCat.{u} k ⥤ ModuleCat.{u} k ⥤ P} (h : IsKellyDeligneProduct k S) :
    ∃ e : ModuleCat.{u} k ≌ P, Nonempty (curriedTensor (ModuleCat.{u} k) ⋙
      (Functor.whiskeringRight (ModuleCat.{u} k) (ModuleCat.{u} k) P).obj e.functor ≅ S) := by
  obtain ⟨e, -, he⟩ := exists_equivalence (isKellyDeligneProduct_curriedTensor_moduleCat k) h
  exact ⟨e, he⟩

/-- The functor of two variables that is constantly the zero space, although cocontinuous
and linear in each variable with a locally finitely presentable target, is no Kelly–Deligne
product of vector spaces with vector spaces: the tensor product does not factor through
it. -/
theorem not_isKellyDeligneProduct_const_zero :
    ¬ IsKellyDeligneProduct k ((Functor.const (ModuleCat.{u} k)).obj
      ((Functor.const (ModuleCat.{u} k)).obj (ModuleCat.of k PUnit.{u + 1}))) := fun h => by
  have := PrTensorLemmas.isLocallyFinitelyPresentable_moduleCat k
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_factorization h (curriedTensor (ModuleCat.{u} k))
    (isCocontinuousBilinear_curriedTensor_moduleCat k)
  have := hG.1
  have hz : IsZero (ModuleCat.of k PUnit.{u + 1}) := ModuleCat.isZero_of_subsingleton _
  have hk : IsZero (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k)) :=
    (G.map_isZero hz).of_iso ((e.app (𝟙_ _)).app (𝟙_ _)).symm
  have hk' : IsZero (ModuleCat.of k k) := hk.of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k (hk'.eq_of_src _ _)

/-- The tensor product of finite-dimensional vector spaces is no Kelly–Deligne product: the
category of finite-dimensional vector spaces is not locally finitely presentable. -/
theorem not_isKellyDeligneProduct_curriedTensor_fgModuleCat :
    ¬ IsKellyDeligneProduct k (curriedTensor (FGModuleCat.{u} k)) := fun h => by
  have := h.isLocallyFinitelyPresentable
  exact PrTensorLemmas.not_isLocallyPresentable_fgModuleCat k
    (isLocallyPresentable_of_isLocallyFinitelyPresentable _)

end Vect

end PrTensor.KellyDeligneSanity
