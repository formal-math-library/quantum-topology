/-
Tests for the Deligne tensor product.
-/
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.Lemmas.TensorCat.FiniteModules.RelativeDeligne
import Canon.Lemmas.TensorCat.UnitGenerated
import Canon.TensorCat.Deligne.Sanity
import Canon.TensorCat.DeligneTensor
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

namespace TensorCat.DeligneTensorSanity

open CategoryTheory CategoryTheory.Limits

universe w v u

section

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A Deligne tensor product has a zero object: it is an abelian category. -/
theorem hasZeroObject {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) : HasZeroObject P := by
  obtain ⟨a, -⟩ := h.abelian
  infer_instance

/-- The factorization property: every right exact bilinear functor from `M × N` to an
abelian category is isomorphic to the universal one followed by a right exact linear
functor. -/
theorem exists_factorization {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) {L : Type u}
    [Category.{v} L] [Abelian L] [Linear k L] (F : M ⥤ N ⥤ L) (hF : IsRightExactBilinear k F) :
    ∃ (G : P ⥤ L) (_ : IsRightExactLinear k G),
      Nonempty (T ⋙ (Functor.whiskeringRight N P L).obj G ≅ F) := by
  have := h.isEquivalence L
  let Φ := postcompBilinear k L T h.isRightExactBilinear
  exact ⟨(Φ.objPreimage ⟨F, hF⟩).obj, (Φ.objPreimage ⟨F, hF⟩).property,
    ⟨(rightExactBilinear k M N L).ι.mapIso (Φ.objObjPreimageIso ⟨F, hF⟩)⟩⟩

/-- The objects `T (m, n)` detect natural transformations: two transformations between
right exact linear functors on a Deligne tensor product that agree on these objects are
equal. -/
theorem natTrans_ext {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) {L : Type u}
    [Category.{v} L] [Abelian L] [Linear k L] {G G' : P ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G') (θ θ' : G ⟶ G')
    (hθ : ∀ (m : M) (n : N), θ.app ((T.obj m).obj n) = θ'.app ((T.obj m).obj n)) :
    θ = θ' := by
  have := h.isEquivalence L
  let a : (⟨G, hG⟩ : (rightExactLinear k P L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ
  let a' : (⟨G, hG⟩ : (rightExactLinear k P L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ'
  have e : (postcompBilinear k L T h.isRightExactBilinear).map a =
      (postcompBilinear k L T h.isRightExactBilinear).map a' := by
    apply ObjectProperty.hom_ext
    ext m n
    exact hθ m n
  exact congrArg (fun t => t.hom)
    ((postcompBilinear k L T h.isRightExactBilinear).map_injective e)

/-- Every natural transformation between two composites of a universal right exact
bilinear functor with right exact linear functors is induced by exactly one natural
transformation of these functors. -/
theorem existsUnique_natTrans {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) {L : Type u}
    [Category.{v} L] [Abelian L] [Linear k L] {G G' : P ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G')
    (β : T ⋙ (Functor.whiskeringRight N P L).obj G ⟶
      T ⋙ (Functor.whiskeringRight N P L).obj G') :
    ∃! θ : G ⟶ G', ∀ (m : M) (n : N), θ.app ((T.obj m).obj n) = (β.app m).app n := by
  have := h.isEquivalence L
  let Φ := postcompBilinear k L T h.isRightExactBilinear
  obtain ⟨a, ha⟩ := Φ.map_surjective
    (show Φ.obj ⟨G, hG⟩ ⟶ Φ.obj ⟨G', hG'⟩ from ObjectProperty.homMk β)
  have ha' : (Φ.map a).hom = β := congrArg (fun t => t.hom) ha
  refine ⟨a.hom, fun m n => ?_, fun θ hθ => ?_⟩
  · rw [← ha']
    rfl
  · refine natTrans_ext h hG hG' θ a.hom fun m n => ?_
    rw [hθ, ← ha']
    rfl

/-- The factorization is unique up to isomorphism: two right exact linear functors with
isomorphic composites with the universal functor are isomorphic. -/
theorem factorization_unique {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) {L : Type u}
    [Category.{v} L] [Abelian L] [Linear k L] {G G' : P ⥤ L} (hG : IsRightExactLinear k G)
    (hG' : IsRightExactLinear k G')
    (e : T ⋙ (Functor.whiskeringRight N P L).obj G ≅
      T ⋙ (Functor.whiskeringRight N P L).obj G') : Nonempty (G ≅ G') := by
  have := h.isEquivalence L
  let Φ := postcompBilinear k L T h.isRightExactBilinear
  exact ⟨(rightExactLinear k P L).ι.mapIso
    (Φ.preimageIso (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) (ObjectProperty.isoMk _ e))⟩

/-- The universal property does not depend on the functor of two variables beyond its
isomorphism class. -/
theorem of_iso {T T' : M ⥤ N ⥤ P} (e : T ≅ T') (h : IsDeligneTensorProduct k T) :
    IsDeligneTensorProduct k T' :=
  h.of_iso e

variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- The composite of two right exact linear functors is right exact and linear. -/
private theorem isRightExactLinear_comp_aux {Q : Type u} [Category.{v} Q] [Preadditive Q]
    [Linear k Q] {G : P ⥤ P'} {F : P' ⥤ Q} (hG : IsRightExactLinear k G)
    (hF : IsRightExactLinear k F) : IsRightExactLinear k (G ⋙ F) := by
  have := hG.1
  have := hG.2.1
  have := hG.2.2
  have := hF.1
  have := hF.2.1
  have := hF.2.2
  exact ⟨inferInstance, inferInstance, PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩

/-- A universal right exact bilinear functor followed by a right exact linear equivalence
is universal. -/
private theorem postcomp_of_isEquivalence {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T)
    (G : P ⥤ P') [G.IsEquivalence] (hG : IsRightExactLinear k G) :
    IsDeligneTensorProduct k (T ⋙ (Functor.whiskeringRight N P P').obj G) where
  isRightExactBilinear := h.isRightExactBilinear.postcomp hG
  abelian := by
    obtain ⟨a, ha⟩ := h.abelian
    subst ha
    have : HasFiniteProducts P' :=
      ⟨fun n => Adjunction.hasLimitsOfShape_of_equivalence G.inv⟩
    exact ⟨abelianOfEquivalence G.inv, rfl⟩
  isEquivalence L _ _ _ := by
    let e := G.asEquivalence
    have : e.functor.Additive := hG.1
    have : e.functor.Linear k := hG.2.1
    have : PreservesColimitsOfSize.{0, 0} e.inverse := inferInstance
    have hinv : IsRightExactLinear k e.inverse :=
      ⟨inferInstance, inferInstance, PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩
    let E : (P ⥤ L) ≌ (P' ⥤ L) := e.congrLeft
    let W := (Functor.whiskeringLeft P P' L).obj G
    have : W.IsEquivalence := E.isEquivalence_inverse
    have hc : ∀ X : (rightExactLinear k P' L).FullSubcategory,
        IsRightExactLinear k (G ⋙ X.obj) :=
      fun X => isRightExactLinear_comp_aux hG X.property
    exact
      { faithful :=
          { map_injective := fun {X Y} a b hab => by
              apply ObjectProperty.hom_ext
              apply W.map_injective
              refine natTrans_ext h (hc X) (hc Y) (W.map a.hom) (W.map b.hom) fun m n => ?_
              have e1 := congrArg (fun t => (t.hom.app m).app n) hab
              exact e1 }
        full :=
          { map_surjective := fun {X Y} β => by
              obtain ⟨θ, hθ, -⟩ := existsUnique_natTrans h (hc X) (hc Y) β.hom
              obtain ⟨φ, hφ⟩ := W.map_surjective (show W.obj X.obj ⟶ W.obj Y.obj from θ)
              refine ⟨ObjectProperty.homMk φ, ?_⟩
              apply ObjectProperty.hom_ext
              ext m n
              have e1 := congrArg (fun t => t.app ((T.obj m).obj n)) hφ
              exact e1.trans (hθ m n) }
        essSurj :=
          { mem_essImage := fun B => by
              obtain ⟨F, hF, ⟨i⟩⟩ := exists_factorization h B.obj B.property
              let j : G ⋙ e.inverse ⋙ F ≅ F :=
                ((Functor.whiskeringRight P P L).obj F).mapIso e.unitIso.symm
              let i' : T ⋙ (Functor.whiskeringRight N P L).obj (G ⋙ e.inverse ⋙ F) ≅
                  T ⋙ (Functor.whiskeringRight N P L).obj F :=
                ((Functor.whiskeringLeft M (N ⥤ P) (N ⥤ L)).obj T).mapIso
                  ((Functor.whiskeringRight N P L).mapIso j)
              exact ⟨⟨e.inverse ⋙ F, isRightExactLinear_comp_aux hinv hF⟩,
                ⟨ObjectProperty.isoMk _ (i' ≪≫ i)⟩⟩ } }

/-- A universal right exact bilinear functor followed by a right exact linear functor `G`
is again universal exactly when `G` is an equivalence of categories. -/
theorem postcomp_iff_isEquivalence {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T)
    (G : P ⥤ P') (hG : IsRightExactLinear k G) :
    IsDeligneTensorProduct k (T ⋙ (Functor.whiskeringRight N P P').obj G) ↔
      G.IsEquivalence :=
  ⟨h.isEquivalence_of_postcomp G hG, fun _ => postcomp_of_isEquivalence h G hG⟩

/-- The Deligne tensor product is unique up to equivalence: any two universal right exact
bilinear functors out of `M × N` differ by a right exact linear equivalence between their
targets. -/
theorem exists_equivalence {T : M ⥤ N ⥤ P} {T' : M ⥤ N ⥤ P'}
    (h : IsDeligneTensorProduct k T) (h' : IsDeligneTensorProduct k T') :
    ∃ (e : P ≌ P') (_ : IsRightExactLinear k e.functor),
      Nonempty (T ⋙ (Functor.whiskeringRight N P P').obj e.functor ≅ T') :=
  h.exists_equivalence h'

open scoped ZeroObject in
/-- The Deligne tensor product with a zero category is a zero category: if every object of
`M` is a zero object, so is every object of a Deligne tensor product of `M` and `N`, since
its identity functor and its zero functor have isomorphic composites with the universal
functor. -/
theorem isZero_of_forall_isZero_left {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T)
    (hM : ∀ m : M, IsZero m) (X : P) : IsZero X := by
  obtain ⟨a, rfl⟩ := h.abelian
  have hz : ∀ (m : M) (n : N), IsZero ((T.obj m).obj n) := fun m n => by
    have := (h.isRightExactBilinear.2 n).1
    exact (T.flip.obj n).map_isZero (hM m)
  have e : T ⋙ (Functor.whiskeringRight N P P).obj (𝟭 P) ≅
      T ⋙ (Functor.whiskeringRight N P P).obj ((Functor.const P).obj 0) :=
    NatIso.ofComponents
      (fun m => NatIso.ofComponents (fun n => (hz m n).isoZero)
        (fun _ => (isZero_zero P).eq_of_tgt _ _))
      (fun _ => NatTrans.ext (funext fun _ => (isZero_zero P).eq_of_tgt _ _))
  obtain ⟨i⟩ := factorization_unique h isRightExactLinear_id
    (isRightExactLinear_const_of_isZero (isZero_zero P)) e
  exact (isZero_zero P).of_iso (i.app X)

/-- A universal right exact bilinear functor vanishes at no pair of objects at which some
right exact bilinear functor to an abelian category does not vanish. -/
theorem not_isZero_obj {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) {L : Type u}
    [Category.{v} L] [Abelian L] [Linear k L] (F : M ⥤ N ⥤ L) (hF : IsRightExactBilinear k F)
    {m : M} {n : N} (hFmn : ¬ IsZero ((F.obj m).obj n)) : ¬ IsZero ((T.obj m).obj n) := by
  intro hT
  obtain ⟨G, hG, ⟨e⟩⟩ := exists_factorization h F hF
  have := hG.1
  exact hFmn ((G.map_isZero hT).of_iso ((e.app m).app n).symm)

end

section UnitGenerated

open MonoidalCategory

variable {k : Type w} [Field k]
variable {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V] [MonoidalCategory V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

variable (hdec : ∀ X : V, ∃ (n : ℕ) (π : Fin n → (X ⟶ 𝟙_ V)) (ι : Fin n → (𝟙_ V ⟶ X)),
  ∑ i, π i ≫ ι i = 𝟙 X)
variable (hend : ∀ e : 𝟙_ V ⟶ 𝟙_ V, ∃ c : k, e = c • 𝟙 (𝟙_ V))
variable (hT : IsRightExactBilinear k (Functor.curry.obj (tensor V)))

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- Composition with the tensor product functor sends a transformation `θ` to the family
of its components at the objects `X ⊗ Y`. -/
theorem postcompBilinear_map_app {G G' : (rightExactLinear k V L).FullSubcategory} (θ : G ⟶ G')
    (X Y : V) :
    (((postcompBilinear k L (Functor.curry.obj (tensor V)) hT).map θ).hom.app X).app Y =
      θ.hom.app (X ⊗ Y) :=
  rfl

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- Composition with the tensor product functor is faithful on right exact linear functors:
a transformation is determined by its components at the objects `𝟙 ⊗ W`. -/
theorem postcompBilinear_faithful :
    (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).Faithful where
  map_injective {G G'} θ θ' e := by
    apply ObjectProperty.hom_ext
    ext W
    have h1 : ∀ φ : G ⟶ G', φ.hom.app W =
        G.obj.map (λ_ W).inv ≫ φ.hom.app (𝟙_ V ⊗ W) ≫ G'.obj.map (λ_ W).hom := by
      intro φ
      rw [← φ.hom.naturality, ← Category.assoc, ← Functor.map_comp]
      simp
    have h2 : θ.hom.app (𝟙_ V ⊗ W) = θ'.hom.app (𝟙_ V ⊗ W) := by
      rw [← postcompBilinear_map_app hT θ, ← postcompBilinear_map_app hT θ', e]
    rw [h1 θ, h1 θ', h2]

/-- The components of a transformation between two composites with the tensor product
functor, as morphisms `G (X ⊗ Y) ⟶ G' (X ⊗ Y)`. -/
def component {G G' : (rightExactLinear k V L).FullSubcategory}
    (β : (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).obj G ⟶
      (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).obj G') (X Y : V) :
    G.obj.obj (X ⊗ Y) ⟶ G'.obj.obj (X ⊗ Y) :=
  (β.hom.app X).app Y

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The components of a transformation between composites with the tensor product functor
are natural in the second variable. -/
theorem component_naturality_right {G G' : (rightExactLinear k V L).FullSubcategory}
    (β : (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).obj G ⟶
      (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).obj G') (X : V) {Y Y' : V}
    (g : Y ⟶ Y') :
    G.obj.map (X ◁ g) ≫ component hT β X Y' = component hT β X Y ≫ G'.obj.map (X ◁ g) := by
  rw [← id_tensorHom]
  exact (β.hom.app X).naturality g

omit [MonoidalPreadditive V] [MonoidalLinear k V] in
/-- The components of a transformation between composites with the tensor product functor
are natural in the first variable. -/
theorem component_naturality_left {G G' : (rightExactLinear k V L).FullSubcategory}
    (β : (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).obj G ⟶
      (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).obj G') {X X' : V} (f : X ⟶ X')
    (Y : V) :
    G.obj.map (f ▷ Y) ≫ component hT β X' Y = component hT β X Y ≫ G'.obj.map (f ▷ Y) := by
  rw [← tensorHom_id]
  exact congrArg (fun t => t.app Y) (β.hom.naturality f)

omit [MonoidalLinear k V] in
include hdec in
/-- Composition with the tensor product functor is full on right exact linear functors. -/
theorem postcompBilinear_full :
    (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).Full where
  map_surjective {G G'} β := by
    have := G'.property.1
    let θ : G.obj ⟶ G'.obj :=
      { app := fun W => G.obj.map (λ_ W).inv ≫ component hT β (𝟙_ V) W ≫ G'.obj.map (λ_ W).hom
        naturality := fun W W' g => by
          have h1 : G.obj.map g ≫ G.obj.map (λ_ W').inv =
              G.obj.map (λ_ W).inv ≫ G.obj.map (𝟙_ V ◁ g) := by
            rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_inv_naturality]
          have h2 : G'.obj.map (𝟙_ V ◁ g) ≫ G'.obj.map (λ_ W').hom =
              G'.obj.map (λ_ W).hom ≫ G'.obj.map g := by
            rw [← Functor.map_comp, ← Functor.map_comp, leftUnitor_naturality]
          rw [reassoc_of% h1, reassoc_of% (component_naturality_right hT β (𝟙_ V) g), h2]
          simp }
    refine ⟨ObjectProperty.homMk θ, ?_⟩
    apply ObjectProperty.hom_ext
    ext X Y
    refine UnitGenerated.family_ext hdec (G := G.obj) (G' := G'.obj) (fun X Y => θ.app (X ⊗ Y))
      (component hT β) (fun f Y => θ.naturality (f ▷ Y))
      (component_naturality_left hT β) (fun Y => ?_) X Y
    have h3 : (λ_ (𝟙_ V ⊗ Y)).hom = 𝟙_ V ◁ (λ_ Y).hom := by
      rw [← cancel_mono (λ_ Y).hom, leftUnitor_naturality]
    have h4 : (λ_ (𝟙_ V ⊗ Y)).inv = 𝟙_ V ◁ (λ_ Y).inv := by
      rw [← cancel_mono (λ_ (𝟙_ V ⊗ Y)).hom, Iso.inv_hom_id, h3, ← whiskerLeft_comp,
        Iso.inv_hom_id, whiskerLeft_id]
    change G.obj.map (λ_ (𝟙_ V ⊗ Y)).inv ≫ component hT β (𝟙_ V) (𝟙_ V ⊗ Y) ≫
      G'.obj.map (λ_ (𝟙_ V ⊗ Y)).hom = component hT β (𝟙_ V) Y
    rw [h3, h4, ← component_naturality_right, ← Category.assoc, ← Functor.map_comp,
      ← whiskerLeft_comp]
    simp

include hdec hend in
/-- Composition with the tensor product functor is essentially surjective onto right exact
bilinear functors: such a functor `B` is recovered from `B (𝟙, -)`. -/
theorem postcompBilinear_essSurj :
    (postcompBilinear k L (Functor.curry.obj (tensor V)) hT).EssSurj where
  mem_essImage B := by
    choose n π ι hsum using hdec
    have hB : IsRightExactBilinear k B.obj := B.property
    let e : ∀ X Y : V, (B.obj.obj (𝟙_ V)).obj (X ⊗ Y) ≅ (B.obj.obj X).obj Y := fun X Y =>
      { hom := UnitGenerated.compHom B.obj (π X) (ι X) Y
        inv := UnitGenerated.compInv B.obj (π X) (ι X) Y
        hom_inv_id := UnitGenerated.compHom_compInv hend B.obj hB (π X) (ι X) (hsum X) Y
        inv_hom_id := UnitGenerated.compInv_compHom hend B.obj hB (π X) (ι X) (hsum X) Y }
    refine ⟨⟨B.obj.obj (𝟙_ V), hB.1 (𝟙_ V)⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    refine NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => e X Y) ?_) ?_
    · intro Y Y' g
      have := UnitGenerated.compHom_naturality_right B.obj (π X) (ι X) g
      rw [← id_tensorHom] at this
      exact this
    · intro X X' f
      ext Y
      have := UnitGenerated.compHom_naturality_left hend B.obj hB (π X) (ι X) (hsum X) (π X')
        (ι X') (hsum X') f Y
      rw [← tensorHom_id] at this
      exact this

include hdec hend hT in
/-- In a `k`-linear monoidal category in which the identity of every object is a finite sum
of morphisms that factor through the unit object, and in which the endomorphisms of the
unit object are the scalars, the tensor product functor is a Deligne tensor product of the
category with itself. -/
theorem isDeligneTensorProduct_tensor_of_unit_generated
    (hab : ∃ a : Abelian V, a.toPreadditive = ‹Preadditive V›) :
    IsDeligneTensorProduct k (Functor.curry.obj (tensor V)) where
  isRightExactBilinear := hT
  abelian := hab
  isEquivalence _ _ _ _ :=
    { faithful := postcompBilinear_faithful hT
      full := postcompBilinear_full hdec hT
      essSurj := postcompBilinear_essSurj hdec hend hT }

/-- The tensor product of finite-dimensional vector spaces over `k` is a Deligne tensor
product of the category of finite-dimensional vector spaces with itself: `Vect ⊠ Vect` is
`Vect`. -/
theorem isDeligneTensorProduct_tensor_fgModuleCat (k : Type w) [Field k] :
    IsDeligneTensorProduct k (Functor.curry.obj (tensor (FGModuleCat.{w} k))) :=
  isDeligneTensorProduct_tensor_of_unit_generated (fgModuleCat_exists_unit_decomposition k)
    (fgModuleCat_unit_end_exists_smul k) (fgModuleCat_isRightExactBilinear_curry_tensor k)
    ⟨inferInstance, rfl⟩

end UnitGenerated

section examples

open MonoidalCategory TensorProduct

open scoped ZeroObject

variable (k : Type w) [Field k]

/-- Existence for module categories: for finite-dimensional algebras `A` and `B` over `k`,
the finitely generated modules over `A ⊗ B` are a Deligne tensor product of those over `A`
and those over `B`, by a functor that sends the pair of regular modules to the regular
module. -/
theorem exists_isDeligneTensorProduct_fgModuleCat (A B : Type v) [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    ∃ T : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ FGModuleCat.{v} (A ⊗[k] B),
      Nonempty ((T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅
        FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B)) ∧ IsDeligneTensorProduct k T :=
  ⟨FiniteModules.tensorFunctor k, ⟨FiniteModules.tensorRingIso k A B⟩,
    FiniteModules.isDeligneTensorProduct_tensorFunctor k A B⟩

/-- A functor `Vect × Vect → Vect` that vanishes at the pair of one-dimensional spaces is
not a Deligne tensor product of `Vect` with itself. -/
theorem not_isDeligneTensorProduct_of_isZero_vect
    (T : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ FGModuleCat.{w} k)
    (hT : IsZero ((T.obj (𝟙_ (FGModuleCat.{w} k))).obj (𝟙_ (FGModuleCat.{w} k)))) :
    ¬ IsDeligneTensorProduct k T := by
  intro h
  have : Simple (FGModuleCat.of k k) := fgModuleCat_simple_field
  refine not_isZero_obj h (Functor.curry.obj (tensor (FGModuleCat.{w} k)))
    (fgModuleCat_isRightExactBilinear_curry_tensor k) (fun h0 => ?_) hT
  exact Simple.not_isZero (FGModuleCat.of k k)
    (h0.of_iso (λ_ (𝟙_ (FGModuleCat.{w} k))).symm)

/-- There is a right exact bilinear functor `Vect × Vect → Vect` that is not a Deligne
tensor product: one that sends every pair of spaces to a zero object. -/
theorem exists_not_isDeligneTensorProduct_vect :
    ∃ T : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ FGModuleCat.{w} k,
      IsRightExactBilinear k T ∧ (∀ X Y : FGModuleCat.{w} k, IsZero ((T.obj X).obj Y)) ∧
        ¬ IsDeligneTensorProduct k T :=
  ⟨Functor.curry.obj (tensor (FGModuleCat.{w} k)) ⋙
      (Functor.whiskeringRight _ _ _).obj ((Functor.const _).obj (0 : FGModuleCat.{w} k)),
    (fgModuleCat_isRightExactBilinear_curry_tensor k).postcomp
      (isRightExactLinear_const_of_isZero (isZero_zero _)),
    fun _ _ => isZero_zero _,
    not_isDeligneTensorProduct_of_isZero_vect k _ (isZero_zero _)⟩

/-- The Deligne tensor product of `Vect` with itself agrees with the Deligne product in the
form of a completion under direct sums (`TensorCat.IsDeligneProduct`): a functor
`Vect × Vect → E` has the latter property exactly when its curried form is a universal
right exact bilinear functor. -/
theorem isDeligneProduct_iff_isDeligneTensorProduct_vect {E : Type (w + 1)} [Category.{w} E]
    [Preadditive E] [Linear k E] (T : FGModuleCat.{w} k × FGModuleCat.{w} k ⥤ E) :
    IsDeligneProduct k T ↔ IsDeligneTensorProduct k (Functor.curry.obj T) := by
  have h0 := isDeligneProduct_tensor_fgModuleCat k
  have h1 := isDeligneTensorProduct_tensor_fgModuleCat k
  constructor
  · intro h
    obtain ⟨F, hA, hL, ⟨i⟩⟩ := h0.exists_equivalence h
    have : PreservesColimitsOfSize.{0, 0} F.functor := inferInstance
    have hF : IsRightExactLinear k F.functor :=
      ⟨hA, hL, PreservesFiniteColimits.mk fun J _ _ => inferInstance⟩
    exact (postcomp_of_isEquivalence h1 F.functor hF).of_iso (Functor.curry.mapIso i)
  · intro h
    obtain ⟨e, he, ⟨φ⟩⟩ := h1.exists_equivalence h
    have := he.1
    have := he.2.1
    have φ' : Functor.curry.obj (tensor (FGModuleCat.{w} k) ⋙ e.functor) ≅
        Functor.curry.obj T := φ
    exact (h0.comp_equivalence e).of_iso
      ((Functor.currying.counitIso.app (tensor (FGModuleCat.{w} k) ⋙ e.functor)).symm ≪≫
        Functor.uncurry.mapIso φ' ≪≫ Functor.currying.counitIso.app T)

attribute [local instance] FiniteModules.vectRightAction FiniteModules.vectLeftAction

/-- The Deligne tensor product is the relative Deligne tensor product over vector spaces:
for finite-dimensional algebras `A` and `B`, one and the same functor to the modules over
`A ⊗ B` is a Deligne tensor product of the two module categories and, with a balancing
over `Vect`, their relative Deligne tensor product over `Vect`. -/
theorem exists_isRelativeDeligneProduct_vect_fgModuleCat (A B : Type w) [Ring A] [Ring B]
    [Algebra k A] [Algebra k B] [Module.Finite k A] [Module.Finite k B] :
    ∃ F : BalancedFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} A) (FGModuleCat.{w} B)
        (FGModuleCat.{w} (A ⊗[k] B)),
      IsDeligneTensorProduct k F.functor ∧ IsRelativeDeligneProduct k F :=
  ⟨FiniteModules.tensorBalanced k A B, FiniteModules.isDeligneTensorProduct_tensorFunctor k A B,
    FiniteModules.isRelativeDeligneProduct_tensorBalanced k A B⟩

end examples

/-! ### Finite linear categories -/

section finite

open TensorProduct

variable {k : Type w} [Field k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

variable (k M N) in
/-- Theorem 2.2.17 (1): two finite linear categories have a Deligne tensor product. -/
theorem exists_isDeligneTensorProduct :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (T : M ⥤ N ⥤ P), IsDeligneTensorProduct k T :=
  have ⟨P, _, _, _, T, _, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k M N
  ⟨P, _, _, _, T, hT⟩

/-- Theorem 2.2.17 (1), (4): the Deligne tensor product of finite linear categories is a finite
linear category, its functor is exact in each variable, and the morphisms between products are the
tensor products of the morphisms: `Hom (m ⊠ n, m' ⊠ n') = Hom (m, m') ⊗ Hom (n, n')`. -/
theorem isFiniteAbelian_exact_hom {T : M ⥤ N ⥤ P} (h : IsDeligneTensorProduct k T) :
    IsFiniteAbelian k P ∧
      (∀ m, PreservesFiniteLimits (T.obj m) ∧ PreservesFiniteColimits (T.obj m)) ∧
      (∀ n, PreservesFiniteLimits (T.flip.obj n) ∧ PreservesFiniteColimits (T.flip.obj n)) ∧
      ∀ (m m' : M) (n n' : N),
        ∃ e : (m ⟶ m') ⊗[k] (n ⟶ n') ≃ₗ[k] ((T.obj m).obj n ⟶ (T.obj m').obj n'),
          ∀ f g, e (f ⊗ₜ[k] g) = (T.map f).app n ≫ (T.obj m').map g :=
  ⟨h.isFiniteAbelian,
    fun m => ⟨h.preservesFiniteLimits_obj m, (h.isRightExactBilinear.1 m).2.2⟩,
    fun n => ⟨h.preservesFiniteLimits_flip_obj n, (h.isRightExactBilinear.2 n).2.2⟩,
    h.exists_linearEquiv_hom⟩

end finite

end TensorCat.DeligneTensorSanity
