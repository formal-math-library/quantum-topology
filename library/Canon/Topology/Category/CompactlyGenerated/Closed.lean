import Canon.Topology.Category.CompactlyGenerated
import Canon.CategoryTheory.Enriched.Limits.Weighted
import Mathlib.Topology.Convenient.HomSpace
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.Category.CompHaus.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.Topology.UnitInterval


universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology

namespace KTop

abbrev KTest : CompHaus.{u} → Type u := fun K ↦ K

end KTop

open KTop

abbrev KTop : Type (u + 1) := GeneratedByTopCat.{u} KTest.{u}

namespace KTop


theorem isGeneratedBy_iff (Y : Type u) [TopologicalSpace Y] :
    IsGeneratedBy KTest.{u} Y ↔ UCompactlyGeneratedSpace.{u} Y := by
  constructor
  · intro h
    exact uCompactlyGeneratedSpace_of_isOpen fun s hs ↦
      (IsGeneratedBy.isOpen_iff KTest.{u}).2 fun K f ↦ hs K f
  · intro h
    refine ⟨continuous_def.2 fun U hU ↦ ?_⟩
    rw [WithGeneratedByTopology.isOpen_iff] at hU
    exact UCompactlyGeneratedSpace.isOpen fun K f ↦ hU f

theorem generatedBy_eq_compactlyGenerated (T : Type u) [TopologicalSpace T] :
    TopologicalSpace.generatedBy KTest.{u} (Y := T) =
      TopologicalSpace.compactlyGenerated.{u} T := by
  rw [TopologicalSpace.generatedBy_eq_coinduced]
  rfl

def toCompactlyGenerated : KTop.{u} ⥤ CompactlyGenerated.{u, u} where
  obj X := @CompactlyGenerated.mk X.obj ((isGeneratedBy_iff X.obj).1 X.property)
  map f := InducedCategory.homMk f.hom

def ofCompactlyGenerated : CompactlyGenerated.{u, u} ⥤ KTop.{u} where
  obj X := ⟨X.toTop, (isGeneratedBy_iff X.toTop).2 X.is_compactly_generated⟩
  map f := ObjectProperty.homMk f.hom

def equivCompactlyGenerated : KTop.{u} ≌ CompactlyGenerated.{u, u} where
  functor := toCompactlyGenerated
  inverse := ofCompactlyGenerated
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
  functor_unitIso_comp _ := rfl

theorem toCompactlyGenerated_comp_toTop :
    toCompactlyGenerated.{u} ⋙ CompactlyGenerated.compactlyGeneratedToTop.{u, u} =
      GeneratedByTopCat.toTopCat :=
  rfl


abbrev kify (T : Type u) [TopologicalSpace T] : KTop.{u} :=
  GeneratedByTopCat.of (WithGeneratedByTopology KTest.{u} T)

theorem kify_eq_toCompactlyGenerated (T : TopCat.{u}) :
    (toCompactlyGenerated.obj (kify T)).toTop =
      (TopCat.toCompactlyGenerated.{u, u}.obj T).toTop := by
  change @TopCat.of T (TopologicalSpace.generatedBy KTest.{u}) =
    @TopCat.of T (TopologicalSpace.compactlyGenerated.{u} T)
  rw [generatedBy_eq_compactlyGenerated]

abbrev ap {A B : KTop.{u}} (f : A ⟶ B) : A → B := f.hom.hom

abbrev mk {A B : KTop.{u}} (f : A → B) (hf : Continuous f) : A ⟶ B :=
  ObjectProperty.homMk (TopCat.ofHom ⟨f, hf⟩)

lemma ap_comp {A B C : KTop.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    ap (f ≫ g) x = ap g (ap f x) := rfl

lemma hom_ext' {A B : KTop.{u}} {f g : A ⟶ B} (h : ∀ x, ap f x = ap g x) : f = g :=
  ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext h))

abbrev toK {T : Type u} [TopologicalSpace T] : T → WithGeneratedByTopology KTest.{u} T :=
  (WithGeneratedByTopology.equiv (X := KTest.{u}) (Y := T)).symm

abbrev fromK {T : Type u} [TopologicalSpace T] : WithGeneratedByTopology KTest.{u} T → T :=
  WithGeneratedByTopology.equiv (X := KTest.{u}) (Y := T)

lemma continuous_toK_comp {A : KTop.{u}} {T : Type u} [TopologicalSpace T] (g : A → T)
    (hg : Continuous g) : Continuous (fun a ↦ toK (g a)) :=
  (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTest.{u}) g).2 hg

lemma continuous_comp_fromK {T Z : Type u} [TopologicalSpace T] [TopologicalSpace Z] (h : T → Z)
    (hh : ContinuousGeneratedBy KTest.{u} h) : Continuous (fun x ↦ h (fromK x)) := by
  rw [WithGeneratedByTopology.continuous_from_iff]
  exact fun _ f ↦ hh f


abbrev Pt : KTop.{u} := GeneratedByTopCat.of PUnit.{u + 1}

def ptIsTerminal : IsTerminal Pt.{u} :=
  IsTerminal.ofUniqueHom (fun _ ↦ mk (fun _ ↦ PUnit.unit) continuous_const)
    fun _ _ ↦ hom_ext' fun _ ↦ rfl

def ptCone : LimitCone (Functor.empty.{0} KTop.{u}) := ⟨asEmptyCone Pt, ptIsTerminal⟩

abbrev Pr (A B : KTop.{u}) : KTop.{u} := kify (A × B)

abbrev ofP {A B : KTop.{u}} (a : A) (b : B) : Pr A B := toK (T := A × B) (a, b)

abbrev fromP {A B : KTop.{u}} (x : Pr A B) : A × B := fromK (T := A × B) x

def pfst (A B : KTop.{u}) : Pr A B ⟶ A :=
  mk (fun x ↦ (fromP x).1) (continuous_fst.comp WithGeneratedByTopology.continuous_equiv)

def psnd (A B : KTop.{u}) : Pr A B ⟶ B :=
  mk (fun x ↦ (fromP x).2) (continuous_snd.comp WithGeneratedByTopology.continuous_equiv)

def plift {T A B : KTop.{u}} (f : T ⟶ A) (g : T ⟶ B) : T ⟶ Pr A B :=
  mk (fun t ↦ ofP (ap f t) (ap g t))
    (continuous_toK_comp (T := A × B) _ (f.hom.hom.continuous.prodMk g.hom.hom.continuous))

lemma pr_ext {A B : KTop.{u}} {x y : Pr A B} (h₁ : (fromP x).1 = (fromP y).1)
    (h₂ : (fromP x).2 = (fromP y).2) : x = y :=
  (WithGeneratedByTopology.equiv (X := KTest.{u}) (Y := A × B)).injective (Prod.ext h₁ h₂)

def prCone (A B : KTop.{u}) : LimitCone (pair A B) :=
  ⟨BinaryFan.mk (pfst A B) (psnd A B),
    BinaryFan.IsLimit.mk _ (fun f g ↦ plift f g) (fun _ _ ↦ hom_ext' fun _ ↦ rfl)
      (fun _ _ ↦ hom_ext' fun _ ↦ rfl)
      fun _ _ _ h₁ h₂ ↦ hom_ext' fun t ↦
        pr_ext (congrArg (fun h ↦ ap h t) h₁) (congrArg (fun h ↦ ap h t) h₂)⟩

instance cartesianMonoidal : CartesianMonoidalCategory KTop.{u} :=
  .ofChosenFiniteProducts ptCone prCone

lemma tensorObj_eq (A B : KTop.{u}) : A ⊗ B = Pr A B := rfl

lemma tensorUnit_eq : 𝟙_ KTop.{u} = Pt := rfl

lemma fst_eq (A B : KTop.{u}) : fst A B = pfst A B := rfl

lemma snd_eq (A B : KTop.{u}) : snd A B = psnd A B := rfl

lemma lift_eq {T A B : KTop.{u}} (f : T ⟶ A) (g : T ⟶ B) : lift f g = plift f g := rfl

lemma tensor_ext {A B : KTop.{u}} {z z' : (A ⊗ B : KTop.{u})}
    (h₁ : ap (fst A B) z = ap (fst A B) z') (h₂ : ap (snd A B) z = ap (snd A B) z') : z = z' :=
  pr_ext h₁ h₂


instance isGeneratedBy_prod (K L : CompHaus.{u}) : IsGeneratedBy KTest.{u} (KTest K × KTest L) :=
  inferInstanceAs (IsGeneratedBy KTest.{u} (KTest (CompHaus.of (K × L))))

abbrev Map (A C : KTop.{u}) : KTop.{u} := kify (ContinuousMapGeneratedBy KTest.{u} A C)

abbrev fn {A C : KTop.{u}} (v : Map A C) : ContinuousMapGeneratedBy KTest.{u} A C :=
  fromK (T := ContinuousMapGeneratedBy KTest.{u} A C) v

abbrev toM {A C : KTop.{u}} (g : ContinuousMapGeneratedBy KTest.{u} A C) : Map A C :=
  toK (T := ContinuousMapGeneratedBy KTest.{u} A C) g

lemma map_ext {A C : KTop.{u}} {v w : Map A C} (h : ∀ a, fn v a = fn w a) : v = w :=
  (WithGeneratedByTopology.equiv (X := KTest.{u})
    (Y := ContinuousMapGeneratedBy KTest.{u} A C)).injective
      (ContinuousMapGeneratedBy.ext (funext h))

def curryK {A B C : KTop.{u}} (φ : A ⊗ B ⟶ C) : B ⟶ Map A C :=
  let g : ContinuousMapGeneratedBy KTest.{u} (A × B) C :=
    ⟨fun x ↦ ap φ (toK (T := A × B) x), fun i f ↦ φ.hom.hom.continuous.comp
      ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := KTest.{u})
        (f : KTest i → A × B)).2 f.continuous)⟩
  mk (fun b ↦ toM (ContinuousMapGeneratedBy.curryEquiv g b))
    (continuous_toK_comp (T := ContinuousMapGeneratedBy KTest.{u} A C) _
      ((IsGeneratedBy.continuous_iff KTest.{u} _).2
      (ContinuousMapGeneratedBy.curryEquiv g).prop))

def uncurryK {A B C : KTop.{u}} (ψ : B ⟶ Map A C) : A ⊗ B ⟶ C :=
  let ψ' : ContinuousMapGeneratedBy KTest.{u} B (ContinuousMapGeneratedBy KTest.{u} A C) :=
    ⟨fun b ↦ fn (ap ψ b),
      ((WithGeneratedByTopology.continuous_equiv (X := KTest.{u})
        (Y := ContinuousMapGeneratedBy KTest.{u} A C)).comp
          ψ.hom.hom.continuous).continuousGeneratedBy⟩
  mk (fun x ↦ ContinuousMapGeneratedBy.curryEquiv.symm ψ' (fromP x))
    (continuous_comp_fromK (T := A × B) _ (ContinuousMapGeneratedBy.curryEquiv.symm ψ').prop)

lemma curryK_apply {A B C : KTop.{u}} (φ : A ⊗ B ⟶ C) (b : B) (a : A) :
    fn (ap (curryK φ) b) a = ap φ (ofP a b) := rfl

lemma uncurryK_apply {A B C : KTop.{u}} (ψ : B ⟶ Map A C) (z : (A ⊗ B : KTop.{u})) :
    ap (uncurryK ψ) z = fn (ap ψ (ap (snd A B) z)) (ap (fst A B) z) := rfl

def homEquiv (A B C : KTop.{u}) : (A ⊗ B ⟶ C) ≃ (B ⟶ Map A C) where
  toFun := curryK
  invFun := uncurryK
  left_inv _ := hom_ext' fun _ ↦ rfl
  right_inv _ := hom_ext' fun _ ↦ map_ext fun _ ↦ rfl

lemma homEquiv_naturality (A : KTop.{u}) (B' B C : KTop.{u}) (f : B' ⟶ B) (g : A ⊗ B ⟶ C) :
    homEquiv A B' C ((A ◁ f) ≫ g) = f ≫ homEquiv A B C g :=
  hom_ext' fun _ ↦ map_ext fun _ ↦ rfl

instance monoidalClosed : MonoidalClosed KTop.{u} where
  closed A :=
    { rightAdj := Adjunction.rightAdjointOfEquiv (F := tensorLeft A) (G_obj := Map A)
        (homEquiv A) (homEquiv_naturality A)
      adj := Adjunction.adjunctionOfEquivRight (F := tensorLeft A) (G_obj := Map A)
        (homEquiv A) (homEquiv_naturality A) }

instance enrichedSelf : EnrichedOrdinaryCategory KTop.{u} KTop.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

lemma ihom_obj (A C : KTop.{u}) : (ihom A).obj C = Map A C := rfl


lemma curry_eq {A B C : KTop.{u}} (f : A ⊗ B ⟶ C) : MonoidalClosed.curry f = curryK f := by
  change ((Adjunction.adjunctionOfEquivRight (F := tensorLeft A) (G_obj := Map A)
    (homEquiv A) (homEquiv_naturality A)).homEquiv B C) f = _
  rw [Adjunction.adjunctionOfEquivRight, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

def fnI {A C : KTop.{u}} (v : (ihom A).obj C) : A → C := fn (A := A) (C := C) v

lemma ihomI_ext {A C : KTop.{u}} {v w : (ihom A).obj C} (h : ∀ a, fnI v a = fnI w a) : v = w :=
  map_ext h

lemma curry_apply {A B C : KTop.{u}} (f : A ⊗ B ⟶ C) (b : B) (a : A) :
    fnI (ap (MonoidalClosed.curry f) b) a = ap f (ofP a b) := by
  rw [curry_eq]
  rfl

lemma ev_apply (X Y : KTop.{u}) (z : (X ⊗ (ihom X).obj Y : KTop.{u})) :
    ap ((ihom.ev X).app Y) z = fnI (ap (snd _ _) z) (ap (fst _ _) z) := rfl

lemma comp_apply (X Y Z : KTop.{u}) (w : ((ihom X).obj Y ⊗ (ihom Y).obj Z : KTop.{u})) (x : X) :
    fnI (ap (MonoidalClosed.comp X Y Z) w) x =
      fnI (ap (snd _ _) w) (fnI (ap (fst _ _) w) x) := by
  rw [MonoidalClosed.comp_eq, curry_apply]
  rfl


def cotensorCounit (K X : KTop.{u}) : K ⟶ (ihom ((ihom K).obj X)).obj X :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ (ihom.ev K).app X)

lemma cotensorCounit_apply (K X : KTop.{u}) (k : K) (v : (ihom K).obj X) :
    fnI (ap (cotensorCounit K X) k) v = fnI v k := by
  rw [cotensorCounit, curry_apply]
  rfl

lemma cotensor_key (K X Y L : KTop.{u}) (φ : L ⟶ (ihom Y).obj ((ihom K).obj X))
    (w : (L ⊗ K : KTop.{u})) (y : Y) :
    fnI (ap ((φ ⊗ₘ cotensorCounit K X) ≫
      MonoidalClosed.comp Y ((ihom K).obj X) X) w) y =
      fnI (fnI (ap φ (ap (fst L K) w)) y) (ap (snd L K) w) := by
  rw [ap_comp, comp_apply]
  exact cotensorCounit_apply K X _ _

lemma cotensor_bijective (K X Y L : KTop.{u}) :
    Function.Bijective fun φ : L ⟶ (ihom Y).obj ((ihom K).obj X) ↦
      (φ ⊗ₘ cotensorCounit K X) ≫ MonoidalClosed.comp Y ((ihom K).obj X) X := by
  refine ⟨fun φ₁ φ₂ h ↦ hom_ext' fun l ↦ ihomI_ext fun y ↦ ihomI_ext fun k ↦ ?_, fun ψ ↦ ?_⟩
  · have := congrArg (fun v ↦ fnI v y) (congrArg (fun g ↦ ap g (ofP l k)) h)
    exact (cotensor_key K X Y L φ₁ (ofP l k) y).symm.trans
      (this.trans (cotensor_key K X Y L φ₂ (ofP l k) y))
  · let θ : (K ⊗ (Y ⊗ L) : KTop.{u}) ⟶ X :=
      lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ MonoidalClosed.uncurry ψ
    refine ⟨MonoidalClosed.curry (MonoidalClosed.curry θ),
      hom_ext' fun w ↦ ihomI_ext fun y ↦ ?_⟩
    change fnI (ap ((_ ⊗ₘ cotensorCounit K X) ≫ _) w) y = _
    rw [cotensor_key]
    simp only [curry_eq]
    rfl

theorem isCotensor (K X : KTop.{u}) :
    Enriched.IsCotensor K X ((ihom K).obj X) (cotensorCounit K X) :=
  fun A Y μ ↦ (cotensor_bijective K X Y A).existsUnique μ


instance isGeneratedBy_Iobj : IsGeneratedBy KTest.{u} (ULift.{u} unitInterval) :=
  inferInstanceAs (IsGeneratedBy KTest.{u} (KTest (CompHaus.of (ULift.{u} unitInterval))))

abbrev Iobj : KTop.{u} := GeneratedByTopCat.of (ULift.{u} unitInterval)

def endpoint (t : unitInterval) : 𝟙_ KTop.{u} ⟶ Iobj.{u} :=
  mk (fun _ ↦ ULift.up t) continuous_const

theorem isCotensor_Iobj (Y : KTop.{u}) :
    Enriched.IsCotensor Iobj Y ((ihom Iobj).obj Y) (cotensorCounit Iobj Y) :=
  isCotensor Iobj Y

end KTop
