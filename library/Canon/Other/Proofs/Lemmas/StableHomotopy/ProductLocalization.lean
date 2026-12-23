import Canon.Other.Proofs.StableHomotopy.StableSpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.BoundarySpan
import Canon.Other.Proofs.Lemmas.StableHomotopy.ProductClasses
import Canon.Other.Proofs.Lemmas.StableHomotopy.SpanEquivalences
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Localization.FiniteProducts

/-!
# Products in the localised categories of spectra

Spectra, Borel spectra and spans over the twist have binary products, formed level by level and
componentwise, and these keep the weak equivalences. Hence localisation keeps them: classes of
maps into a product are pairs of classes. Twisting, looping and constant spans keep products.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open CategoryTheory Limits Spectrum

/-- Localisation keeps binary products that keep the weak equivalences. -/
def isLimitLocalizedPair {C : Type*} [Category* C] (W : MorphismProperty C) [W.IsMultiplicative]
    (hiso : MorphismProperty.isomorphisms C ≤ W) (c : ∀ A B : C, BinaryFan A B)
    (hc : ∀ A B, IsLimit (c A B))
    (hW : ∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') (m : (c A B).pt ⟶ (c A' B').pt),
      W f → W g → m ≫ (c A' B').fst = (c A B).fst ≫ f → m ≫ (c A' B').snd = (c A B).snd ≫ g → W m)
    {P A B : C} {p : P ⟶ A} {q : P ⟶ B} (h : IsLimit (BinaryFan.mk p q)) :
    IsLimit (BinaryFan.mk (W.Q.map p) (W.Q.map q)) := by
  have : HasBinaryProducts C := by
    have : ∀ {A B : C}, HasLimit (pair A B) := fun {A B} => ⟨_, hc A B⟩
    exact hasBinaryProducts_of_hasLimit_pair C
  have : W.RespectsIso := MorphismProperty.respectsIso_of_isStableUnderComposition hiso
  have : W.IsStableUnderProductsOfShape WalkingPair := by
    refine MorphismProperty.IsStableUnderProductsOfShape.mk W WalkingPair fun X₁ X₂ _ _ f hf => ?_
    let F : ∀ X : WalkingPair → C, Fan X := fun X =>
      Fan.mk (c (X .left) (X .right)).pt fun j => WalkingPair.casesOn (motive := fun j =>
        (c (X .left) (X .right)).pt ⟶ X j) j (c _ _).fst (c _ _).snd
    have hF : ∀ X, IsLimit (F X) := fun X => Fan.IsLimit.mk _
      (fun s => BinaryFan.IsLimit.lift' (hc _ _) (s.proj .left) (s.proj .right) |>.1)
      (fun s j => by
        cases j
        exacts [(BinaryFan.IsLimit.lift' (hc _ _) _ _).2.1, (BinaryFan.IsLimit.lift' (hc _ _) _ _).2.2])
      (fun s m hm => BinaryFan.IsLimit.hom_ext (hc _ _)
        ((hm .left).trans (BinaryFan.IsLimit.lift' (hc _ _) _ _).2.1.symm)
        ((hm .right).trans (BinaryFan.IsLimit.lift' (hc _ _) _ _).2.2.symm))
    let e₁ := IsLimit.conePointUniqueUpToIso (productIsProduct X₁) (hF X₁)
    let e₂ := IsLimit.conePointUniqueUpToIso (productIsProduct X₂) (hF X₂)
    have h₁ : ∀ j, e₁.inv ≫ Pi.π X₁ j = (F X₁).proj j := fun j =>
      IsLimit.conePointUniqueUpToIso_inv_comp (productIsProduct X₁) (hF X₁) ⟨j⟩
    have h₂ : ∀ j, e₂.hom ≫ (F X₂).proj j = Pi.π X₂ j := fun j =>
      IsLimit.conePointUniqueUpToIso_hom_comp (productIsProduct X₂) (hF X₂) ⟨j⟩
    have hm : W (e₁.inv ≫ Limits.Pi.map f ≫ e₂.hom) := by
      have key : ∀ j, (e₁.inv ≫ Limits.Pi.map f ≫ e₂.hom) ≫ (F X₂).proj j = (F X₁).proj j ≫ f j :=
        fun j => by
          rw [Category.assoc, Category.assoc, h₂, Limits.Pi.map_π, ← Category.assoc, h₁]
      exact hW (f .left) (f .right) _ (hf _) (hf _) (key .left) (key .right)
    exact (W.cancel_left_of_respectsIso e₁.inv _).1
      ((W.cancel_right_of_respectsIso _ e₂.hom).1 (by rwa [Category.assoc]))
  have := Localization.preservesProductsOfShape W.Q W WalkingPair
  exact mapIsLimitOfPreservesOfIsLimit W.Q _ _ h

/-! ### Products of spectra, Borel spectra and spans -/

namespace Spectrum

/-- Maps into a product are pairs of maps. -/
def isLimitProd (E F : Spectrum) : IsLimit (BinaryFan.mk (prodFst E F) (prodSnd E F)) :=
  BinaryFan.IsLimit.mk _ (fun a b => prodLift a b) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ _ ha hb => by subst ha hb; rfl

/-- A map of products of stable equivalences is one. -/
theorem prodMap_mem {E E' F F' : Spectrum} {f : E ⟶ E'} {g : F ⟶ F'}
    (m : prod E F ⟶ prod E' F') (hf : stableEquivalences f) (hg : stableEquivalences g)
    (h₁ : m ≫ prodFst E' F' = prodFst E F ≫ f) (h₂ : m ≫ prodSnd E' F' = prodSnd E F ≫ g) :
    stableEquivalences m := fun k => by
  have e₁ := fun x => congrFun ((stableHomotopyMap_comp m (prodFst E' F') k).symm.trans
    ((congrArg (stableHomotopyMap · k) h₁).trans (stableHomotopyMap_comp (prodFst E F) f k))) x
  have e₂ := fun x => congrFun ((stableHomotopyMap_comp m (prodSnd E' F') k).symm.trans
    ((congrArg (stableHomotopyMap · k) h₂).trans (stableHomotopyMap_comp (prodSnd E F) g k))) x
  refine Function.Bijective.of_comp_iff' (bijective_prod E' F' k) _ |>.1 ?_
  convert ((hf k).prodMap (hg k)).comp (bijective_prod E F k) using 1
  exact funext fun x => Prod.ext (e₁ x) (e₂ x)

/-- An isomorphism of spectra is a stable equivalence. -/
theorem isIso_mem {E F : Spectrum} (f : E ⟶ F) [IsIso f] : stableEquivalences f := fun k => by
  refine Function.bijective_iff_has_inverse.2 ⟨stableHomotopyMap (inv f) k, fun x => ?_, fun x => ?_⟩
  · refine (congrFun (stableHomotopyMap_comp f (inv f) k) x).symm.trans ?_
    rw [IsIso.hom_inv_id, stableHomotopyMap_id]
    rfl
  · refine (congrFun (stableHomotopyMap_comp (inv f) f k) x).symm.trans ?_
    rw [IsIso.inv_hom_id, stableHomotopyMap_id]
    rfl

/-- Localisation keeps products of spectra. -/
def isLimitClassesPair {P A B : Spectrum} {p : P ⟶ A} {q : P ⟶ B}
    (h : IsLimit (BinaryFan.mk p q)) :
    IsLimit (BinaryFan.mk (stableEquivalences.Q.map p) (stableEquivalences.Q.map q)) :=
  isLimitLocalizedPair stableEquivalences
    (fun _ _ f (hf : IsIso f) => have := hf; isIso_mem f)
    (fun A B => BinaryFan.mk (prodFst A B) (prodSnd A B)) isLimitProd
    (fun _ _ m hf hg h₁ h₂ => prodMap_mem m hf hg h₁ h₂) h

end Spectrum

variable {G : Type} [Group G] [Finite G]

/-- The product of Borel spectra, with the group acting on both factors. -/
def borelProd (X Y : BorelSpectrum G) : BorelSpectrum G where
  V := X.V.prod Y.V
  ρ :=
    { toFun := fun g => prodLift (prodFst _ _ ≫ X.ρ g) (prodSnd _ _ ≫ Y.ρ g)
      map_one' := by
        rw [show X.ρ 1 = 𝟙 _ from map_one X.ρ, show Y.ρ 1 = 𝟙 _ from map_one Y.ρ, Category.comp_id,
          Category.comp_id]
        rfl
      map_mul' := fun g h => by
        rw [map_mul, map_mul]
        rfl }

/-- The projection of a product of Borel spectra to the first factor. -/
def borelFst (X Y : BorelSpectrum G) : borelProd X Y ⟶ X where
  hom := prodFst _ _
  comm _ := rfl

/-- The projection of a product of Borel spectra to the second factor. -/
def borelSnd (X Y : BorelSpectrum G) : borelProd X Y ⟶ Y where
  hom := prodSnd _ _
  comm _ := rfl

/-- The map to a product of Borel spectra given by two maps. -/
def borelProdLift {X Y Z : BorelSpectrum G} (a : Z ⟶ X) (b : Z ⟶ Y) : Z ⟶ borelProd X Y where
  hom := prodLift a.hom b.hom
  comm g := by
    change Z.ρ g ≫ prodLift a.hom b.hom =
      prodLift a.hom b.hom ≫ prodLift (prodFst _ _ ≫ X.ρ g) (prodSnd _ _ ≫ Y.ρ g)
    exact congrArg₂ prodLift (a.comm g) (b.comm g)

/-- Maps into a product of Borel spectra are pairs of maps. -/
def isLimitBorelProd (X Y : BorelSpectrum G) :
    IsLimit (BinaryFan.mk (borelFst X Y) (borelSnd X Y)) :=
  BinaryFan.IsLimit.mk _ (fun a b => borelProdLift a b) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ _ ha hb => by subst ha hb; rfl

/-- A map of products of Borel equivalences is one. -/
theorem borelProdMap_mem {X X' Y Y' : BorelSpectrum G} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (m : borelProd X Y ⟶ borelProd X' Y') (hf : borelEquivalences G f)
    (hg : borelEquivalences G g) (h₁ : m ≫ borelFst X' Y' = borelFst X Y ≫ f)
    (h₂ : m ≫ borelSnd X' Y' = borelSnd X Y ≫ g) : borelEquivalences G m :=
  Spectrum.prodMap_mem m.hom hf hg (congrArg Action.Hom.hom h₁) (congrArg Action.Hom.hom h₂)

/-- An isomorphism of Borel spectra is a Borel equivalence. -/
theorem borel_isIso_mem {X Y : BorelSpectrum G} (f : X ⟶ Y) [IsIso f] : borelEquivalences G f :=
  have : IsIso f.hom := inferInstanceAs (IsIso ((Action.forget Spectrum G).map f))
  Spectrum.isIso_mem f.hom

/-- Localisation keeps products of Borel spectra. -/
def isLimitBorelPair {P A B : BorelSpectrum G} {p : P ⟶ A} {q : P ⟶ B}
    (h : IsLimit (BinaryFan.mk p q)) :
    IsLimit (BinaryFan.mk ((borelEquivalences G).Q.map p) ((borelEquivalences G).Q.map q)) :=
  isLimitLocalizedPair (borelEquivalences G) (fun _ _ f hf => have : IsIso f := hf; borel_isIso_mem f)
    (fun A B => BinaryFan.mk (borelFst A B) (borelSnd A B)) isLimitBorelProd
    (fun _ _ m hf hg h₁ h₂ => borelProdMap_mem m hf hg h₁ h₂) h

namespace Spectrum

variable {E F Z : Spectrum}

/-- The loops of two maps, as loops of pairs. -/
def loopPair (a : Z ⟶ E.loop) (b : Z ⟶ F.loop) : Z ⟶ (E.prod F).loop where
  app n := ⟨fun x => ((asPath (a.app n x)).prod (asPath (b.app n x)) :
      Path ((E.prod F).base n) ((E.prod F).base n)),
    Path.continuous_uncurry_iff.1 <| Continuous.prodMk
      (Continuous.eval (f := fun q : Z.space n × I => asPath (a.app n q.1)) (g := Prod.snd)
        ((map_continuous (a.app n)).comp continuous_fst) continuous_snd)
      (Continuous.eval (f := fun q : Z.space n × I => asPath (b.app n q.1)) (g := Prod.snd)
        ((map_continuous (b.app n)).comp continuous_fst) continuous_snd)⟩
  map_base n := Path.ext (funext fun s => Prod.ext
    (congrArg (fun p => asPath p s) (a.map_base n)) (congrArg (fun p => asPath p s) (b.map_base n)))
  comm n t x := Path.ext (funext fun s => Prod.ext
    (congrArg (fun p => asPath p s) (a.comm n t x)) (congrArg (fun p => asPath p s) (b.comm n t x)))

/-- Loops keep products. -/
def isLimitLoopProd (E F : Spectrum) :
    IsLimit (BinaryFan.mk (loopMap (prodFst E F)) (loopMap (prodSnd E F))) :=
  BinaryFan.IsLimit.mk _ (fun a b => loopPair a b)
    (fun _ _ => Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))
    (fun _ _ => Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))
    fun _ _ _ ha hb => by
      subst ha hb
      exact Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)

end Spectrum

/-- Two maps to twists give one to the twist of the product. -/
def twistPair {E F : Spectrum} {X : BorelSpectrum TwoGroup} (a : X ⟶ gammaTwistFunctor.obj E)
    (b : X ⟶ gammaTwistFunctor.obj F) : X ⟶ gammaTwistFunctor.obj (E.prod F) where
  hom := Spectrum.loopPair (E := E.shift 1) (F := F.shift 1) a.hom b.hom
  comm g := Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x => by
    have ha := borel_comm_app a g n x
    have hb := borel_comm_app b g n x
    have hρ : ∀ (U : Spectrum) (y : ((gammaTwistFunctor.obj U).V).space n),
        ((gammaTwistFunctor.obj U).ρ g : (U.shift 1).loop ⟶ (U.shift 1).loop).app n y =
          (reflectLoop (U.shift 1) g).app n y := fun U y =>
      congrArg (fun w : (U.shift 1).loop ⟶ (U.shift 1).loop => w.app n y)
        (gammaTwist_trivialBorel_ρ U g)
    refine Eq.trans ?_ (hρ _ _).symm
    replace ha := ha.trans (hρ E _)
    replace hb := hb.trans (hρ F _)
    refine Path.ext (funext fun s => Prod.ext ?_ ?_)
    · refine (congrArg (fun p => asPath p s) ha).trans ?_
      simp only [reflectLoop]
      split_ifs <;> rfl
    · refine (congrArg (fun p => asPath p s) hb).trans ?_
      simp only [reflectLoop]
      split_ifs <;> rfl)

/-- The twist keeps products. -/
def isLimitTwistProd (E F : Spectrum) :
    IsLimit (BinaryFan.mk (gammaTwistFunctor.map (prodFst E F))
      (gammaTwistFunctor.map (prodSnd E F))) :=
  BinaryFan.IsLimit.mk _ (fun a b => twistPair a b)
    (fun _ _ => Action.Hom.ext
      (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
    (fun _ _ => Action.Hom.ext
      (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
    fun _ _ _ ha hb => by
      subst ha hb
      exact Action.Hom.ext
        (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))

/-! ### Products of spans -/

variable {X Y Z : RestrictionData}

/-- The product of two spans. -/
def spanProd (X Y : RestrictionData) : RestrictionData where
  bulk := borelProd X.bulk Y.bulk
  boundary := borelProd X.boundary Y.boundary
  positive := X.positive.prod Y.positive
  incl := borelProdLift (borelFst _ _ ≫ X.incl) (borelSnd _ _ ≫ Y.incl)
  proj := twistPair (borelFst _ _ ≫ X.proj) (borelSnd _ _ ≫ Y.proj)

/-- The projection of a product of spans to the first factor. -/
def spanFst (X Y : RestrictionData) : spanProd X Y ⟶ X where
  bulk := borelFst _ _
  boundary := borelFst _ _
  positive := prodFst _ _
  incl_comm := rfl
  proj_comm := Action.Hom.ext
    (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))

/-- The projection of a product of spans to the second factor. -/
def spanSnd (X Y : RestrictionData) : spanProd X Y ⟶ Y where
  bulk := borelSnd _ _
  boundary := borelSnd _ _
  positive := prodSnd _ _
  incl_comm := rfl
  proj_comm := Action.Hom.ext
    (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl))

/-- The map to a product of spans given by two maps. -/
def spanProdLift (a : Z ⟶ X) (b : Z ⟶ Y) : Z ⟶ spanProd X Y where
  bulk := borelProdLift a.bulk b.bulk
  boundary := borelProdLift a.boundary b.boundary
  positive := prodLift a.positive b.positive
  incl_comm := BinaryFan.IsLimit.hom_ext (isLimitBorelProd _ _) a.incl_comm b.incl_comm
  proj_comm := BinaryFan.IsLimit.hom_ext (isLimitTwistProd _ _)
    (by
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (gammaTwistFunctor.map_comp _ _).symm)).trans (a.proj_comm.trans ?_)
      exact Action.Hom.ext
        (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
    (by
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (gammaTwistFunctor.map_comp _ _).symm)).trans (b.proj_comm.trans ?_)
      exact Action.Hom.ext
        (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))

/-- Maps into a product of spans are pairs of maps. -/
def isLimitSpanProd (X Y : RestrictionData) :
    IsLimit (BinaryFan.mk (spanFst X Y) (spanSnd X Y)) :=
  BinaryFan.IsLimit.mk _ (fun a b => spanProdLift a b) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ _ ha hb => by subst ha hb; rfl

/-- Localisation keeps products of spans. -/
def isLimitSpanPair {P A B : RestrictionData} {p : P ⟶ A} {q : P ⟶ B}
    (h : IsLimit (BinaryFan.mk p q)) :
    IsLimit (BinaryFan.mk (spanEquivalences.Q.map p) (spanEquivalences.Q.map q)) :=
  isLimitLocalizedPair spanEquivalences
    (fun U V f hf => by
      have : IsIso f := hf
      have : IsIso f.bulk := inferInstanceAs (IsIso ((PositivitySpan.bulkFunctor _).map f))
      have : IsIso f.boundary := inferInstanceAs (IsIso ((PositivitySpan.boundaryFunctor _).map f))
      have : IsIso f.positive := inferInstanceAs (IsIso ((PositivitySpan.positiveFunctor _).map f))
      exact ⟨borel_isIso_mem _, borel_isIso_mem _, Spectrum.isIso_mem _⟩)
    (fun A B => BinaryFan.mk (spanFst A B) (spanSnd A B)) isLimitSpanProd
    (fun _ _ m hf hg h₁ h₂ =>
      ⟨borelProdMap_mem m.bulk hf.1 hg.1 (congrArg PositivitySpan.Hom.bulk h₁)
          (congrArg PositivitySpan.Hom.bulk h₂),
        borelProdMap_mem m.boundary hf.2.1 hg.2.1 (congrArg PositivitySpan.Hom.boundary h₁)
          (congrArg PositivitySpan.Hom.boundary h₂),
        Spectrum.prodMap_mem m.positive hf.2.2 hg.2.2 (congrArg PositivitySpan.Hom.positive h₁)
          (congrArg PositivitySpan.Hom.positive h₂)⟩) h

/-- Constant spans keep weak equivalences. -/
theorem constantSpan_map_mem {E F : Spectrum} {φ : E ⟶ F} (h : stableEquivalences φ) :
    spanEquivalences ((PositivitySpan.constantFunctor gammaTwistFunctor).map φ) :=
  ⟨gammaTwistFunctor_map_mem h, gammaTwistFunctor_map_mem h, h⟩

/-- The constant span of a class. -/
abbrev constantClasses : stableEquivalences.Localization ⥤ spanEquivalences.Localization :=
  Localization.Construction.lift ((PositivitySpan.constantFunctor gammaTwistFunctor) ⋙ spanEquivalences.Q)
    fun _ _ _ h => spanEquivalences.Q_inverts _ (constantSpan_map_mem h)

/-- Constant spans keep products. -/
def isLimitConstantProd (E F : Spectrum) :
    IsLimit (BinaryFan.mk ((PositivitySpan.constantFunctor gammaTwistFunctor).map (prodFst E F))
      ((PositivitySpan.constantFunctor gammaTwistFunctor).map (prodSnd E F))) :=
  BinaryFan.IsLimit.mk _
    (fun a b =>
      { bulk := twistPair a.bulk b.bulk
        boundary := twistPair a.boundary b.boundary
        positive := prodLift a.positive b.positive
        incl_comm := (BinaryFan.IsLimit.hom_ext (isLimitTwistProd _ _)
          (a.incl_comm.trans (Category.comp_id _)) (b.incl_comm.trans (Category.comp_id _))).trans
            (Category.comp_id _).symm
        proj_comm := (BinaryFan.IsLimit.hom_ext (isLimitTwistProd _ _)
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)).trans
            (a.proj_comm.trans (Category.comp_id _)))
          (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)).trans
            (b.proj_comm.trans (Category.comp_id _)))).trans (Category.comp_id _).symm })
    (fun a b => PositivitySpan.hom_ext
      (Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
      (Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
      rfl)
    (fun a b => PositivitySpan.hom_ext
      (Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
      (Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
      rfl)
    fun _ _ _ ha hb => by
      subst ha hb
      exact PositivitySpan.hom_ext
        (Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
        (Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => Path.ext rfl)))
        rfl

end StableHomotopy

end Canon

end
