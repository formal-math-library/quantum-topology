/-
The spaces of the standard surfaces in a theory through a model of the modular presentation.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.ParagraphTransfer
import Canon.Lemmas.BordismPresentation.Presentation.ModularModel
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardHandlebody
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Blocks
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.Bridge
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.ClosedValue.EmptySpace

/-!
# The spaces of the standard surfaces through a model

Let `W` carry a model `κ` to a model `ψ` and `H` carry it to a model `φ` in linear categories,
and let `W` followed by `Z` be equivalent to `H`.  Then the space which `Z` assigns to a closed
sentence of `ψ` is that of morphisms from the unit line to its value under `φ`, naturally in
paragraphs and with the vector of the identity going to a multiple of the identity.  So for the
standard surfaces the spaces of `Z` are those of the modular object of `φ`, with the filling
vector and the draining form up to scalars.

## Main results

* `SignatureTheory.exists_modelSpace`: the identification for all closed sentences.
* `SignatureTheory.exists_surfaceTransport`: the standard surfaces.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ u₀

open CategoryTheory Bicategory FinSemisimpleLinCat
open ReshetikhinTuraev.ExtendedTheory

noncomputable section

namespace BordismPresentation.SignatureTheory

open Generation MappingClass RibbonGen₁ RibbonGen₂

variable {k : Type w} [Field k]

/-- The spaces of closed 1-cells correspond along a transformation, given up to equalities of
their ends. -/
theorem exists_transportFamily {F₀ : Type u₁} [Bicategory.{w₁, v₁} F₀] {B₀ : Type u₂}
    [Bicategory.{w₂, v₂} B₀] (W : Pseudofunctor F₀ B₀)
    (Z : Pseudofunctor B₀ (FinSemisimpleLinCat.{w, v, u} k))
    (H : Pseudofunctor F₀ (FinSemisimpleLinCat.{w, v, u} k))
    (η : Pseudofunctor.StrongTrans (W.comp Z) H) {a : F₀}
    (h : Bicategory.IsEquivalence (η.app a)) {b : B₀} (hb : W.obj a = b)
    {c : FinSemisimpleLinCat.{w, v, u} k} (hc : H.obj a = c) (x : Z.obj b) (y : c)
    (hx : Function.Bijective fun r : k => r • 𝟙 x)
    (hy : ∀ y' : c, Function.Bijective (fun r : k => r • 𝟙 y') → Nonempty (y' ≅ y)) {ι : Type*}
    (sF : ι → (a ⟶ a)) (sB : ι → (b ⟶ b)) (sV : ι → (c ⟶ c))
    (hsB : ∀ i, W.map (sF i) ≍ sB i) (hsV : ∀ i, H.map (sF i) ≍ sV i) :
    ∃ Φ : ∀ i, (x ⟶ (Z.map (sB i)).functor.obj x) ≃ₗ[k] (y ⟶ (sV i).functor.obj y),
      ∀ (i j : ι) (e : sF i ⟶ sF j) (eB : sB i ⟶ sB j) (eV : sV i ⟶ sV j),
        W.map₂ e ≍ eB → H.map₂ e ≍ eV →
          ∀ v, Φ j (v ≫ NatTrans.app (Z.map₂ eB) x) = Φ i v ≫ NatTrans.app eV y := by
  subst hb hc
  obtain rfl : sB = fun i => W.map (sF i) := funext fun i => (eq_of_heq (hsB i)).symm
  obtain rfl : sV = fun i => H.map (sF i) := funext fun i => (eq_of_heq (hsV i)).symm
  have hs : (fun r : k => r • 𝟙 ((η.app a).functor.obj x)) =
      ((η.app a).functor.mapLinearMap k (X := x) (Y := x)) ∘ fun r : k => r • 𝟙 x := by
    funext r
    exact ((Functor.map_smul (η.app a).functor r (𝟙 x)).trans
      (congrArg (r • ·) ((η.app a).functor.map_id x))).symm
  obtain ⟨ν⟩ := hy ((η.app a).functor.obj x) (hs ▸ (bijective_map_app η h x x).comp hx)
  refine ⟨fun i => transportSpace η h ν (sF i), fun i j e eB eV hB hV z => ?_⟩
  cases eq_of_heq hB
  cases eq_of_heq hV
  exact transportSpace_naturality η h ν e z

/-- The multiple to which an equivalence takes a generator of a line is not zero. -/
theorem ne_zero_of_smul_eq {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (L : M ≃ₗ[k] N) {m : M} (hm : Function.Bijective fun r : k => r • m) {r : k}
    {n : N} (h : r • n = L m) : r ≠ 0 := by
  rintro rfl
  rw [zero_smul, eq_comm, LinearEquiv.map_eq_zero_iff] at h
  exact one_ne_zero (hm.injective (show (1 : k) • m = (0 : k) • m by simp [h]))

variable {V : DeligneSymMonBicat.{w, v, u} k}

/-- The space of morphisms from the unit line to its value under an endomorphism. -/
abbrev valueSpace (f : V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorUnit.unit) : Type v :=
  V.unitObj ⟶ (show (V.monoidal.tensorUnit.unit : FinSemisimpleLinCat k) ⟶ _ from f).functor.obj
    V.unitObj

/-- The component at the unit line of a cell between endomorphisms of the unit. -/
abbrev valueApp {f g : V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorUnit.unit} (η : f ⟶ g) :=
  NatTrans.app (show (show (V.monoidal.tensorUnit.unit : FinSemisimpleLinCat k) ⟶ _ from f) ⟶
    (show (V.monoidal.tensorUnit.unit : FinSemisimpleLinCat k) ⟶ _ from g) from η) V.unitObj

/-- The generating object of the category of the unit object has only scalar endomorphisms. -/
theorem bijective_smul_id_emptyObj {B : SymMonBicat.{w₁, v₁, u₁}}
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat) :
    Function.Bijective fun r : k => r • 𝟙 (emptyObj Z) := by
  let e := unitEquiv Z
  let E := CategoryTheory.Equivalence.mk e.hom.functor e.inv.functor (cellIso e.unit)
    (cellIso e.counit)
  have h : (fun r : k => r • 𝟙 (emptyObj Z)) =
      (fun f : V.unitObj ⟶ V.unitObj => e.hom.functor.map f) ∘ fun r : k => r • 𝟙 V.unitObj := by
    funext r
    exact ((Functor.map_smul e.hom.functor r (𝟙 V.unitObj)).trans
      (congrArg (r • ·) (e.hom.functor.map_id V.unitObj))).symm
  rw [h]
  exact (E.fullyFaithfulFunctor.map_bijective V.unitObj V.unitObj).comp V.unitObj_scalar

variable {F : SymMonBicat.{w₂, v₂, u₂}} {B : SymMonBicat.{w₁, v₁, u₁}}

/-- **The spaces of the closed sentences of a model.**  If `W` carries `κ` to `ψ`, `H` carries it
to `φ` and `W` followed by `Z` is equivalent to `H`, the spaces of `Z` at the values under `ψ` are
the spaces at the values under `φ`, naturally in paragraphs, and the vector of the identity goes
to a nonzero multiple of the identity. -/
theorem exists_modelSpace {Q : SymmetricMonoidalPresentation.{u₀}} {κ : Q.Model F}
    {ψ : Q.Model B} {φ : Q.Model V.toSymMonBicat} {W : SymmetricMonoidalHomomorphism F B}
    (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
    {H : SymmetricMonoidalHomomorphism F V.toSymMonBicat} (hW : CarriesComposites W κ ψ)
    (hH : CarriesComposites H κ φ) (he : (W.comp Z).IsEquivalentTo H) :
    ∃ (Φ : ∀ s : BinarySentence Q.gen₁ .unit .unit,
        (emptySpace Z).obj (ψ.sentence s) ≃ₗ[k] valueSpace (φ.sentence s)) (c : k),
      (∀ (s t : BinarySentence Q.gen₁ .unit .unit) (p : Paragraph Q.gen₂ s t) z,
        Φ t ((emptySpace Z).map (ψ.paragraph p) z) = Φ s z ≫ valueApp (φ.paragraph p)) ∧
      c ≠ 0 ∧ Φ (.id .unit) (emptyVec Z) = c • 𝟙 V.unitObj := by
  obtain ⟨θ, hθ⟩ := he
  obtain ⟨Φ, hΦ⟩ := exists_transportFamily (k := k) W.toPseudofunctor (linearValues Z)
    (linearValues H) θ.toStrongTrans (Classification.isEquivalence_app hθ (κ.word .unit))
    (hW.word .unit) (hH.word .unit) (emptyObj Z) V.unitObj (bijective_smul_id_emptyObj Z)
    (fun y hy => nonempty_iso_of_generates V.unitObj y V.unitObj_scalar hy
      (V.unitObj_generates y))
    (fun s : BinarySentence Q.gen₁ .unit .unit => κ.sentence s) (fun s => ψ.sentence s)
    (fun s => φ.sentence s) (fun s => hW.sentence s) fun s => hH.sentence s
  obtain ⟨c, hc⟩ := V.unitObj_scalar.surjective (Φ (.id .unit) (emptyVec Z))
  exact ⟨Φ, c, fun s t p z => hΦ s t (κ.paragraph p) _ _ (hW.paragraph p) (hH.paragraph p) z,
    ne_zero_of_smul_eq (M := (emptySpace Z).obj (ψ.sentence (.id .unit)))
      (N := valueSpace (φ.sentence (.id .unit))) (Φ (.id .unit)) (bijective_smul_emptyVec Z) hc,
    hc.symm⟩

/-- The value of a sentence under a refined model is its value for the data of the model. -/
theorem sentence_eq_refinedData {R : ParagraphRelation.{0}} (hR : RefinesModular R)
    {N : SymMonBicat.{w₁, v₁, u₁}} (φ : (refinedPresentation R).Model N)
    {a b : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence RibbonGen₁.{0} a b) :
    φ.sentence s = N.evalSentence (fun _ => (refinedData hR φ).obj)
      (dataHom (refinedData hR φ)) s := by
  have h : @φ.hom = @dataHom _ (refinedData hR φ) := by
    funext a b x
    cases x <;> rfl
  exact congrArg (fun h : ∀ {a b}, RibbonGen₁.{0} a b → _ =>
    N.evalSentence (fun _ => (refinedData hR φ).obj) h s) h

/-- The value of a paragraph under a refined model is its value for the data of the model. -/
theorem paragraph_heq_refinedData {R : ParagraphRelation.{0}} (hR : RefinesModular R)
    {N : SymMonBicat.{w₁, v₁, u₁}} (φ : (refinedPresentation R).Model N)
    {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
    (p : Paragraph RibbonGen₂.{0} f g) :
    φ.paragraph p ≍ dataValue (refinedData hR φ) p :=
  evalParagraph_heq_dataValue (refinedData hR φ) φ.hom φ.hom₂
    (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl) p

variable {R : ParagraphRelation.{0}} (hR : RefinesModular R)
  {κ : (refinedPresentation R).Model F} {ψ : (refinedPresentation R).Model B}
  {φ : (refinedPresentation R).Model V.toSymMonBicat} {W : SymmetricMonoidalHomomorphism F B}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
  {H : SymmetricMonoidalHomomorphism F V.toSymMonBicat}

/-- The space of a standard surface is that of the value for the data of the model. -/
theorem exists_componentTransport (hW : CarriesComposites W κ ψ) (hH : CarriesComposites H κ φ)
    (he : (W.comp Z).IsEquivalentTo H) {D : ModularObjectData V.toSymMonBicat}
    (hD : refinedData hR φ = D) (g : ℕ) :
    ∃ (Φ : (emptySpace Z).obj (surface (refinedData hR ψ) g) ≃ₗ[k] valueSpace (surface D g))
      (c : k), c ≠ 0 ∧
      (∀ (p : Paragraph RibbonGen₂.{0} (closedComponentSentence g) (closedComponentSentence g))
        (η : surface (refinedData hR ψ) g ⟶ surface (refinedData hR ψ) g)
        (η' : surface D g ⟶ surface D g),
          η ≍ dataValue (refinedData hR ψ) p → η' ≍ dataValue D p →
          ∀ z, Φ ((emptySpace Z).map η z) = Φ z ≫ valueApp η') ∧
      Φ ((emptySpace Z).map (fillCell (refinedData hR ψ) g) (emptyVec Z)) =
        c • valueApp (fillCell D g) ∧
      ∀ z r, Φ z ≫ valueApp (drainCell D g) = r • 𝟙 V.unitObj →
        emptyCoord Z ((emptySpace Z).map (drainCell (refinedData hR ψ) g) z) = c⁻¹ * r := by
  subst hD
  obtain ⟨Φ, c, hn, hc, he₁⟩ := exists_modelSpace Z hW hH he
  have key : ∀ (f : B.monoidal.tensorUnit.unit ⟶ B.monoidal.tensorUnit.unit),
      ψ.sentence (closedComponentSentence g) = f →
      ∀ (f' : V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorUnit.unit),
      φ.sentence (closedComponentSentence g) = f' →
      ∀ (up : 𝟙 _ ⟶ f) (up' : 𝟙 _ ⟶ f') (down : f ⟶ 𝟙 _) (down' : f' ⟶ 𝟙 _),
        ψ.paragraph (fillPara g) ≍ up → φ.paragraph (fillPara g) ≍ up' →
        ψ.paragraph (drainPara g) ≍ down → φ.paragraph (drainPara g) ≍ down' →
      ∃ (Ψ : (emptySpace Z).obj f ≃ₗ[k] valueSpace f'),
        (∀ (p : Paragraph RibbonGen₂.{0} (closedComponentSentence g) (closedComponentSentence g))
          (η : f ⟶ f) (η' : f' ⟶ f'), η ≍ ψ.paragraph p → η' ≍ φ.paragraph p →
          ∀ z, Ψ ((emptySpace Z).map η z) = Ψ z ≫ valueApp η') ∧
        Ψ ((emptySpace Z).map up (emptyVec Z)) = c • valueApp up' ∧
        ∀ z r, Ψ z ≫ valueApp down' = r • 𝟙 V.unitObj →
          emptyCoord Z ((emptySpace Z).map down z) = c⁻¹ * r := by
    rintro f rfl f' rfl up up' down down' hu hu' hd hd'
    cases eq_of_heq hu
    cases eq_of_heq hu'
    cases eq_of_heq hd
    cases eq_of_heq hd'
    refine ⟨Φ _, fun p η η' hη hη' z => ?_, ?_, fun z r hr => ?_⟩
    · cases eq_of_heq hη
      cases eq_of_heq hη'
      exact hn _ _ p z
    · refine (hn _ _ (fillPara g) _).trans ?_
      refine (congrArg (· ≫ valueApp (φ.paragraph (fillPara g))) he₁).trans ?_
      exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (c • ·) (Category.id_comp _))
    · let m := (emptySpace Z).map (ψ.paragraph (drainPara g)) z
      have hm : emptyCoord Z m • emptyVec Z = m := (emptyCoord Z).symm_apply_apply m
      have h : (emptyCoord Z m * c) • 𝟙 V.unitObj = r • 𝟙 V.unitObj := by
        refine Eq.trans ?_ ((hn _ _ (drainPara g) z).trans hr)
        refine Eq.trans ?_ (congrArg (fun y => Φ (one .unit) y) hm)
        refine Eq.trans ?_ ((Φ (one .unit)).map_smul (emptyCoord Z m) (emptyVec Z)).symm
        exact (smul_smul _ _ _).symm.trans (congrArg (emptyCoord Z m • ·) he₁.symm)
      have h' := V.unitObj_scalar.injective h
      show emptyCoord Z m = c⁻¹ * r
      rw [← h', mul_comm (emptyCoord Z m) c, inv_mul_cancel_left₀ hc]
  obtain ⟨Ψ, h₁, h₂, h₃⟩ := key _
    ((sentence_eq_refinedData hR ψ _).trans (sentence_closedComponent (refinedData hR ψ) g)) _
    ((sentence_eq_refinedData hR φ _).trans (sentence_closedComponent (refinedData hR φ) g))
    (fillCell (refinedData hR ψ) g) (fillCell (refinedData hR φ) g)
    (drainCell (refinedData hR ψ) g) (drainCell (refinedData hR φ) g)
    ((paragraph_heq_refinedData hR ψ _).trans (dataValue_fillPara_heq _ g))
    ((paragraph_heq_refinedData hR φ _).trans (dataValue_fillPara_heq _ g))
    ((paragraph_heq_refinedData hR ψ _).trans (dataValue_drainPara_heq _ g))
    ((paragraph_heq_refinedData hR φ _).trans (dataValue_drainPara_heq _ g))
  exact ⟨Ψ, c, hc, fun p η η' h h' => h₁ p η η' (h.trans (paragraph_heq_refinedData hR ψ p).symm)
    (h'.trans (paragraph_heq_refinedData hR φ p).symm), h₂, h₃⟩

section Data

open ModularObjectOfCategory MonoidalCategory

variable {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [RightRigidCategory A.carrier] (K : V.BraidedCells A)
  (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) {Δ : A ⟶ V.monoidal.tensorObj A A}
  {cap : A ⟶ V.monoidal.tensorUnit.unit} (adjm : K.m.functor ⊣ Δ.functor)
  (adje : K.e.functor ⊣ cap.functor) (tA : LinearTrace k A.carrier)
  (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

omit [RightRigidCategory A.carrier] in
/-- **The spaces of the standard surfaces.**  If `φ` has the data of a modular object of a
category, the space which `Z` gives the standard surface of `ψ` is that of the surface in this
category, with the operators of paragraphs, and the filling vector and the draining form up to
one scalar. -/
theorem exists_surfaceTransport (hW : CarriesComposites W κ ψ) (hH : CarriesComposites H κ φ)
    (he : (W.comp Z).IsEquivalentTo H)
    (hφ : refinedData hR φ = data K θ adjm adje tA t₂ t₁) (g : ℕ) :
    ∃ (Φ : (emptySpace Z).obj (surface (refinedData hR ψ) g) ≃ₗ[k]
        surfaceSpace K θ adjm adje tA t₂ t₁ g) (c : k), c ≠ 0 ∧
      (∀ (p : Paragraph RibbonGen₂.{0} (closedComponentSentence g) (closedComponentSentence g))
        (η : surface (refinedData hR ψ) g ⟶ surface (refinedData hR ψ) g)
        (η' : surface (data K θ adjm adje tA t₂ t₁) g ⟶ surface (data K θ adjm adje tA t₂ t₁) g),
          η ≍ dataValue (refinedData hR ψ) p → η' ≍ dataValue (data K θ adjm adje tA t₂ t₁) p →
          ∀ z, Φ ((emptySpace Z).map η z) = surfaceOp K θ adjm adje tA t₂ t₁ η' (Φ z)) ∧
      Φ ((emptySpace Z).map (fillCell (refinedData hR ψ) g) (emptyVec Z)) =
        c • fillVec K θ adjm adje tA t₂ t₁ g ∧
      ∀ form : surfaceSpace K θ adjm adje tA t₂ t₁ g →ₗ[k] k,
        (∀ z, z ≫ drainApp K θ adjm adje tA t₂ t₁ g = form z • 𝟙 V.unitObj) →
        ∀ z, emptyCoord Z ((emptySpace Z).map (drainCell (refinedData hR ψ) g) z) =
          c⁻¹ * form (Φ z) := by
  obtain ⟨Φ, c, hc, hn, hu, hd⟩ := exists_componentTransport hR Z hW hH he hφ g
  exact ⟨Φ, c, hc, hn, hu, fun form hform z => hd z _ (hform (Φ z))⟩

omit [RightRigidCategory A.carrier] in
/-- The draining cells give a form on the space of a surface. -/
theorem exists_drainForm (g : ℕ) :
    ∃ form : surfaceSpace K θ adjm adje tA t₂ t₁ g →ₗ[k] k,
      ∀ z, z ≫ drainApp K θ adjm adje tA t₂ t₁ g = form z • 𝟙 V.unitObj :=
  let L := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 V.unitObj)) V.unitObj_scalar
  ⟨L.symm.toLinearMap ∘ₗ Linear.rightComp k V.unitObj (drainApp K θ adjm adje tA t₂ t₁ g),
    fun _ => (L.apply_symm_apply _).symm⟩

end Data

end BordismPresentation.SignatureTheory
