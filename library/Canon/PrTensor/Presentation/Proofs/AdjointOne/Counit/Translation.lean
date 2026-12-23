/-
Translations of the unit by a composite acting on a paired algebra.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Counit
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Restriction

/-!
# Translations in the counit bimodule of a pairing

Let `C` be paired with `G`, and let a composite of `G` and `C` act on `C` from the left extending
multiplication from both sides. Then images of `G` act by multiplying from the right by their
images under the pairing, images of `C` act by multiplying from the left, and on the unit the two
are exchanged by the pairing.

* `BraidedDualizability.AdjointOne.fstTranslate`, `sndTranslate`: the two translations.
* `BraidedDualizability.AdjointOne.unitExchange`: the exchange on the unit.
* `BraidedDualizability.AdjointOne.unitExchange_tensor`: it is multiplicative.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon CentralAlgebra.MopPairing

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {G : CentralAlgebra B A} (h : CentralAlgebra.MopPairing C G)
  {Q : CentralAlgebra B B} {γ : CentralAlgebraComposition G C Q}
  (E : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [E.Monoidal]
  (α : γ.proj ⋙ E ≅ h.copairAction)

/-- The composite acts through the extension. -/
@[instance_reducible]
def extensionAction : MonoidalLeftAction Q.carrier C.carrier :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (leftEndofunctor E)

/-- Pairs act by multiplication from both sides. -/
def pairTranslate (p : G.carrier × C.carrier) (m : C.carrier) :
    letI := extensionAction E
    γ.proj.obj p ⊙ₗ m ≅ (p.2 ⊗ m) ⊗ (h.functor.obj p.1).unmop :=
  letI := extensionAction E
  ((cocontinuousMopι.mapIso (α.app p)).unmop.symm.app m).symm

/-- Translations by pairs are natural in the pair. -/
theorem pairTranslate_naturality_left {p p' : G.carrier × C.carrier} (f : p ⟶ p')
    (m : C.carrier) :
    letI := extensionAction E
    γ.proj.map f ⊵ₗ m ≫ (pairTranslate h E α p' m).hom =
      (pairTranslate h E α p m).hom ≫ ((f.2 ▷ m) ⊗ₘ (h.functor.map f.1).unmop) :=
  letI := extensionAction E
  congrArg (fun t ↦ t.unmop.hom.app m) (α.hom.naturality f)

/-- Translations by pairs are natural in the translated object. -/
theorem pairTranslate_naturality_right (p : G.carrier × C.carrier) {m m' : C.carrier}
    (g : m ⟶ m') :
    letI := extensionAction E
    γ.proj.obj p ⊴ₗ g ≫ (pairTranslate h E α p m').hom =
      (pairTranslate h E α p m).hom ≫ (p.2 ◁ g) ▷ (h.functor.obj p.1).unmop :=
  letI := extensionAction E
  (α.hom.app p).unmop.hom.naturality g

private theorem counit_coherence {V : Type*} [Category V] [MonoidalCategory V] (c c' m : V)
    {X : V} (e : X ⟶ 𝟙_ V) (t : X ⊗ X ⟶ X) (ht : t ≫ e = (e ⊗ₘ e) ≫ (λ_ _).hom) :
    ((α_ c (c' ⊗ m) X).inv ≫ (α_ c c' m).inv ▷ X) ▷ X ≫ (α_ _ X X).hom ≫
        ((𝟙 (c ⊗ c') ▷ m) ⊗ₘ t) ≫ ((c ⊗ c') ⊗ m) ◁ e ≫ (ρ_ _).hom =
      (c ◁ ((c' ⊗ m) ◁ e ≫ (ρ_ (c' ⊗ m)).hom)) ▷ X ≫
        ((c ⊗ (c' ⊗ m)) ◁ e ≫ (ρ_ _).hom) ≫ (α_ c c' m).inv := by
  rw [id_whiskerRight, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, ht,
    tensorHom_def]
  monoidal

private theorem assoc₃ {V : Type*} [Category V] {a b c d e : V} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (r : d ⟶ e) : (f ≫ g ≫ h) ≫ r = f ≫ g ≫ h ≫ r := by
  simp

/-- The shift on the unit, between the counits of the pairing. -/
private theorem shift_coherence {V : Type*} [Category V] [MonoidalCategory V] {L X U : V}
    (b : HalfBraiding L) (r : X ⟶ L) (e : 𝟙_ V ⟶ U) (n : U ⟶ 𝟙_ V) (hen : e ≫ n = 𝟙 _) :
    (λ_ (𝟙_ V)).hom ▷ X ≫ (λ_ X).hom ≫ r =
      (((𝟙 (𝟙_ V) ≫ 𝟙 _) ▷ 𝟙_ V ⊗ₘ (𝟙 _ ≫ r)) ≫
          ((λ_ (𝟙_ V)).hom ▷ L ≫ (b.β (𝟙_ V)).inv ≫ (ρ_ _).inv) ≫
          ((𝟙 L) ▷ 𝟙_ V ⊗ₘ e)) ≫
        (L ⊗ 𝟙_ V) ◁ n ≫ (ρ_ _).hom ≫ (ρ_ L).hom := by
  have hb : (b.β (𝟙_ V)).inv = (λ_ L).hom ≫ (ρ_ L).inv := by
    rw [← cancel_epi (b.β (𝟙_ V)).hom, Iso.hom_inv_id, DrinfeldCenter.halfBraiding_unit]
    simp
  simp only [Category.id_comp, id_whiskerRight, id_tensorHom, Category.assoc, hb]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hen]
  monoidal

/-- The pasting that makes the exchange on the unit the middle isomorphism. -/
private theorem middle_pasting {V : Type*} [Category V] {o a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ : V}
    {ω : o ⟶ a₁} {S : a₁ ⟶ a₂} {r₁ : a₂ ⟶ a₃} {F : o ⟶ a₄} {l : a₄ ⟶ a₃} {mr : a₁ ⟶ b₁}
    {S' : b₁ ⟶ b₂} {rw' : a₂ ⟶ b₂} {r₂ : b₂ ⟶ b₃} {r : a₃ ⟶ b₃} {β' : b₁ ⟶ c₁} {s₁ : c₁ ⟶ c₂}
    {s₂ : c₂ ⟶ b₂} {mid : o ⟶ b₁} {β : o ⟶ b₄} {cm : b₄ ⟶ c₁} {f : b₄ ⟶ a₄}
    (hω : ω ≫ S ≫ r₁ = F ≫ l) (nS : mr ≫ S' = S ≫ rw') (nr : rw' ≫ r₂ = r₁ ≫ r)
    (hS : S' = β' ≫ s₁ ≫ s₂) (hm : mid ≫ β' = β ≫ cm) (hF : F = β ≫ f)
    (hc : f ≫ l ≫ r = cm ≫ s₁ ≫ s₂ ≫ r₂) :
    (ω ≫ mr) ≫ S' ≫ r₂ = mid ≫ S' ≫ r₂ := by
  simp only [Category.assoc]
  rw [reassoc_of% nS, nr, reassoc_of% hω, hF, hS]
  simp only [Category.assoc]
  rw [hc, reassoc_of% hm]

/-- The pasting that makes the exchange on the unit multiplicative. -/
private theorem exchange_pasting {V : Type*} [Category V] (P R : V ⥤ V)
    {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ w₁ w₂ d₀ d₁ d₂ d₃ s₀ s₁ s₂ s₃ t₁ t₂ t₃ r₁ r₂ l₁ l₂ : V}
    {ω' : u₁ ⟶ u₂} {Sx' : u₂ ⟶ u₃} {rx' : u₃ ⟶ u₄} {F' : u₁ ⟶ w₁} {lx' : w₁ ⟶ u₄}
    {ω : v₁ ⟶ v₂} {Sx : v₂ ⟶ v₃} {rx : v₃ ⟶ v₄} {F : v₁ ⟶ w₂} {lx : w₂ ⟶ v₄}
    {a : P.obj u₂ ⟶ R.obj v₁} {ai : R.obj v₂ ⟶ s₀} {μR : s₀ ⟶ s₁} {mμ : s₁ ⟶ d₁}
    {ai'' : P.obj u₁ ⟶ d₀} {μL : d₀ ⟶ t₁} {ω'' : t₁ ⟶ d₁} {S'' : d₁ ⟶ d₂} {ρ'' : d₂ ⟶ d₃}
    {Sxx : s₁ ⟶ s₂} {μw : s₂ ⟶ d₂} {rxx : s₂ ⟶ s₃} {mu : s₃ ⟶ d₃}
    {SR : R.obj v₃ ⟶ r₁} {aR : r₁ ⟶ s₂} {wρ : r₁ ⟶ s₃} {SR' : R.obj v₄ ⟶ s₃}
    {SL : R.obj w₂ ⟶ r₂} {wl : r₂ ⟶ s₃} {aL : r₂ ⟶ l₁} {ρw : l₁ ⟶ s₃}
    {FP : P.obj u₃ ⟶ l₁} {Fx : P.obj u₄ ⟶ s₃} {FL : P.obj w₁ ⟶ l₂} {lw : l₂ ⟶ s₃}
    {aμ : l₂ ⟶ t₂} {μ' : t₂ ⟶ t₃} {F'' : t₁ ⟶ t₃} {l'' : t₃ ⟶ d₃}
    (hω' : ω' ≫ Sx' ≫ rx' = F' ≫ lx') (hω : ω ≫ Sx ≫ rx = F ≫ lx)
    (hω'' : ω'' ≫ S'' ≫ ρ'' = F'' ≫ l'') (nS : mμ ≫ S'' = Sxx ≫ μw)
    (nρ : μw ≫ ρ'' = rxx ≫ mu) (sT : ai ≫ μR ≫ Sxx = R.map Sx ≫ SR ≫ aR)
    (hS : aR ≫ rxx = wρ) (nR : R.map rx ≫ SR' = SR ≫ wρ) (nR' : R.map lx ≫ SR' = SL ≫ wl)
    (hx : aL ≫ ρw = wl) (exch : P.map Sx' ≫ FP = a ≫ R.map F ≫ SL ≫ aL)
    (nP : P.map rx' ≫ Fx = FP ≫ ρw) (nP' : P.map lx' ≫ Fx = FL ≫ lw)
    (fT : ai'' ≫ μL ≫ F'' = P.map F' ≫ FL ≫ aμ ≫ μ')
    (hl : aμ ≫ μ' ≫ l'' = lw ≫ mu) :
    (P.map ω' ≫ a ≫ R.map ω ≫ ai ≫ μR ≫ mμ) ≫ S'' ≫ ρ'' =
      (ai'' ≫ μL ≫ ω'') ≫ S'' ≫ ρ'' := by
  simp only [Category.assoc]
  rw [hω'', reassoc_of% fT, hl, reassoc_of% nS, nρ, reassoc_of% sT, reassoc_of% hS,
    ← reassoc_of% nR, ← R.map_comp_assoc, ← R.map_comp_assoc, Category.assoc, hω,
    R.map_comp_assoc, reassoc_of% nR', ← hx, Category.assoc, ← reassoc_of% exch,
    ← reassoc_of% nP, ← P.map_comp_assoc, ← P.map_comp_assoc, Category.assoc, hω',
    P.map_comp_assoc, reassoc_of% nP']

variable [NatTrans.IsMonoidal α.hom]

/-- The translation by a product is that by the factors, one after the other. -/
theorem pairTranslate_product (m : C.carrier) {p p' r : G.carrier × C.carrier}
    (f : p ⊗ p' ⟶ r) :
    letI := extensionAction E
    (αₗ _ _ m).inv ≫ (μ γ.proj p p' ≫ γ.proj.map f) ⊵ₗ m ≫ (pairTranslate h E α r m).hom =
      γ.proj.obj p ⊴ₗ (pairTranslate h E α p' m).hom ≫ (pairTranslate h E α p _).hom ≫
        (((α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _) ▷ _ ≫ (α_ _ _ _).hom) ≫
          ((f.2 ▷ m) ⊗ₘ ((μ h.functor p.1 p'.1).unmop ≫ (h.functor.map f.1).unmop)) := by
  let := extensionAction E
  have t := NatTrans.IsMonoidal.tensor (τ := α.hom) p p'
  rw [comp_μ, Category.assoc] at t
  have t' := congrArg (fun t ↦ t.unmop.hom.app m) t
  have key : (αₗ _ _ m).inv ≫ μ γ.proj p p' ⊵ₗ m ≫ (pairTranslate h E α (p ⊗ p') m).hom =
      (γ.proj.obj p ⊴ₗ (pairTranslate h E α p' m).hom ≫ (pairTranslate h E α p _).hom) ≫
        (((α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _) ▷ _ ≫ (α_ _ _ _).hom) ≫
          ((𝟙 (p.2 ⊗ p'.2) ▷ m) ⊗ₘ (μ h.functor p.1 p'.1).unmop) := by
    have hα : (αₗ (γ.proj.obj p) (γ.proj.obj p') m).inv =
        (μ E (γ.proj.obj p) (γ.proj.obj p')).unmop.hom.app m := by
      have hl : μ (leftEndofunctor E) (γ.proj.obj p) (γ.proj.obj p') =
          cocontinuousMopι.map (μ E (γ.proj.obj p) (γ.proj.obj p')) :=
        (comp_μ E cocontinuousMopι _ _).trans (Category.id_comp _)
      exact congrArg (fun t ↦ t.unmop.app m) hl
    rw [hα]
    refine t'.trans ?_
    rw [comp_μ]
    exact congrArg (· ≫ _) ((α.hom.app p).unmop.hom.naturality
      ((α.hom.app p').unmop.hom.app m)).symm
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, pairTranslate_naturality_left,
    reassoc_of% key]
  simp only [Category.assoc, tensorHom_comp_tensorHom]
  simp

/-- The image of `g` acts by multiplying from the right by its image under the pairing. -/
def fstTranslate (g : G.carrier) (m : C.carrier) :
    letI := extensionAction E
    γ.proj.obj (g, 𝟙_ C.carrier) ⊙ₗ m ≅ m ⊗ (h.functor.obj g).unmop :=
  letI := extensionAction E
  pairTranslate h E α _ m ≪≫ whiskerRightIso (λ_ m) _

/-- The image of `c` acts by multiplying from the left by `c`. -/
def sndTranslate (c m : C.carrier) :
    letI := extensionAction E
    γ.proj.obj (𝟙_ G.carrier, c) ⊙ₗ m ≅ c ⊗ m :=
  letI := extensionAction E
  pairTranslate h E α _ m ≪≫
    whiskerLeftIso _ (Functor.Monoidal.εIso h.functor).symm.unmop ≪≫ ρ_ _

omit [NatTrans.IsMonoidal α.hom] in
/-- A translation by the paired algebra, unfolded. -/
theorem fstTranslate_hom (g : G.carrier) (m : C.carrier) :
    letI := extensionAction E
    (fstTranslate h E α g m).hom =
      (pairTranslate h E α (g, 𝟙_ C.carrier) m).hom ≫
        (λ_ m).hom ▷ (h.functor.obj g).unmop :=
  letI := extensionAction E
  rfl

omit [NatTrans.IsMonoidal α.hom] in
/-- A translation by the algebra itself, unfolded. -/
theorem sndTranslate_hom (c m : C.carrier) :
    letI := extensionAction E
    (sndTranslate h E α c m).hom =
      (pairTranslate h E α (𝟙_ G.carrier, c) m).hom ≫ (c ⊗ m) ◁ (η h.functor).unmop ≫
        (ρ_ (c ⊗ m)).hom :=
  letI := extensionAction E
  rfl

omit [NatTrans.IsMonoidal α.hom] in
/-- Translations by the paired algebra are natural in it. -/
theorem fstTranslate_naturality_left {g g' : G.carrier} (f : g ⟶ g') (m : C.carrier) :
    letI := extensionAction E
    γ.proj.map (f ×ₘ 𝟙 (𝟙_ C.carrier) : (g, 𝟙_ C.carrier) ⟶ (g', 𝟙_ C.carrier)) ⊵ₗ m ≫
        (fstTranslate h E α g' m).hom =
      (fstTranslate h E α g m).hom ≫ m ◁ (h.functor.map f).unmop := by
  let := extensionAction E
  rw [fstTranslate_hom, fstTranslate_hom, reassoc_of% (pairTranslate_naturality_left h E α _ m),
    Category.assoc]
  simp

omit [NatTrans.IsMonoidal α.hom] in
/-- Translations by the paired algebra are natural in the translated object. -/
theorem fstTranslate_naturality_right (g : G.carrier) {m m' : C.carrier} (t : m ⟶ m') :
    letI := extensionAction E
    γ.proj.obj (g, 𝟙_ C.carrier) ⊴ₗ t ≫ (fstTranslate h E α g m').hom =
      (fstTranslate h E α g m).hom ≫ t ▷ (h.functor.obj g).unmop := by
  let := extensionAction E
  rw [fstTranslate_hom, fstTranslate_hom,
    reassoc_of% (pairTranslate_naturality_right h E α _ t), Category.assoc]
  simp only [← comp_whiskerRight, leftUnitor_naturality]

omit [NatTrans.IsMonoidal α.hom] in
/-- Translations by the algebra itself are natural in it. -/
theorem sndTranslate_naturality_left {c c' : C.carrier} (f : c ⟶ c') (m : C.carrier) :
    letI := extensionAction E
    γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ f : (𝟙_ G.carrier, c) ⟶ (𝟙_ G.carrier, c')) ⊵ₗ m ≫
        (sndTranslate h E α c' m).hom =
      (sndTranslate h E α c m).hom ≫ f ▷ m := by
  let := extensionAction E
  rw [sndTranslate_hom, sndTranslate_hom, reassoc_of% (pairTranslate_naturality_left h E α _ m)]
  simp [tensorHom_def, ← rightUnitor_naturality, ← whisker_exchange_assoc, -whiskerRight_id,
    -tensor_whiskerLeft]

omit [NatTrans.IsMonoidal α.hom] in
/-- Translations by the algebra itself are natural in the translated object. -/
theorem sndTranslate_naturality_right (c : C.carrier) {m m' : C.carrier} (t : m ⟶ m') :
    letI := extensionAction E
    γ.proj.obj (𝟙_ G.carrier, c) ⊴ₗ t ≫ (sndTranslate h E α c m').hom =
      (sndTranslate h E α c m).hom ≫ c ◁ t := by
  let := extensionAction E
  rw [sndTranslate_hom, sndTranslate_hom,
    reassoc_of% (pairTranslate_naturality_right h E α _ t)]
  simp [← rightUnitor_naturality, ← whisker_exchange_assoc, -whiskerRight_id,
    -whisker_assoc, -tensor_whiskerLeft]

/-- Translation by images of `G` is compatible with tensor products. -/
theorem fstTranslate_tensor (g g' : G.carrier) (m : C.carrier) :
    letI := extensionAction E
    (αₗ _ _ m).inv ≫ μ (inclLeft G.carrier C.carrier ⋙ γ.proj) g g' ⊵ₗ m ≫
        (fstTranslate h E α (g ⊗ g') m).hom =
      γ.proj.obj (g, 𝟙_ C.carrier) ⊴ₗ (fstTranslate h E α g' m).hom ≫
        (fstTranslate h E α g _).hom ≫ (α_ _ _ _).hom ≫ m ◁ (μ h.functor g g').unmop := by
  let := extensionAction E
  let p : G.carrier × C.carrier := (g, 𝟙_ C.carrier)
  let p' : G.carrier × C.carrier := (g', 𝟙_ C.carrier)
  let f : p ⊗ p' ⟶ ((g ⊗ g', 𝟙_ C.carrier) : G.carrier × C.carrier) :=
    𝟙 _ ×ₘ (λ_ (𝟙_ C.carrier)).hom
  have hμ : μ (inclLeft G.carrier C.carrier ⋙ γ.proj) g g' = μ γ.proj p p' ≫ γ.proj.map f := by
    rw [comp_μ]
    exact congrArg (_ ≫ γ.proj.map ·) (Prod.ext (by simp [f]; rfl) (by simp [f]; rfl))
  rw [hμ, fstTranslate_hom, fstTranslate_hom, fstTranslate_hom]
  erw [reassoc_of% (pairTranslate_product h E α m f), MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, Category.assoc,
    reassoc_of% (pairTranslate_naturality_right h E α p
      ((λ_ m).hom ▷ (h.functor.obj g').unmop))]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  simp [f, p, p', tensorHom_def]
  monoidal

/-- Translation by images of `C` is compatible with tensor products. -/
theorem sndTranslate_tensor (c c' m : C.carrier) :
    letI := extensionAction E
    (αₗ _ _ m).inv ≫ μ (inclRight G.carrier C.carrier ⋙ γ.proj) c c' ⊵ₗ m ≫
        (sndTranslate h E α (c ⊗ c') m).hom =
      γ.proj.obj (𝟙_ G.carrier, c) ⊴ₗ (sndTranslate h E α c' m).hom ≫
        (sndTranslate h E α c _).hom ≫ (α_ _ _ _).inv := by
  let := extensionAction E
  let p : G.carrier × C.carrier := (𝟙_ G.carrier, c)
  let p' : G.carrier × C.carrier := (𝟙_ G.carrier, c')
  let f : p ⊗ p' ⟶ ((𝟙_ G.carrier, c ⊗ c') : G.carrier × C.carrier) :=
    (λ_ (𝟙_ G.carrier)).hom ×ₘ 𝟙 _
  have hμ : μ (inclRight G.carrier C.carrier ⋙ γ.proj) c c' = μ γ.proj p p' ≫ γ.proj.map f := by
    rw [comp_μ]
    exact congrArg (_ ≫ γ.proj.map ·) (Prod.ext (by simp [f]; rfl) (by simp [f]; rfl))
  let e : (h.functor.obj (𝟙_ G.carrier)).unmop ⟶ 𝟙_ C.carrier := (η h.functor).unmop
  have hh : (μ h.functor (𝟙_ G.carrier) (𝟙_ G.carrier)).unmop ≫
      (h.functor.map (λ_ (𝟙_ G.carrier)).hom).unmop ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ C.carrier)).hom := by
    have h₁ : μ h.functor (𝟙_ G.carrier) (𝟙_ G.carrier) ≫ h.functor.map (λ_ (𝟙_ G.carrier)).hom ≫
        η h.functor = (η h.functor ⊗ₘ η h.functor) ≫ (λ_ (𝟙_ C.carrierᴹᵒᵖ)).hom := by
      simp [tensorHom_def]
    refine (congrArg (fun t ↦ t.unmop) h₁).trans ?_
    change (e ⊗ₘ e) ≫ (ρ_ (𝟙_ C.carrier)).hom = _
    rw [unitors_equal]
  rw [hμ, sndTranslate_hom, sndTranslate_hom, sndTranslate_hom]
  erw [reassoc_of% (pairTranslate_product h E α m f), MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, Category.assoc,
    reassoc_of% (pairTranslate_naturality_right h E α p
      ((c' ⊗ m) ◁ (η h.functor).unmop ≫ (ρ_ (c' ⊗ m)).hom))]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact counit_coherence c c' m e
    ((μ h.functor (𝟙_ G.carrier) (𝟙_ G.carrier)).unmop ≫
      (h.functor.map (λ_ (𝟙_ G.carrier)).hom).unmop) ((Category.assoc _ _ _).trans hh)

/-- The two translations commute. -/
theorem translate_exchange (g : G.carrier) (c m : C.carrier) :
    letI := extensionAction E
    γ.proj.obj (g, 𝟙_ C.carrier) ⊴ₗ (sndTranslate h E α c m).hom ≫
        (fstTranslate h E α g (c ⊗ m)).hom =
      (αₗ _ _ m).inv ≫ (factorExchange γ g c).hom ⊵ₗ m ≫ (αₗ _ _ m).hom ≫
        γ.proj.obj (𝟙_ G.carrier, c) ⊴ₗ (fstTranslate h E α g m).hom ≫
          (sndTranslate h E α c _).hom ≫ (α_ _ _ _).inv := by
  let := extensionAction E
  let p : G.carrier × C.carrier := (g, 𝟙_ C.carrier)
  let p' : G.carrier × C.carrier := (𝟙_ G.carrier, c)
  let f₁ : p ⊗ p' ⟶ ((g, c) : G.carrier × C.carrier) := (ρ_ g).hom ×ₘ (λ_ c).hom
  let f₂ : p' ⊗ p ⟶ ((g, c) : G.carrier × C.carrier) := (λ_ g).hom ×ₘ (ρ_ c).hom
  let e : (h.functor.obj (𝟙_ G.carrier)).unmop ⟶ 𝟙_ C.carrier := (η h.functor).unmop
  let x := (h.functor.obj g).unmop
  have hρ : (μ h.functor g (𝟙_ G.carrier)).unmop ≫ (h.functor.map (ρ_ g).hom).unmop =
      e ▷ x ≫ (λ_ x).hom := by
    rw [← unmop_comp]
    exact congrArg (fun t ↦ t.unmop) (show μ h.functor g (𝟙_ G.carrier) ≫
      h.functor.map (ρ_ g).hom = h.functor.obj g ◁ η h.functor ≫ (ρ_ (h.functor.obj g)).hom by simp)
  have hl : (μ h.functor (𝟙_ G.carrier) g).unmop ≫ (h.functor.map (λ_ g).hom).unmop =
      x ◁ e ≫ (ρ_ x).hom := by
    rw [← unmop_comp]
    exact congrArg (fun t ↦ t.unmop) (show μ h.functor (𝟙_ G.carrier) g ≫
      h.functor.map (λ_ g).hom = η h.functor ▷ h.functor.obj g ≫ (λ_ (h.functor.obj g)).hom by simp)
  have hs : (factorExchange γ g c).hom ≫ μ γ.proj p' p ≫ γ.proj.map f₂ =
      μ γ.proj p p' ≫ γ.proj.map f₁ := by
    simp only [factorExchange, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
      Functor.Monoidal.μIso_inv, Functor.mapIso_hom, Category.assoc]
    erw [Functor.Monoidal.δ_μ_assoc]
    rw [← Functor.map_comp]
    refine congrArg (_ ≫ γ.proj.map ·) (Prod.ext ?_ ?_) <;>
      simp [f₁, f₂, p, p', pairSwap, Iso.prod]
  have h₁ := pairTranslate_product h E α m f₁
  have h₂ := pairTranslate_product h E α m f₂
  have hA : γ.proj.obj p ⊴ₗ (sndTranslate h E α c m).hom ≫
      (fstTranslate h E α g (c ⊗ m)).hom =
        (αₗ _ _ m).inv ≫ (μ γ.proj p p' ≫ γ.proj.map f₁) ⊵ₗ m ≫
          (pairTranslate h E α (g, c) m).hom := by
    rw [h₁, sndTranslate_hom, fstTranslate_hom, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    erw [reassoc_of% (pairTranslate_naturality_right h E α p
      ((c ⊗ m) ◁ (η h.functor).unmop ≫ (ρ_ (c ⊗ m)).hom))]
    refine congrArg (_ ≫ ·) ?_
    simp [f₁, p, p', hρ, tensorHom_def]
    monoidal
  have hB : γ.proj.obj p' ⊴ₗ (fstTranslate h E α g m).hom ≫
      (sndTranslate h E α c (m ⊗ x)).hom ≫ (α_ _ _ _).inv =
        (αₗ _ _ m).inv ≫ (μ γ.proj p' p ≫ γ.proj.map f₂) ⊵ₗ m ≫
          (pairTranslate h E α (g, c) m).hom := by
    rw [h₂, sndTranslate_hom, fstTranslate_hom, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    erw [Category.assoc, reassoc_of% (pairTranslate_naturality_right h E α p'
      ((λ_ m).hom ▷ (h.functor.obj g).unmop))]
    refine congrArg (_ ≫ ·) ?_
    simp [f₂, p, p', hl, tensorHom_def, x, e]
    monoidal
  rw [hA, hB]
  refine congrArg (_ ≫ ·) ?_
  rw [← hs, MonoidalLeftAction.comp_actionHomLeft (factorExchange γ g c).hom, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- On the unit an image of `G` is exchanged with that of its pairing in `C`. -/
def unitExchange (g : G.carrier) :
    letI := extensionAction E
    γ.proj.obj (g, 𝟙_ C.carrier) ⊙ₗ 𝟙_ C.carrier ≅
      γ.proj.obj (𝟙_ G.carrier, (h.functor.obj g).unmop) ⊙ₗ 𝟙_ C.carrier :=
  letI := extensionAction E
  fstTranslate h E α g _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm ≪≫
    (sndTranslate h E α (h.functor.obj g).unmop _).symm

omit [NatTrans.IsMonoidal α.hom] in
/-- Morphisms into a translation of the unit are equal if they agree after translating. -/
theorem eq_of_comp_sndTranslate {X : C.carrier} {c : C.carrier}
    (f f' : letI := extensionAction E; X ⟶ γ.proj.obj (𝟙_ G.carrier, c) ⊙ₗ 𝟙_ C.carrier)
    (hf :
      letI := extensionAction E
      f ≫ (sndTranslate h E α c _).hom ≫ (ρ_ c).hom =
        f' ≫ (sndTranslate h E α c _).hom ≫ (ρ_ c).hom) :
    f = f' :=
  (cancel_mono (sndTranslate h E α c _).hom).1 ((cancel_mono (ρ_ c).hom).1 (by
    simpa using hf))

omit [NatTrans.IsMonoidal α.hom] in
/-- The exchange on the unit followed by translating is translating by the paired algebra. -/
theorem unitExchange_comp (g : G.carrier) :
    letI := extensionAction E
    (unitExchange h E α g).hom ≫ (sndTranslate h E α (h.functor.obj g).unmop _).hom ≫
        (ρ_ _).hom =
      (fstTranslate h E α g _).hom ≫ (λ_ _).hom := by
  let := extensionAction E
  simp [unitExchange]

omit [NatTrans.IsMonoidal α.hom] in
/-- The exchange on the unit is natural. -/
theorem unitExchange_naturality {g g' : G.carrier} (f : g ⟶ g') :
    letI := extensionAction E
    γ.proj.map (f ×ₘ 𝟙 (𝟙_ C.carrier) : (g, 𝟙_ C.carrier) ⟶ (g', 𝟙_ C.carrier)) ⊵ₗ
          𝟙_ C.carrier ≫ (unitExchange h E α g').hom =
      (unitExchange h E α g).hom ≫
        γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (h.functor.map f).unmop :
          (𝟙_ G.carrier, (h.functor.obj g).unmop) ⟶
            (𝟙_ G.carrier, (h.functor.obj g').unmop)) ⊵ₗ 𝟙_ C.carrier := by
  let := extensionAction E
  apply eq_of_comp_sndTranslate h E α
  simp only [Category.assoc]
  rw [unitExchange_comp, reassoc_of% (sndTranslate_naturality_left h E α _ _),
    rightUnitor_naturality, reassoc_of% (unitExchange_comp h E α g),
    reassoc_of% (fstTranslate_naturality_left h E α f _), leftUnitor_naturality]

omit [NatTrans.IsMonoidal α.hom] in
/-- The exchange at the unit of `G` is the unit of the pairing. -/
theorem unitExchange_unit :
    letI := extensionAction E
    (unitExchange h E α (𝟙_ G.carrier)).hom =
      γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (ε h.functor).unmop :
        (𝟙_ G.carrier, 𝟙_ C.carrier) ⟶
          (𝟙_ G.carrier, (h.functor.obj (𝟙_ G.carrier)).unmop)) ⊵ₗ 𝟙_ C.carrier := by
  let := extensionAction E
  apply eq_of_comp_sndTranslate h E α
  rw [unitExchange_comp, reassoc_of% (sndTranslate_naturality_left h E α _ _),
    rightUnitor_naturality, fstTranslate_hom, sndTranslate_hom]
  have hu : (η h.functor).unmop ≫ (ε h.functor).unmop = 𝟙 _ := by
    rw [← unmop_comp, Functor.Monoidal.η_ε, unmop_id]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have key : ∀ {X : C.carrier} (a : X ⟶ 𝟙_ C.carrier) (b : 𝟙_ C.carrier ⟶ X), a ≫ b = 𝟙 _ →
      (λ_ (𝟙_ C.carrier)).hom ▷ X ≫ (λ_ X).hom =
        (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ◁ a ≫ (ρ_ _).hom ≫ (ρ_ _).hom ≫ b := by
    intro X a b hab
    have ha : (λ_ (𝟙_ C.carrier)).hom ▷ X ≫ (λ_ X).hom ≫ a =
        (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ◁ a ≫ (ρ_ _).hom ≫ (ρ_ _).hom := by
      monoidal
    rw [← Category.comp_id (λ_ X).hom, ← hab, reassoc_of% ha]
  exact key _ _ hu

/-- The exchange of a product is the two exchanges, around the exchange of the factors. -/
theorem unitExchange_tensor (g g' : G.carrier) :
    letI := extensionAction E
    γ.proj.obj (g, 𝟙_ C.carrier) ⊴ₗ (unitExchange h E α g').hom ≫ (αₗ _ _ _).inv ≫
        (factorExchange γ g (h.functor.obj g').unmop).hom ⊵ₗ 𝟙_ C.carrier ≫ (αₗ _ _ _).hom ≫
          γ.proj.obj (𝟙_ G.carrier, (h.functor.obj g').unmop) ⊴ₗ (unitExchange h E α g).hom ≫
            (αₗ _ _ _).inv ≫
              μ (inclRight G.carrier C.carrier ⋙ γ.proj) (h.functor.obj g').unmop
                  (h.functor.obj g).unmop ⊵ₗ 𝟙_ C.carrier ≫
                γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (μ h.functor g g').unmop :
                  (𝟙_ G.carrier, (h.functor.obj g').unmop ⊗ (h.functor.obj g).unmop) ⟶
                    (𝟙_ G.carrier, (h.functor.obj (g ⊗ g')).unmop)) ⊵ₗ 𝟙_ C.carrier =
      (αₗ _ _ _).inv ≫ μ (inclLeft G.carrier C.carrier ⋙ γ.proj) g g' ⊵ₗ 𝟙_ C.carrier ≫
        (unitExchange h E α (g ⊗ g')).hom := by
  let := extensionAction E
  let x := (h.functor.obj g).unmop
  let x' := (h.functor.obj g').unmop
  have hS : ∀ (c d : C.carrier), (α_ c d (𝟙_ C.carrier)).inv ≫ (ρ_ (c ⊗ d)).hom =
      c ◁ (ρ_ d).hom := fun c d ↦ by simp
  have hx : (α_ x' (𝟙_ C.carrier) x).inv ≫ (ρ_ x').hom ▷ x = x' ◁ (λ_ x).hom := by simp
  have hl : (α_ (𝟙_ C.carrier) x' x).hom ≫
      𝟙_ C.carrier ◁ (μ h.functor g g').unmop ≫ (λ_ _).hom =
        (λ_ x').hom ▷ x ≫ (μ h.functor g g').unmop := by simp
  apply eq_of_comp_sndTranslate h E α
  refine Eq.trans ?_ (exchange_pasting
    ((MonoidalLeftAction.curriedAction Q.carrier C.carrier).obj
      (γ.proj.obj (g, 𝟙_ C.carrier)))
    ((MonoidalLeftAction.curriedAction Q.carrier C.carrier).obj
      (γ.proj.obj (𝟙_ G.carrier, x')))
    (a := (αₗ _ _ _).inv ≫ (factorExchange γ g x').hom ⊵ₗ 𝟙_ C.carrier ≫ (αₗ _ _ _).hom)
    (unitExchange_comp h E α g') (unitExchange_comp h E α g)
    (unitExchange_comp h E α (g ⊗ g'))
    (sndTranslate_naturality_left h E α (μ h.functor g g').unmop _)
    (rightUnitor_naturality _) (sndTranslate_tensor h E α x' x _) (hS x' x)
    (sndTranslate_naturality_right h E α x' (ρ_ x).hom)
    (sndTranslate_naturality_right h E α x' (λ_ x).hom) hx
    ((translate_exchange h E α g x' _).trans (assoc₃ _ _ _ _).symm)
    (fstTranslate_naturality_right h E α g (ρ_ x').hom)
    (fstTranslate_naturality_right h E α g (λ_ x').hom)
    (fstTranslate_tensor h E α g g' _) hl)
  exact congrArg (· ≫ _) (congrArg (_ ≫ ·) (assoc₃ _ _ _ _).symm)

omit [NatTrans.IsMonoidal α.hom] in
/-- On images of `A` the exchange is the middle isomorphism. -/
theorem unitExchange_middle
    (hmid : ∀ a, E.map (γ.middle.hom.app a) ≫ α.hom.app (𝟙_ G.carrier, (C.central.left.obj a).1) =
      α.hom.app ((G.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a)
    (a : A.carrier) :
    letI := extensionAction E
    (unitExchange h E α (G.central.right.obj a).1).hom ≫
        γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (h.rightIso.hom.app a).unmop :
          (𝟙_ G.carrier, (h.functor.obj (G.central.right.obj a).1).unmop) ⟶
            (𝟙_ G.carrier, (C.central.left.obj a).1)) ⊵ₗ 𝟙_ C.carrier =
      γ.middle.hom.app a ⊵ₗ 𝟙_ C.carrier := by
  let := extensionAction E
  have hm : γ.middle.hom.app a ⊵ₗ 𝟙_ C.carrier ≫
      (pairTranslate h E α (𝟙_ G.carrier, (C.central.left.obj a).1) _).hom =
        (pairTranslate h E α ((G.central.right.obj a).1, 𝟙_ C.carrier) _).hom ≫
          (h.comiddle.hom.app a).unmop.hom.app (𝟙_ C.carrier) :=
    congrArg (fun t ↦ t.unmop.hom.app (𝟙_ C.carrier)) (hmid a)
  apply eq_of_comp_sndTranslate h E α
  refine middle_pasting (unitExchange_comp h E α _)
    (sndTranslate_naturality_left h E α (h.rightIso.hom.app a).unmop _)
    (rightUnitor_naturality _) (sndTranslate_hom h E α _ _) hm (fstTranslate_hom h E α _ _) ?_
  rw [h.comiddle_hom_app]
  change _ = (((𝟙 (𝟙_ C.carrier) ≫ 𝟙 _) ▷ 𝟙_ C.carrier ⊗ₘ
        (𝟙 _ ≫ (h.rightIso.hom.app a).unmop)) ≫
      ((λ_ (𝟙_ C.carrier)).hom ▷ (C.central.left.obj a).1 ≫
        ((C.central.left.obj a).2.β (𝟙_ C.carrier)).inv ≫ (ρ_ _).inv) ≫
      ((𝟙 (C.central.left.obj a).1) ▷ 𝟙_ C.carrier ⊗ₘ (ε h.functor).unmop)) ≫ _
  exact shift_coherence (C.central.left.obj a).2 (h.rightIso.hom.app a).unmop (ε h.functor).unmop
    (η h.functor).unmop (by rw [← unmop_comp, Functor.Monoidal.ε_η, unmop_id]; rfl)

end BraidedDualizability.AdjointOne

end
