import Canon.Published2.GroupFunctor.ComodEquivalence
import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition.Factorizable
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory Limits MonObj GeometricLanglands

noncomputable section

namespace FactorizableSanity

section Rep

open Published2.GroupFunctor ComplementaryLemmas.LParameter

universe u

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) {P : Type} [DecidableEq P]

omit [DecidableEq P] in
/-- The fibre of `Rep(G)` at the empty point of Ran is `Vect`: `G^∅` acts trivially.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
theorem repFactorization_empty_trivial (V : repFactorization G (∅ : Finset P))
    (R : CommAlgCat.{u} k) (g : (power G (∅ : Finset P)).obj R) : V.act R g = 1 := by
  have hg : g = 1 := funext fun i => absurd i.2 (Finset.notMem_empty _)
  rw [hg, map_one]

omit [DecidableEq P] in
/-- The projection of `G^{p}` to `G`. -/
def atPoint (p : P) : power G ({p} : Finset P) ⟶ G where
  app R := GrpCat.ofHom (Pi.evalMonoidHom _ ⟨p, Finset.mem_singleton_self p⟩)

omit [DecidableEq P] in
/-- The fibre of `Rep(G)` at a point `p` of the curve is the category of the algebraic
representations of `G`.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
def fibreAtPoint (p : P) : repFactorization G {p} ≌ Rep G where
  functor := Rep.restrict (diagonal (𝟙 G) ({p} : Finset P))
  inverse := Rep.restrict (atPoint G p)
  unitIso := NatIso.ofComponents fun V => Rep.isoOfAct _ _ fun R g => by
    have hg : (fun _ => g ⟨p, Finset.mem_singleton_self p⟩) = g :=
      funext fun i => congrArg g (Subsingleton.elim _ _)
    exact congrArg (fun g => ((V.ρ.app R).hom g).val) hg.symm
  counitIso := NatIso.ofComponents fun V => Iso.refl _

omit [DecidableEq P] in
/-- For an affine group the fibre at a point `p` is the category of the comodules over its algebra
of functions.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
theorem nonempty_fibreAtPoint_comod (K : Type u) [Field K] (H : Type u) [CommRing H]
    [HopfAlgebra K H] (p : P) :
    Nonempty (repFactorization (AffineGroup.points K H) {p} ≌ Comod.{u, u, u} K H) :=
  ⟨(fibreAtPoint _ p).trans (Rep.comodEquivalence K H).symm⟩

omit [DecidableEq P] in
/-- `ins_{S ⊆ S} ≅ id`: inserting along the identity changes nothing.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
theorem repFactorizationIns_refl (S : Finset P) (V : repFactorization G S) :
    Nonempty ((repFactorizationIns G (Finset.Subset.refl S)).obj V ≅ V) :=
  ⟨Iso.refl _⟩

/-- `V ⊠ 1 ≅ ins_{S ⊆ S ∪ T}(V)`: the insertions are `V ↦ V ⊠ 1`.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
theorem repFactorizationExt_unit_right (S T : Finset P) (h : Disjoint S T)
    (V : repFactorization G S) :
    Nonempty ((repFactorizationExt G S T h).obj (V, 𝟙_ _) ≅
      (repFactorizationIns G Finset.subset_union_left).obj V) :=
  ⟨ρ_ _⟩

/-- `1 ⊠ W ≅ ins_{T ⊆ S ∪ T}(W)`: `⊠` sees its second factor.
Catalogue: rt-not-notational-convention-factorization-category-constant-crysta. -/
theorem repFactorizationExt_unit_left (S T : Finset P) (h : Disjoint S T)
    (W : repFactorization G T) :
    Nonempty ((repFactorizationExt G S T h).obj (𝟙_ _, W) ≅
      (repFactorizationIns G Finset.subset_union_right).obj W) :=
  ⟨λ_ _⟩

end Rep

section Spec

universe v w u₃ v₃ u₄ v₄

variable {k : Type} [CommRing k] {G : CommAlgCat.{0} k ⥤ GrpCat.{0}}
  {T : Pseudofunctor (LocallyDiscrete FintypeCat.{0}) Cat.{v, w}} [∀ I, Preadditive (T.obj I)]
  [∀ I, Linear k (T.obj I)] [ComplementaryLemmas.IsLinearDiagram k T]
  (H : ComplementaryLemmas.DiagramFamily k (ComplementaryLemmas.algebraicRepPowers k G) T)
  {M : Type u₃} [Category.{v₃} M] {𝒮 : LocallyDiscrete FintypeCat.{0} → Type u₄}
  [∀ I, Category.{v₄} (𝒮 I)] (ev : ∀ I, T.obj I ⥤ M ⥤ 𝒮 I)

/-- If every value is lisse (e.g. Betti sheaves that are all local systems), `M^spec = M`.
Catalogue: rt-def-spectrally-decomposable-part-m-spec-category-factorizable-re. -/
theorem spectrallyDecomposablePart_of_top (lisse : ∀ I, ObjectProperty (𝒮 I))
    (h : ∀ I, lisse I = ⊤) (c : M) : spectrallyDecomposablePart k G H ev lisse c :=
  fun I _ => by rw [h I]; trivial

/-- If no object of `M ⊗ Shv(Σ^{I₀})` is lisse for one `I₀`, `M^spec` is empty: local constancy
is required for every `I`, not for some.
Catalogue: rt-def-spectrally-decomposable-part-m-spec-category-factorizable-re. -/
theorem not_spectrallyDecomposablePart_of_bot (lisse : ∀ I, ObjectProperty (𝒮 I))
    (I₀ : LocallyDiscrete FintypeCat.{0}) (h : lisse I₀ = ⊥) (c : M) :
    ¬ spectrallyDecomposablePart k G H ev lisse c := by
  intro hc
  have := hc I₀ (𝟙_ _)
  rw [h] at this
  exact this

/-- `M^spec` is the largest: it contains every full subcategory on which all values are lisse.
Catalogue: rt-def-spectrally-decomposable-part-m-spec-category-factorizable-re. -/
theorem le_spectrallyDecomposablePart (lisse : ∀ I, ObjectProperty (𝒮 I))
    (N : ObjectProperty M)
    (hN : ∀ c, N c → ∀ I (V : (ComplementaryLemmas.algebraicRepPowers k G).obj I),
      lisse I (((ev I).obj ((H.app I).obj V)).obj c)) :
    N ≤ spectrallyDecomposablePart k G H ev lisse :=
  fun c hc => hN c hc

end Spec

section Upgrade

universe u₃ v₃ u₄ v₄

variable {𝒞 : Type u₃} [Category.{v₃} 𝒞] [MonoidalCategory 𝒞] {𝒳 : Type u₄} [Category.{v₄} 𝒳]

/-- For the unit algebra `Ω = 𝟙` every (E.1) upgrades: `𝟙`-modules are all objects.
Catalogue: rt-con-functor-rep-sph-spec-i-spec-loc-spec-mod-fact. -/
theorem moduleUpgrade_unit (Φ : 𝒳 ⥤ 𝒞) : Nonempty (ModuleUpgrade (𝟙_ 𝒞) Φ) :=
  ⟨{ functor :=
      { obj := fun x => ⟨Φ.obj x⟩
        map := fun f => Mod.Hom.mk' (Φ.map f) (leftUnitor_naturality _).symm }
     forgetIso := Iso.refl _ }⟩

/-- (E.3) carries an `Ω`-action on each `Φ(x)`: if there is no map `Ω ⊗ Φ(x) → Φ(x)`, there is
no upgrade.
Catalogue: rt-con-functor-rep-sph-spec-i-spec-loc-spec-mod-fact. -/
theorem moduleUpgrade_isEmpty (Ω : 𝒞) [MonObj Ω] (Φ : 𝒳 ⥤ 𝒞) (x : 𝒳)
    (h : IsEmpty (Ω ⊗ Φ.obj x ⟶ Φ.obj x)) : IsEmpty (ModuleUpgrade Ω Φ) :=
  ⟨fun U => h.false (Ω ◁ (U.forgetIso.app x).inv ≫
    (show Ω ⊗ (U.functor.obj x).X ⟶ (U.functor.obj x).X from
      ModObj.smul (M := Ω) (X := (U.functor.obj x).X)) ≫ (U.forgetIso.app x).hom)⟩

end Upgrade

section BaseChange

universe u₃ v₃

variable {𝒟 : Type u₃} [Category.{v₃} 𝒟] [MonoidalCategory 𝒟] [HasCoequalizers 𝒟]
  {T R S : Mon 𝒟}

/-- On `F ⊗ 𝒪`, `(q^{-,spec})^{IndCoh,*} ⊗ Id` is `(q^{-,spec})^{IndCoh,*}`.
Catalogue: rt-con-functor-indcoh-id. -/
theorem pullbackTensorId_unit (N : Bimod T R) (N' : Bimod T S) (φ : R.X ⟶ S.X) [IsMonHom φ]
    (f : N.X ⟶ N'.X) (hf : N.actRight ≫ f = (f ⊗ₘ φ) ≫ N'.actRight) :
    (ρ_ N.X).inv ≫ N.X ◁ η[S.X] ≫
      (coequalizer.π _ _ : N.X ⊗ S.X ⟶ indCohBaseChange N φ) ≫
        pullbackTensorId N N' φ f hf = f := by
  rw [pullbackTensorId, coequalizer.π_desc, whisker_exchange_assoc, N'.actRight_one,
    ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- `(q^{-,spec})^{IndCoh,*} ⊗ Id` on `F ⊗ E` is `f(F) · E`. -/
theorem pullbackTensorId_π (N : Bimod T R) (N' : Bimod T S) (φ : R.X ⟶ S.X) [IsMonHom φ]
    (f : N.X ⟶ N'.X) (hf : N.actRight ≫ f = (f ⊗ₘ φ) ≫ N'.actRight) :
    (coequalizer.π _ _ : N.X ⊗ S.X ⟶ indCohBaseChange N φ) ≫ pullbackTensorId N N' φ f hf =
      f ▷ S.X ≫ N'.actRight := by
  rw [pullbackTensorId, coequalizer.π_desc]

/-- The source is balanced over `R = QCoh(LS_M̌)`: `(F · r) ⊗ E = F ⊗ (q^*(r) · E)`.
Catalogue: rt-con-functor-indcoh-id. -/
theorem indCohBaseChange_balanced (N : Bimod T R) (φ : R.X ⟶ S.X) [IsMonHom φ] :
    N.actRight ▷ S.X ≫ (coequalizer.π _ _ : N.X ⊗ S.X ⟶ indCohBaseChange N φ) =
      ((α_ N.X R.X S.X).hom ≫ N.X ◁ (φ ▷ S.X ≫ μ[S.X])) ≫ coequalizer.π _ _ :=
  coequalizer.condition _ _

/-- `(q^{-,spec})^{IndCoh,*} ⊗ Id` is `QCoh(LS_{P̌⁻})`-linear: `(F ⊗ E) · E' ↦ f(F) · (E E')`.
Catalogue: rt-con-functor-indcoh-id. -/
theorem pullbackTensorId_actRight [∀ X : 𝒟, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : 𝒟, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (N : Bimod T R)
    (N' : Bimod T S) (φ : R.X ⟶ S.X) [IsMonHom φ] (f : N.X ⟶ N'.X)
    (hf : N.actRight ≫ f = (f ⊗ₘ φ) ≫ N'.actRight) :
    pullbackTensorId N N' φ f hf ▷ S.X ≫ N'.actRight =
      (indCohBaseChangeBimod N φ).actRight ≫ pullbackTensorId N N' φ f hf := by
  have : Epi ((coequalizer.π _ _ : N.X ⊗ S.X ⟶ indCohBaseChange N φ) ▷ S.X) :=
    inferInstanceAs (Epi ((tensorRight S.X).map _))
  refine (cancel_epi ((coequalizer.π _ _ : N.X ⊗ S.X ⟶ indCohBaseChange N φ) ▷ S.X)).1 ?_
  erw [← comp_whiskerRight_assoc, pullbackTensorId_π, Bimod.tensorBimod_actRight,
    ← Category.assoc, Bimod.TensorBimod.π_tensor_id_actRight, Category.assoc, Category.assoc,
    pullbackTensorId_π]
  rw [comp_whiskerRight_assoc, whisker_exchange_assoc, N'.right_assoc,
    associator_inv_naturality_left_assoc, Iso.hom_inv_id_assoc]

end BaseChange

/-- `Bool` acting on itself by `xor`. -/
def xorAct : (Bool ⊗ Bool : Type) ⟶ Bool := TypeCat.ofHom fun p : Bool × Bool => xor p.1 p.2

/-- `Bool` is a monoid object of `Type` under `xor`, with unit `false`. -/
instance xorMonObj : MonObj (Bool : Type) where
  one := TypeCat.ofHom fun _ => false
  mul := xorAct
  one_mul := by ext ⟨_, b⟩; cases b <;> rfl
  mul_one := by ext ⟨b, _⟩; cases b <;> rfl
  mul_assoc := by ext ⟨⟨a, b⟩, c⟩; cases a <;> cases b <;> cases c <;> rfl

/-- The monoid object `(Bool, xor)`. -/
abbrev boolMon : Mon Type := Mon.mk Bool

/-- `Bool` as a right `(Bool, xor)`-module. -/
def xorRight : Bimod (Mon.trivial Type) boolMon where
  X := Bool
  actLeft := (λ_ Bool).hom
  one_actLeft := by ext; rfl
  left_assoc := by ext; rfl
  actRight := xorAct
  actRight_one := by ext ⟨b, _⟩; cases b <;> rfl
  right_assoc := by ext ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl
  middle_assoc := by ext; rfl

/-- `not` is `(Bool, xor)`-linear: `not (a xor r) = (not a) xor r`. -/
theorem not_linear : xorRight.actRight ≫ TypeCat.ofHom not =
    (TypeCat.ofHom not ⊗ₘ 𝟙 boolMon.X) ≫ xorRight.actRight := by
  ext ⟨a, r⟩; cases a <;> cases r <;> rfl

/-- In `Bool ⊗_{(Bool, xor)} Bool`, `(true, false) = (false · true, false)` and
`(false, true) = (false, true · false)` are identified.
Catalogue: rt-con-functor-indcoh-id. -/
theorem indCohBaseChange_xor_identifies :
    (coequalizer.π _ _ : (Bool ⊗ Bool : Type) ⟶ indCohBaseChange xorRight (𝟙 boolMon.X))
        (true, false) =
      (coequalizer.π _ _ : (Bool ⊗ Bool : Type) ⟶ indCohBaseChange xorRight (𝟙 boolMon.X))
        (false, true) :=
  ConcreteCategory.congr_hom (indCohBaseChange_balanced xorRight (𝟙 boolMon.X))
    (((false, true), false) : (Bool × Bool) × Bool)

/-- For `f = not`, `(q^{-,spec})^{IndCoh,*} ⊗ Id` sends `(false, true)` to `not false xor true =
false`.
Catalogue: rt-con-functor-indcoh-id. -/
theorem pullbackTensorId_not :
    pullbackTensorId xorRight xorRight (𝟙 boolMon.X) (TypeCat.ofHom not) not_linear
      ((coequalizer.π _ _ : (Bool ⊗ Bool : Type) ⟶ indCohBaseChange xorRight (𝟙 boolMon.X))
        (false, true)) = false :=
  (ConcreteCategory.congr_hom (pullbackTensorId_π xorRight xorRight (𝟙 boolMon.X)
    (TypeCat.ofHom not) not_linear) ((false, true) : Bool × Bool)).trans rfl

end FactorizableSanity
