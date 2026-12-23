/-
Composites of crossed pairings with a module carrying an exchange on an element.
-/
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeGenerator
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.InducedModule.Left
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.Category.Linear.RestrictLeftLinear
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Cross
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Shift

/-!
# Vertical composites restricted to bimodules

Let a composite of `G` and `C` act on `V`, freely through `C` on an element `v₀` on which the
images of `G` are exchanged with those of their pairings in `C`. For a bimodule `J` from `D` to
`C`, a composite of the identity bimodule of `G` with `J` followed by `V` restricts to `J`.

* `BraidedDualizability.AdjointOne.ElementExchange`: the exchange on the element.
* `BraidedDualizability.AdjointOne.nonempty_restriction_of_exchange`: the restriction.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} {G : CentralAlgebra B A} {KC KD : CentralAlgebra B B}

/-- An exchange on `v₀` of the images of `G` with those of their pairings, respecting the tensor
products and the middle isomorphism. -/
structure ElementExchange (h : CentralAlgebra.MopPairing C G)
    (γ : CentralAlgebraComposition G C KC) {V : Type u} [Category.{v} V]
    [MonoidalLeftAction KC.carrier V] (v₀ : V) where
  /-- The exchange. -/
  iso (g : G.carrier) :
    γ.proj.obj (g, 𝟙_ C.carrier) ⊙ₗ v₀ ≅
      γ.proj.obj (𝟙_ G.carrier, (h.functor.obj g).unmop) ⊙ₗ v₀
  naturality {g g' : G.carrier} (f : g ⟶ g') :
    γ.proj.map (f ×ₘ 𝟙 (𝟙_ C.carrier) : (g, 𝟙_ C.carrier) ⟶ (g', 𝟙_ C.carrier)) ⊵ₗ v₀ ≫
        (iso g').hom =
      (iso g).hom ≫ γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (h.functor.map f).unmop :
        (𝟙_ G.carrier, (h.functor.obj g).unmop) ⟶
          (𝟙_ G.carrier, (h.functor.obj g').unmop)) ⊵ₗ v₀
  unit :
    (iso (𝟙_ G.carrier)).hom =
      γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (ε h.functor).unmop :
        (𝟙_ G.carrier, 𝟙_ C.carrier) ⟶
          (𝟙_ G.carrier, (h.functor.obj (𝟙_ G.carrier)).unmop)) ⊵ₗ v₀
  tensor (g g' : G.carrier) :
    γ.proj.obj (g, 𝟙_ C.carrier) ⊴ₗ (iso g').hom ≫ (αₗ _ _ _).inv ≫
        (factorExchange γ g (h.functor.obj g').unmop).hom ⊵ₗ v₀ ≫ (αₗ _ _ _).hom ≫
          γ.proj.obj (𝟙_ G.carrier, (h.functor.obj g').unmop) ⊴ₗ (iso g).hom ≫
            (αₗ _ _ _).inv ≫
              μ (inclRight G.carrier C.carrier ⋙ γ.proj) (h.functor.obj g').unmop
                  (h.functor.obj g).unmop ⊵ₗ v₀ ≫
                γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (μ h.functor g g').unmop :
                  (𝟙_ G.carrier, (h.functor.obj g').unmop ⊗ (h.functor.obj g).unmop) ⟶
                    (𝟙_ G.carrier, (h.functor.obj (g ⊗ g')).unmop)) ⊵ₗ v₀ =
      (αₗ _ _ _).inv ≫ μ (inclLeft G.carrier C.carrier ⋙ γ.proj) g g' ⊵ₗ v₀ ≫
        (iso (g ⊗ g')).hom
  middle (a : A.carrier) :
    (iso (G.central.right.obj a).1).hom ≫
        γ.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (h.rightIso.hom.app a).unmop :
          (𝟙_ G.carrier, (h.functor.obj (G.central.right.obj a).1).unmop) ⟶
            (𝟙_ G.carrier, (C.central.left.obj a).1)) ⊵ₗ v₀ =
      γ.middle.hom.app a ⊵ₗ v₀

section Pasting

variable {K : Type*} [Category K] [MonoidalCategory K] {Z : Type*} [Category Z]
  [MonoidalLeftAction K Z] {R : Type*} [Category R] [MonoidalLeftAction K R] (F : Z ⥤ R)
  [F.LeftLinear K]

/-- The lineators of two acting objects, one after the other. -/
theorem lineator_lineator (p q : K) (z : Z) :
    p ⊴ₗ μₗ F q z ≫ μₗ F p (q ⊙ₗ z) =
      (αₗ p q (F.obj z)).inv ≫ μₗ F (p ⊗ q) z ≫ F.map (αₗ p q z).hom := by
  rw [μₗ_associativity, Iso.inv_hom_id_assoc]

/-- The pasting of the comparisons of two factors with the exchange between them. -/
theorem exchange_composite {p q : K} (fe : p ⊗ q ⟶ q ⊗ p) {z z' w w' u u' v v' y y' e : Z}
    {oL : q ⊙ₗ z ⟶ z'} {cr : p ⊙ₗ z ⟶ w} {cr' : p ⊙ₗ z' ⟶ w'} {m : q ⊙ₗ w ⟶ u} {oq : u ⟶ w'}
    {s : F.obj w ⟶ F.obj v} {s' : F.obj w' ⟶ F.obj v'} {su : F.obj u ⟶ F.obj u'} {oq' : u' ⟶ v'}
    {m' : u' ⟶ q ⊙ₗ v} {r : v ⟶ y} {r' : v' ⟶ y'} {mid : y' ⟶ e} {oy : q ⊙ₗ y ⟶ e}
    (hE : p ⊴ₗ oL ≫ cr' = (αₗ p q z).inv ≫ fe ⊵ₗ z ≫ (αₗ q p z).hom ≫ q ⊴ₗ cr ≫ m ≫ oq)
    (hs : F.map oq ≫ s' = su ≫ F.map oq') (hr : oq' ≫ r' ≫ mid = m' ≫ q ⊴ₗ r ≫ oy)
    (hl : q ⊴ₗ s ≫ μₗ F q v = μₗ F q w ≫ F.map m ≫ su ≫ F.map m') :
    p ⊴ₗ (μₗ F q z ≫ F.map oL) ≫ (μₗ F p z' ≫ F.map cr' ≫ s' ≫ F.map r') ≫ F.map mid =
      (αₗ p q (F.obj z)).inv ≫ fe ⊵ₗ F.obj z ≫ (αₗ q p (F.obj z)).hom ≫
        q ⊴ₗ (μₗ F p z ≫ F.map cr ≫ s ≫ F.map r) ≫ μₗ F q y ≫ F.map oy := by
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [μₗ_naturality_right_assoc F p oL, reassoc_of% (lineator_lineator F p q z),
    μₗ_naturality_right_assoc F q r, reassoc_of% hl, μₗ_naturality_right_assoc F q cr,
    ← μₗ_associativity_assoc F q p z, ← F.map_comp_assoc (p ⊴ₗ oL), hE]
  simp only [Functor.map_comp, Category.assoc, Iso.map_hom_inv_id_assoc]
  rw [reassoc_of% hs, ← μₗ_naturality_left_assoc]
  simp only [← Functor.map_comp]
  rw [hr]

/-- The pasting of two comparisons of factors into that of their product. -/
theorem product_composite {p p' pp : K} (μ' : p ⊗ p' ≅ pp) {z w₁ v₁ y₁ u u' t t' tt tt₁ tt₂ t₂ t₂'
    ww vv yy w₀ w₂ v₂ e : Z} {cr' : p' ⊙ₗ z ⟶ w₁} {s₁ : F.obj w₁ ⟶ F.obj v₁} {oR' : v₁ ⟶ y₁}
    {crR : p ⊙ₗ y₁ ⟶ w₂} {s₂ : F.obj w₂ ⟶ F.obj v₂} {oR : v₂ ⟶ e} {m : p ⊙ₗ w₁ ⟶ u}
    {su : F.obj u ⟶ F.obj u'} {m' : u' ⟶ p ⊙ₗ v₁} {crq : u ⟶ t} {crq' : u' ⟶ t'}
    {st : F.obj t ⟶ F.obj t'} {ai : t ⟶ tt} {sθ' : F.obj tt ⟶ F.obj tt₁} {a₁ : tt₁ ⟶ t'}
    {ai' : t' ⟶ tt₁} {fe : tt₁ ⟶ tt₂} {a₂ : tt₂ ⟶ t₂} {oRq : t₂ ⟶ w₂} {oRq' : t₂' ⟶ v₂}
    {st₂ : F.obj t₂ ⟶ F.obj t₂'} {sθ : F.obj tt₂ ⟶ F.obj w₀} {a₃ : w₀ ⟶ t₂'}
    {crr : pp ⊙ₗ z ⟶ ww} {s : F.obj ww ⟶ F.obj vv} {o : vv ⟶ yy} {last : yy ⟶ e} {dd : ww ⟶ tt}
    (hl : p ⊴ₗ s₁ ≫ μₗ F p v₁ = μₗ F p w₁ ≫ F.map m ≫ su ≫ F.map m')
    (hE : m' ≫ p ⊴ₗ oR' ≫ crR = crq' ≫ ai' ≫ fe ≫ a₂ ≫ oRq)
    (hu : su ≫ F.map crq' = F.map crq ≫ st) (hs₂ : F.map oRq ≫ s₂ = st₂ ≫ F.map oRq')
    (ht : st = F.map ai ≫ sθ' ≫ F.map a₁) (ha₁ : a₁ ≫ ai' = 𝟙 _)
    (ht₂ : F.map a₂ ≫ st₂ = sθ ≫ F.map a₃)
    (hM : p ⊴ₗ cr' ≫ m ≫ crq ≫ ai = (αₗ p p' z).inv ≫ μ'.hom ⊵ₗ z ≫ crr ≫ dd)
    (hω : s ≫ F.map o ≫ F.map last =
      F.map dd ≫ sθ' ≫ F.map fe ≫ sθ ≫ F.map a₃ ≫ F.map oRq' ≫ F.map oR) :
    (μₗ F pp z ≫ F.map crr ≫ s ≫ F.map o) ≫ F.map last =
      (μ'.inv ⊵ₗ F.obj z ≫ (αₗ p p' (F.obj z)).hom) ≫
        p ⊴ₗ (μₗ F p' z ≫ F.map cr' ≫ s₁ ≫ F.map oR') ≫
          μₗ F p y₁ ≫ F.map crR ≫ s₂ ≫ F.map oR := by
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [μₗ_naturality_right_assoc F p oR', reassoc_of% hl, μₗ_naturality_right_assoc F p cr',
    reassoc_of% (lineator_lineator F p p' z), Iso.hom_inv_id_assoc,
    μₗ_naturality_left_assoc, ← F.map_comp_assoc (p ⊴ₗ oR'), ← F.map_comp_assoc m', hE]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hu, ht, hω]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc a₁, ha₁, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% ht₂.symm, reassoc_of% hs₂]
  simp only [← F.map_comp_assoc]
  rw [hM]
  simp

/-- The pasting of a comparison at the unit. -/
theorem unit_pasting {p : K} (e : p ⟶ 𝟙_ K) (z : Z) {w v y : Z} {cr : p ⊙ₗ z ⟶ w}
    {s : F.obj w ⟶ F.obj v} {f : w ⟶ v} {o : v ⟶ y} {l : y ⟶ z} (hs : s = F.map f)
    (hc : cr ≫ f ≫ o ≫ l = e ⊵ₗ z ≫ (λₗ z).hom) :
    e ⊵ₗ F.obj z ≫ (λₗ (F.obj z)).hom = (μₗ F p z ≫ F.map cr ≫ s ≫ F.map o) ≫ F.map l := by
  subst hs
  rw [Category.assoc, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, ← F.map_comp, hc,
    F.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality]

/-- The pasting of a comparison with the middle isomorphisms. -/
theorem middle_composite {p q : K} (m : p ⟶ q) {z w v v' y y' e : Z} {cr : p ⊙ₗ z ⟶ w}
    {s : F.obj w ⟶ F.obj v} {r : v ⟶ v'} {f : w ⟶ v'} {o : v ⟶ y} {o' : v' ⟶ y'} {t : y ⟶ y'}
    {oL : q ⊙ₗ z ⟶ e} {cent : e ≅ y'} (hs : s ≫ F.map r = F.map f) (ho : r ≫ o' = o ≫ t)
    (hc : m ⊵ₗ z ≫ oL ≫ cent.hom = cr ≫ f ≫ o') :
    m ⊵ₗ F.obj z ≫ μₗ F q z ≫ F.map oL =
      (μₗ F p z ≫ F.map cr ≫ s ≫ F.map o) ≫ F.map (t ≫ cent.inv) := by
  have hc' : m ⊵ₗ z ≫ oL = cr ≫ f ≫ o' ≫ cent.inv := by
    rw [← cancel_mono cent.hom]
    simp [hc]
  rw [μₗ_naturality_left_assoc, ← F.map_comp, hc', F.map_comp, F.map_comp, ← hs]
  simp only [Category.assoc, ← F.map_comp, reassoc_of% ho]

end Pasting

section Setting

variable {h : CentralAlgebra.MopPairing C G} {γD : CentralAlgebraComposition G D KD}
  {γC : CentralAlgebraComposition G C KC} {J : CenteredBimodule D C}
  {Z : CenteredBimodule KD KC} (n : HorizontalComposition γD γC G.identityBimodule J Z)
  {E : Type u} [Category.{v} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V] [MonoidalLeftAction KC.carrier V]
  [MonoidalRightAction E V] [BimoduleCategory k KC.carrier E V]
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalLeftAction KD.carrier R]
  [MonoidalRightAction E R] [BimoduleCategory k KD.carrier E R]
  (b : BimoduleBalancedFunctor k KD.carrier KC.carrier E Z.carrier V R) {v₀ : V}

/-- Pairing with an element is linear over the outer left action. -/
@[instance_reducible]
def flipLeftLinear (v : V) : (b.toFunctor.flip.obj v).LeftLinear KD.carrier :=
  leftLinearOfIso (fun p z ↦ b.leftIso p z v) (fun f z ↦ b.leftIso_naturality_left f z v)
    (fun p _ _ f ↦ b.leftIso_naturality_middle p f v) (fun p q z ↦ b.leftIso_assoc p q z v)
    (fun z ↦ (b.leftIso_unit z v).symm)

/-- Pairing with the unit and with `v`. -/
abbrev pairFunctor (v : V) : J.carrier ⥤ R :=
  n.toFunctor.obj (𝟙_ G.carrier) ⋙ b.toFunctor.flip.obj v

/-- Pairing with the unit and an element commutes with the second algebra. -/
@[instance_reducible]
def pairSndLinear (v : V) :
    letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γD.proj) R
    (pairFunctor n b v).LeftLinear D.carrier :=
  letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γD.proj) R
  letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γD.proj) Z.carrier
  letI := n.objLeftLinear (𝟙_ G.carrier)
  letI := flipLeftLinear b v
  letI := restrictLeftLinear (inclRight G.carrier D.carrier ⋙ γD.proj) (b.toFunctor.flip.obj v)
  TensorCat.leftLinearComp (n.toFunctor.obj (𝟙_ G.carrier)) (b.toFunctor.flip.obj v)

variable (U : ElementExchange h γC v₀)

/-- Moving an image of `G` past the element to the image of its pairing in `C`. -/
abbrev pairShift (g : G.carrier) (z : Z.carrier) :
    (b.toFunctor.flip.obj v₀).obj (z ⊙ᵣ γC.proj.obj (g, 𝟙_ C.carrier)) ≅
      (b.toFunctor.flip.obj v₀).obj
        (z ⊙ᵣ γC.proj.obj (𝟙_ G.carrier, (h.functor.obj g).unmop)) :=
  shift b z (U.iso g)

/-- The comparison of `G` with the pairings in `C`. -/
def fstIso (g : G.carrier) (x : J.carrier) :
    γD.proj.obj (g, 𝟙_ D.carrier) ⊙ₗ (pairFunctor n b v₀).obj x ≅
      (pairFunctor n b v₀).obj (x ⊙ᵣ (h.functor.obj g).unmop) :=
  b.leftIso _ _ v₀ ≪≫ (b.toFunctor.flip.obj v₀).mapIso (cross n g x) ≪≫ pairShift b U g _ ≪≫
    (b.toFunctor.flip.obj v₀).mapIso (objRightIso n (𝟙_ G.carrier) x (h.functor.obj g).unmop)

theorem fstIso_hom (g : G.carrier) (x : J.carrier) :
    letI := flipLeftLinear b v₀
    (fstIso n b U g x).hom =
      μₗ (b.toFunctor.flip.obj v₀) (γD.proj.obj (g, 𝟙_ D.carrier)) _ ≫
        (b.toFunctor.flip.obj v₀).map (cross n g x).hom ≫ (pairShift b U g _).hom ≫
          (b.toFunctor.flip.obj v₀).map
            (objRightIso n (𝟙_ G.carrier) x (h.functor.obj g).unmop).hom :=
  rfl

theorem fstIso_naturality_left {g g' : G.carrier} (f : g ⟶ g') (x : J.carrier) :
    γD.proj.map (f ×ₘ 𝟙 (𝟙_ D.carrier) : (g, 𝟙_ D.carrier) ⟶ (g', 𝟙_ D.carrier)) ⊵ₗ
          (pairFunctor n b v₀).obj x ≫ (fstIso n b U g' x).hom =
      (fstIso n b U g x).hom ≫ (pairFunctor n b v₀).map (x ⊴ᵣ (h.functor.map f).unmop) := by
  let := flipLeftLinear b v₀
  let F := b.toFunctor.flip.obj v₀
  rw [fstIso_hom, fstIso_hom]
  erw [μₗ_naturality_left_assoc F, ← F.map_comp_assoc, cross_naturality_left, F.map_comp_assoc]
  erw [reassoc_of% (shift_square b _ _ _ (U.iso g) _ (U.naturality f))]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact (F.map_comp _ _).symm.trans ((congrArg F.map
    (objRightIso_naturality_right n (𝟙_ G.carrier) x (h.functor.map f).unmop)).trans
      (F.map_comp _ _))

theorem fstIso_naturality_right (g : G.carrier) {x x' : J.carrier} (f : x ⟶ x') :
    γD.proj.obj (g, 𝟙_ D.carrier) ⊴ₗ (pairFunctor n b v₀).map f ≫ (fstIso n b U g x').hom =
      (fstIso n b U g x).hom ≫
        (pairFunctor n b v₀).map (f ⊵ᵣ (h.functor.obj g).unmop) := by
  let := flipLeftLinear b v₀
  let F := b.toFunctor.flip.obj v₀
  rw [fstIso_hom, fstIso_hom]
  erw [μₗ_naturality_right_assoc F, ← F.map_comp_assoc, cross_naturality_right, F.map_comp_assoc]
  erw [reassoc_of% (shift_naturality b ((n.toFunctor.obj (𝟙_ G.carrier)).map f) (U.iso g))]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  exact (F.map_comp _ _).symm.trans ((congrArg F.map
    (objRightIso_naturality_left n (𝟙_ G.carrier) f (h.functor.obj g).unmop)).trans
      (F.map_comp _ _))

private theorem cancel_translate {W : Type*} [Category W] {p p' q q' q₁ r : W} {dL : p ⟶ p'}
    {mL : p' ⟶ p} {i : p' ≅ r} {u : p ⟶ q} {a : r ⟶ q'} {mR : q' ⟶ q₁} {mu : q₁ ⟶ q}
    {du : q ⟶ q₁} {dR : q₁ ⟶ q'} (h : a ≫ mR ≫ mu = i.inv ≫ mL ≫ u) (hL : dL ≫ mL = 𝟙 p)
    (hu : mu ≫ du = 𝟙 q₁) (hR : mR ≫ dR = 𝟙 q') : u ≫ du ≫ dR = dL ≫ i.hom ≫ a :=
  calc u ≫ du ≫ dR = dL ≫ i.hom ≫ (i.inv ≫ mL ≫ u) ≫ du ≫ dR := by
        simp [reassoc_of% hL]
    _ = dL ≫ i.hom ≫ a := by
        rw [← h]
        simp [reassoc_of% hu, hR]

private theorem assoc₇ {W : Type*} [Category W] {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : W} (f₁ : a₀ ⟶ a₁)
    (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) (f₅ : a₄ ⟶ a₅) (f₆ : a₅ ⟶ a₆)
    (f₇ : a₆ ⟶ a₇) (f₈ : a₇ ⟶ a₈) :
    (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆) ≫ f₇ ≫ f₈ =
      f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ f₈ := by
  simp

omit [Preadditive V] [Linear k V] in
include U in
/-- The exchange of a product, read on the translated exchanges of the factors. -/
theorem ElementExchange.tensor_translate (g g' : G.carrier) :
    (U.iso (g ⊗ g')).hom ≫
        γC.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (δ h.functor g g').unmop :
          (𝟙_ G.carrier, (h.functor.obj (g ⊗ g')).unmop) ⟶
            (𝟙_ G.carrier, (h.functor.obj g').unmop ⊗ (h.functor.obj g).unmop)) ⊵ₗ v₀ ≫
          δ (inclRight G.carrier C.carrier ⋙ γC.proj) (h.functor.obj g').unmop
            (h.functor.obj g).unmop ⊵ₗ v₀ =
      δ (inclLeft G.carrier C.carrier ⋙ γC.proj) g g' ⊵ₗ v₀ ≫ (αₗ _ _ _).hom ≫
        γC.proj.obj (g, 𝟙_ C.carrier) ⊴ₗ (U.iso g').hom ≫ (αₗ _ _ _).inv ≫
          (factorExchange γC g (h.functor.obj g').unmop).hom ⊵ₗ v₀ ≫ (αₗ _ _ _).hom ≫
            γC.proj.obj (𝟙_ G.carrier, (h.functor.obj g').unmop) ⊴ₗ (U.iso g).hom ≫
              (αₗ _ _ _).inv := by
  have cancel : ∀ {a a' : KC.carrier} (f : a ⟶ a') (f' : a' ⟶ a), f ≫ f' = 𝟙 a →
      f ⊵ₗ v₀ ≫ f' ⊵ₗ v₀ = 𝟙 _ := fun f f' hf ↦ by
    rw [← MonoidalLeftAction.comp_actionHomLeft, hf, MonoidalLeftAction.id_actionHomLeft]
  refine cancel_translate ((assoc₇ _ _ _ _ _ _ _ _).trans (U.tensor g g'))
    (cancel _ _ (Functor.Monoidal.δ_μ _ _ _)) (cancel _ _ ?_)
    (cancel _ _ (Functor.Monoidal.μ_δ _ _ _))
  rw [← γC.proj.map_comp]
  exact (congrArg γC.proj.map (Prod.ext (Category.id_comp _)
    (congrArg (fun t ↦ t.unmop) (Functor.Monoidal.μ_δ h.functor g g')))).trans
      (γC.proj.map_id _)

private theorem cancel_product {W : Type*} [Category W] {o a₀ a₁ a₂ a₃ o' w : W} {p : o ⟶ a₀}
    {m : a₀ ⟶ a₁} {c : a₁ ⟶ a₂} {ai : a₂ ⟶ a₃} {μ' : a₃ ⟶ w} {δ' : w ⟶ a₃} {i : o ⟶ o'}
    {o'' : W} {q : o'' ⟶ w} {r' : o' ⟶ o''}
    (h : p ≫ m ≫ c ≫ ai ≫ μ' = i ≫ r' ≫ q) (hc : μ' ≫ δ' = 𝟙 a₃) :
    p ≫ m ≫ c ≫ ai = i ≫ r' ≫ q ≫ δ' := by
  rw [← reassoc_of% h, hc, Category.comp_id]

private theorem shift_product_pasting {W : Type*} [Category W] {w₀ w₁ w₂ w₃ w₄ w₅ w₆ e : W}
    {s : w₀ ⟶ w₁} {o : w₁ ⟶ w₂} {last : w₂ ⟶ e} {du : w₁ ⟶ w₃} {dR : w₃ ⟶ w₄} {a₃ : w₄ ⟶ w₅}
    {oq : w₅ ⟶ w₆} {oR : w₆ ⟶ e} {t₁ t₂ t₃ : W} {dd : w₀ ⟶ t₁} {sθ' : t₁ ⟶ t₂} {fe : t₂ ⟶ t₃}
    {sθ : t₃ ⟶ w₄}
    (h₁ : o ≫ last = du ≫ dR ≫ a₃ ≫ oq ≫ oR) (h₂ : s ≫ du ≫ dR = dd ≫ sθ' ≫ fe ≫ sθ) :
    s ≫ o ≫ last = dd ≫ sθ' ≫ fe ≫ sθ ≫ a₃ ≫ oq ≫ oR := by
  rw [h₁, reassoc_of% h₂]

private theorem conjugate₃ {W W' : Type*} [Category W] [Category W'] (T : W ⥤ W')
    {a₀ a₁ a₂ a₃ : W} {b₀ b₁ b₂ b₃ : W'} (e₀ : b₀ ≅ T.obj a₀) (e₁ : b₁ ≅ T.obj a₁)
    (e₂ : b₂ ≅ T.obj a₂) (e₃ : b₃ ≅ T.obj a₃) (f₁ : a₀ ⟶ a₁) (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) :
    (e₀.hom ≫ T.map f₁ ≫ e₁.inv) ≫ (e₁.hom ≫ T.map f₂ ≫ e₂.inv) ≫
        (e₂.hom ≫ T.map f₃ ≫ e₃.inv) =
      e₀.hom ≫ T.map (f₁ ≫ f₂ ≫ f₃) ≫ e₃.inv := by
  simp

private theorem conjugate₄ {W W' : Type*} [Category W] [Category W'] (T : W ⥤ W')
    {a₀ a₁ a₂ a₃ a₄ : W} {b₀ b₁ b₂ b₃ b₄ : W'} (e₀ : b₀ ≅ T.obj a₀) (e₁ : b₁ ≅ T.obj a₁)
    (e₂ : b₂ ≅ T.obj a₂) (e₃ : b₃ ≅ T.obj a₃) (e₄ : b₄ ≅ T.obj a₄) (f₁ : a₀ ⟶ a₁)
    (f₂ : a₁ ⟶ a₂) (f₃ : a₂ ⟶ a₃) (f₄ : a₃ ⟶ a₄) :
    (e₀.hom ≫ T.map f₁ ≫ e₁.inv) ≫ (e₁.hom ≫ T.map f₂ ≫ e₂.inv) ≫
        (e₂.hom ≫ T.map f₃ ≫ e₃.inv) ≫ (e₃.hom ≫ T.map f₄ ≫ e₄.inv) =
      e₀.hom ≫ T.map (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ e₄.inv := by
  simp

/-- The shift of a product is the shifts of the factors, around the exchange of the factors. -/
theorem pairShift_tensor (g g' : G.carrier) (z : Z.carrier)
    (θ' : (γC.proj.obj (g, 𝟙_ C.carrier) ⊗ γC.proj.obj (g', 𝟙_ C.carrier)) ⊙ₗ v₀ ≅
      (γC.proj.obj (g, 𝟙_ C.carrier) ⊗
        γC.proj.obj (𝟙_ G.carrier, (h.functor.obj g').unmop)) ⊙ₗ v₀)
    (θ : (γC.proj.obj (𝟙_ G.carrier, (h.functor.obj g').unmop) ⊗
          γC.proj.obj (g, 𝟙_ C.carrier)) ⊙ₗ v₀ ≅
      (γC.proj.obj (𝟙_ G.carrier, (h.functor.obj g').unmop) ⊗
        γC.proj.obj (𝟙_ G.carrier, (h.functor.obj g).unmop)) ⊙ₗ v₀)
    (hθ' : θ'.hom = (αₗ _ _ v₀).hom ≫
      γC.proj.obj (g, 𝟙_ C.carrier) ⊴ₗ (U.iso g').hom ≫ (αₗ _ _ v₀).inv)
    (hθ : θ.hom = (αₗ _ _ v₀).hom ≫
      γC.proj.obj (𝟙_ G.carrier, (h.functor.obj g').unmop) ⊴ₗ (U.iso g).hom ≫
        (αₗ _ _ v₀).inv) :
    (pairShift b U (g ⊗ g') z).hom ≫
        (b.toFunctor.map (z ⊴ᵣ γC.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (δ h.functor g g').unmop :
          (𝟙_ G.carrier, (h.functor.obj (g ⊗ g')).unmop) ⟶
            (𝟙_ G.carrier, (h.functor.obj g').unmop ⊗ (h.functor.obj g).unmop)))).app v₀ ≫
          (b.toFunctor.map (z ⊴ᵣ δ (inclRight G.carrier C.carrier ⋙ γC.proj)
            (h.functor.obj g').unmop (h.functor.obj g).unmop)).app v₀ =
      (b.toFunctor.map (z ⊴ᵣ δ (inclLeft G.carrier C.carrier ⋙ γC.proj) g g')).app v₀ ≫
        (shift b z θ').hom ≫
          (b.toFunctor.map (z ⊴ᵣ (factorExchange γC g (h.functor.obj g').unmop).hom)).app v₀ ≫
            (shift b z θ).hom := by
  refine (congrArg₂ (· ≫ ·) (shift_hom b z (U.iso (g ⊗ g')))
    (congrArg₂ (· ≫ ·) (map_eq_balance b z _) (map_eq_balance b z _))).trans (Eq.trans ?_
      (congrArg₂ (· ≫ ·) (map_eq_balance b z _) (congrArg₂ (· ≫ ·) (shift_hom b z θ')
        (congrArg₂ (· ≫ ·) (map_eq_balance b z _) (shift_hom b z θ)))).symm)
  refine (conjugate₃ (b.toFunctor.obj z) _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (conjugate₄ (b.toFunctor.obj z) _ _ _ _ _ _ _ _ _).symm)
  refine congrArg (fun t ↦ _ ≫ (b.toFunctor.obj z).map t ≫ _) ((U.tensor_translate g g').trans ?_)
  rw [hθ', hθ]
  simp only [Category.assoc]
  rfl

theorem fstIso_assoc (g g' : G.carrier) (x : J.carrier) :
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γD.proj) R
    (fstIso n b U (g ⊗ g') x).hom ≫ (pairFunctor n b v₀).map (αₗ g g' x).hom =
      (αₗ g g' ((pairFunctor n b v₀).obj x)).hom ≫
        γD.proj.obj (g, 𝟙_ D.carrier) ⊴ₗ (fstIso n b U g' x).hom ≫
          (fstIso n b U g (x ⊙ᵣ (h.functor.obj g').unmop)).hom := by
  let := flipLeftLinear b v₀
  let F := b.toFunctor.flip.obj v₀
  let T := n.toFunctor.obj (𝟙_ G.carrier)
  let z := T.obj x
  let c := (h.functor.obj g).unmop
  let c' := (h.functor.obj g').unmop
  let eG := γC.proj.obj (g, 𝟙_ C.carrier)
  let eC' := γC.proj.obj (𝟙_ G.carrier, c')
  let θ' := αₗ eG _ v₀ ≪≫
    ((MonoidalLeftAction.curriedAction KC.carrier V).obj eG).mapIso (U.iso g') ≪≫
      (αₗ eG _ v₀).symm
  let θ := αₗ eC' _ v₀ ≪≫
    ((MonoidalLeftAction.curriedAction KC.carrier V).obj eC').mapIso (U.iso g) ≪≫
      (αₗ eC' _ v₀).symm
  refine product_composite F (Functor.Monoidal.μIso (inclLeft G.carrier D.carrier ⋙ γD.proj) g g')
    (sθ' := (shift b z θ').hom) (sθ := (shift b z θ).hom)
    (a₃ := (αᵣ z eC' (γC.proj.obj (𝟙_ G.carrier, c))).hom)
    (dd := z ⊴ᵣ δ (inclLeft G.carrier C.carrier ⋙ γC.proj) g g')
    (shift_leftAct b _ z (U.iso g'))
    ((Iso.eq_inv_comp _).1 (cross_objRightIso n g x c'))
    (shift_naturality b (cross n g x).hom (U.iso g')).symm
    (shift_naturality b (objRightIso n (𝟙_ G.carrier) x c').hom (U.iso g))
    (shift_translate b z eG (U.iso g') θ' rfl) (Iso.hom_inv_id _) ?_ ?_ ?_
  · exact (congrArg (_ ≫ ·) (shift_translate b z eC' (U.iso g) θ rfl)).trans
      ((F.mapIso (αᵣ z eC' _)).hom_inv_id_assoc _)
  · have hc : z ⊴ᵣ μ (inclLeft G.carrier C.carrier ⋙ γC.proj) g g' ≫
        z ⊴ᵣ δ (inclLeft G.carrier C.carrier ⋙ γC.proj) g g' = 𝟙 _ := by
      rw [← MonoidalRightAction.actionHomRight_comp, Functor.Monoidal.μ_δ,
        MonoidalRightAction.actionHomRight_id]
    exact cancel_product (cross_tensor n g g' x) hc
  · refine shift_product_pasting ?_ (pairShift_tensor b U g g' z θ' θ rfl rfl)
    refine (F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map ?_)
      ((F.map_comp _ _).trans (congrArg (_ ≫ ·) ((F.map_comp _ _).trans (congrArg (_ ≫ ·)
        ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _))))))))
    refine (congrArg (_ ≫ ·) (T.map_comp _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (objRightIso_naturality_right n (𝟙_ G.carrier) x
        (δ h.functor g g').unmop).symm).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) ((objRightIso_assoc n (𝟙_ G.carrier) x c' c).trans
            (Category.assoc _ _ _))))))

theorem inclLeft_η_eq_inclRight_η :
    η (inclLeft G.carrier C.carrier ⋙ γC.proj) = η (inclRight G.carrier C.carrier ⋙ γC.proj) := by
  rw [comp_η, comp_η]
  exact congrArg (γC.proj.map · ≫ _) (Prod.ext (by simp; rfl) (by simp; rfl))

/-- The comparison at the unit, read on the crossing. -/
theorem cross_objRightIso_unit (x : J.carrier) :
    (cross n (𝟙_ G.carrier) x).hom ≫
        (n.toFunctor.obj (𝟙_ G.carrier)).obj x ⊴ᵣ
            γC.proj.map (𝟙 (𝟙_ G.carrier) ×ₘ (ε h.functor).unmop :
              (𝟙_ G.carrier, 𝟙_ C.carrier) ⟶
                (𝟙_ G.carrier, (h.functor.obj (𝟙_ G.carrier)).unmop)) ≫
          (objRightIso n (𝟙_ G.carrier) x (h.functor.obj (𝟙_ G.carrier)).unmop).hom ≫
            (n.toFunctor.obj (𝟙_ G.carrier)).map (x ⊴ᵣ (η h.functor).unmop ≫ (ρᵣ x).hom) =
      η (inclLeft G.carrier D.carrier ⋙ γD.proj) ⊵ₗ
        (n.toFunctor.obj (𝟙_ G.carrier)).obj x ≫ (λₗ _).hom := by
  let T := n.toFunctor.obj (𝟙_ G.carrier)
  let P : T.obj x ⊙ᵣ 𝟙_ KC.carrier ⟶ T.obj x := (ρᵣ _).hom
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (cross_unit n x)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (objRightIso_naturality_right n (𝟙_ G.carrier) x (ε h.functor).unmop))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans
        ((objRightIso_unit n (𝟙_ G.carrier) x).trans
          (congrArg (fun t ↦ T.obj x ⊴ᵣ t ≫ P) inclLeft_η_eq_inclRight_η.symm))))
  refine (T.map_comp _ _).symm.trans (congrArg T.map ?_)
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, ← unmop_comp, Functor.Monoidal.ε_η]
  simp

theorem fstIso_unit (x : J.carrier) :
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γD.proj) R
    (MonoidalLeftAction.actionUnitIso (C := G.carrier) ((pairFunctor n b v₀).obj x)).hom =
      (fstIso n b U (𝟙_ G.carrier) x).hom ≫
        (pairFunctor n b v₀).map (MonoidalLeftAction.actionUnitIso (C := G.carrier) x).hom := by
  let := flipLeftLinear b v₀
  let F := b.toFunctor.flip.obj v₀
  let z := (n.toFunctor.obj (𝟙_ G.carrier)).obj x
  exact unit_pasting F (η (inclLeft G.carrier D.carrier ⋙ γD.proj)) z
    (shift_eq_map b z (U.iso (𝟙_ G.carrier)) _ U.unit) (cross_objRightIso_unit n x)

/-- Pairing with the unit and the element commutes with `G` through the pairing. -/
@[instance_reducible]
def pairFstLinear :
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γD.proj) R
    (pairFunctor n b v₀).LeftLinear G.carrier :=
  letI := restrictLeftAction h.functor J.carrier
  letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γD.proj) R
  leftLinearOfIso (fstIso n b U) (fun f x ↦ fstIso_naturality_left n b U f x)
    (fun g _ _ f ↦ fstIso_naturality_right n b U g f) (fstIso_assoc n b U) (fstIso_unit n b U)

theorem pair_exchange (g : G.carrier) (d : D.carrier) (x : J.carrier) :
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γD.proj) R
    letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γD.proj) R
    letI := pairFstLinear n b U
    letI := pairSndLinear n b v₀
    MonoidalLeftAction.actionHomRight (C := KD.carrier) (γD.proj.obj (g, 𝟙_ D.carrier))
          (μₗ (pairFunctor n b v₀) d x) ≫
        μₗ (pairFunctor n b v₀) g (d ⊙ₗ x) ≫
          (pairFunctor n b v₀).map
            (BimoduleCategory.middle k d x (h.functor.obj g).unmop).hom =
      (MonoidalLeftAction.actionAssocIso (C := KD.carrier) _ _
            ((pairFunctor n b v₀).obj x)).inv ≫
        MonoidalLeftAction.actionHomLeft (C := KD.carrier) (factorExchange γD g d).hom
            ((pairFunctor n b v₀).obj x) ≫
          (MonoidalLeftAction.actionAssocIso (C := KD.carrier) _ _
              ((pairFunctor n b v₀).obj x)).hom ≫
            MonoidalLeftAction.actionHomRight (C := KD.carrier)
                (γD.proj.obj (𝟙_ G.carrier, d)) (μₗ (pairFunctor n b v₀) g x) ≫
              μₗ (pairFunctor n b v₀) d (x ⊙ᵣ (h.functor.obj g).unmop) := by
  let := flipLeftLinear b v₀
  exact exchange_composite (b.toFunctor.flip.obj v₀) (factorExchange γD g d).hom
    (cross_objLeftIso n g d x)
    (shift_naturality b (objLeftIso n d (𝟙_ G.carrier) x).hom (U.iso g))
    (objLeftIso_objRightIso n d (𝟙_ G.carrier) x (h.functor.obj g).unmop)
    (shift_leftAct b (γD.proj.obj (𝟙_ G.carrier, d)) _ (U.iso g))

theorem pair_middle (a : A.carrier) (x : J.carrier) :
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γD.proj) R
    letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γD.proj) R
    letI := pairFstLinear n b U
    letI := pairSndLinear n b v₀
    MonoidalLeftAction.actionHomLeft (C := KD.carrier) (γD.middle.hom.app a)
          ((pairFunctor n b v₀).obj x) ≫
        μₗ (pairFunctor n b v₀) (D.leftFunctor.obj a) x =
      μₗ (pairFunctor n b v₀) (G.rightFunctor.obj a) x ≫
        (pairFunctor n b v₀).map
          (x ⊴ᵣ (h.rightIso.hom.app a).unmop ≫ (J.centeredLeft.iso a x).inv) := by
  let := flipLeftLinear b v₀
  let T := n.toFunctor.obj (𝟙_ G.carrier)
  refine (middle_composite (b.toFunctor.flip.obj v₀) (γD.middle.hom.app a)
    (cent := T.mapIso (J.centeredLeft.iso a x))
    (shift_comp_eq_map b _ (U.iso _) _ _ (U.middle a))
    (objRightIso_naturality_right n (𝟙_ G.carrier) x (h.rightIso.hom.app a).unmop)
    (cross_middle n a x)).trans ?_
  exact congrArg (_ ≫ (b.toFunctor.flip.obj v₀).map ·) (T.map_comp _ _).symm

section Equivalence

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  MonoidalRightAction.monoidalOppositeRightAction

variable (hb : IsCocontinuousBilinear k b.toFunctor)
  (hV : ∀ v : V, IsCocontinuousLinear k
    (MonoidalLeftAction.actionRight KC.carrier v : KC.carrier ⥤ V))
  (hV' : ∀ q : KC.carrier, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft V q))

include n hb in
theorem isCocontinuousLinear_pairFunctor (v : V) :
    IsCocontinuousLinear k (pairFunctor n b v) :=
  (n.universal.isCocontinuousBilinear.cocontinuousLinear_left (𝟙_ G.carrier)).comp
    (hb.cocontinuousLinear_right v)

include hV hV' in
/-- If `C` acts freely on an element of `V`, pairing with the unit and the element is an
equivalence onto a composite. -/
theorem isEquivalence_pairFunctor [IsLocallyPresentable.{v} V]
    (hB : b.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hfree : ((inclRight G.carrier C.carrier ⋙ γC.proj) ⋙
      (MonoidalLeftAction.curriedAction KC.carrier V).flip.obj v₀).IsEquivalence) :
    (pairFunctor n b v₀).IsEquivalence := by
  let g := inclRight G.carrier C.carrier ⋙ γC.proj
  let := restrictLeftAction g V
  have := J.toPresentableLinearCategory.isLocallyPresentable
  have := hB.isLocallyPresentable
  have h := ((BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlong_iff (g := g)
    (j := n.toFunctor.obj (𝟙_ G.carrier))
    (hj' := n.universal.isCocontinuousBilinear.cocontinuousLinear_left (𝟙_ G.carrier))
    (isBalancedDeligneKellyProduct_inducedTarget n)
    (fun q ↦ Z.toTensorCatBimodule.isCocontinuousLinear_right q) hV hV'
    ⟨b.toBalancedFunctor, hB.isCocontinuousBilinear⟩).2 hB).unflip
  have := (MonoidalOpposite.unmopEquiv C.carrier).isEquivalence_functor
  have hfree' : ((MonoidalRightAction.curriedAction C.carrierᴹᵒᵖ V).flip.obj v₀).IsEquivalence :=
    inferInstanceAs ((MonoidalOpposite.unmopEquiv C.carrier).functor ⋙ (g ⋙
      (MonoidalLeftAction.curriedAction KC.carrier V).flip.obj v₀)).IsEquivalence
  exact h.isEquivalence_obj v₀ (fun a ↦ hV' (g.obj a.unmop))
    (fun m ↦ BalancedFunctor.isCocontinuousLinear_unmopFunctor.comp
      (γC.isCocontinuousLinear_inclRight.comp (hV m)))
    (fun a ↦ J.toTensorCatBimodule.isCocontinuousLinear_right a.unmop)
    fun x ↦ BalancedFunctor.isCocontinuousLinear_unmopFunctor.comp
      (J.toTensorCatBimodule.isCocontinuousLinear_right' x)

include n U hV hV' in
/-- A composite of the identity bimodule of `G` with `J`, followed by `V`, restricts to `J`. -/
theorem nonempty_restriction_of_exchange [IsLocallyPresentable.{v} V]
    (hB : b.toBalancedFunctor.IsBalancedDeligneKellyProduct)
    (hfree : ((inclRight G.carrier C.carrier ⋙ γC.proj) ⋙
      (MonoidalLeftAction.curriedAction KC.carrier V).flip.obj v₀).IsEquivalence) :
    Nonempty (Restriction h γD J R) :=
  ⟨{  functor := pairFunctor n b v₀
      isEquivalence := isEquivalence_pairFunctor n b hV hV' hB hfree
      cocontinuous := isCocontinuousLinear_pairFunctor n b hB.isCocontinuousBilinear v₀
      fstLinear := pairFstLinear n b U
      sndLinear := pairSndLinear n b v₀
      exchange := pair_exchange n b U
      middle := pair_middle n b U }⟩

end Equivalence

end Setting

end BraidedDualizability.AdjointOne

end
