/-
A generator identified on two factors makes a balanced pairing linear.
-/
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.PairBimodule

/-!
# Pairings balanced over one factor of pairs

Let pairs in `C × G` act on `U` and pairs in `C × D` on `Z` from the right, and let `T` pair `U`
with a bimodule `J` from `G` to `D`, balanced over `G`, the pairs in `C × D` acting componentwise.
If on an object `e` of `U` each `g` acts as its image in `C` does, compatibly with tensor products,
then fixing `e` is linear over `G`, acting on `Z` through the pairing, and over `D`, and carries
the commutation of the actions to the exchange of the factors.

* `BraidedDualizability.AdjointOne.PairedBalancing`: the pairing and its comparisons.
* `BraidedDualizability.AdjointOne.PairedBalancing.exists_fstLinear`, `exists_sndLinear`: the
  linearities.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] {G : Type*} [Category G] [MonoidalCategory G]
  {U : Type*} [Category U] [MonoidalRightAction (C × G) U]
  {J : Type*} [Category J] [MonoidalLeftAction G J] [MonoidalRightAction D J]
  {Z : Type*} [Category Z] [MonoidalRightAction (C × D) Z]

variable (C) in
/-- A pairing of a module over pairs in `C × G` with a bimodule from `G` to `D`, balanced over
`G`, on which pairs in `C × D` act componentwise. -/
structure PairedBalancing (T : U ⥤ J ⥤ Z)
    (middle : ∀ (g : G) (x : J) (d : D), (g ⊙ₗ x) ⊙ᵣ d ≅ g ⊙ₗ (x ⊙ᵣ d)) where
  /-- Pairs act componentwise. -/
  act (m : U) (x : J) (w : C × D) :
    (T.obj m).obj x ⊙ᵣ w ≅ (T.obj (m ⊙ᵣ ((w.1, 𝟙_ G) : C × G))).obj (x ⊙ᵣ w.2)
  /-- It is balanced over `G`. -/
  bal (m : U) (g : G) (x : J) :
    (T.obj (m ⊙ᵣ ((𝟙_ C, g) : C × G))).obj x ≅ (T.obj m).obj (g ⊙ₗ x)
  act_natural (m : U) (x : J) {w w' : C × D} (q : w ⟶ w') :
    (T.obj m).obj x ⊴ᵣ q ≫ (act m x w').hom =
      (act m x w).hom ≫ (T.map (m ⊴ᵣ ((q.1 ×ₘ 𝟙 (𝟙_ G)) :
        (w.1, 𝟙_ G) ⟶ (w'.1, 𝟙_ G)))).app _ ≫ (T.obj _).map (x ⊴ᵣ q.2)
  act_natural_fst {m m' : U} (f : m ⟶ m') (x : J) (w : C × D) :
    (T.map f).app x ⊵ᵣ w ≫ (act m' x w).hom =
      (act m x w).hom ≫ (T.map (f ⊵ᵣ ((w.1, 𝟙_ G) : C × G))).app _
  act_natural_snd (m : U) {x x' : J} (f : x ⟶ x') (w : C × D) :
    (T.obj m).map f ⊵ᵣ w ≫ (act m x' w).hom = (act m x w).hom ≫ (T.obj _).map (f ⊵ᵣ w.2)
  act_tensor (m : U) (x : J) (w w' : C × D) :
    (act m x (w ⊗ w')).hom ≫
        (T.map (m ⊴ᵣ ((𝟙 _ ×ₘ (λ_ (𝟙_ G)).inv) :
              ((w.1 ⊗ w'.1, 𝟙_ G) : C × G) ⟶ (w.1, 𝟙_ G) ⊗ (w'.1, 𝟙_ G)) ≫
            (αᵣ m _ _).hom)).app _ ≫ (T.obj _).map (αᵣ x w.2 w'.2).hom =
      (αᵣ _ w w').hom ≫ (act m x w).hom ⊵ᵣ w' ≫ (act _ _ w').hom
  act_unit (m : U) (x : J) :
    (act m x (𝟙_ (C × D))).hom ≫ (T.map (ρᵣ m).hom).app _ ≫ (T.obj m).map (ρᵣ x).hom =
      (ρᵣ ((T.obj m).obj x)).hom
  bal_natural (m : U) {g g' : G} (f : g ⟶ g') (x : J) :
    (T.map (m ⊴ᵣ ((𝟙 (𝟙_ C) ×ₘ f) : ((𝟙_ C, g) : C × G) ⟶ (𝟙_ C, g')))).app x ≫
        (bal m g' x).hom =
      (bal m g x).hom ≫ (T.obj m).map (f ⊵ₗ x)
  bal_natural_fst {m m' : U} (f : m ⟶ m') (g : G) (x : J) :
    (T.map (f ⊵ᵣ ((𝟙_ C, g) : C × G))).app x ≫ (bal m' g x).hom =
      (bal m g x).hom ≫ (T.map f).app _
  bal_natural_snd (m : U) (g : G) {x x' : J} (f : x ⟶ x') :
    (T.obj _).map f ≫ (bal m g x').hom = (bal m g x).hom ≫ (T.obj m).map (g ⊴ₗ f)
  bal_tensor (m : U) (g g' : G) (x : J) :
    (T.map (m ⊴ᵣ (((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (g ⊗ g')) :
          ((𝟙_ C, g ⊗ g') : C × G) ⟶ (𝟙_ C, g) ⊗ (𝟙_ C, g')) ≫ (αᵣ m _ _).hom)).app x ≫
        (bal _ g' x).hom ≫ (bal m g (g' ⊙ₗ x)).hom =
      (bal m (g ⊗ g') x).hom ≫ (T.obj m).map (αₗ g g' x).hom
  bal_unit (m : U) (x : J) :
    (T.map (ρᵣ m).hom).app x = (bal m (𝟙_ G) x).hom ≫ (T.obj m).map (λₗ x).hom
  /-- The componentwise action commutes with the balancing by exchanging the pairs. -/
  act_bal (m : U) (g : G) (x : J) (w : C × D) :
    (bal m g x).hom ⊵ᵣ w ≫ (act m (g ⊙ₗ x) w).hom ≫ (T.obj _).map (middle g x w.2).hom =
      (act _ x w).hom ≫ (T.map (actExchange m (pairSwap w.1 g)).hom).app _ ≫
        (bal _ g (x ⊙ᵣ w.2)).hom

namespace PairedBalancing

variable {T : U ⥤ J ⥤ Z}
  {middle : ∀ (g : G) (x : J) (d : D), (g ⊙ₗ x) ⊙ᵣ d ≅ g ⊙ₗ (x ⊙ᵣ d)}
  (P : PairedBalancing C T middle) {u : G ⥤ Cᴹᵒᵖ} [u.Monoidal] (e : U)
  (ω : ∀ g : G, e ⊙ᵣ (((u.obj g).unmop, 𝟙_ G) : C × G) ≅ e ⊙ᵣ ((𝟙_ C, g) : C × G))

/-- Fixing the generator commutes with `G`. -/
def fstIso (g : G) (x : J) :
    (T.obj e).obj x ⊙ᵣ (((u.obj g).unmop, 𝟙_ D) : C × D) ≅ (T.obj e).obj (g ⊙ₗ x) :=
  P.act e x _ ≪≫ (T.obj _).mapIso (ρᵣ x) ≪≫ (T.mapIso (ω g)).app x ≪≫ P.bal e g x

/-- Fixing the generator commutes with `D`. -/
def sndIso (x : J) (d : D) :
    (T.obj e).obj x ⊙ᵣ ((𝟙_ C, d) : C × D) ≅ (T.obj e).obj (x ⊙ᵣ d) :=
  P.act e x _ ≪≫ (T.mapIso (ρᵣ e)).app _

omit [u.Monoidal] in
/-- The comparison of actions of `G`, unfolded. -/
theorem fstIso_hom (g : G) (x : J) :
    (P.fstIso e ω g x).hom = (P.act e x _).hom ≫ (T.obj _).map (ρᵣ x).hom ≫
      (T.map (ω g).hom).app x ≫ (P.bal e g x).hom :=
  rfl

/-- The comparison of actions of `D`, unfolded. -/
theorem sndIso_hom (x : J) (d : D) :
    (P.sndIso e x d).hom = (P.act e x _).hom ≫ (T.map (ρᵣ e).hom).app _ :=
  rfl

/-- Acting by two units is acting by their product. -/
theorem unit_unit {W : Type*} [Category W] [MonoidalCategory W] {M : Type*} [Category M]
    [MonoidalRightAction W M] (m : M) :
    m ⊴ᵣ (λ_ (𝟙_ W)).inv ≫ (αᵣ m (𝟙_ W) (𝟙_ W)).hom ≫ (ρᵣ m).hom ⊵ᵣ 𝟙_ W ≫ (ρᵣ m).hom =
      (ρᵣ m).hom := by
  rw [← cancel_epi (m ⊴ᵣ (λ_ (𝟙_ W)).hom), MonoidalRightAction.actionHomRight_hom_inv_assoc,
    MonoidalRightAction.actionHom_leftUnitor]
  simp

/-- Acting by the unit in the second place. -/
theorem act_unit_snd {W : Type*} [Category W] [MonoidalCategory W] {M : Type*} [Category M]
    [MonoidalRightAction W M] (m : M) (Q : W) :
    m ⊴ᵣ (ρ_ Q).inv ≫ (αᵣ m Q (𝟙_ W)).hom ≫ (ρᵣ (m ⊙ᵣ Q)).hom = 𝟙 _ := by
  rw [← cancel_epi (m ⊴ᵣ (ρ_ Q).hom), MonoidalRightAction.actionHomRight_hom_inv_assoc,
    Category.comp_id, MonoidalRightAction.actionHom_rightUnitor]

/-- Acting by the unit in the first place. -/
theorem act_unit_fst {W : Type*} [Category W] [MonoidalCategory W] {M : Type*} [Category M]
    [MonoidalRightAction W M] (m : M) (Q : W) :
    m ⊴ᵣ (λ_ Q).inv ≫ (αᵣ m (𝟙_ W) Q).hom ≫ (ρᵣ m).hom ⊵ᵣ Q = 𝟙 _ := by
  rw [← cancel_epi (m ⊴ᵣ (λ_ Q).hom), MonoidalRightAction.actionHomRight_hom_inv_assoc,
    Category.comp_id, MonoidalRightAction.actionHom_leftUnitor]

variable (hω : ∀ {g g' : G} (f : g ⟶ g'),
    e ⊴ᵣ (((u.map f).unmop ×ₘ 𝟙 (𝟙_ G)) :
        (((u.obj g).unmop, 𝟙_ G) : C × G) ⟶ ((u.obj g').unmop, 𝟙_ G)) ≫ (ω g').hom =
      (ω g).hom ≫ e ⊴ᵣ ((𝟙 (𝟙_ C) ×ₘ f) : ((𝟙_ C, g) : C × G) ⟶ (𝟙_ C, g')))
  (hω_tensor : ∀ g g' : G,
    (ω (g ⊗ g')).hom ≫ e ⊴ᵣ (((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (g ⊗ g')) :
          ((𝟙_ C, g ⊗ g') : C × G) ⟶ (𝟙_ C, g) ⊗ (𝟙_ C, g')) ≫ (αᵣ e _ _).hom =
      e ⊴ᵣ (((δ u g g').unmop ×ₘ (λ_ (𝟙_ G)).inv) :
          (((u.obj (g ⊗ g')).unmop, 𝟙_ G) : C × G) ⟶
            ((u.obj g').unmop, 𝟙_ G) ⊗ ((u.obj g).unmop, 𝟙_ G)) ≫ (αᵣ e _ _).hom ≫
        (ω g').hom ⊵ᵣ (((u.obj g).unmop, 𝟙_ G) : C × G) ≫
          (actExchange e (pairSwap (u.obj g).unmop g')).hom ≫
            (ω g).hom ⊵ᵣ ((𝟙_ C, g') : C × G))
  (hω_unit : (ω (𝟙_ G)).hom ≫ (ρᵣ e).hom =
    e ⊴ᵣ (((η u).unmop ×ₘ 𝟙 (𝟙_ G)) : (((u.obj (𝟙_ G)).unmop, 𝟙_ G) : C × G) ⟶ 𝟙_ (C × G)) ≫
      (ρᵣ e).hom)
  (hmiddle : ∀ g x, (middle g x (𝟙_ D)).hom ≫ g ⊴ₗ (ρᵣ x).hom = (ρᵣ (g ⊙ₗ x)).hom)

include hω_tensor hmiddle in
/-- Associativity of commuting the generator with `G`. -/
theorem fstIso_tensor (g g' : G) (x : J) :
    (P.fstIso e ω (g ⊗ g') x).hom ≫ (T.obj e).map (αₗ g g' x).hom =
      ((T.obj e).obj x ⊴ᵣ (((δ u g g').unmop ×ₘ (λ_ (𝟙_ D)).inv) :
          (((u.obj (g ⊗ g')).unmop, 𝟙_ D) : C × D) ⟶
            ((u.obj g').unmop, 𝟙_ D) ⊗ ((u.obj g).unmop, 𝟙_ D)) ≫
          (αᵣ ((T.obj e).obj x) _ _).hom) ≫
        (P.fstIso e ω g' x).hom ⊵ᵣ (((u.obj g).unmop, 𝟙_ D) : C × D) ≫
          (P.fstIso e ω g (g' ⊙ₗ x)).hom := by
  let w : C × D := ((u.obj g).unmop, 𝟙_ D)
  let p : C × G := ((u.obj g).unmop, 𝟙_ G)
  let l : C × G := (𝟙_ C, g')
  let w' : C × D := ((u.obj g').unmop, 𝟙_ D)
  let X := actExchange e (pairSwap (u.obj g).unmop g')
  simp only [fstIso_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  -- the last balancing is carried to the front
  have h₁ : (P.bal e g' x).hom ⊵ᵣ w ≫ (P.act e (g' ⊙ₗ x) w).hom ≫
      (T.obj _).map (ρᵣ (g' ⊙ₗ x)).hom ≫ (T.map (ω g).hom).app _ =
      (P.act _ x w).hom ≫ (T.map (X.hom ≫ (ω g).hom ⊵ᵣ l)).app _ ≫
        (T.obj _).map (ρᵣ x).hom ≫ (P.bal _ g' x).hom := by
    rw [← hmiddle, Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% (P.act_bal e g' x w)]
    erw [← reassoc_of% (P.bal_natural_snd (e ⊙ᵣ p) g' (ρᵣ x).hom)]
    rw [← P.bal_natural_fst, Functor.map_comp, NatTrans.comp_app]
    simp only [Category.assoc, NatTrans.naturality_assoc]
    rfl
  rw [reassoc_of% h₁, reassoc_of% (P.act_natural_fst (ω g').hom x w),
    reassoc_of% (P.act_natural_snd _ (ρᵣ x).hom w)]
  erw [← reassoc_of% (P.act_tensor e x w' w), reassoc_of% (P.act_natural e x
    (((δ u g g').unmop ×ₘ (λ_ (𝟙_ D)).inv) : (((u.obj (g ⊗ g')).unmop, 𝟙_ D) : C × D) ⟶ w' ⊗ w))]
  refine congrArg (_ ≫ ·) ?_
  rw [← P.bal_tensor, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hω_tensor]
  have hx : x ⊴ᵣ (λ_ (𝟙_ D)).inv ≫ (αᵣ x (𝟙_ D) (𝟙_ D)).hom ≫ (ρᵣ x).hom ⊵ᵣ 𝟙_ D ≫
      (ρᵣ x).hom = (ρᵣ x).hom := unit_unit x
  have hq : ((δ u g g').unmop ×ₘ (λ_ (𝟙_ G)).inv :
      (((u.obj (g ⊗ g')).unmop, 𝟙_ G) : C × G) ⟶
        ((u.obj g').unmop, 𝟙_ G) ⊗ ((u.obj g).unmop, 𝟙_ G)) =
      (((δ u g g').unmop ×ₘ 𝟙 (𝟙_ G)) : (((u.obj (g ⊗ g')).unmop, 𝟙_ G) : C × G) ⟶
        ((u.obj g').unmop ⊗ (u.obj g).unmop, 𝟙_ G)) ≫ (𝟙 _ ×ₘ (λ_ (𝟙_ G)).inv) :=
    Prod.ext (by simp) (by simp)
  conv_lhs => rw [← hx]
  rw [hq, MonoidalRightAction.actionHomRight_comp]
  dsimp only [w, w', X, l, prodMonoidal_tensorObj]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

include hω_unit in
/-- Commuting the generator with the unit of `G`. -/
theorem fstIso_unit (x : J) :
    (T.obj e).obj x ⊴ᵣ (((η u).unmop ×ₘ 𝟙 (𝟙_ D)) :
          (((u.obj (𝟙_ G)).unmop, 𝟙_ D) : C × D) ⟶ 𝟙_ (C × D)) ≫ (ρᵣ _).hom =
      (P.fstIso e ω (𝟙_ G) x).hom ≫ (T.obj e).map (λₗ x).hom := by
  rw [fstIso_hom, Category.assoc, Category.assoc, Category.assoc, ← P.bal_unit, ← NatTrans.comp_app,
    ← Functor.map_comp, hω_unit, ← P.act_unit]
  erw [reassoc_of% (P.act_natural e x (((η u).unmop ×ₘ 𝟙 (𝟙_ D)) :
    (((u.obj (𝟙_ G)).unmop, 𝟙_ D) : C × D) ⟶ 𝟙_ (C × D)))]
  refine congrArg (_ ≫ ·) ?_
  simp [NatTrans.naturality]

omit [u.Monoidal] in
include hω in
/-- The comparison of actions of `G` is natural in `G`. -/
theorem fstIso_natural {g g' : G} (f : g ⟶ g') (x : J) :
    (T.obj e).obj x ⊴ᵣ (((u.map f).unmop ×ₘ 𝟙 (𝟙_ D)) :
        (((u.obj g).unmop, 𝟙_ D) : C × D) ⟶ ((u.obj g').unmop, 𝟙_ D)) ≫
        (P.fstIso e ω g' x).hom =
      (P.fstIso e ω g x).hom ≫ (T.obj e).map (f ⊵ₗ x) := by
  simp only [fstIso_hom, Category.assoc]
  erw [reassoc_of% (P.act_natural e x (((u.map f).unmop ×ₘ 𝟙 (𝟙_ D)) :
    (((u.obj g).unmop, 𝟙_ D) : C × D) ⟶ ((u.obj g').unmop, 𝟙_ D)))]
  refine congrArg (_ ≫ ·) ?_
  rw [← P.bal_natural]
  simp only [MonoidalRightAction.actionHomRight_id]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hω,
    Functor.map_comp, NatTrans.comp_app, Category.assoc]

omit [u.Monoidal] in
/-- The comparison of actions of `G` is natural in the bimodule. -/
theorem fstIso_natural_snd (g : G) {x x' : J} (f : x ⟶ x') :
    (T.obj e).map f ⊵ᵣ (((u.obj g).unmop, 𝟙_ D) : C × D) ≫ (P.fstIso e ω g x').hom =
      (P.fstIso e ω g x).hom ≫ (T.obj e).map (g ⊴ₗ f) := by
  simp only [fstIso_hom, Category.assoc]
  rw [reassoc_of% (P.act_natural_snd e f _), ← P.bal_natural_snd, ← NatTrans.naturality_assoc,
    ← Functor.map_comp_assoc]
  simp

/-- The comparison of actions of `D` is natural in `D`. -/
theorem sndIso_natural (x : J) {d d' : D} (f : d ⟶ d') :
    (T.obj e).obj x ⊴ᵣ ((𝟙 (𝟙_ C) ×ₘ f) : ((𝟙_ C, d) : C × D) ⟶ (𝟙_ C, d')) ≫
        (P.sndIso e x d').hom =
      (P.sndIso e x d).hom ≫ (T.obj e).map (x ⊴ᵣ f) := by
  simp only [sndIso_hom, Category.assoc]
  erw [reassoc_of% (P.act_natural e x
    ((𝟙 (𝟙_ C) ×ₘ f) : ((𝟙_ C, d) : C × D) ⟶ (𝟙_ C, d')))]
  erw [MonoidalRightAction.actionHomRight_id, T.map_id, NatTrans.id_app, Category.id_comp,
    NatTrans.naturality]

/-- The comparison of actions of `D` is natural in the bimodule. -/
theorem sndIso_natural_fst {x x' : J} (f : x ⟶ x') (d : D) :
    (T.obj e).map f ⊵ᵣ ((𝟙_ C, d) : C × D) ≫ (P.sndIso e x' d).hom =
      (P.sndIso e x d).hom ≫ (T.obj e).map (f ⊵ᵣ d) := by
  simp only [sndIso_hom, Category.assoc]
  rw [reassoc_of% (P.act_natural_snd e f _), NatTrans.naturality]

/-- The comparison of actions of `D` respects products. -/
theorem sndIso_tensor (x : J) (d d' : D) :
    (P.sndIso e x (d ⊗ d')).hom ≫ (T.obj e).map (αᵣ x d d').hom =
      ((T.obj e).obj x ⊴ᵣ (((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (d ⊗ d')) :
          ((𝟙_ C, d ⊗ d') : C × D) ⟶ (𝟙_ C, d) ⊗ (𝟙_ C, d')) ≫ (αᵣ _ _ _).hom) ≫
        (P.sndIso e x d).hom ⊵ᵣ ((𝟙_ C, d') : C × D) ≫ (P.sndIso e (x ⊙ᵣ d) d').hom := by
  let w : C × D := (𝟙_ C, d)
  let w' : C × D := (𝟙_ C, d')
  simp only [sndIso_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [reassoc_of% (P.act_natural_fst (ρᵣ e).hom (x ⊙ᵣ d) w')]
  erw [← reassoc_of% (P.act_tensor e x w w'), reassoc_of% (P.act_natural e x
    (((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (d ⊗ d')) : ((𝟙_ C, d ⊗ d') : C × D) ⟶ w ⊗ w'))]
  refine congrArg (_ ≫ ·) ?_
  have he : e ⊴ᵣ (((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (𝟙_ G)) :
        ((𝟙_ C, 𝟙_ G) : C × G) ⟶ (𝟙_ C ⊗ 𝟙_ C, 𝟙_ G)) ≫
      e ⊴ᵣ ((𝟙 _ ×ₘ (λ_ (𝟙_ G)).inv) :
        ((𝟙_ C ⊗ 𝟙_ C, 𝟙_ G) : C × G) ⟶ 𝟙_ (C × G) ⊗ 𝟙_ (C × G)) ≫
        (αᵣ e (𝟙_ (C × G)) (𝟙_ (C × G))).hom ≫ (ρᵣ e).hom ⊵ᵣ 𝟙_ (C × G) ≫ (ρᵣ e).hom =
      (ρᵣ e).hom := by
    rw [← MonoidalRightAction.actionHomRight_comp_assoc]
    refine Eq.trans ?_ (unit_unit e)
    exact congrArg (fun t ↦ e ⊴ᵣ t ≫ _) (Prod.ext (by simp) (by simp))
  conv_lhs => rw [← he]
  dsimp only [w, w', prodMonoidal_tensorObj]
  simp [NatTrans.naturality]

/-- The comparison of actions of `D` at the unit is the unitor. -/
theorem sndIso_unit (x : J) :
    (ρᵣ ((T.obj e).obj x)).hom = (P.sndIso e x (𝟙_ D)).hom ≫ (T.obj e).map (ρᵣ x).hom := by
  rw [sndIso_hom, Category.assoc]
  exact (P.act_unit e x).symm

include hω_tensor hω_unit hmiddle hω in
/-- Fixing the generator is linear over `G`, acting through the pairing. -/
theorem exists_fstLinear :
    letI := pairLeftAction (D := D) u Z
    ∃ _L : (T.obj e).LeftLinear G, ∀ g x, μₗ (T.obj e) g x = (P.fstIso e ω g x).hom := by
  let _ := pairLeftAction (D := D) u Z
  refine ⟨leftLinearOfIso (P.fstIso e ω) (fun f x ↦ P.fstIso_natural e ω hω f x)
    (fun g _ _ f ↦ P.fstIso_natural_snd e ω g f) (fun g g' x ↦ ?_) (fun x ↦ ?_), fun _ _ ↦ rfl⟩
  · have h : (δ (u ⋙ mopMap (inclLeft C D)) g g').unmop =
        (((δ u g g').unmop ×ₘ (λ_ (𝟙_ D)).inv) :
          (((u.obj (g ⊗ g')).unmop, 𝟙_ D) : C × D) ⟶
            ((u.obj g').unmop, 𝟙_ D) ⊗ ((u.obj g).unmop, 𝟙_ D)) := by
      have e : (δ (u ⋙ mopMap (inclLeft C D)) g g').unmop = (inclLeft C D).map (δ u g g').unmop ≫
          δ (inclLeft C D) (u.obj g').unmop (u.obj g).unmop := rfl
      rw [(incl_δ (C := C) (D := D) _ _ (𝟙_ D) (𝟙_ D)).1] at e
      exact e.trans (Prod.ext (Category.comp_id _) (Category.id_comp _))
    refine (P.fstIso_tensor e ω hω_tensor hmiddle g g' x).trans ?_
    rw [← h]
    rfl
  · have h : (η (u ⋙ mopMap (inclLeft C D))).unmop = ((η u).unmop ×ₘ 𝟙 (𝟙_ D)) := by
      have e : (η (u ⋙ mopMap (inclLeft C D))).unmop =
          (inclLeft C D).map (η u).unmop ≫ η (inclLeft C D) := rfl
      rw [(incl_η (C := C) (D := D)).1] at e
      exact e.trans (Category.comp_id _)
    refine Eq.trans ?_ (P.fstIso_unit e ω hω_unit x)
    rw [← h]
    rfl

/-- Fixing the generator is linear over `D`. -/
theorem exists_sndLinear :
    letI := pairRightAction (C := C) (D := D) Z
    ∃ _R : (T.obj e).RightLinear D, ∀ x d, μᵣ (T.obj e) x d = (P.sndIso e x d).hom := by
  let _ := pairRightAction (C := C) (D := D) Z
  refine ⟨rightLinearOfIso (P.sndIso e) (fun x _ _ f ↦ P.sndIso_natural e x f)
    (fun f d ↦ P.sndIso_natural_fst e f d) (fun x d d' ↦ ?_) (fun x ↦ ?_), fun _ _ ↦ rfl⟩
  · refine (P.sndIso_tensor e x d d').trans ?_
    rw [← (incl_δ (C := C) (D := D) (𝟙_ C) (𝟙_ C) d d').2]
    rfl
  · refine Eq.trans ?_ (P.sndIso_unit e x)
    change (T.obj e).obj x ⊴ᵣ η (inclRight C D) ≫ _ = _
    rw [(incl_η (C := C) (D := D)).2]
    erw [MonoidalRightAction.actionHomRight_id, Category.id_comp]

omit [u.Monoidal] in
/-- Exchanging the pairs is carried to the commutation of the actions. -/
theorem fstIso_sndIso (g : G) (x : J) (d : D) :
    (P.fstIso e ω g x).hom ⊵ᵣ ((𝟙_ C, d) : C × D) ≫ (P.sndIso e (g ⊙ₗ x) d).hom ≫
        (T.obj e).map (middle g x d).hom =
      (actExchange ((T.obj e).obj x) (pairSwap (u.obj g).unmop d).symm).hom ≫
        (P.sndIso e x d).hom ⊵ᵣ (((u.obj g).unmop, 𝟙_ D) : C × D) ≫
          (P.fstIso e ω g (x ⊙ᵣ d)).hom := by
  let c := (u.obj g).unmop
  let q : C × D := (c, 𝟙_ D)
  let q₀ : C × D := (𝟙_ C, d)
  let p : C × G := (c, 𝟙_ G)
  simp only [fstIso_hom, sndIso_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  have hX : (actExchange e (pairSwap (𝟙_ C) g)).hom ≫ (ρᵣ e).hom ⊵ᵣ ((𝟙_ C, g) : C × G) =
      (ρᵣ (e ⊙ᵣ ((𝟙_ C, g) : C × G))).hom := by
    have := actExchange_triangle_snd e (R := 𝟙_ (C × G)) (σ := pairSwap (𝟙_ C) g) (𝟙 _) (by
      ext <;> simp [pairSwap, Iso.prod, unitors_equal])
    rw [MonoidalRightAction.actionHomRight_id, Category.id_comp,
      MonoidalRightAction.actionHomRight_id, Category.id_comp] at this
    exact this
  have h₁ : (P.bal e g x).hom ⊵ᵣ q₀ ≫ (P.act e (g ⊙ₗ x) q₀).hom ≫
      (T.map (ρᵣ e).hom).app _ ≫ (T.obj e).map (middle g x d).hom =
      (P.act _ x q₀).hom ≫ (T.map (ρᵣ (e ⊙ᵣ ((𝟙_ C, g) : C × G))).hom).app _ ≫
        (P.bal e g (x ⊙ᵣ d)).hom := by
    rw [← NatTrans.naturality]
    erw [reassoc_of% (P.act_bal e g x q₀)]
    rw [← P.bal_natural_fst, ← hX]
    simp
    rfl
  rw [h₁, reassoc_of% (P.act_natural_fst (ω g).hom x q₀),
    reassoc_of% (P.act_natural_snd _ (ρᵣ x).hom q₀),
    reassoc_of% (P.act_natural_fst (ρᵣ e).hom (x ⊙ᵣ d) q)]
  simp only [actExchange, Category.assoc]
  erw [← reassoc_of% (P.act_tensor e x q₀ q), reassoc_of% (P.act_natural e x
    (pairSwap c d).inv)]
  rw [← cancel_epi (αᵣ ((T.obj e).obj x) q q₀).hom, Iso.hom_inv_id_assoc,
    ← reassoc_of% (P.act_tensor e x q q₀)]
  refine congrArg (_ ≫ ·) ?_
  have hU : e ⊴ᵣ (((pairSwap c d).inv).1 ×ₘ 𝟙 (𝟙_ G) :
        ((c ⊗ 𝟙_ C, 𝟙_ G) : C × G) ⟶ (𝟙_ C ⊗ c, 𝟙_ G)) ≫
      (e ⊴ᵣ ((𝟙 _ ×ₘ (λ_ (𝟙_ G)).inv) : ((𝟙_ C ⊗ c, 𝟙_ G) : C × G) ⟶ 𝟙_ (C × G) ⊗ p) ≫
        (αᵣ e _ _).hom) ≫ (ρᵣ e).hom ⊵ᵣ p =
      (e ⊴ᵣ ((𝟙 _ ×ₘ (λ_ (𝟙_ G)).inv) : ((c ⊗ 𝟙_ C, 𝟙_ G) : C × G) ⟶ p ⊗ 𝟙_ (C × G)) ≫
        (αᵣ e _ _).hom) ≫ (ρᵣ (e ⊙ᵣ p)).hom := by
    refine (cancel_epi ((MonoidalRightAction.actionLeft (C × G) e).mapIso
      ((ρ_ c).symm.prod (Iso.refl (𝟙_ G)) : ((c, 𝟙_ G) : C × G) ≅ (c ⊗ 𝟙_ C, 𝟙_ G))).hom).1 ?_
    change e ⊴ᵣ (((ρ_ c).inv ×ₘ 𝟙 (𝟙_ G)) : ((c, 𝟙_ G) : C × G) ⟶ (c ⊗ 𝟙_ C, 𝟙_ G)) ≫ _ = _
    change _ = e ⊴ᵣ (((ρ_ c).inv ×ₘ 𝟙 (𝟙_ G)) : ((c, 𝟙_ G) : C × G) ⟶ (c ⊗ 𝟙_ C, 𝟙_ G)) ≫ _
    simp only [Category.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc]
    refine Eq.trans ?_ (Eq.trans ((act_unit_fst e p).trans (act_unit_snd e p).symm) ?_)
    · refine congrArg (· ≫ _) (congrArg (fun t : _ ⟶ _ ↦ e ⊴ᵣ t) ?_)
      ext <;> simp [pairSwap, Iso.prod, p]
    · refine congrArg (· ≫ _) (congrArg (fun t : _ ⟶ _ ↦ e ⊴ᵣ t) ?_)
      ext <;> simp [Iso.prod, p, unitors_inv_equal]
  have hJ : x ⊴ᵣ (pairSwap c d).inv.2 ≫ (αᵣ x d (𝟙_ D)).hom ≫ (ρᵣ (x ⊙ᵣ d)).hom =
      (αᵣ x (𝟙_ D) d).hom ≫ (ρᵣ x).hom ⊵ᵣ d := by
    rw [← cancel_epi (x ⊴ᵣ (λ_ d).inv), act_unit_fst x d,
      ← MonoidalRightAction.actionHomRight_comp_assoc]
    refine Eq.trans ?_ (act_unit_snd x d)
    refine congrArg (fun t ↦ x ⊴ᵣ t ≫ _) ?_
    simp [pairSwap, Iso.prod]
  have key : ∀ {a₀ a₁ a₂ a₃ b b' : U} {y₀ y₁ y₂ y₃ z : J} {v : Z} (s : a₀ ⟶ a₁) (s' : y₀ ⟶ y₁)
      (t : a₁ ⟶ a₂) (t' : y₁ ⟶ y₂) (r : a₂ ⟶ b) (r' : y₂ ⟶ z) (t₂ : a₀ ⟶ a₃) (t₂' : y₀ ⟶ y₃)
      (r₂ : a₃ ⟶ b) (r₂' : y₃ ⟶ z) (o : b ⟶ b') (q : (T.obj b').obj z ⟶ v),
      s ≫ t ≫ r = t₂ ≫ r₂ → s' ≫ t' ≫ r' = t₂' ≫ r₂' →
        (T.map t₂).app y₀ ≫ (T.obj a₃).map t₂' ≫ (T.obj a₃).map r₂' ≫ (T.map r₂).app z ≫
            (T.map o).app z ≫ q =
        (T.map s).app y₀ ≫ (T.obj a₁).map s' ≫ (T.map t).app y₁ ≫ (T.obj a₂).map t' ≫
          (T.map r).app y₂ ≫ (T.obj b).map r' ≫ (T.map o).app z ≫ q := by
    intro a₀ a₁ a₂ a₃ b b' y₀ y₁ y₂ y₃ z v s s' t t' r r' t₂ t₂' r₂ r₂' o q ha hy
    simp only [← NatTrans.naturality_assoc, ← Functor.map_comp_assoc, hy]
    simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp]
    rw [reassoc_of% ha]
  refine Eq.trans ?_ (key (((pairSwap c d).inv).1 ×ₘ 𝟙 (𝟙_ G) |> fun t ↦ e ⊴ᵣ t) _ _ _ _ _ _ _ _ _
    (ω g).hom _ hU hJ)
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  rw [← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← Functor.map_comp, MonoidalRightAction.actionUnitIso_hom_naturality]
  rfl

end PairedBalancing

end BraidedDualizability.AdjointOne

end
