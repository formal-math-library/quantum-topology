/-
Pairings balanced over one factor of pairs from crossed values in a composite.
-/
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.PairedBalancing

/-!
# Crossed values and the pairings they give in a vertical composite

Let pairs in `C × G` map to `P` and pairs in `C × D` to `K`, and let `j` carry a bimodule from `G`
to `D` to a bimodule from `P` to `K`, so that the values move past `G` and a pair in `C × D`
acting on a value from the right is its first entry acting on the translated value from the left.
In a vertical composite of a bimodule into `P` with that bimodule, pairing with the values is then
balanced over `G`, pairs acting componentwise.

* `BraidedDualizability.AdjointOne.CrossedValues`: the data on the values.
* `BraidedDualizability.AdjointOne.CrossedValues.pairedBalancing`: the pairing in a composite.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

variable (k : Type w) [CommRing k]
  {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D] [MonoidalCategory D]
  {G : Type*} [Category G] [MonoidalCategory G]
  {J : Type*} [Category J] [MonoidalLeftAction G J] [MonoidalRightAction D J]
  {P : Type*} [Category P] [MonoidalCategory P] [Preadditive P] [Linear k P]
  {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear k K]
  {Q : Type*} [Category Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction P Q]
  [MonoidalRightAction K Q] [BimoduleCategory k P K Q]
  (π : C × G ⥤ P) [π.Monoidal] (κ : C × D ⥤ K) [κ.Monoidal] (j : J ⥤ Q)
  (middle : ∀ (g : G) (x : J) (d : D), (g ⊙ₗ x) ⊙ᵣ d ≅ g ⊙ₗ (x ⊙ᵣ d))

/-- The exchange of the images of two pairs with complementary unit entries. -/
def imageExchange (c : C) (g : G) :
    π.obj (𝟙_ C, g) ⊗ π.obj (c, 𝟙_ G) ≅ π.obj (c, 𝟙_ G) ⊗ π.obj (𝟙_ C, g) :=
  Functor.Monoidal.μIso π _ _ ≪≫ π.mapIso (pairSwap c g) ≪≫ (Functor.Monoidal.μIso π _ _).symm

/-- Values of a bimodule from `G` to `D` in a bimodule between images of pairs, moving past `G`
and crossed by pairs. -/
structure CrossedValues where
  /-- A pair acting from the right acts by its first entry from the left on the translate. -/
  cross (x : J) (w : C × D) : j.obj x ⊙ᵣ κ.obj w ≅ π.obj (w.1, 𝟙_ G) ⊙ₗ j.obj (x ⊙ᵣ w.2)
  /-- Values move past `G`. -/
  move (g : G) (x : J) : π.obj (𝟙_ C, g) ⊙ₗ j.obj x ≅ j.obj (g ⊙ₗ x)
  cross_natural (x : J) {w w' : C × D} (q : w ⟶ w') :
    j.obj x ⊴ᵣ κ.map q ≫ (cross x w').hom =
      (cross x w).hom ≫ π.map ((q.1 ×ₘ 𝟙 (𝟙_ G)) : (w.1, 𝟙_ G) ⟶ (w'.1, 𝟙_ G)) ⊵ₗ _ ≫
        π.obj (w'.1, 𝟙_ G) ⊴ₗ j.map (x ⊴ᵣ q.2)
  cross_natural_snd {x x' : J} (f : x ⟶ x') (w : C × D) :
    j.map f ⊵ᵣ κ.obj w ≫ (cross x' w).hom =
      (cross x w).hom ≫ π.obj (w.1, 𝟙_ G) ⊴ₗ j.map (f ⊵ᵣ w.2)
  cross_tensor (x : J) (w w' : C × D) :
    (cross x (w ⊗ w')).hom ≫
        (π.map ((𝟙 _ ×ₘ (λ_ (𝟙_ G)).inv) :
            ((w.1 ⊗ w'.1, 𝟙_ G) : C × G) ⟶ (w.1, 𝟙_ G) ⊗ (w'.1, 𝟙_ G)) ≫ δ π _ _) ⊵ₗ _ ≫
          (αₗ (π.obj (w.1, 𝟙_ G)) (π.obj (w'.1, 𝟙_ G)) _).hom ≫
            π.obj (w.1, 𝟙_ G) ⊴ₗ (π.obj (w'.1, 𝟙_ G) ⊴ₗ j.map (αᵣ x w.2 w'.2).hom) =
      j.obj x ⊴ᵣ δ κ w w' ≫ (αᵣ (j.obj x) _ _).hom ≫ (cross x w).hom ⊵ᵣ κ.obj w' ≫
        (BimoduleCategory.middle k (π.obj (w.1, 𝟙_ G)) (j.obj (x ⊙ᵣ w.2)) (κ.obj w')).hom ≫
          π.obj (w.1, 𝟙_ G) ⊴ₗ (cross (x ⊙ᵣ w.2) w').hom
  cross_unit (x : J) :
    (cross x (𝟙_ (C × D))).hom ≫ η π ⊵ₗ _ ≫
        (λₗ (j.obj (x ⊙ᵣ (𝟙_ (C × D)).2))).hom ≫ j.map (ρᵣ x).hom =
      j.obj x ⊴ᵣ η κ ≫ (ρᵣ (j.obj x)).hom
  move_natural {g g' : G} (f : g ⟶ g') (x : J) :
    π.map ((𝟙 (𝟙_ C) ×ₘ f) : ((𝟙_ C, g) : C × G) ⟶ (𝟙_ C, g')) ⊵ₗ j.obj x ≫ (move g' x).hom =
      (move g x).hom ≫ j.map (f ⊵ₗ x)
  move_natural_snd (g : G) {x x' : J} (f : x ⟶ x') :
    π.obj (𝟙_ C, g) ⊴ₗ j.map f ≫ (move g x').hom = (move g x).hom ≫ j.map (g ⊴ₗ f)
  move_tensor (g g' : G) (x : J) :
    (π.map (((λ_ (𝟙_ C)).inv ×ₘ 𝟙 (g ⊗ g')) :
          ((𝟙_ C, g ⊗ g') : C × G) ⟶ (𝟙_ C, g) ⊗ (𝟙_ C, g')) ≫ δ π _ _) ⊵ₗ j.obj x ≫
        (αₗ (π.obj (𝟙_ C, g)) (π.obj (𝟙_ C, g')) (j.obj x)).hom ≫
          π.obj (𝟙_ C, g) ⊴ₗ (move g' x).hom ≫ (move g (g' ⊙ₗ x)).hom =
      (move (g ⊗ g') x).hom ≫ j.map (αₗ g g' x).hom
  move_unit (x : J) :
    η π ⊵ₗ j.obj x ≫ (λₗ (j.obj x)).hom = (move (𝟙_ G) x).hom ≫ j.map (λₗ x).hom
  /-- Crossing commutes with moving by exchanging the images of the pairs. -/
  cross_move (g : G) (x : J) (w : C × D) :
    (move g x).hom ⊵ᵣ κ.obj w ≫ (cross (g ⊙ₗ x) w).hom ≫
        π.obj (w.1, 𝟙_ G) ⊴ₗ j.map (middle g x w.2).hom =
      (BimoduleCategory.middle k (π.obj (𝟙_ C, g)) (j.obj x) (κ.obj w)).hom ≫
        π.obj (𝟙_ C, g) ⊴ₗ (cross x w).hom ≫ (αₗ _ _ _).inv ≫
          (imageExchange π w.1 g).hom ⊵ₗ j.obj (x ⊙ᵣ w.2) ≫ (αₗ _ _ _).hom ≫
            π.obj (w.1, 𝟙_ G) ⊴ₗ (move g (x ⊙ᵣ w.2)).hom

namespace CrossedValues

variable {middle}

section

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {I P K : CentralAlgebra A B} {U : CenteredBimodule I P} {Q : CenteredBimodule P K}
  {Z : CenteredBimodule I K} (V : VerticalComposition U Q Z)
  {π : C × G ⥤ P.carrier} [π.Monoidal] {κ : C × D ⥤ K.carrier} [κ.Monoidal]
  {j : J ⥤ Q.carrier} (X : CrossedValues k π κ j middle)

/-- The pairing with the values in the composite. -/
abbrev pairing : U.carrier ⥤ J ⥤ Z.carrier :=
  V.toFunctor ⋙ (Functor.whiskeringLeft J Q.carrier Z.carrier).obj j

/-- A pair acts componentwise on the pairing. -/
def act (m : U.carrier) (x : J) (w : C × D) :
    (V.toFunctor.obj m).obj (j.obj x) ⊙ᵣ κ.obj w ≅
      (V.toFunctor.obj (m ⊙ᵣ π.obj (w.1, 𝟙_ G))).obj (j.obj (x ⊙ᵣ w.2)) :=
  V.rightIso m (j.obj x) (κ.obj w) ≪≫ (V.toFunctor.obj m).mapIso (X.cross x w) ≪≫
    (V.balance m (π.obj (w.1, 𝟙_ G)) (j.obj (x ⊙ᵣ w.2))).symm

/-- The pairing is balanced over `G`. -/
def bal (m : U.carrier) (g : G) (x : J) :
    (V.toFunctor.obj (m ⊙ᵣ π.obj (𝟙_ C, g))).obj (j.obj x) ≅
      (V.toFunctor.obj m).obj (j.obj (g ⊙ₗ x)) :=
  V.balance m _ (j.obj x) ≪≫ (V.toFunctor.obj m).mapIso (X.move g x)

/-- The action of pairs on pairings with the values, unfolded. -/
theorem act_hom (m : U.carrier) (x : J) (w : C × D) :
    (X.act V m x w).hom = (V.rightIso m (j.obj x) (κ.obj w)).hom ≫
      (V.toFunctor.obj m).map (X.cross x w).hom ≫ (V.balance m _ _).inv :=
  rfl

/-- The balancing over `G` of pairings with the values, unfolded. -/
theorem bal_hom (m : U.carrier) (g : G) (x : J) :
    (X.bal V m g x).hom =
      (V.balance m _ (j.obj x)).hom ≫ (V.toFunctor.obj m).map (X.move g x).hom :=
  rfl

/-- The inverse balancing is natural in the middle object. -/
theorem balance_inv_naturality_middle (m : U.carrier) {p p' : P.carrier} (f : p ⟶ p')
    (n : Q.carrier) :
    (V.balance m p n).inv ≫ (V.toFunctor.map (m ⊴ᵣ f)).app n =
      (V.toFunctor.obj m).map (f ⊵ₗ n) ≫ (V.balance m p' n).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, V.balance_naturality_middle, Iso.inv_hom_id_assoc]

/-- The inverse balancing is natural in the right object. -/
theorem balance_inv_naturality_right (m : U.carrier) (p : P.carrier) {n n' : Q.carrier}
    (f : n ⟶ n') :
    (V.balance m p n).inv ≫ (V.toFunctor.obj (m ⊙ᵣ p)).map f =
      (V.toFunctor.obj m).map (p ⊴ₗ f) ≫ (V.balance m p n').inv := by
  rw [Iso.eq_comp_inv, Category.assoc, V.balance_naturality_right, Iso.inv_hom_id_assoc]

/-- The inverse balancing commutes with the right comparison. -/
theorem balance_inv_rightIso (m : U.carrier) (p : P.carrier) (n : Q.carrier) (e : K.carrier) :
    (V.balance m p n).inv ⊵ᵣ e ≫ (V.rightIso (m ⊙ᵣ p) n e).hom =
      (V.rightIso m (p ⊙ₗ n) e).hom ≫
        (V.toFunctor.obj m).map (BimoduleCategory.middle k p n e).hom ≫
          (V.balance m p (n ⊙ᵣ e)).inv := by
  refine (cancel_epi ((MonoidalRightAction.actionRight Z.carrier e).mapIso
    (V.balance m p n)).hom).1 ?_
  change (V.balance m p n).hom ⊵ᵣ e ≫ _ = (V.balance m p n).hom ⊵ᵣ e ≫ _
  rw [reassoc_of% (V.rightIso_balance m p n e), MonoidalRightAction.hom_inv_actionHomLeft_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

/-- The inverse balancing respects products of the middle algebra. -/
theorem balance_inv_pentagon (m : U.carrier) (p p' : P.carrier) (n : Q.carrier) :
    (V.balance m (p ⊗ p') n).inv ≫ (V.toFunctor.map (αᵣ m p p').hom).app n =
      (V.toFunctor.obj m).map (αₗ p p' n).hom ≫ (V.balance m p (p' ⊙ₗ n)).inv ≫
        (V.balance (m ⊙ᵣ p) p' n).inv := by
  rw [Iso.inv_comp_eq]
  erw [reassoc_of% (V.pentagon m p p' n)]
  simp

/-- The action of pairs respects their products. -/
theorem act_tensor (m : U.carrier) (x : J) (w w' : C × D) :
    (X.act V m x (w ⊗ w')).hom ≫
        (V.toFunctor.map (m ⊴ᵣ (π.map ((𝟙 _ ×ₘ (λ_ (𝟙_ G)).inv) :
              ((w.1 ⊗ w'.1, 𝟙_ G) : C × G) ⟶ (w.1, 𝟙_ G) ⊗ (w'.1, 𝟙_ G)) ≫ δ π _ _) ≫
            (αᵣ m _ _).hom)).app _ ≫
          (V.toFunctor.obj _).map (j.map (αᵣ x w.2 w'.2).hom) =
      ((V.toFunctor.obj m).obj (j.obj x) ⊴ᵣ δ κ w w' ≫ (αᵣ _ _ _).hom) ≫
        (X.act V m x w).hom ⊵ᵣ κ.obj w' ≫ (X.act V _ _ w').hom := by
  simp only [act_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc, Functor.map_comp,
    NatTrans.comp_app]
  rw [reassoc_of% (balance_inv_rightIso V m (π.obj (w.1, 𝟙_ G)) _ (κ.obj w')),
    reassoc_of% (V.rightIso_naturality_middle m (X.cross x w).hom (κ.obj w')),
    reassoc_of% (balance_inv_naturality_right V m (π.obj (w.1, 𝟙_ G))),
    ← reassoc_of% (V.rightIso_assoc m (j.obj x) (κ.obj w) (κ.obj w')),
    reassoc_of% (V.rightIso_naturality_right m (j.obj x) (δ κ w w'))]
  refine congrArg (_ ≫ ·) ?_
  simp only [MonoidalRightAction.actionHomRight_comp, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]
  rw [reassoc_of% (balance_inv_naturality_middle V m),
    reassoc_of% (balance_inv_naturality_middle V m),
    reassoc_of% (balance_inv_pentagon V m), balance_inv_naturality_right,
    reassoc_of% (balance_inv_naturality_right V m)]
  simp only [← Functor.map_comp_assoc]
  rw [← X.cross_tensor]
  simp [MonoidalLeftAction.comp_actionHomLeft]

/-- The unit pair acts trivially. -/
theorem act_unit (m : U.carrier) (x : J) :
    (X.act V m x (𝟙_ (C × D))).hom ≫
        (V.toFunctor.map (m ⊴ᵣ η π ≫ (ρᵣ m).hom)).app _ ≫
          (V.toFunctor.obj m).map (j.map (ρᵣ x).hom) =
      (V.toFunctor.obj m).obj (j.obj x) ⊴ᵣ η κ ≫ (ρᵣ _).hom := by
  simp only [act_hom, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  erw [reassoc_of% (balance_inv_naturality_middle V m (η π)), ← reassoc_of% (V.triangle m _)]
  rw [← V.rightIso_unit, reassoc_of% (V.rightIso_naturality_right m (j.obj x) (η κ)),
    Iso.inv_hom_id_assoc]
  simp only [← Functor.map_comp]
  erw [X.cross_unit]

/-- The action of pairs commutes with the balancing over `G`. -/
theorem act_bal (m : U.carrier) (g : G) (x : J) (w : C × D) :
    (X.bal V m g x).hom ⊵ᵣ κ.obj w ≫ (X.act V m (g ⊙ₗ x) w).hom ≫
        (V.toFunctor.obj _).map (j.map (middle g x w.2).hom) =
      (X.act V (m ⊙ᵣ π.obj (𝟙_ C, g)) x w).hom ≫
        (V.toFunctor.map (actExchange m (imageExchange π w.1 g)).hom).app _ ≫
          (X.bal V _ g (x ⊙ᵣ w.2)).hom := by
  let L := π.obj (𝟙_ C, g)
  let R := π.obj (w.1, 𝟙_ G)
  simp only [act_hom, bal_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [balance_inv_naturality_right, reassoc_of% (V.rightIso_naturality_middle m (X.move g x).hom _),
    reassoc_of% (V.rightIso_balance m L (j.obj x) (κ.obj w))]
  refine congrArg (_ ≫ ·) ?_
  simp only [← Functor.map_comp_assoc]
  rw [X.cross_move, Iso.inv_hom_id_assoc]
  simp only [Functor.map_comp, Category.assoc, actExchange, NatTrans.comp_app]
  rw [← reassoc_of% (V.balance_naturality_right m L (X.cross x w).hom)]
  refine congrArg (_ ≫ ·) ?_
  have hp : (V.balance (m ⊙ᵣ L) R (j.obj (x ⊙ᵣ w.2))).inv ≫
      (V.toFunctor.map (αᵣ m L R).inv).app _ =
      (V.balance m L (R ⊙ₗ j.obj (x ⊙ᵣ w.2))).hom ≫
        (V.toFunctor.obj m).map (αₗ L R _).inv ≫ (V.balance m (L ⊗ R) _).inv := by
    rw [← cancel_mono ((V.toFunctor.map (αᵣ m L R).hom).app _), Category.assoc, Category.assoc,
      Category.assoc, balance_inv_pentagon, ← NatTrans.comp_app, ← Functor.map_comp]
    simp
  rw [reassoc_of% hp, reassoc_of% (balance_inv_naturality_middle V m), reassoc_of%
    (balance_inv_pentagon V m), Iso.inv_hom_id_assoc, balance_inv_naturality_right]

/-- The pairing with crossed values is balanced over `G`, pairs acting componentwise. -/
def pairedBalancing :
    letI := restrictRightAction π U.carrier
    letI := restrictRightAction κ Z.carrier
    PairedBalancing C (pairing V (j := j)) middle :=
  letI := restrictRightAction π U.carrier
  letI := restrictRightAction κ Z.carrier
  { act := X.act V
    bal := X.bal V
    act_natural := fun m x w w' q ↦ by
      change (V.toFunctor.obj m).obj (j.obj x) ⊴ᵣ κ.map q ≫ _ = _
      simp only [act_hom, Category.assoc]
      rw [reassoc_of% (V.rightIso_naturality_right m (j.obj x) (κ.map q))]
      refine congrArg (_ ≫ ·) ?_
      erw [reassoc_of% (balance_inv_naturality_middle V m), balance_inv_naturality_right]
      rw [← Functor.map_comp_assoc, X.cross_natural]
      simp
    act_natural_fst := fun {m m'} f x w ↦ by
      change (V.toFunctor.map f).app (j.obj x) ⊵ᵣ κ.obj w ≫ _ = _
      simp only [act_hom, Category.assoc]
      rw [reassoc_of% (V.rightIso_naturality_left f (j.obj x) (κ.obj w)),
        ← NatTrans.naturality_assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (V.balance_naturality_left f _ _).symm
    act_natural_snd := fun m {x x'} f w ↦ by
      change (V.toFunctor.obj m).map (j.map f) ⊵ᵣ κ.obj w ≫ _ = _
      simp only [act_hom, Category.assoc]
      erw [reassoc_of% (V.rightIso_naturality_middle m (j.map f) (κ.obj w)),
        balance_inv_naturality_right]
      rw [← Functor.map_comp_assoc, X.cross_natural_snd]
      simp
    act_tensor := fun m x w w' ↦ by
      refine Eq.trans ?_ (X.act_tensor V m x w w')
      rw [MonoidalRightAction.actionHomRight_comp, Category.assoc]
      rfl
    act_unit := fun m x ↦ X.act_unit V m x
    bal_natural := fun m g g' f x ↦ by
      change (V.toFunctor.map (m ⊴ᵣ π.map _)).app (j.obj x) ≫ _ = _
      simp only [bal_hom, Category.assoc]
      erw [reassoc_of% (V.balance_naturality_middle m (π.map _) (j.obj x))]
      rw [← Functor.map_comp, X.move_natural]
      simp
    bal_natural_fst := fun {m m'} f g x ↦ by
      change (V.toFunctor.map (f ⊵ᵣ π.obj _)).app (j.obj x) ≫ _ = _
      simp only [bal_hom, Category.assoc]
      erw [reassoc_of% (V.balance_naturality_left f (π.obj _) (j.obj x))]
      exact congrArg (_ ≫ ·) ((V.toFunctor.map f).naturality _).symm
    bal_natural_snd := fun m g {x x'} f ↦ by
      change (V.toFunctor.obj (m ⊙ᵣ π.obj _)).map (j.map f) ≫ _ = _
      simp only [bal_hom, Category.assoc]
      erw [reassoc_of% (V.balance_naturality_right m (π.obj _) (j.map f))]
      rw [← Functor.map_comp, X.move_natural_snd]
      simp
    bal_tensor := fun m g g' x ↦ by
      change (V.toFunctor.map (m ⊴ᵣ π.map _ ≫ m ⊴ᵣ δ π _ _ ≫ (αᵣ m _ _).hom)).app (j.obj x) ≫
        (X.bal V _ g' x).hom ≫ (X.bal V m g _).hom = _
      simp only [bal_hom, Functor.map_comp, NatTrans.comp_app, Category.assoc]
      erw [reassoc_of% (V.balance_naturality_right m (π.obj _) (X.move g' x).hom)]
      erw [← reassoc_of% (V.pentagon m _ _ (j.obj x)),
        reassoc_of% (V.balance_naturality_middle m (δ π _ _) (j.obj x)),
        reassoc_of% (V.balance_naturality_middle m (π.map _) (j.obj x))]
      simp only [← Functor.map_comp]
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, X.move_tensor]
      simp
    bal_unit := fun m x ↦ by
      change (V.toFunctor.map (m ⊴ᵣ η π ≫ (ρᵣ m).hom)).app (j.obj x) = _
      rw [Functor.map_comp, NatTrans.comp_app]
      erw [← V.triangle m (j.obj x),
        reassoc_of% (V.balance_naturality_middle m (η π) (j.obj x))]
      rw [← Functor.map_comp, X.move_unit, Functor.map_comp, bal_hom, Category.assoc]
      rfl
    act_bal := fun m g x w ↦ by
      refine (X.act_bal V m g x w).trans
        (congrArg (fun t ↦ _ ≫ (V.toFunctor.map t).app _ ≫ _) ?_)
      change _ = ((αᵣ m (π.obj _) (π.obj _)).inv ≫ m ⊴ᵣ μ π _ _) ≫
        m ⊴ᵣ π.map (pairSwap w.1 g).hom ≫ m ⊴ᵣ δ π _ _ ≫ (αᵣ _ _ _).hom
      simp [actExchange, imageExchange] }

end

end CrossedValues

end BraidedDualizability.AdjointOne

end
