/-
The exchange of the factors of a Deligne product, in the diagram of strings.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.MoritaCellData
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.MoritaCells

/-!
# The exchange of the factors of a Deligne product in the diagram of strings

In the diagram of strings over the finite pointed sets, the exchange of the two points of `⟨2⟩`
takes the pair of a Deligne product of finite tensor categories to the pair of the product with
the two factors exchanged, on the nose. So does it in the space of the diagram.

* `flipProduct`: a Deligne product with exchanged factors;
* `regularOfIso`: the regular bimodule categories join
  the pairs of monoidally isomorphic products;
* `restrGamma_exchange_objProd`: the exchange takes the pair of a product to that of the
  exchanged product.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace FusionFieldTheory.ZeroUniverse

open Canon


section

open FiniteTensorCat FiniteTensorCat.ExternalProduct

variable {k : Type} [Field k] {C C' P : FiniteTensorCat.{0, 0, 1} k}
  (e : FiniteTensorCat.ExternalProduct C C' P)

/-- The functor of a product, composed with the exchange of the factors, is monoidal through
the same comparisons. -/
@[instance_reducible]
def swapBoxMonoidal : (CategoryTheory.Prod.swap C'.carrier C.carrier ⋙ e.box).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso e.box
      μIso := fun X Y ↦ Functor.Monoidal.μIso e.box (X.2, X.1) (Y.2, Y.1)
      μIso_hom_natural_left := fun f _ ↦
        Functor.LaxMonoidal.μ_natural_left e.box ((CategoryTheory.Prod.swap _ _).map f) _
      μIso_hom_natural_right := fun _ f ↦
        Functor.LaxMonoidal.μ_natural_right e.box _ ((CategoryTheory.Prod.swap _ _).map f)
      associativity := fun _ _ _ ↦ Functor.LaxMonoidal.associativity e.box _ _ _
      left_unitality := fun _ ↦ Functor.LaxMonoidal.left_unitality e.box _
      right_unitality := fun _ ↦ Functor.LaxMonoidal.right_unitality e.box _ }

/-- A Deligne product with its two factors exchanged. -/
def flipProduct : FiniteTensorCat.ExternalProduct C' C P where
  box := CategoryTheory.Prod.swap C'.carrier C.carrier ⋙ e.box
  monoidal := swapBoxMonoidal e
  isDeligneProduct := e.isDeligneProduct.flip

end

section

variable {k : Type} [Field k] {C C' P : FiniteTensorCat.{0, 0, 1} k}

/-- Isomorphic Deligne products of finite tensor categories have as a product of regular
bimodule categories the regular bimodule category: the identity bimodule categories join the
pairs of the two products. -/
def regularOfIso
    (e e' : FiniteTensorCat.ExternalProduct C C' P) (ψ : e'.box ≅ e.box) [ψ.hom.IsMonoidal] :
    FiniteBimoduleCat.ExternalProduct e e' (FiniteTensorCat.regularBimodule k C)
      (FiniteTensorCat.regularBimodule k C') (FiniteTensorCat.regularBimodule k P) where
  box := e.box
  isDeligneProduct := e.isDeligneProduct
  leftIso c m := (Functor.Monoidal.μIso e.box c m :)
  leftIso_naturality := fun {_ _} f {_ _} g =>
    (Functor.LaxMonoidal.μ_natural e.box f g :)
  leftIso_assoc c c' m := (Functor.LaxMonoidal.associativity e.box c c' m :)
  leftIso_unit m := ((Functor.LaxMonoidal.left_unitality e.box m).symm :)
  rightIso m d := (whiskerLeftIso (e.box.obj m) (ψ.app d) ≪≫ Functor.Monoidal.μIso e.box m d :)
  rightIso_naturality := fun {m m'} g {d d'} f => by
    change C.carrier × C'.carrier at m m'
    change m ⟶ m' at g
    change (e.box.map g ⊗ₘ e'.box.map f) ≫ e.box.obj m' ◁ ψ.hom.app d' ≫ μ e.box m' d' =
      (e.box.obj m ◁ ψ.hom.app d ≫ μ e.box m d) ≫ e.box.map (g ⊗ₘ f)
    simp only [Category.assoc]
    rw [← μ_natural, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, ψ.hom.naturality, Category.comp_id, Category.id_comp]
  rightIso_assoc m d d' := by
    change C.carrier × C'.carrier at m
    change e.box.obj m ◁ μ e'.box d d' ≫
        (e.box.obj m ◁ ψ.hom.app (d ⊗ d') ≫ μ e.box m (d ⊗ d')) ≫
          e.box.map (α_ m d d').inv =
      (α_ (e.box.obj m) (e'.box.obj d) (e'.box.obj d')).inv ≫
        (e.box.obj m ◁ ψ.hom.app d ≫ μ e.box m d) ▷ e'.box.obj d' ≫
          e.box.obj (m ⊗ d) ◁ ψ.hom.app d' ≫ μ e.box (m ⊗ d) d'
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      NatTrans.IsMonoidal.tensor (τ := ψ.hom), MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.LaxMonoidal.associativity_inv, comp_whiskerRight_assoc]
    rw [← whisker_exchange_assoc, tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]
  rightIso_unit m := by
    change C.carrier × C'.carrier at m
    change e.box.obj m ◁ ε e'.box ≫
        (e.box.obj m ◁ ψ.hom.app (𝟙_ _) ≫ μ e.box m (𝟙_ _)) ≫ e.box.map (ρ_ m).hom =
      (ρ_ (e.box.obj m)).hom
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      NatTrans.IsMonoidal.unit (τ := ψ.hom), Functor.LaxMonoidal.right_unitality]
  middle c m d := by
    change C.carrier × C'.carrier at c m
    change μ e.box c m ▷ e'.box.obj d ≫
        (e.box.obj (c ⊗ m) ◁ ψ.hom.app d ≫ μ e.box (c ⊗ m) d) ≫ e.box.map (α_ c m d).hom =
      (α_ (e.box.obj c) (e.box.obj m) (e'.box.obj d)).hom ≫
        e.box.obj c ◁ (e.box.obj m ◁ ψ.hom.app d ≫ μ e.box m d) ≫ μ e.box c (m ⊗ d)
    rw [Category.assoc, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ← associator_naturality_right_assoc, ← Functor.LaxMonoidal.associativity]

end

/-- The exchange of the two points of `⟨2⟩`. -/
def exchangePoints : SegalGamma.mk 2 ⟶ SegalGamma.mk 2 :=
  ⟨fun i : Fin 2 ↦ some (Fin.rev i)⟩

section

open Canon.UnitVect

variable {k : Type} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}

/-- The colour of two points with the points exchanged. -/
def exchangePart : Option TwoPart → Option TwoPart
  | none => none
  | some .fst => some .snd
  | some .snd => some .fst
  | some .both => some .both

/-- Exchanging the points exchanges the factors of the collage of a colour. -/
theorem twoCollage_exchange : ∀ c : Option TwoPart,
    twoCollage A B C (exchangePart c) = twoCollage B A C c
  | none => rfl
  | some .fst => rfl
  | some .snd => rfl
  | some .both => rfl

variable (Φ : CollageProduct A B C) {t u v tu uv w' : Option TwoPart}

/-- Exchanging the points takes the products of splittings to those of the exchanged product. -/
theorem twoProd_exchange
    (q : TwoSplit (exchangePart t) (exchangePart u) (exchangePart w'))
    (p : TwoSplit t u w') : HEq (twoProd Φ q) (twoProd Φ.flip p) := by
  cases p with
  | left =>
    rcases u with _ | _ | _ | _ <;> (cases q; rfl)
  | right p =>
    cases p <;> (cases q; rfl)
  | pair => cases q; rfl
  | swap => cases q; rfl

/-- The unit of the empty colour is not changed. -/
theorem twoOne_exchange (hc : t = none) (hc' : exchangePart t = none) :
    HEq (twoOne A B C hc') (twoOne B A C hc) := by
  subst hc
  rfl

/-- Exchanging the points takes associativity to that of the exchanged product. -/
theorem twoα_exchange {i j : P} (h : i ≤ j)
    (q₁ : TwoSplit (exchangePart t) (exchangePart u) (exchangePart tu))
    (q₂ : TwoSplit (exchangePart tu) (exchangePart v) (exchangePart w'))
    (q₃ : TwoSplit (exchangePart u) (exchangePart v) (exchangePart uv))
    (q₄ : TwoSplit (exchangePart t) (exchangePart uv) (exchangePart w'))
    (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w') (p₃ : TwoSplit u v uv)
    (p₄ : TwoSplit t uv w') :
    HEq (twoα Φ q₁ q₂ q₃ q₄ h) (twoα Φ.flip p₁ p₂ p₃ p₄ h) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  all_goals first
    | (cases q₁; cases q₂; cases q₃; cases q₄; rfl)
    | (rename Option TwoPart => c; rcases c with _ | _ | _ | _ <;>
        (cases q₁; cases q₂; cases q₃; cases q₄; rfl))
    | (rename TwoPart => p; cases p <;> (cases q₁; cases q₂; cases q₃; cases q₄; rfl))

/-- Exchanging the points takes symmetry to that of the exchanged product. -/
theorem twoσ_exchange {i j : P} (h : i ≤ j)
    (q₁ : TwoSplit (exchangePart t) (exchangePart u) (exchangePart w'))
    (q₂ : TwoSplit (exchangePart u) (exchangePart t) (exchangePart w'))
    (p₁ : TwoSplit t u w') (p₂ : TwoSplit u t w') :
    HEq (twoσ Φ q₁ q₂ h) (twoσ Φ.flip p₁ p₂ h) := by
  cases p₁ <;> cases p₂
  all_goals first
    | (cases q₁; cases q₂; rfl)
    | (rename TwoPart => p; cases p <;> (cases q₁; cases q₂; rfl))

/-- Exchanging the points takes the unit isomorphism to that of the exchanged product. -/
theorem twoυ_exchange {i j : P} (h : i ≤ j) (ht : t = none) (ht' : exchangePart t = none)
    (q : TwoSplit (exchangePart t) (exchangePart u) (exchangePart u))
    (p : TwoSplit t u u) : HEq (twoυ Φ ht' q h) (twoυ Φ.flip ht p h) := by
  subst ht
  cases p with
  | left => rcases u with _ | _ | _ | _ <;> (cases q; rfl)

end

section

open Canon.LevelData

open UnitVect

variable {k : Type} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}

/-- The colour of the preimage of a subset under the exchange of the points. -/
theorem twoColour_exchangePoints (S : Fin 2 → Bool) :
    twoColour ((SegalGamma.colour exchangePoints).toFun S) = exchangePart (twoColour S) := by
  change twoValue (S 1) (S 0) = exchangePart (twoValue (S 0) (S 1))
  cases S 0 <;> cases S 1 <;> rfl

/-- Restricted along the exchange of the points, the diagram of a product is that of the
exchanged product. -/
theorem pullback_exchange_ofProduct (Φ : CollageProduct A B C) :
    (ofProduct Φ).pullback (SegalGamma.colour exchangePoints) OrderHom.id = ofProduct Φ.flip := by
  have e := twoColour_exchangePoints
  refine ext_of_heq (fun S ↦ ?_) (fun {T U W} s ↦ ?_) (fun {S} hS ↦ ?_)
    (fun {T U V TU UV W} h₁ h₂ h₃ h₄ _ _ h ↦ ?_) (fun {T U W} h₁ h₂ _ _ h ↦ ?_)
    (fun {E S} hE h₁ _ _ h ↦ ?_)
  · change (twoCollage A B C (twoColour ((SegalGamma.colour exchangePoints).toFun S))).restrict
      OrderHom.id = twoCollage B A C (twoColour S)
    rw [e S]
    exact twoCollage_exchange _
  · change HEq (twoProd Φ (TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum s)))
      (twoProd Φ.flip (TwoSplit.ofSum s))
    have q := TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum s)
    generalize TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum s) = q'
    revert q'
    rw [e T, e U, e W]
    exact fun q' ↦ twoProd_exchange Φ q' _
  · change HEq (twoOne A B C (twoColour_eq_none ((SegalGamma.colour exchangePoints).map_empty hS)))
      (twoOne B A C (twoColour_eq_none hS))
    generalize twoColour_eq_none ((SegalGamma.colour exchangePoints).map_empty hS) = hc'
    revert hc'
    rw [e S]
    exact fun hc' ↦ twoOne_exchange (twoColour_eq_none hS) hc'
  · change HEq
      (twoα Φ (TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₁))
        (TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₂))
        (TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₃))
        (TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₄)) h)
      (twoα Φ.flip (TwoSplit.ofSum h₁) (TwoSplit.ofSum h₂) (TwoSplit.ofSum h₃)
        (TwoSplit.ofSum h₄) h)
    generalize TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₁) = q₁,
      TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₂) = q₂,
      TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₃) = q₃,
      TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₄) = q₄
    revert q₁ q₂ q₃ q₄
    rw [e T, e U, e V, e TU, e UV, e W]
    exact fun q₁ q₂ q₃ q₄ ↦ twoα_exchange Φ h q₁ q₂ q₃ q₄ _ _ _ _
  · change HEq (twoσ Φ (TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₁))
        (TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₂)) h)
      (twoσ Φ.flip (TwoSplit.ofSum h₁) (TwoSplit.ofSum h₂) h)
    generalize TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₁) = q₁,
      TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₂) = q₂
    revert q₁ q₂
    rw [e T, e U, e W]
    exact fun q₁ q₂ ↦ twoσ_exchange Φ h q₁ q₂ _ _
  · change HEq (twoυ Φ (twoColour_eq_none ((SegalGamma.colour exchangePoints).map_empty hE))
        (TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₁)) h)
      (twoυ Φ.flip (twoColour_eq_none hE) (TwoSplit.ofSum h₁) h)
    generalize twoColour_eq_none ((SegalGamma.colour exchangePoints).map_empty hE) = hc',
      TwoSplit.ofSum ((SegalGamma.colour exchangePoints).map_sum h₁) = q
    revert hc' q
    rw [e E, e S]
    exact fun hc' q ↦ twoυ_exchange Φ h _ hc' q _

end

open LevelCondition TensorMoritaDiagram in
/-- A map of pointed sets takes a constant string to the constant string at the pullback. -/
theorem restrGamma_constString {k : Type} [Field k] {C : LevelCondition k} {m m' a b : ℕ}
    (f : SegalGamma.mk m ⟶ SegalGamma.mk m')
    (L : C.Obj m (Fin ((SimplexCategory.mk a).len + 1))) :
    (C.stringDiagram.restrGamma f a b).obj (constString L) =
      constString (L.pullback (SegalGamma.colour f) OrderHom.id) :=
  restrictStrings_constString L _ _ _

open LevelCondition TensorMoritaDiagram in
/-- The exchange of the two points takes the pair of a Deligne product to that of the product
with exchanged factors. -/
theorem moritaPair_exchange {k : Type} [Field k]
    {C C' P : FiniteTensorCat.{0, 0, 1} k} (e : FiniteTensorCat.ExternalProduct C C' P) :
    ((moritaStrings k).restrGamma exchangePoints 0 0).obj e.moritaPair =
        (flipProduct e).moritaPair :=
  (restrGamma_constString exchangePoints e.moritaPairLevel).trans (congrArg constString
    (Subtype.ext (pullback_exchange_ofProduct e.collageProduct) :
      e.moritaPairLevel.pullback (SegalGamma.colour exchangePoints) OrderHom.id =
        (flipProduct e).moritaPairLevel))

open MultiSimplicialSpace in
/-- A map of diagrams over finite pointed sets commutes with the action of a map of pointed sets
on objects. -/
theorem map_levelMap_of_levelMap {n : ℕ} {X Z : GammaSpace.{0} n} (ψ : X ⟶ Z)
    {m l : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk l) {x : (X.level m).Object}
    {y : (X.level l).Object} (h : Object.map (X.levelMap g) x = y) :
    Object.map (Z.levelMap g) (Object.map ((Functor.curry.map ψ).app (SegalGamma.mk m)) x) =
      Object.map ((Functor.curry.map ψ).app (SegalGamma.mk l)) y :=
  (congrArg (fun G ↦ Object.map G x) ((Functor.curry.map ψ).naturality g).symm).trans
    (congrArg (Object.map ((Functor.curry.map ψ).app (SegalGamma.mk l))) h)

section

open Canon.TensorMoritaCellData

open MultiSimplicialSpace GammaSpace TensorMoritaDiagram

variable {k : Type} [Field k] {P : TensorMoritaDiagram} (d : TensorMoritaCellData k P)
  {C C' Q : FiniteTensorCat.{0, 0, 1} k} {e : FiniteTensorCat.ExternalProduct C C' Q}
  {e' : FiniteTensorCat.ExternalProduct C' C Q}

/-- If the exchange takes the pair of `e` to that of `e'` in a diagram of strings, it does so in
the space of strings. -/
theorem map_objProdCell_exchange
    (h : (P.restrGamma exchangePoints 0 0).obj (d.objProd e) = d.objProd e') :
    Object.map (P.stringSpace.levelMap exchangePoints) (d.objProdCell e) = d.objProdCell e' :=
  (coreNerve_map_objPoint _ _ _).trans (congrArg objPoint h)

/-- If the exchange takes the pair of `e` to that of `e'` in a diagram of strings, it does so in
the space of the diagram. -/
theorem map_objProd_exchange
    (h : (P.restrGamma exchangePoints 0 0).obj (d.objProd e) = d.objProd e') :
    Object.map (P.moritaSpace.levelMap exchangePoints)
        (Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 2))
          (d.productCells.anchor.objProd e)) =
      Object.map ((Functor.curry.map P.anchoredMap).app (SegalGamma.mk 2))
        (d.productCells.anchor.objProd e') :=
  map_levelMap_of_levelMap P.anchoredMap exchangePoints
    ((map_anchorObj exchangePoints (d.objProdCell e)).trans
      (congrArg anchorObj ((map_objProdCell_exchange d) h)))

omit d in
/-- In the cell data of finite tensor categories the exchange takes the pair of a product to that
of the exchanged product. -/
theorem restrGamma_exchange_objProd [PerfectField k] (e : FiniteTensorCat.ExternalProduct C C' Q) :
    ((moritaStrings k).restrGamma exchangePoints 0 0).obj ((moritaCellData k).objProd e) =
      (moritaCellData k).objProd (flipProduct e) :=
  moritaPair_exchange e

end

open MultiSimplicialSpace GammaSpace in
/-- A map of diagrams over finite pointed sets commutes with the action of a map of pointed sets
on cells of degree one. -/
theorem mapCell₁_levelMap_of_levelMap {n : ℕ} {X Z : GammaSpace.{0} (n + 1)}
    (ψ : X ⟶ Z) {m l : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk l)
    {x : (X.level m).Simplices 1} {y : (X.level l).Simplices 1}
    (h : mapCell₁ (X.levelMap g) x = y) :
    mapCell₁ (Z.levelMap g) (mapCell₁ ((Functor.curry.map ψ).app (SegalGamma.mk m)) x) =
      mapCell₁ ((Functor.curry.map ψ).app (SegalGamma.mk l)) y :=
  (congrArg (fun G ↦ mapCell₁ G x) ((Functor.curry.map ψ).naturality g).symm).trans
    (congrArg (mapCell₁ ((Functor.curry.map ψ).app (SegalGamma.mk l))) h)

end FusionFieldTheory.ZeroUniverse

end
