/-
Tests of the pseudofunctor of homotopy 2-categories of a trifunctor.
-/
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.ConstantSpace
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.StatementNotions.Trifunctor.ArrowValues
import Canon.Lemmas.StatementNotions.Trifunctor.NerveCocycle
import Canon.Lemmas.StatementNotions.Trifunctor.NerveValues
import Canon.StatementNotions.Triequivalence
import Canon.StatementNotions.Trifunctor.HomotopyPseudofunctor
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the pseudofunctor of homotopy 2-categories of a trifunctor

The pseudofunctor has the values of the trifunctor on objects and 1-morphisms, and on classes of
2-morphisms. Its comparisons are the classes of `χ` and `ι`. It is the only pseudofunctor with these
values and comparisons. An equivalence of tricategories gives a biequivalence, so it is bijective on
classes of 2-morphisms.

A function from the morphisms of a category to a preordered monoid gives a trifunctor if it takes
composites to products, up to inequalities in both directions. Its pseudofunctor has the values of
the function, on identities too. So has the trifunctor of such a function on the 1-morphisms of a
3-fold Segal space, and isomorphic 1-morphisms may have different values. A 2-cocycle on a monoid
gives a trifunctor to the tricategory of a commutative group, with one 1-morphism. The comparisons
of its pseudofunctor have the values of the cocycle.
-/

namespace StatementNotions.HomotopyPseudofunctorTests

universe w u v

noncomputable section

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLurie CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram FieldTheoryResults
open HomotopyOneCategory
open scoped Pseudofunctor.StrongTrans

/-- A reading of edges takes the composite of a string to the value of the string. -/
theorem composeIso_fold {X : NUpleSimplicialSpace.{w} 3} {hX : IsNFoldSegal X} {W : Type u}
    [Bicategory.{v, v} W] {R : EdgeReading (simplexDiagram (n := 1) hX).toFunctor W}
    {edge : ∀ a b, level (simplexDiagram (n := 1) hX).toFunctor (pair a b) ⥤ (R.obj a ⟶ R.obj b)}
    (he : ∀ a b, edge a b = R.edge a b)
    {glue : ∀ {a b c} (τ : level (simplexDiagram (n := 1) hX).toFunctor (triple a b c)),
      (edge a b).obj ((pr _ (edge₀₁ a b c)).obj τ) ≫ (edge b c).obj ((pr _ (edge₁₂ a b c)).obj τ) ≅
        (edge a c).obj ((pr _ (edge₀₂ a b c)).obj τ)}
    (hg : ∀ {a b c} (τ : level (simplexDiagram (n := 1) hX).toFunctor (triple a b c)),
      glue τ ≍ R.glue τ) {a b c : X.Obj}
    (τ : level (simplexDiagram (n := 1) hX).toFunctor (triple a b c)) :
    (composeIso (isSegalDiagram_simplexDiagram (n := 1) hX) edge glue _ _).hom ≫ (edge a c).map
        ((isSegalDiagram_simplexDiagram (n := 1) hX).fold (DiagramMap.selfTriangle a b c) (𝟙 _)
          (𝟙 _)) = (glue τ).hom := by
  obtain ⟨rfl, ⟨⟩⟩ := EdgeReading.eq_of_forall he hg
  rw [R.compIso_fold, R.glueAt_selfTriangle]
  simp [EdgeReading.beside]

/-! ### Comparisons of composites -/

section Unique

variable {B : Type*} [Bicategory B] {D : Type*} [Bicategory D]

/-- The comparison of the composite of two 1-morphisms is given by that of isomorphic ones. -/
theorem mapComp_hom_eq (F : B ⥤ᵖ D) {a b c : B} {f f' : a ⟶ b} (i : f ≅ f') {g g' : b ⟶ c}
    (j : g ≅ g') : (F.mapComp f g).hom =
      F.map₂ (i.hom ▷ g ≫ f' ◁ j.hom) ≫ (F.mapComp f' g').hom ≫
        F.map f' ◁ F.map₂ j.inv ≫ F.map₂ i.inv ▷ F.map g := by
  have h : F.map₂ i.hom ▷ F.map g ≫ F.map₂ i.inv ▷ F.map g = 𝟙 _ := by
    rw [← comp_whiskerRight, ← F.map₂_comp, i.hom_inv_id, F.map₂_id, id_whiskerRight]
  have h' : F.map f' ◁ F.map₂ j.hom ≫ F.map f' ◁ F.map₂ j.inv = 𝟙 _ := by
    rw [← whiskerLeft_comp, ← F.map₂_comp, j.hom_inv_id, F.map₂_id, whiskerLeft_id]
  simp [reassoc_of% h', h]

/-- Pseudofunctors with the same values are equal if their comparisons agree on identities and on
the composites of some 1-morphisms in all isomorphism classes. -/
theorem eq_of_comparisons {F G : B ⥤ᵖ D} (h : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hι : ∀ a, (F.mapId a).inv ≍ (G.mapId a).inv)
    (hχ : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), ∃ (f' : a ⟶ b) (g' : b ⟶ c) (k : a ⟶ c)
      (t : f' ≫ g' ⟶ k), IsIso t ∧ Nonempty (f ≅ f') ∧ Nonempty (g ≅ g') ∧
        (F.mapComp f' g').inv ≫ F.map₂ t ≍ (G.mapComp f' g').inv ≫ G.map₂ t) : F = G := by
  have hF := @mapComp_hom_eq _ _ _ _ F
  have hG := @mapComp_hom_eq _ _ _ _ G
  obtain ⟨P, ι, χ⟩ := F
  obtain ⟨P', ι', χ'⟩ := G
  obtain rfl : P = P' := h
  obtain rfl : ι = ι' := funext fun a => Iso.ext_inv (eq_of_heq (hι a))
  obtain rfl : @χ = @χ' := by
    funext a b c f g
    obtain ⟨f', g', k, t, _, ⟨i⟩, ⟨j⟩, h⟩ := hχ f g
    have h' : χ f' g' = χ' f' g' := Iso.ext_inv ((cancel_mono (P.map₂ t)).1 (eq_of_heq h))
    refine Iso.ext ((hF i j).trans (Eq.trans ?_ (hG i j).symm))
    dsimp
    rw [h']
  rfl

end Unique

/-! ### The values -/

section Values

variable {V : NUpleSimplicialSpace.{w} 3} {hV : IsNFoldSegal V} {K : ConcreteTwoCategory.{u, v}}
  {C : Dicategory K} (E : Trifunctor (homotopyTricategory hV) C.tricategory)

section Arrows

variable {a b : HomotopyBicategory V hV}

/-- A 1-morphism of `V`, as an object of the bicategory of 1-morphisms from `a` to `b`. -/
abbrev arrow (f : a ⟶ b) : (homotopyTricategory hV).obj (op (pair a.obj b.obj)) :=
  ((Simplices.classes hV (pair a.obj b.obj)).obj f).as

/-- The values of the 1-morphisms from `a` to `b`. -/
abbrev value (a b : HomotopyBicategory V hV) :
    (homotopyTricategory hV).obj (op (pair a.obj b.obj)) ⥤ᵖ
      C.tricategory.Hom (E.obj a.obj) (E.obj b.obj) :=
  E.hom (pair a.obj b.obj) (i := 0) (j := 1) (Fin.zero_le 1)

/-- **Objects and 1-morphisms have the values of the trifunctor.** -/
theorem map_eq (f : a ⟶ b) :
    E.homotopyPseudofunctor.obj a = ⟨E.obj a.obj⟩ ∧
      E.homotopyPseudofunctor.map f = ⟨(value E a b).obj (arrow f)⟩ :=
  ⟨rfl, rfl⟩

/-- **The class of a 2-morphism goes to the class of its value.** -/
theorem map₂_eq {f g : a ⟶ b} {η : f ⟶ g} {x : arrow f ⟶ arrow g}
    (h : (Simplices.classes hV (pair a.obj b.obj)).map η = homMk x) :
    E.homotopyPseudofunctor.map₂ η = homMk ((value E a b).map x) :=
  congrArg (HomotopyOneCategory.map (value E a b)).map h

end Arrows

section Strings

variable {a b c : V.Obj}

/-- The strings of two 1-morphisms from `a` over `b` to `c`, with their composite. -/
abbrev Strings (hV : IsNFoldSegal V) (a b c : V.Obj) : Type w :=
  level (simplexDiagram (n := 1) hV).toFunctor (triple a b c)

variable (τ : Strings hV a b c)

/-- The first 1-morphism of a string. -/
abbrev first : (⟨a⟩ : HomotopyBicategory V hV) ⟶ ⟨b⟩ := (pr _ (edge₀₁ a b c)).obj τ

/-- The second 1-morphism of a string. -/
abbrev second : (⟨b⟩ : HomotopyBicategory V hV) ⟶ ⟨c⟩ := (pr _ (edge₁₂ a b c)).obj τ

/-- The composite that a string contains. -/
abbrev long : (⟨a⟩ : HomotopyBicategory V hV) ⟶ ⟨c⟩ := (pr _ (edge₀₂ a b c)).obj τ

/-- The composite of the two 1-morphisms of a string is isomorphic to the one that it contains. -/
def toLong : first τ ≫ second τ ⟶ long τ :=
  (isSegalDiagram_simplexDiagram (n := 1) hV).fold (DiagramMap.selfTriangle a b c) (𝟙 _) (𝟙 _)

/-- In a string the comparison of composites is the value of the string. -/
theorem composite_eq : (composeIso (isSegalDiagram_simplexDiagram (n := 1) hV) E.arrows E.composite
    (first τ) (second τ)).hom ≫ (E.arrows a c).map (toLong τ) = (E.composite τ).hom :=
  composeIso_fold (R := E.homotopyReading.toEdgeReading) E.arrows_eq
    (fun τ => heq_of_eq (E.composite_eq τ)) τ

/-- **The comparison of composites is the class of `χ`.** -/
theorem heq_mapComp : (E.homotopyPseudofunctor.mapComp (first τ) (second τ)).inv ≫
      E.homotopyPseudofunctor.map₂ (toLong τ) ≍
    homMk ((E.χ (triple a b c) (Fin.zero_le (1 : Fin 3)) (show (1 : Fin 3) ≤ 2 by decide)).hom.app
      ((Simplices.classes hV (triple a b c)).obj τ).as) :=
  (heq_of_eq (composite_eq E τ)).trans (E.homotopyReading.heq_composite τ)

/-- **The comparison of identities is the class of `ι`.** -/
theorem heq_mapId (a : HomotopyBicategory V hV) : (E.homotopyPseudofunctor.mapId a).inv ≍
    homMk ((E.ι (pair a.obj a.obj) 0).hom.app (arrow (𝟙 a))) :=
  comp_eqToHom_heq _ (E.homotopyReading.edge_unitObj (HomotopyBicategory.basePoint hV) a.obj)

end Strings

/-- **The values and the comparisons determine the pseudofunctor.** -/
theorem eq_homotopyPseudofunctor
    {F : Bicat.of (HomotopyBicategory V hV) ⥤ᵖ HomotopyTwoCategory C}
    (h : F.toPrelaxFunctor = E.homotopyPseudofunctor.toPrelaxFunctor)
    (hχ : ∀ {a b c : V.Obj} (τ : Strings hV a b c),
      (F.mapComp (first τ) (second τ)).inv ≫ F.map₂ (toLong τ) ≍
        homMk ((E.χ (triple a b c) (Fin.zero_le (1 : Fin 3))
          (show (1 : Fin 3) ≤ 2 by decide)).hom.app
            ((Simplices.classes hV (triple a b c)).obj τ).as))
    (hι : ∀ a : HomotopyBicategory V hV, (F.mapId a).inv ≍
      homMk ((E.ι (pair a.obj a.obj) 0).hom.app (arrow (𝟙 a)))) :
    F = E.homotopyPseudofunctor :=
  eq_of_comparisons h (fun a => (hι a).trans (heq_mapId E a).symm) fun f g =>
    let hP := isSegalDiagram_simplexDiagram (n := 1) hV
    let e := (chosenPair hP f g).symm
    ⟨_, _, _, toLong (chosenSimplex hP f g), inferInstanceAs (IsIso (hP.fold _ (𝟙 _) (𝟙 _))),
      ⟨(CategoryTheory.Prod.fst _ _).mapIso e⟩, ⟨(CategoryTheory.Prod.snd _ _).mapIso e⟩,
      (hχ _).trans (heq_mapComp E _).symm⟩

/-- **An equivalence of tricategories gives a biequivalence.** -/
theorem isBiequivalence (hc : IsCompleteNFoldSegal V) (hE : E.IsTriequivalence) :
    E.homotopyPseudofunctor.IsBiequivalence := by
  refine ⟨fun c => ?_, fun a b => ?_⟩
  · obtain ⟨a, f, g, h, h'⟩ := hE.exists_areEquivalent c.cell
    obtain ⟨η⟩ := nonempty_iso_iff_equivalent.2 h
    obtain ⟨ε⟩ := (nonempty_iso_iff_equivalent
      (B := HomBicategory C c.cell c.cell)).2 h'
    exact ⟨⟨a⟩, ⟨Equivalence.mkOfAdjointifyCounit
      (f := (⟨f⟩ : (⟨E.obj a⟩ : HomotopyTwoCategory C) ⟶ c)) (g := ⟨g⟩) η.symm ε⟩⟩
  · have h₁ : (Simplices.classes hV (pair a.obj b.obj)).IsEquivalence :=
      isEquivalence_componentFunctor (n := 0) (isCompleteNFoldSegal_homSpace hc a.obj b.obj)
    have h₂ := isEquivalence_map _ (hE.isEquivalence_hom a.obj b.obj).isBiequivalence
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

/-- **An equivalence of tricategories is bijective on classes of 2-morphisms.** -/
theorem map₂_bijective (hc : IsCompleteNFoldSegal V) (hE : E.IsTriequivalence)
    {a b : HomotopyBicategory V hV} (f g : a ⟶ b) :
    Function.Bijective fun η : f ⟶ g => E.homotopyPseudofunctor.map₂ η :=
  have h := (isBiequivalence E hc hE).2 a b
  ⟨fun _ _ e => h.faithful.map_injective e, fun η => h.full.map_surjective η⟩

end Values

/-! ### Functions on the morphisms of a category -/

section Functions

open NerveValues Ordered

variable {C : Type} [SmallCategory C] {M : Type} [Monoid M] [Preorder M] [MulLeftMono M]
  [MulRightMono M] (φ : ∀ {a b : C}, (a ⟶ b) → M)
  (map_id : ∀ a : C, AntisymmRel (· ≤ ·) 1 (φ (𝟙 a)))
  (map_comp : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
    AntisymmRel (· ≤ ·) (φ f * φ g) (φ (f ≫ g)))

/-- **A function on the morphisms of a category, as a trifunctor from its nerve to a preordered
monoid, gives the function back.** -/
theorem element_map
    {a b : HomotopyBicategory (nerveThree C) (isNFoldSegal_nerve_extension C)} (f : a ⟶ b) :
    element ((trifunctor _ φ map_id map_comp).homotopyPseudofunctor.map f).as =
      φ (chain (arrow f)).hom :=
  rfl

end Functions

/-! ### Functions on the 1-morphisms of a Segal space -/

section Arrows

open ArrowValues hiding arrow
open Ordered

/-- **A function on the 1-morphisms of a 3-fold Segal space, as a trifunctor to a preordered monoid,
gives the function back.** -/
theorem element_map_arrow {V : NUpleSimplicialSpace.{0} 3} {hV : IsNFoldSegal V} {M : Type}
    [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M] {φ : ∀ v, Arrow hV v → M}
    (hφ : IsMultiplicative φ) {a b : HomotopyBicategory V hV} (f : a ⟶ b) :
    element ((ArrowValues.trifunctor hφ).homotopyPseudofunctor.map f).as = φ _ (arrow f) :=
  apply_arrow_self φ _

/-- **Isomorphic 1-morphisms may have different values.** -/
theorem exists_iso_and_map_ne :
    ∃ (V : NUpleSimplicialSpace.{0} 3) (hV : IsNFoldSegal V)
      (K : ConcreteTwoCategory.{0, 0}) (C : Dicategory K)
      (E : Trifunctor (homotopyTricategory hV) C.tricategory) (a b : HomotopyBicategory V hV)
      (f g : a ⟶ b), Nonempty (f ≅ g) ∧
        E.homotopyPseudofunctor.map f ≠ E.homotopyPseudofunctor.map g := by
  classical
  have := kanComplex_nerve_codiscrete Bool
  let hV := isNFoldSegal_const 3 (nerve (Codiscrete Bool))
  let a : HomotopyBicategory _ hV := ⟨nerveEquiv.symm (Codiscrete.mk true)⟩
  obtain ⟨f, i, hf⟩ := exists_iso_id_and_ne (n := 1) (hX := hV)
    (π₀_mk_eq_nerve_codiscrete _ a.obj (nerveEquiv.symm (Codiscrete.mk false)))
    (nerveEquiv.symm.injective.ne fun e => Bool.noConfusion (congrArg Codiscrete.as e))
  let M := Multiplicative (ZMod 2)
  let : Preorder M := .lift fun _ => ()
  have : MulLeftMono M := ⟨fun _ _ _ _ => le_refl ()⟩
  have : MulRightMono M := ⟨fun _ _ _ _ => le_refl ()⟩
  let φ (v) (g : Arrow hV v) : M :=
    if (⟨v, g⟩ : Σ v, Arrow hV v) = ⟨_, arrow f⟩ then .ofAdd 1 else 1
  have hφ : IsMultiplicative φ := .of_forall_le φ fun _ _ => le_refl ()
  refine ⟨_, hV, _, _, ArrowValues.trifunctor hφ, a, a, f, 𝟙 a, i, fun e => hf ?_⟩
  have h := (element_map_arrow hφ f).symm.trans ((congrArg (fun D => element D.as) e).trans
    (element_map_arrow hφ (𝟙 a)))
  have h' : (⟨_, arrow f⟩ : Σ v, Arrow hV v) = ⟨_, arrow (𝟙 a)⟩ := by
    by_contra hn
    exact absurd ((if_pos rfl).symm.trans (h.trans (if_neg (Ne.symm hn))))
      (by decide : (.ofAdd 1 : M) ≠ 1)
  exact congrArg (fun g : HomotopyBicategory _ _ => HomotopyBicategory.homMk g.obj)
    (eq_of_heq (Sigma.mk.inj h').2)

end Arrows

/-! ### Cocycles on a monoid -/

section Cocycles

open NerveCocycle NerveValues HomotopyTwoCategory

variable {G : Type} [Monoid G] {A : Type} [CommGroup A] (c : G → G → A)
  (hc : ∀ x y z, c x y * c (x * y) z = c y z * c x (y * z))
  {x y z : HomotopyBicategory _ (isNFoldSegal_nerve_extension (SingleObj Gᵐᵒᵖ))}

/-- **The comparison of composites for the trifunctor of a 2-cocycle `c` has the values of `c`.** -/
theorem label_mapComp (f : x ⟶ y) (g : y ⟶ z) :
    label ((trifunctor c hc _).homotopyPseudofunctor.mapComp f g).inv =
      c (elementOf f) (elementOf g) :=
  label_compositeComparison c hc f g

/-- **The comparison of identities has the value `(c 1 1)⁻¹`.** -/
theorem label_mapId :
    label ((trifunctor c hc _).homotopyPseudofunctor.mapId x).inv = (c 1 1)⁻¹ :=
  label_identityComparison c hc x.obj

end Cocycles

end

end StatementNotions.HomotopyPseudofunctorTests
