import Canon.TensorCat.GCentre.Structure
import Canon.TensorCat.GCentre.Sanity
import Canon.Lemmas.TensorCat.GCentre.CrossingExists
import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.Lemmas.TensorCat.GCrossed.OfBraided

/-!
# Tests for the canonical structure on the centre of a graded category

* The canonical structure exists for graded vector spaces of a finite group
  (`exists_isGCentreStructure_vecG`); in a canonical structure a line keeps its degree
  (`component_lift`), the action conjugates the degrees (`component_action`), and the braiding of
  an object of degree `1` is its inverse half-braiding (`braiding_degree_one`).
* In the orientation of the source, with the crossing `φ_g = T_{g⁻¹}`, a canonical structure
  has an enhanced braiding `A ⊗ V ≅ V ⊗ φ_g A` that extends the half-braidings and is inverse to
  the crossed braiding (`exists_enhancedBraiding`), and for a fusion category any two canonical
  structures have isomorphic crossings, compatibly with the braidings, the monoidal structures
  and the composition isomorphisms (`exists_iso_of_isGCentreStructure`).
* A structure that puts every half-braiding in degree `1` is not the canonical one
  (`exists_not_isGCentreStructure`).
-/

noncomputable section

namespace TensorCat.GCentreStructureSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open GCentreSanity (isEquivalence_forget_vecG)

universe w w' v u

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C}

/-- In a canonical structure the crossed braiding of an object of degree `1` is the inverse of
its half-braiding with it. -/
theorem braiding_degree_one {S : BraidedGCrossed k G γ.GCentre} (hS : γ.IsGCentreStructure S)
    (B : γ.GCentre) (hB : S.grading.component 1 B) (hB' : γ.component 1 B.1) (A : γ.GCentre) :
    (S.trivialBraiding B hB A).hom.f = (A.2.β B.1 hB').inv := by
  obtain ⟨-, e, -, -, h3, h4, -⟩ := hS
  change (S.braiding 1 B hB A).hom.f ≫ (S.action.unitIso.hom.app A).f ▷ B.1 = _
  rw [h3 1 B hB hB' A]
  exact h4 B.1 hB' A

/-- In a canonical structure the crossing of degree `g` sends objects of degree `h` to objects
of degree `g * h * g⁻¹`. -/
theorem component_action {S : BraidedGCrossed k G γ.GCentre} (hS : γ.IsGCentreStructure S)
    (g h : G) (A : γ.GCentre) (hA : γ.component h A.1) :
    γ.component (g * h * g⁻¹) ((S.action.F g).obj A).1 :=
  (hS.1 _ _).1 (S.map_component g h A ((hS.1 _ _).2 hA))

/-- The isomorphisms of a canonical structure at a tensor product, for degrees with product
`m`. -/
theorem enhanced_tensor (S : BraidedGCrossed k G γ.GCentre)
    (e : ∀ g (V : C), γ.component g V → ∀ A : γ.GCentre,
      V ⊗ A.1 ≅ ((S.action.F g).obj A).1 ⊗ V)
    (h6 : ∀ g h (V W : C) (hV : γ.component g V) (hW : γ.component h W) (A : γ.GCentre),
      (α_ V W A.1).inv ≫ (e (g * h) (V ⊗ W) (γ.tensor_mem hV hW) A).hom ≫
          ((S.action.γ g h).inv.app A).f ▷ (V ⊗ W) ≫
            (α_ ((S.action.F g).obj ((S.action.F h).obj A)).1 V W).inv =
        V ◁ (e h W hW A).hom ≫ (α_ V ((S.action.F h).obj A).1 W).inv ≫
          (e g V hV ((S.action.F h).obj A)).hom ▷ W)
    {g h m : G} (hm : g * h = m) (V W : C) (hV : γ.component g V) (hW : γ.component h W)
    (hVW : γ.component m (V ⊗ W)) (A : γ.GCentre) :
    (e m (V ⊗ W) hVW A).hom = (α_ V W A.1).hom ≫ V ◁ (e h W hW A).hom ≫
      (α_ V ((S.action.F h).obj A).1 W).inv ≫ (e g V hV ((S.action.F h).obj A)).hom ▷ W ≫
        ((S.action.γ g h).hom.app A ≫
          eqToHom (congrArg (fun n => (S.action.F n).obj A) hm)).f ▷ V ▷ W ≫
            (α_ ((S.action.F m).obj A).1 V W).hom := by
  subst hm
  have cancel : ∀ {P Q : C} (f : P ⟶ Q) (f' : Q ⟶ P), f ≫ f' = 𝟙 P →
      f ▷ (V ⊗ W) ≫ (α_ Q V W).inv ≫ f' ▷ V ▷ W ≫ (α_ P V W).hom = 𝟙 _ := fun f f' hf => by
    rw [associator_naturality_left, Iso.inv_hom_id_assoc, ← comp_whiskerRight, hf,
      id_whiskerRight]
  have hγ' : ((S.action.γ g h).inv.app A).f ≫ ((S.action.γ g h).hom.app A ≫
      eqToHom (congrArg (fun n => (S.action.F n).obj A) (rfl : g * h = g * h))).f = 𝟙 _ :=
    congrArg (fun m => m.f) ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (Iso.inv_hom_id_app (S.action.γ g h) A))
  let J : ((S.action.F g).obj ((S.action.F h).obj A)).1 ⟶ ((S.action.F (g * h)).obj A).1 :=
    ((S.action.γ g h).hom.app A ≫
      eqToHom (congrArg (fun n => (S.action.F n).obj A) (rfl : g * h = g * h))).f
  let J' : ((S.action.F (g * h)).obj A).1 ⟶ ((S.action.F g).obj ((S.action.F h).obj A)).1 :=
    ((S.action.γ g h).inv.app A).f
  have k : (α_ V W A.1).inv ≫ (e (g * h) (V ⊗ W) hVW A).hom ≫ J' ▷ (V ⊗ W) ≫ (α_ _ V W).inv =
      V ◁ (e h W hW A).hom ≫ (α_ V ((S.action.F h).obj A).1 W).inv ≫
        (e g V hV ((S.action.F h).obj A)).hom ▷ W := h6 g h V W hV hW A
  show _ = (α_ V W A.1).hom ≫ V ◁ (e h W hW A).hom ≫
      (α_ V ((S.action.F h).obj A).1 W).inv ≫ (e g V hV ((S.action.F h).obj A)).hom ▷ W ≫
        J ▷ V ▷ W ≫ (α_ _ V W).hom
  rw [← reassoc_of% k, Iso.hom_inv_id_assoc, cancel J' J hγ', Category.comp_id]

/-- The isomorphisms of a canonical structure, as crossings of the objects of the centre. -/
def crossingOfEnhanced (S : BraidedGCrossed k G γ.GCentre)
    (e : ∀ g (V : C), γ.component g V → ∀ A : γ.GCentre,
      V ⊗ A.1 ≅ ((S.action.F g).obj A).1 ⊗ V)
    (h1 : ∀ g (V V' : C) (hV : γ.component g V) (hV' : γ.component g V') (f : V ⟶ V')
      (A : γ.GCentre),
      f ▷ A.1 ≫ (e g V' hV' A).hom = (e g V hV A).hom ≫ ((S.action.F g).obj A).1 ◁ f)
    (h2 : ∀ g (V : C) (hV : γ.component g V) (A B : γ.GCentre) (f : A ⟶ B),
      V ◁ f.f ≫ (e g V hV B).hom = (e g V hV A).hom ≫ ((S.action.F g).map f).f ▷ V)
    (h4 : ∀ (V : C) (hV : γ.component 1 V) (A : γ.GCentre),
      (e 1 V hV A).hom ≫ (S.action.unitIso.hom.app A).f ▷ V = (A.2.β V hV).inv)
    (h6 : ∀ g h (V W : C) (hV : γ.component g V) (hW : γ.component h W) (A : γ.GCentre),
      (α_ V W A.1).inv ≫ (e (g * h) (V ⊗ W) (γ.tensor_mem hV hW) A).hom ≫
          ((S.action.γ g h).inv.app A).f ▷ (V ⊗ W) ≫
            (α_ ((S.action.F g).obj ((S.action.F h).obj A)).1 V W).inv =
        V ◁ (e h W hW A).hom ≫ (α_ V ((S.action.F h).obj A).1 W).inv ≫
          (e g V hV ((S.action.F h).obj A)).hom ▷ W)
    (g : G) (A : γ.GCentre) : Grading.Crossing γ g A where
  pt := (S.action.F g).obj A
  e W hW := e g W hW A
  natural hW hW' f := h1 g _ _ hW hW' f A
  tensor_right W Y hW hY hWY := by
    rw [enhanced_tensor S e h6 (mul_one g) W Y hW hY hWY A, GroupAction.γ_app_one,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    refine congrArg ((α_ W Y A.1).hom ≫ ·) ?_
    rw [← comp_whiskerRight_assoc (e g W hW _).hom,
      ← h2 g W hW _ _ (S.action.unitIso.hom.app A), comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h4]
    rfl
  tensor_left X W hX hW hXW := by
    rw [enhanced_tensor S e h6 (one_mul g) X W hX hW hXW A,
      ← GroupAction.unitIso_hom_app_F]
    refine congrArg (fun m => (α_ X W A.1).hom ≫ X ◁ (e g W hW A).hom ≫
      (α_ X ((S.action.F g).obj A).1 W).inv ≫ m) ?_
    rw [← comp_whiskerRight_assoc, h4]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Two hexagons and isomorphisms between their corners give the square of the tensor
structures. -/
theorem tensor_square {A B V P P' Q Q' X X' : C} (eA : V ⊗ A ⟶ P ⊗ V) (eA' : V ⊗ A ⟶ P' ⊗ V)
    (eB : V ⊗ B ⟶ Q ⊗ V) (eB' : V ⊗ B ⟶ Q' ⊗ V) (eX : V ⊗ (A ⊗ B) ⟶ X ⊗ V)
    (eX' : V ⊗ (A ⊗ B) ⟶ X' ⊗ V) (d : X ⟶ P ⊗ Q) (d' : X' ⟶ P' ⊗ Q') (uA : P ⟶ P') (uB : Q ⟶ Q')
    (uX : X ⟶ X')
    (h : (α_ V A B).hom ≫ eX ≫ d ▷ V ≫ (α_ P Q V).hom = eA ▷ B ≫ (α_ P V B).hom ≫ P ◁ eB)
    (h' : (α_ V A B).hom ≫ eX' ≫ d' ▷ V ≫ (α_ P' Q' V).hom =
      eA' ▷ B ≫ (α_ P' V B).hom ≫ P' ◁ eB')
    (hA : eA ≫ uA ▷ V = eA') (hB : eB ≫ uB ▷ V = eB') (hX : eX ≫ uX ▷ V = eX') :
    eX ≫ (d ≫ (uA ⊗ₘ uB)) ▷ V = eX ≫ (uX ≫ d') ▷ V := by
  subst hA hB hX
  rw [← cancel_epi (α_ V A B).hom, ← cancel_mono (α_ P' Q' V).hom]
  calc
    _ = ((α_ V A B).hom ≫ eX ≫ d ▷ V ≫ (α_ P Q V).hom) ≫
        uA ▷ (Q ⊗ V) ≫ P' ◁ uB ▷ V := by
      rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = eA ▷ B ≫ (α_ P V B).hom ≫ (P ◁ eB ≫ uA ▷ (Q ⊗ V)) ≫ P' ◁ uB ▷ V := by
      rw [h]; simp only [Category.assoc]
    _ = (eA ≫ uA ▷ V) ▷ B ≫ (α_ P' V B).hom ≫ P' ◁ (eB ≫ uB ▷ V) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← h']; monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Two products of crossings and isomorphisms between their corners give the square of the
composition isomorphisms. -/
theorem comp_square {A V W P P' R R' R'' T T' : C} (eh : W ⊗ A ⟶ P ⊗ W) (eh' : W ⊗ A ⟶ P' ⊗ W)
    (eg : V ⊗ P ⟶ R ⊗ V) (eg' : V ⊗ P ⟶ R' ⊗ V) (eg'' : V ⊗ P' ⟶ R'' ⊗ V)
    (et : (V ⊗ W) ⊗ A ⟶ T ⊗ (V ⊗ W)) (et' : (V ⊗ W) ⊗ A ⟶ T' ⊗ (V ⊗ W))
    (J : R ⟶ T) (J' : R'' ⟶ T') (uh : P ⟶ P') (ug : R ⟶ R') (Fu : R' ⟶ R'') (ut : T ⟶ T')
    (k : et = (α_ V W A).hom ≫ V ◁ eh ≫ (α_ V P W).inv ≫ eg ▷ W ≫ J ▷ V ▷ W ≫ (α_ T V W).hom)
    (k' : et' = (α_ V W A).hom ≫ V ◁ eh' ≫ (α_ V P' W).inv ≫ eg'' ▷ W ≫ J' ▷ V ▷ W ≫
      (α_ T' V W).hom)
    (hh : eh ≫ uh ▷ W = eh') (hg : eg ≫ ug ▷ V = eg') (nat : V ◁ uh ≫ eg'' = eg' ≫ Fu ▷ V)
    (ht : et ≫ ut ▷ (V ⊗ W) = et') :
    (V ◁ eh ≫ (α_ V P W).inv ≫ eg ▷ W) ≫ (J ≫ ut) ▷ V ▷ W =
      (V ◁ eh ≫ (α_ V P W).inv ≫ eg ▷ W) ≫ (ug ≫ Fu ≫ J') ▷ V ▷ W := by
  subst hh hg
  rw [← cancel_epi (α_ V W A).hom, ← cancel_mono (α_ T' V W).hom]
  calc
    _ = ((α_ V W A).hom ≫ V ◁ eh ≫ (α_ V P W).inv ≫ eg ▷ W ≫ J ▷ V ▷ W ≫ (α_ T V W).hom) ≫
        ut ▷ (V ⊗ W) := by monoidal
    _ = (α_ V W A).hom ≫ V ◁ (eh ≫ uh ▷ W) ≫ (α_ V P' W).inv ≫ eg'' ▷ W ≫ J' ▷ V ▷ W ≫
        (α_ T' V W).hom := by rw [← k, ht, k']
    _ = (α_ V W A).hom ≫ V ◁ eh ≫ (α_ V P W).inv ≫ (V ◁ uh ≫ eg'') ▷ W ≫ J' ▷ V ▷ W ≫
        (α_ T' V W).hom := by monoidal
    _ = _ := by rw [nat]; monoidal

/-- In the source's orientation: with the crossing `φ_g = T_{g⁻¹}` a canonical structure has
isomorphisms `τ : A ⊗ V ≅ V ⊗ φ_g A`, for `V` of degree `g`, natural in both, that are the
half-braidings in degree `1` and, on objects of the centre, inverse to the crossed braiding. -/
theorem exists_enhancedBraiding {S : BraidedGCrossed k G γ.GCentre}
    (hS : γ.IsGCentreStructure S) :
    ∃ τ : ∀ g (V : C), γ.component g V → ∀ A : γ.GCentre,
        A.1 ⊗ V ≅ V ⊗ ((S.action.F g⁻¹).obj A).1,
      (∀ g (V V' : C) (hV : γ.component g V) (hV' : γ.component g V') (f : V ⟶ V')
        (A : γ.GCentre),
        A.1 ◁ f ≫ (τ g V' hV' A).hom =
          (τ g V hV A).hom ≫ f ▷ ((S.action.F g⁻¹).obj A).1) ∧
      (∀ g (V : C) (hV : γ.component g V) (A B : γ.GCentre) (f : A ⟶ B),
        f.f ▷ V ≫ (τ g V hV B).hom =
          (τ g V hV A).hom ≫ V ◁ ((S.action.F g⁻¹).map f).f) ∧
      (∀ (V : C) (hV : γ.component 1 V) (A : γ.GCentre),
        (τ 1 V hV A).hom ≫ V ◁ (eqToHom (congrArg (fun m => (S.action.F m).obj A)
          (inv_one (G := G))) ≫ S.action.unitIso.hom.app A).f = (A.2.β V hV).hom) ∧
      ∀ g (B : γ.GCentre) (hB : S.grading.component g B) (hB' : γ.component g B.1)
        (A : γ.GCentre),
        (τ g B.1 hB' A).hom ≫ (S.braiding g B hB ((S.action.F g⁻¹).obj A)).hom.f ≫
          ((S.action.invCompIso g).hom.app A).f ▷ B.1 = 𝟙 (A.1 ⊗ B.1) := by
  obtain ⟨-, e, h1, h2, h3, h4, -⟩ := hS
  let r : ∀ g (A : γ.GCentre), ((S.action.F g).obj ((S.action.F g⁻¹).obj A)).1 ≅ A.1 :=
    fun g A => (Grading.GCentre.forget γ).mapIso ((S.action.invCompIso g).app A)
  refine ⟨fun g V hV A => whiskerRightIso (r g A).symm V ≪≫
    (e g V hV ((S.action.F g⁻¹).obj A)).symm, ?_, ?_, ?_, ?_⟩
  · intro g V V' hV hV' f A
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    rw [whisker_exchange_assoc, cancel_epi, Iso.comp_inv_eq, Category.assoc,
      h1 g V V' hV hV' f, Iso.inv_hom_id_assoc]
  · intro g V hV A B f
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    have hr : f.f ≫ (r g B).inv =
        (r g A).inv ≫ ((S.action.F g).map ((S.action.F g⁻¹).map f)).f :=
      congrArg (fun m => m.f) ((S.action.invCompIso g).inv.naturality f)
    rw [← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, cancel_epi, Iso.comp_inv_eq,
      Category.assoc, h2 g V hV _ _ ((S.action.F g⁻¹).map f), Iso.inv_hom_id_assoc]
  · intro V hV A
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    have key : ∀ m (hm : m = 1) (hm' : 1 * m = 1),
        (S.action.F 1).map (eqToHom (congrArg (fun m => (S.action.F m).obj A) hm) ≫
          S.action.unitIso.hom.app A) =
        (S.action.γ 1 m).hom.app A ≫
          eqToHom (congrArg (fun m => (S.action.F m).obj A) hm') := by
      intro m hm hm'
      subst hm
      simp [GroupAction.map_unitIso_hom_app, GroupAction.congrIso_hom_app]
    have hr : (r 1 A).hom = ((S.action.F 1).map (eqToHom (congrArg
        (fun m => (S.action.F m).obj A) (inv_one (G := G))) ≫
          S.action.unitIso.hom.app A) ≫ S.action.unitIso.hom.app A).f := by
      rw [key _ inv_one (mul_inv_cancel 1)]
      simp [r, GroupAction.invCompIso, GroupAction.congrIso_hom_app, Grading.GCentre.forget]
    let J : (S.action.F 1⁻¹).obj A ⟶ A := eqToHom (congrArg (fun m => (S.action.F m).obj A)
      (inv_one (G := G))) ≫ S.action.unitIso.hom.app A
    have hn : V ◁ J.f ≫ (e 1 V hV A).hom =
        (e 1 V hV ((S.action.F 1⁻¹).obj A)).hom ≫ ((S.action.F 1).map J).f ▷ V :=
      h2 1 V hV _ _ J
    have hr' : (r 1 A).hom ▷ V = ((S.action.F 1).map J).f ▷ V ≫
        (S.action.unitIso.hom.app A).f ▷ V :=
      (congrArg (· ▷ V) hr).trans (comp_whiskerRight _ _ _)
    have h5 : V ◁ J.f = (e 1 V hV ((S.action.F 1⁻¹).obj A)).hom ≫
        ((S.action.F 1).map J).f ▷ V ≫ (S.action.unitIso.hom.app A).f ▷ V ≫
          (A.2.β V hV).hom := by
      rw [← reassoc_of% hn, reassoc_of% h4 V hV A]
      exact ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)).symm
    refine (cancel_epi ((r 1 A).hom ▷ V)).1 ?_
    refine (hom_inv_whiskerRight_assoc _ _ _).trans ?_
    refine (Iso.inv_comp_eq _).2 (h5.trans ?_)
    rw [hr', Category.assoc]
  · intro g B hB hB' A
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    rw [h3 g B hB hB']
    show (r g A).inv ▷ B.1 ≫ (e g B.1 hB' _).inv ≫ (e g B.1 hB' _).hom ≫
      (r g A).hom ▷ B.1 = _
    rw [Iso.inv_hom_id_assoc, inv_hom_whiskerRight]

/-- Any two canonical structures on the `G`-centre of a fusion category have isomorphic
crossings, by isomorphisms that carry one braiding to the other and respect the tensor structures
and the composition of the crossings. -/
theorem exists_iso_of_isGCentreStructure [RightRigidCategory C] [PivotalCategoryB C]
    (hγ : γ.IsGFusion k) {S S' : BraidedGCrossed k G γ.GCentre}
    (hS : γ.IsGCentreStructure S) (hS' : γ.IsGCentreStructure S') :
    ∃ u : ∀ g, S.action.F g ≅ S'.action.F g,
      (∀ g (B : γ.GCentre) (hB : S.grading.component g B) (hB' : S'.grading.component g B)
        (A : γ.GCentre), (S.braiding g B hB A).hom ≫ (u g).hom.app A ▷ B =
          (S'.braiding g B hB' A).hom) ∧
      (∀ g (A B : γ.GCentre), δ (S.action.F g) A B ≫ ((u g).hom.app A ⊗ₘ (u g).hom.app B) =
        (u g).hom.app (A ⊗ B) ≫ δ (S'.action.F g) A B) ∧
      ∀ g h (A : γ.GCentre), (S.action.γ g h).hom.app A ≫ (u (g * h)).hom.app A =
        (u g).hom.app ((S.action.F h).obj A) ≫ (S'.action.F g).map ((u h).hom.app A) ≫
          (S'.action.γ g h).hom.app A := by
  let a := hγ.anchor
  obtain ⟨g1, e, h1, h2, h3, h4, h5, h6⟩ := hS
  obtain ⟨g1', e', h1', h2', h3', h4', h5', h6'⟩ := hS'
  let c : ∀ g A, Grading.Crossing γ g A := crossingOfEnhanced S e h1 h2 h4 h6
  let c' : ∀ g A, Grading.Crossing γ g A := crossingOfEnhanced S' e' h1' h2' h4' h6'
  let uA : ∀ g A, (S.action.F g).obj A ≅ (S'.action.F g).obj A := fun g A =>
    Grading.Crossing.liftIso (a g) (c g A) (c' g A) (Iso.refl A)
  have hu : ∀ g A W (hW : γ.component g W),
      (e g W hW A).hom ≫ (uA g A).hom.f ▷ W = (e' g W hW A).hom := fun g A W hW =>
    (Grading.Crossing.isOver_lift (a g) (c g A) (c' g A) (𝟙 A) W hW).trans (by simp [c']; rfl)
  let u : ∀ g, S.action.F g ≅ S'.action.F g := fun g => NatIso.ofComponents (uA g)
    (fun {A B} f => Grading.GCentre.hom_ext (Grading.Crossing.hom_ext (a g) (c g A) (by
      show (e g _ (a g).mem A).hom ≫ (((S.action.F g).map f).f ≫ (uA g B).hom.f) ▷ _ =
        (e g _ (a g).mem A).hom ≫ ((uA g A).hom.f ≫ ((S'.action.F g).map f).f) ▷ _
      rw [comp_whiskerRight, comp_whiskerRight, ← reassoc_of% h2 g _ (a g).mem A B f, hu,
        reassoc_of% hu g A _ (a g).mem, h2' g _ (a g).mem A B f])))
  refine ⟨u, ?_, ?_, ?_⟩
  · intro g B hB hB' A
    exact Grading.GCentre.hom_ext ((congrArg (· ≫ (uA g A).hom.f ▷ B.1)
      (h3 g B hB ((g1 g B).1 hB) A)).trans ((hu g A B.1 _).trans
        (h3' g B hB' ((g1 g B).1 hB) A).symm))
  · intro g A B
    exact Grading.GCentre.hom_ext (Grading.Crossing.hom_ext (a g) (c g (A ⊗ B))
      (tensor_square _ _ _ _ _ _ _ _ _ _ _ (h5 g _ (a g).mem A B) (h5' g _ (a g).mem A B)
        (hu g A _ (a g).mem) (hu g B _ (a g).mem) (hu g (A ⊗ B) _ (a g).mem)))
  · intro g h A
    have hm := γ.tensor_mem (a g).mem (a h).mem
    have k := enhanced_tensor S e h6 (rfl : g * h = g * h) _ _ (a g).mem (a h).mem hm A
    have k' := enhanced_tensor S' e' h6' (rfl : g * h = g * h) _ _ (a g).mem (a h).mem hm A
    simp only [eqToHom_refl, Category.comp_id] at k k'
    refine Grading.GCentre.hom_ext ((a g).eq_of_whiskerRight ((a h).eq_of_whiskerRight ?_))
    refine (cancel_epi ((a g).V ◁ (e h _ (a h).mem A).hom ≫ (α_ _ _ _).inv ≫
      (e g _ (a g).mem ((S.action.F h).obj A)).hom ▷ (a h).V)).1 ?_
    exact comp_square _ _ _ _ _ _ _ _ _ _ _ _ _ k k' (hu h A _ (a h).mem)
      (hu g _ _ (a g).mem) (h2' g _ (a g).mem _ _ ((u h).hom.app A)) (hu (g * h) A _ hm)

end General

section VecG

variable {G : Type u} [Group G]

/-- The graded vector spaces of a finite group have a canonical braided crossed structure on
their centre relative to the neutral component. -/
theorem exists_isGCentreStructure_vecG [Finite G] :
    ∃ S : BraidedGCrossed ℂ G (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)).GCentre,
      (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
        (MonoidHom.id G)).IsGCentreStructure S := by
  have hγ := GFusionSanity.isGFusion_gradingOfHom_id (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
  have := hγ.isIdempotentComplete
  exact ⟨_, Grading.Crossing.isGCentreStructure hγ.anchor
    fun g A => Grading.Crossing.ofAnchor (hγ.anchor g) A⟩

/-- In a canonical structure the line of degree `g` with a half-braiding has degree `g`. -/
theorem component_lift
    {S : BraidedGCrossed ℂ G (VecG.gradingOfHom (k := ℂ)
      (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ)) (MonoidHom.id G)).GCentre}
    (hS : (VecG.gradingOfHom (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ G ℂˣ))
      (MonoidHom.id G)).IsGCentreStructure S) (g : G) :
    S.grading.component g ⟨VecG.single ℂ 1 g,
      VecG.neutralHalfBraiding (fun _ h i => h i) (VecG.single ℂ 1 g)⟩ :=
  (hS.1 _ _).2 (VecG.fibre_single (MonoidHom.id G) g)

/-- A braided structure on the centre of the vector spaces graded by a group of order three that
inverts the degrees is not the canonical one. -/
theorem exists_not_isGCentreStructure :
    ∃ S : BraidedGCrossed ℂ (Multiplicative (ZMod 3)) (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
        (MonoidHom.id _)).GCentre,
      ¬ (VecG.gradingOfHom (k := ℂ)
        (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))
        (MonoidHom.id _)).IsGCentreStructure S := by
  let _ : BraidedCategory (VecG ℂ
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ)) :=
    VecG.braidedCategory (1 : groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ)
  let γ := VecG.gradingOfHom (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ)) (MonoidHom.id _)
  have := (GFusionSanity.isGFusion_gradingOfHom_id (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))).isIdempotentComplete
  have hF : (Grading.GCentre.forget γ).IsEquivalence := isEquivalence_forget_vecG
  have : (Grading.GCentre.forget γ).Full := inferInstance
  let β : ∀ A B : γ.GCentre, A ⊗ B ≅ B ⊗ A := fun A B =>
    (Grading.GCentre.forget γ).preimageIso (X := A ⊗ B) (Y := B ⊗ A) (β_ A.1 B.1)
  let _ : BraidedCategory γ.GCentre :=
    BraidedCategory.ofFaithful (Grading.GCentre.forget γ) β fun A B => by
      have h : (Grading.GCentre.forget γ).map (β A B).hom = (β_ A.1 B.1).hom :=
        (Grading.GCentre.forget γ).map_preimage (X := A ⊗ B) (Y := B ⊗ A) _
      rw [h]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  let inverted : Grading (Multiplicative (ZMod 3)) γ.GCentre :=
    Grading.ofTensorAdditive (fun g A => γ.component g⁻¹ A.1)
      (fun {g h} A B hA hB => by
        rw [mul_inv_rev, mul_comm h⁻¹ g⁻¹]
        exact γ.tensor_mem hA hB)
      (fun hgh _ _ hA hB f =>
        RelativeCenter.Hom.ext (γ.eq_zero_of_ne (inv_injective.ne hgh) hA hB f.f))
      (fun A => by
        obtain ⟨n, d, Y, b, hY, hb, e⟩ := Grading.GCentre.exists_homogeneous_decomposition A
        exact ⟨n, fun i => (d i)⁻¹, Y, b,
          fun i => (show γ.component ((d i)⁻¹)⁻¹ (Y i).1 by rw [inv_inv]; exact hY i), hb, e⟩)
      (fun g _ Y b hb hY => (Grading.GCentre.grading γ).biproduct_mem g⁻¹ b hb hY)
  refine ⟨BraidedGCrossed.ofBraided ℂ inverted
    (fun g h A hA => by rwa [mul_comm g h, mul_inv_cancel_right]), fun hS => ?_⟩
  have h := (hS.1 (Multiplicative.ofAdd 1)
    ⟨VecG.single ℂ 1 (Multiplicative.ofAdd 1), VecG.neutralHalfBraiding (fun _ h i => h i) _⟩).2
    (VecG.fibre_single (MonoidHom.id _) _)
  exact absurd (h PUnit.unit) (by decide)

end VecG

end TensorCat.GCentreStructureSanity

end
