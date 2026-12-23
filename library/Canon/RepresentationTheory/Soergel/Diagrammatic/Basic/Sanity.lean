import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic
import Canon.RepresentationTheory.Coxeter.Realization.Sanity
import Canon.RepresentationTheory.Soergel.Witnesses.GradedA1
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe u v w

open Module TensorProduct CategoryTheory MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal
open CoxeterSystem (braidWord)

section Coherence

variable {C : Type*} [Category C] [MonoidalCategory C]

private theorem rbox_comp {X Y : C} (m : X ⟶ Y) (b : 𝟙_ C ⟶ 𝟙_ C) :
    (ρ_ X).inv ≫ X ◁ b ≫ (ρ_ X).hom ≫ m = m ≫ (ρ_ Y).inv ≫ Y ◁ b ≫ (ρ_ Y).hom := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

private theorem lbox_comp {X Y : C} (m : X ⟶ Y) (b : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ X).inv ≫ b ▷ X ≫ (λ_ X).hom ≫ m = m ≫ (λ_ Y).inv ≫ b ▷ Y ≫ (λ_ Y).hom := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]

@[reassoc]
private theorem rbox_whiskerRight (X Y : C) (b : 𝟙_ C ⟶ 𝟙_ C) :
    ((ρ_ X).inv ≫ X ◁ b ≫ (ρ_ X).hom) ▷ Y = X ◁ ((λ_ Y).inv ≫ b ▷ Y ≫ (λ_ Y).hom) := by
  monoidal

private theorem whiskerLeft_rbox (X Y : C) (b : 𝟙_ C ⟶ 𝟙_ C) :
    X ◁ ((ρ_ Y).inv ≫ Y ◁ b ≫ (ρ_ Y).hom) = (ρ_ (X ⊗ Y)).inv ≫ (X ⊗ Y) ◁ b ≫ (ρ_ _).hom := by
  monoidal

@[reassoc]
private theorem lbox_whiskerRight (X Y : C) (b : 𝟙_ C ⟶ 𝟙_ C) :
    ((λ_ X).inv ≫ b ▷ X ≫ (λ_ X).hom) ▷ Y = (λ_ (X ⊗ Y)).inv ≫ b ▷ (X ⊗ Y) ≫ (λ_ _).hom := by
  monoidal

end Coherence

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}

section Generators

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

/-- A product of polynomials in one region is the composite of their boxes. -/
theorem SoergelGenerators.box_mul (f g : SymmetricAlgebra k (Dual k h)) :
    G.box (f * g) = (G.box g : 𝟙_ C ⟶ 𝟙_ C) ≫ G.box f := by
  rw [map_mul, End.mul_def]

/-- The box labelled `1` is the empty diagram. -/
theorem SoergelGenerators.box_one : G.box 1 = 𝟙 (𝟙_ C) := by
  rw [map_one, End.one_def]

/-- Boxes are `k`-linear in their label: scaling the polynomial in a region scales its box. -/
theorem SoergelGenerators.box_smul (c : k) (f : SymmetricAlgebra k (Dual k h)) :
    G.box.toLinearMap (c • f) = c • G.box.toLinearMap f :=
  map_smul _ c f

/-- The box labelled by a constant `c ∈ k` is `c` times the empty diagram. -/
theorem SoergelGenerators.box_algebraMap (c : k) :
    G.box (algebraMap k _ c) = c • 𝟙 (𝟙_ C) := by
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, End.one_def]

/-- Two boxes in one region commute, as their labels do. -/
theorem SoergelGenerators.box_comm (f g : SymmetricAlgebra k (Dual k h)) :
    (G.box f : 𝟙_ C ⟶ 𝟙_ C) ≫ G.box g = (G.box g : 𝟙_ C ⟶ 𝟙_ C) ≫ G.box f := by
  rw [← G.box_mul, ← G.box_mul, mul_comm]

/-- For the identity functor with `Iso.refl` on generators, `F(B_x) ≅ B_x` is the identity
(an `eqToHom` along `x.map id = x`). -/
theorem SoergelGenerators.mapWordIso_id_hom (x : List B) :
    (G.mapWordIso G (e := id) (𝟭 C) (fun s ↦ Iso.refl (G.obj s)) x).hom = eqToHom (by simp) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [mapWordIso]
    erw [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, ih]
    simp only [Functor.id_obj, Functor.Monoidal.μIso_inv, id_δ, id_eq, Iso.refl_hom,
      id_tensorHom, whiskerLeft_eqToHom]
    exact Category.id_comp _

/-- Its inverse is the inverse `eqToHom`. -/
theorem SoergelGenerators.mapWordIso_id_inv (x : List B) :
    (G.mapWordIso G (e := id) (𝟭 C) (fun s ↦ Iso.refl (G.obj s)) x).inv = eqToHom (by simp) := by
  rw [← cancel_epi (G.mapWordIso G (e := id) (𝟭 C) (fun s ↦ Iso.refl (G.obj s)) x).hom,
    Iso.hom_inv_id, G.mapWordIso_id_hom, eqToHom_trans, eqToHom_refl]

/-- The identity functor, with `Iso.refl` on generators, is a generator functor along `id` and
`AlgHom.id`: `map_vertex` is satisfiable. -/
theorem GeneratorFunctor.nonempty_id : Nonempty (GeneratorFunctor G G id (AlgHom.id k _)) :=
  ⟨{ functor := 𝟭 C
     objIso s := Iso.refl (G.obj s)
     map_box _ := by simp
     map_startDot _ := by simp
     map_endDot _ := by simp
     map_merge _ := by simp
     map_split _ := by simp
     map_vertex _ _ _ _ _ _ := by
       simp only [Functor.id_obj, G.mapWordIso_id_inv, Functor.id_map, G.mapWordIso_id_hom,
         id_eq] }⟩

end Generators

section TypeA3

variable {P : (CoxeterMatrix.A 3).Realization k h} {C : Type*} [Category C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)

/-- In type `A_3` the distant colours `0, 2` (`m = 2`) give the 4-valent vertex
`B_0 ⊗ (B_2 ⊗ 𝟙) → B_2 ⊗ (B_0 ⊗ 𝟙)`. -/
theorem SoergelGenerators.vertex_distant (h02 : (0 : Fin 3) ≠ 2)
    (hm : CoxeterMatrix.A 3 0 2 ≠ 0) :
    (Arrow.mk (G.vertex 0 2 h02 hm)).left = G.obj 0 ⊗ (G.obj 2 ⊗ 𝟙_ C) ∧
      (Arrow.mk (G.vertex 0 2 h02 hm)).right = G.obj 2 ⊗ (G.obj 0 ⊗ 𝟙_ C) := by
  have h₁ : braidWord (CoxeterMatrix.A 3) 0 2 = [0, 2] := by decide
  have h₂ : braidWord (CoxeterMatrix.A 3) 2 0 = [2, 0] := by decide
  simp only [Arrow.mk_left, Arrow.mk_right, h₁, h₂, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, and_self]

/-- In type `A_3` the adjacent colours `0, 1` (`m = 3`) give the 6-valent vertex
`B_1 ⊗ (B_0 ⊗ (B_1 ⊗ 𝟙)) → B_0 ⊗ (B_1 ⊗ (B_0 ⊗ 𝟙))`. -/
theorem SoergelGenerators.vertex_adjacent (h01 : (0 : Fin 3) ≠ 1)
    (hm : CoxeterMatrix.A 3 0 1 ≠ 0) :
    (Arrow.mk (G.vertex 0 1 h01 hm)).left = G.obj 1 ⊗ (G.obj 0 ⊗ (G.obj 1 ⊗ 𝟙_ C)) ∧
      (Arrow.mk (G.vertex 0 1 h01 hm)).right = G.obj 0 ⊗ (G.obj 1 ⊗ (G.obj 0 ⊗ 𝟙_ C)) := by
  have h₁ : braidWord (CoxeterMatrix.A 3) 0 1 = [1, 0, 1] := by decide
  have h₂ : braidWord (CoxeterMatrix.A 3) 1 0 = [0, 1, 0] := by decide
  simp only [Arrow.mk_left, Arrow.mk_right, h₁, h₂, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, and_self]

end TypeA3

section Category

variable {W : Type*} [Group W] {cs : CoxeterSystem M W}
  (D : P.DiagrammaticHeckeModel.{u, w} cs)

private theorem polyAction_simple_simple (s : B) (f : SymmetricAlgebra k (Dual k h)) :
    P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) f) = f := by
  suffices hc : (P.polyAction cs (cs.simple s)).comp (P.polyAction cs (cs.simple s)) =
      AlgHom.id k _ from congrArg (· f) hc
  ext x
  simp [polyAction]
  refine congrArg (SymmetricAlgebra.ι k (Dual k h)) (LinearMap.ext fun v ↦ ?_)
  simp only [LinearMap.dualMap_apply, Module.involutive_preReflection (P.root_coroot s) v]

/-- Forcing `α_s` across an `s`-line: `α_s · id_s = id_s · (-α_s) + 2 · (broken line)`, i.e.
`s(α_s) = -α_s` and `∂_s(α_s) = 2`. -/
theorem DiagrammaticHeckeModel.forcing_root (s : B) :
    (λ_ _).inv ≫ (D.gens.box (SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷
        D.gens.obj s ≫ (λ_ _).hom =
      (ρ_ _).inv ≫ D.gens.obj s ◁
          (D.gens.box (-SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom +
        D.gens.endDot s ≫ (D.gens.box 2 : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s := by
  have hs : P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k (Dual k h) (P.root s)) =
      -SymmetricAlgebra.ι k (Dual k h) (P.root s) := by
    rw [← map_neg]
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      CoxeterSystem.inv_simple, representation_simple]
    congr 1
    ext v
    simp [LinearMap.dualMap_apply, preReflection_apply, P.root_coroot]
    ring
  rw [← hs]
  exact D.forcing s _ 2 (by rw [hs]; ring)

/-- The barbell `α_s` is nonzero when `α_s ≠ 0`: the zero category carries no `D(𝔥, W)`. -/
theorem DiagrammaticHeckeModel.barbell_ne_zero (s : B)
    (hα : SymmetricAlgebra.ι k (Dual k h) (P.root s) ≠ 0) :
    D.gens.startDot s ≫ D.gens.endDot s ≠ 0 := by
  rw [D.barbell]
  intro h0
  exact hα (D.box_injective (h0.trans (map_zero D.gens.box).symm))

/-- With no colours (`S = ∅`) every object of `D` is the monoidal unit. -/
theorem DiagrammaticHeckeModel.nonempty_iso_unit [IsEmpty B] (X : D.C) :
    Nonempty (X ≅ 𝟙_ D.C) := by
  obtain ⟨x, ⟨e⟩⟩ := D.obj_iso X
  cases x with
  | nil => exact ⟨e⟩
  | cons s _ => exact isEmptyElim s

/-- The needle with `f` inside is `∂_s f`: splitting an `s`-line, putting the box `f` in the eye
and merging gives the box `g` beside the line whenever `α_s g = f - s(f)`. -/
theorem DiagrammaticHeckeModel.needle_box (s : B) (f g : SymmetricAlgebra k (Dual k h))
    (hg : SymmetricAlgebra.ι k _ (P.root s) * g = f - P.polyAction cs (cs.simple s) f) :
    D.gens.split s ≫ D.gens.obj s ◁ ((λ_ _).inv ≫
        (D.gens.box f : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫ (λ_ _).hom) ≫ D.gens.merge s =
      (ρ_ _).inv ≫ D.gens.obj s ◁ (D.gens.box g : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom := by
  have h₁ : ∀ b : 𝟙_ D.C ⟶ 𝟙_ D.C, D.gens.split s ≫
      D.gens.obj s ◁ ((ρ_ _).inv ≫ D.gens.obj s ◁ b ≫ (ρ_ _).hom) ≫ D.gens.merge s = 0 := by
    intro b
    rw [whiskerLeft_rbox]
    simp only [Category.assoc]
    rw [rbox_comp, ← Category.assoc, D.needle, Limits.zero_comp]
  have h₂ : D.gens.split s ≫ D.gens.obj s ◁ (D.gens.endDot s ≫
      (D.gens.box g : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ D.gens.startDot s) ≫ D.gens.merge s =
        (ρ_ _).inv ≫ D.gens.obj s ◁ (D.gens.box g : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom := by
    calc _ = (D.gens.split s ≫ D.gens.obj s ◁ D.gens.endDot s ≫ (ρ_ _).hom) ≫
          ((ρ_ _).inv ≫ D.gens.obj s ◁ (D.gens.box g : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom) ≫
            ((ρ_ _).inv ≫ D.gens.obj s ◁ D.gens.startDot s ≫ D.gens.merge s) := by simp
      _ = _ := by rw [D.counit', D.unit', Category.id_comp, Category.comp_id]
  rw [D.forcing s f g hg, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add, h₁, h₂, zero_add]

/-- `B_s` is twice a retract of `B_s ⊗ B_s`, the two retractions orthogonal and summing to the
identity (ungraded `B_s ⊗ B_s ≅ B_s ⊕ B_s`), given `δ` with `∂_s δ = 1`: `ι₁` the split, `π₁` the
merge with `δ` in the eye, `π₂` the merge, `ι₂` the start dot minus `δ` then the split. -/
theorem DiagrammaticHeckeModel.exists_retractions (s : B) (δ : SymmetricAlgebra k (Dual k h))
    (hδ : SymmetricAlgebra.ι k _ (P.root s) * 1 = δ - P.polyAction cs (cs.simple s) δ) :
    ∃ (ι₁ ι₂ : D.gens.obj s ⟶ D.gens.obj s ⊗ D.gens.obj s)
      (π₁ π₂ : D.gens.obj s ⊗ D.gens.obj s ⟶ D.gens.obj s),
      ι₁ ≫ π₁ = 𝟙 _ ∧ ι₂ ≫ π₂ = 𝟙 _ ∧ ι₁ ≫ π₂ = 0 ∧ ι₂ ≫ π₁ = 0 ∧
        π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 _ := by
  have hbox1 : (D.gens.box 1 : 𝟙_ D.C ⟶ 𝟙_ D.C) = 𝟙 _ := by rw [map_one, End.one_def]
  have hF : (λ_ _).inv ≫ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫ (λ_ _).hom =
      (ρ_ _).inv ≫ D.gens.obj s ◁
          (D.gens.box (P.polyAction cs (cs.simple s) δ) : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom +
        D.gens.endDot s ≫ D.gens.startDot s := by
    rw [D.forcing s δ 1 hδ, hbox1, Category.id_comp]
  have hF' : (λ_ _).inv ≫ (D.gens.box (P.polyAction cs (cs.simple s) δ) : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷
        D.gens.obj s ≫ (λ_ _).hom + D.gens.endDot s ≫ D.gens.startDot s =
      (ρ_ _).inv ≫ D.gens.obj s ◁ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom := by
    rw [D.forcing s _ (-1) (by rw [polyAction_simple_simple, mul_neg, hδ, neg_sub]),
      polyAction_simple_simple]
    have hm1 : (D.gens.box (-1) : 𝟙_ D.C ⟶ 𝟙_ D.C) = -𝟙 _ := by rw [map_neg, map_one]; rfl
    rw [hm1, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg, neg_add_cancel_right]
  have hU : D.gens.startDot s ▷ D.gens.obj s ≫ D.gens.merge s = (λ_ _).hom := by
    calc _ = (λ_ _).hom ≫ ((λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s ≫ D.gens.merge s) := by
          simp
      _ = _ := by rw [D.unit, Category.comp_id]
  have hN : D.gens.split s ≫ D.gens.obj s ◁ ((λ_ _).inv ≫
      (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫ (λ_ _).hom) ≫ D.gens.merge s = 𝟙 _ := by
    rw [D.needle_box s δ 1 hδ, hbox1, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Iso.inv_hom_id]
  have hX : ((λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s) ≫ D.gens.obj s ◁ ((λ_ _).inv ≫
      (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫ (λ_ _).hom) ≫ D.gens.merge s =
        (λ_ _).inv ≫ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫ (λ_ _).hom := by
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, hU, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hA : D.gens.split s ≫ D.gens.obj s ◁ ((λ_ _).inv ≫
      (D.gens.box (P.polyAction cs (cs.simple s) δ) : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫
        (λ_ _).hom) + (λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s =
      (λ_ _).inv ≫ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫ (λ_ _).hom ≫
        D.gens.split s := by
    rw [lbox_comp, ← lbox_whiskerRight, hF, MonoidalPreadditive.add_whiskerRight,
      rbox_whiskerRight, Preadditive.comp_add, comp_whiskerRight]
    congr 1
    symm
    calc _ = (D.gens.split s ≫ D.gens.endDot s ▷ D.gens.obj s ≫ (λ_ _).hom) ≫
          ((λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s) := by simp
      _ = _ := by rw [D.counit, Category.id_comp]
  have hm : D.gens.merge s ≫ (λ_ _).inv ≫
      (D.gens.box (P.polyAction cs (cs.simple s) δ) : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫
        (λ_ _).hom + D.gens.endDot s ▷ D.gens.obj s ≫ (λ_ _).hom =
      ((ρ_ _).inv ≫ D.gens.obj s ◁ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom) ▷
        D.gens.obj s ≫ D.gens.merge s := by
    rw [← lbox_comp, ← lbox_whiskerRight_assoc, ← hF', MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, comp_whiskerRight (D.gens.endDot s), Category.assoc, hU]
  have hR : D.gens.split s ≫ D.gens.obj s ◁ ((ρ_ _).inv ≫
      D.gens.obj s ◁ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom) =
        ((ρ_ _).inv ≫ D.gens.obj s ◁ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ≫ (ρ_ _).hom) ≫
          D.gens.split s := by
    rw [whiskerLeft_rbox]
    simp only [Category.assoc]
    rw [← rbox_comp]
  have hB : D.gens.merge s ≫ D.gens.split s ≫ D.gens.obj s ◁ ((λ_ _).inv ≫
      (D.gens.box (P.polyAction cs (cs.simple s) δ) : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫
        (λ_ _).hom) + 𝟙 _ =
      D.gens.obj s ◁ ((λ_ _).inv ≫ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫
        (λ_ _).hom) ≫ D.gens.merge s ≫ D.gens.split s := by
    have hc : D.gens.split s ▷ D.gens.obj s ≫ (α_ _ _ _).hom ≫
        D.gens.obj s ◁ (D.gens.endDot s ▷ D.gens.obj s ≫ (λ_ _).hom) = 𝟙 _ := by
      rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle,
        ← comp_whiskerRight, ← comp_whiskerRight, D.counit', id_whiskerRight]
    rw [← Category.assoc, D.frobenius]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, ← hc, ← Preadditive.comp_add,
      ← Preadditive.comp_add, ← MonoidalPreadditive.whiskerLeft_add, hm,
      MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, hR, comp_whiskerRight_assoc, rbox_whiskerRight_assoc]
  refine ⟨D.gens.split s, (λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s -
      ((λ_ _).inv ≫ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫ (λ_ _).hom) ≫
        D.gens.split s,
    D.gens.obj s ◁ ((λ_ _).inv ≫ (D.gens.box δ : 𝟙_ D.C ⟶ 𝟙_ D.C) ▷ D.gens.obj s ≫
      (λ_ _).hom) ≫ D.gens.merge s, D.gens.merge s, hN, ?_, D.needle s, ?_, ?_⟩
  · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, D.unit, Category.assoc,
      Category.assoc, D.needle]
    simp only [Limits.comp_zero, sub_zero]
  · rw [Preadditive.sub_comp, hX]
    simp only [Category.assoc]
    rw [hN, Category.comp_id, sub_self]
  · have hA' := congrArg (D.gens.merge s ≫ ·) hA
    simp only [Preadditive.comp_add] at hA'
    rw [Preadditive.comp_sub, Category.assoc, ← hB]
    simp only [Category.assoc] at hA' ⊢
    rw [← hA']
    abel

end Category

section EliasKhovanov

open ComplementaryLemmas.GraphCategory hiding word

variable [IsDomain k] {n : ℕ} {P' : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k)} {hP : _}
  {W : Type*} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}

/-- In `DC_1` the barbell of colour `i` is the box `x_i - x_{i+1}`, an endomorphism of the empty
sequence. -/
theorem EliasKhovanovCategory.barbell_eq (i : Fin n) {X : EliasKhovanovCategory P' hP cs}
    (hX : X.word = []) (hx hc hd) :
    graph X X (word [⟨[], .startDot i, []⟩, ⟨[], .endDot i, []⟩]) hc =
      graph X X (word [⟨[], .box 2 ⟨SymmetricAlgebra.ι k _
        (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
          LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ), hx⟩, []⟩]) hd := by
  refine graph_eq_graph_iff.2 (mem_consequences (n := 2) ?_)
  have h := relation_mem_relationCombinations (cs := cs) (P := P') (.barbell i)
  simpa only [(hP i).2, hX] using h

/-- In `DC_1` the needle of colour `i` is zero. -/
theorem EliasKhovanovCategory.needle_eq (i : Fin n) {X : EliasKhovanovCategory P' hP cs}
    (hX : X.word = [i]) (hc) :
    graph X X (word [⟨[], .split i, []⟩, ⟨[], .merge i, []⟩]) hc = 0 := by
  rw [← graph_zero, graph_eq_graph_iff, sub_zero, hX]
  exact mem_consequences (relation_mem_relationCombinations (.needle i))

end EliasKhovanov

/-- In `DC_1` for `S_3` the adjacent Cartan entry is `⟨α_2^∨, α_1⟩ = -1`. -/
theorem EliasKhovanovCategory.cartan_adjacent
    {P' : (CoxeterMatrix.A 2).Realization k (Fin 3 → k)} {hP : _} {W : Type*} [Group W]
    {cs : CoxeterSystem (CoxeterMatrix.A 2) W} (_X : EliasKhovanovCategory P' hP cs) :
    P'.root 0 (P'.coroot 1) = -1 := by
  rw [(hP 0).2, (hP 1).1]
  simp

section Inclusion

variable {B₂ : Type u} {M₂ : CoxeterMatrix B₂} {h₂ : Type*} [AddCommGroup h₂] [Module k h₂]
  [Module.Free k h₂] [Module.Finite k h₂] {P₂ : M₂.Realization k h₂} {W W₂ : Type*} [Group W]
  [Group W₂] {cs : CoxeterSystem M W} {cs₂ : CoxeterSystem M₂ W₂}
  {D₁ : P.DiagrammaticHeckeModel.{u, w} cs} {D₂ : P₂.DiagrammaticHeckeModel.{u, w} cs₂}
  {e : B ↪ B₂} {ψ : Dual k h →ₗ[k] Dual k h₂} {hM : ∀ s t, M₂ (e s) (e t) = M s t}
  {hψ : ∀ s, ψ (P.root s) = P₂.root (e s)}
  {hψ' : ∀ s x, ψ x (P₂.coroot (e s)) = x (P.coroot s)}

/-- `ι` reinterprets the box `α_s` as the box `α_{e(s)}`. -/
theorem DiagrammaticHeckeModel.Inclusion.map_box_root (F : D₁.Inclusion D₂ e ψ hM hψ hψ')
    (s : B) :
    ε F.functor ≫ F.functor.map
        (D₁.gens.box (SymmetricAlgebra.ι k _ (P.root s)) : 𝟙_ D₁.C ⟶ 𝟙_ D₁.C) ≫ η F.functor =
      D₂.gens.box (SymmetricAlgebra.ι k _ (P₂.root (e s))) :=
  (F.map_box _).trans (by simp [hψ])

/-- `ι` maps the barbell of `s` to the barbell of `e(s)`. -/
theorem DiagrammaticHeckeModel.Inclusion.map_barbell (F : D₁.Inclusion D₂ e ψ hM hψ hψ')
    (s : B) :
    ε F.functor ≫ F.functor.map (D₁.gens.startDot s ≫ D₁.gens.endDot s) ≫ η F.functor =
      D₂.gens.startDot (e s) ≫ D₂.gens.endDot (e s) := by
  rw [Functor.map_comp, Category.assoc, F.map_endDot, reassoc_of% (F.map_startDot s)]

end Inclusion

end CoxeterMatrix.Realization

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} [CommRing k] {h : Type w}
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]

/-- The unit model of the generators in `k`-modules: every `B_s` is the unit `k`, the dots are
identities, merge and split are the unitor `k ⊗ k ≅ k`, the box `f` acts by the value `f(v)` of
`f ∈ R = Sym(𝔥^*)` at a point `v ∈ 𝔥`, and every `2m_st`-valent vertex is the identity of
`k^{⊗ m_st}` (both boundary words have `m_st` letters). It satisfies no barbell relation
(`startDot ≫ endDot = 𝟙 ≠ α_s(v)` in general): it is a model of `SoergelGenerators` only. -/
noncomputable def SoergelGenerators.unitModel (P : M.Realization k h) (v : h) :
    P.SoergelGenerators (ModuleCat.{v} k) where
  obj _ := 𝟙_ (ModuleCat.{v} k)
  box := (Algebra.ofId k (End (𝟙_ (ModuleCat.{v} k)))).comp
    (SymmetricAlgebra.lift (Module.Dual.eval k h v))
  startDot _ := 𝟙 _
  endDot _ := 𝟙 _
  merge _ := (λ_ _).hom
  split _ := (λ_ _).inv
  vertex s t _ _ := eqToHom (by
    simp only [braidWord, List.map_const', CoxeterSystem.length_alternatingWord, M.symmetric])

/-- The unit model for `A₁` over `ℚ` (one colour, `α = 2·id`), the box evaluated at `v = 1`:
`box α = 2`, so boxes are not all `0` or `1`. -/
noncomputable def SoergelGenerators.unitModelA1 :
    (Sanity.a1 ℚ).SoergelGenerators (ModuleCat.{0} ℚ) :=
  SoergelGenerators.unitModel (Sanity.a1 ℚ) 1

/-- In the `A₁` model the box of the root is multiplication by `α(1) = 2`, not `0` or `1`. -/
theorem SoergelGenerators.unitModelA1_box_root :
    SoergelGenerators.unitModelA1.box (SymmetricAlgebra.ι ℚ _ ((Sanity.a1 ℚ).root 0)) =
      algebraMap ℚ _ 2 := by
  simp [SoergelGenerators.unitModelA1, SoergelGenerators.unitModel, Sanity.a1_root]

/-- In the unit model the `2m_st`-valent vertex of `(s, t)` followed by that of `(t, s)` is the
identity of the alternating word ending in `t`: the two vertices exchange the two words. -/
theorem SoergelGenerators.unitModel_vertex_comp (P : M.Realization k h) (v : h) (s t : B)
    (hst : s ≠ t) (hm : M s t ≠ 0) (hm' : M t s ≠ 0) :
    (SoergelGenerators.unitModel P v).vertex s t hst hm ≫
      (SoergelGenerators.unitModel P v).vertex t s hst.symm hm' = 𝟙 _ := by
  simp [SoergelGenerators.unitModel]

/-- The unit model has barbell `𝟙`, not the box `α_s = 2`: generators alone carry no relation. -/
theorem SoergelGenerators.unitModelA1_barbell_ne :
    SoergelGenerators.unitModelA1.startDot 0 ≫ SoergelGenerators.unitModelA1.endDot 0 ≠
      SoergelGenerators.unitModelA1.box (SymmetricAlgebra.ι ℚ _ ((Sanity.a1 ℚ).root 0)) := by
  rw [SoergelGenerators.unitModelA1_box_root]
  intro h2
  have h3 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) ↦ f.hom (1 : ℚ)) h2
  simp [SoergelGenerators.unitModelA1, SoergelGenerators.unitModel,
    Algebra.algebraMap_eq_smul_one] at h3
  have h4 : (1 : ℚ) = (2 : ℚ) • (1 : ℚ) := h3
  norm_num at h4

/-- With no colour and `𝔥 = 0` the ring `R = Sym(𝔥^*)` is `k` and the generators are unique: there
are no objects `B_s`, dots or vertices to choose, and the box is the one `k`-algebra map
`k → End(𝟙)`. -/
theorem SoergelGenerators.subsingleton_of_isEmpty [IsEmpty B] [Subsingleton h]
    (P : M.Realization k h) (C : Type*) [Category C] [MonoidalCategory C] [Preadditive C]
    [Linear k C] : Subsingleton (P.SoergelGenerators C) := by
  refine ⟨fun G G' => ?_⟩
  obtain ⟨obj, box, sd, ed, mg, sp, vx⟩ := G
  obtain ⟨obj', box', sd', ed', mg', sp', vx'⟩ := G'
  obtain rfl : obj = obj' := Subsingleton.elim _ _
  obtain rfl : box = box' := by
    ext x
    obtain rfl : x = 0 := Subsingleton.elim _ _
    simp
  obtain rfl : sd = sd' := funext fun s => isEmptyElim s
  obtain rfl : ed = ed' := funext fun s => isEmptyElim s
  obtain rfl : mg = mg' := funext fun s => isEmptyElim s
  obtain rfl : sp = sp' := funext fun s => isEmptyElim s
  obtain rfl : vx = vx' := funext fun s => isEmptyElim s
  rfl

end CoxeterMatrix.Realization

namespace CoxeterMatrix.Realization

open GradedA1 GradedA1.Obj

/-- The generators in the graded Bott–Samelson category of `A₁` over `ℚ` localized at the root
(`𝔥 = ℚ`, `α = 2x`, `R = ℚ[x]`, `L = R[α⁻¹] = ℚ[T, T⁻¹]` with `T` of degree `2`): over `L` the
bimodule `B_s = R ⊗_{R^s} R` becomes `L ⊕ L_s` (untwisted plus `s`-twisted standard bimodule), a
map `B_s^{⊗ m} → B_s^{⊗ n}` is a matrix over `L` between the `2ᵐ` and the `2ⁿ` standard summands,
of degree `d` when its entries have degree `d + n - m`. The start dot is `1 ↦ (α, 0)`, the end dot
`(a, b) ↦ a`; between summands of equal twist the merge `B_s B_s → B_s` has the entry `α⁻¹` or
`-α⁻¹`, according as the first factor is untwisted or twisted, and the split `B_s → B_s B_s` the
entry `1`; the box `f` is multiplication by `f`. There is one colour, so no `2m_st`-valent
vertex. -/
noncomputable abbrev SoergelGenerators.gradedA1 :
    (Sanity.a1 ℚ).SoergelGenerators GradedA1.Obj where
  obj _ := A1.objB
  box := A1.boxM
  startDot _ := A1.startDotM
  endDot _ := A1.endDotM
  merge _ := A1.mergeM
  split _ := A1.splitM
  vertex s t h := absurd (Subsingleton.elim s t) h

open SoergelGenerators (gradedA1)

/-- The start dot is a unit of the merge (on the left). -/
theorem SoergelGenerators.gradedA1_unit (s : Fin 1) :
    (λ_ _).inv ≫ gradedA1.startDot s ▷ gradedA1.obj s ≫ gradedA1.merge s = 𝟙 _ :=
  A1.unit_left

/-- The start dot is a unit of the merge (on the right). -/
theorem SoergelGenerators.gradedA1_unit' (s : Fin 1) :
    (ρ_ _).inv ≫ gradedA1.obj s ◁ gradedA1.startDot s ≫ gradedA1.merge s = 𝟙 _ :=
  A1.unit_right

/-- The end dot is a counit of the split (on the left). -/
theorem SoergelGenerators.gradedA1_counit (s : Fin 1) :
    gradedA1.split s ≫ gradedA1.endDot s ▷ gradedA1.obj s ≫ (λ_ _).hom = 𝟙 _ :=
  A1.counit_left

/-- The end dot is a counit of the split (on the right). -/
theorem SoergelGenerators.gradedA1_counit' (s : Fin 1) :
    gradedA1.split s ≫ gradedA1.obj s ◁ gradedA1.endDot s ≫ (ρ_ _).hom = 𝟙 _ :=
  A1.counit_right

/-- The merge is associative. -/
theorem SoergelGenerators.gradedA1_assoc (s : Fin 1) :
    gradedA1.merge s ▷ gradedA1.obj s ≫ gradedA1.merge s =
      (α_ _ _ _).hom ≫ gradedA1.obj s ◁ gradedA1.merge s ≫ gradedA1.merge s :=
  A1.merge_assoc

/-- The split is coassociative. -/
theorem SoergelGenerators.gradedA1_coassoc (s : Fin 1) :
    gradedA1.split s ≫ gradedA1.split s ▷ gradedA1.obj s =
      gradedA1.split s ≫ gradedA1.obj s ◁ gradedA1.split s ≫ (α_ _ _ _).inv :=
  A1.split_coassoc

/-- The Frobenius law: merge then split is split on one strand then merge on the other. -/
theorem SoergelGenerators.gradedA1_frobenius (s : Fin 1) :
    gradedA1.merge s ≫ gradedA1.split s =
      gradedA1.split s ▷ gradedA1.obj s ≫ (α_ _ _ _).hom ≫
        gradedA1.obj s ◁ gradedA1.merge s :=
  A1.merge_split

/-- The needle vanishes: split then merge is zero. -/
theorem SoergelGenerators.gradedA1_needle (s : Fin 1) :
    gradedA1.split s ≫ gradedA1.merge s = 0 :=
  A1.split_merge

/-- The barbell is the box `α_s`: start dot then end dot is multiplication by the simple root. -/
theorem SoergelGenerators.gradedA1_barbell (s : Fin 1) :
    gradedA1.startDot s ≫ gradedA1.endDot s =
      gradedA1.box (SymmetricAlgebra.ι ℚ _ ((Sanity.a1 ℚ).root s)) :=
  A1.startDotM_endDotM s

/-- Polynomial forcing: `f · id_s = id_s · s(f) + ∂_s(f) · (broken line)`, for every `g` with
`α_s g = f - s(f)`. -/
theorem SoergelGenerators.gradedA1_forcing (s : Fin 1)
    (f g : SymmetricAlgebra ℚ (Dual ℚ ℚ))
    (hfg : SymmetricAlgebra.ι ℚ _ ((Sanity.a1 ℚ).root s) * g =
      f - (Sanity.a1 ℚ).polyAction Sanity.csA1 (Sanity.csA1.simple s) f) :
    (λ_ _).inv ≫ (gradedA1.box f : 𝟙_ GradedA1.Obj ⟶ 𝟙_ GradedA1.Obj) ▷ gradedA1.obj s ≫
        (λ_ _).hom =
      (ρ_ _).inv ≫ gradedA1.obj s ◁
          (gradedA1.box ((Sanity.a1 ℚ).polyAction Sanity.csA1 (Sanity.csA1.simple s) f) :
            𝟙_ GradedA1.Obj ⟶ 𝟙_ GradedA1.Obj) ≫ (ρ_ _).hom +
        gradedA1.endDot s ≫ (gradedA1.box g : 𝟙_ GradedA1.Obj ⟶ 𝟙_ GradedA1.Obj) ≫
          gradedA1.startDot s :=
  A1.forcing s f g hfg

/-- The boxes of the model are faithful: `R → End(𝟙)` is injective. -/
theorem SoergelGenerators.gradedA1_box_injective : Function.Injective gradedA1.box :=
  A1.boxM_injective

/-- The barbell of the model is not zero. -/
theorem SoergelGenerators.gradedA1_barbell_ne_zero (s : Fin 1) :
    gradedA1.startDot s ≫ gradedA1.endDot s ≠ 0 := by
  rw [SoergelGenerators.gradedA1_barbell]
  intro h0
  exact GradedA1.root_ne_zero s
    (SoergelGenerators.gradedA1_box_injective (h0.trans (map_zero gradedA1.box).symm))

/-- The maps between two Bott–Samelson objects of the model form a graded module: they are the
direct sum of the maps of degree `d`, `d ∈ ℤ`. -/
theorem SoergelGenerators.gradedA1_hom_isInternal (x y : List (Fin 1)) :
    DirectSum.IsInternal (degM ((x.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj))
      ((y.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj))) :=
  isInternal_degM _ _

/-- The identities of the Bott–Samelson objects of the model have degree `0`. -/
theorem SoergelGenerators.gradedA1_id_mem (x : List (Fin 1)) :
    𝟙 ((x.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj)) ∈ degM _ _ 0 :=
  id_mem_degM _

/-- Degrees add under composition of maps between Bott–Samelson objects of the model. -/
theorem SoergelGenerators.gradedA1_comp_mem {x y z : List (Fin 1)} {d d' : ℤ}
    {f : (x.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj) ⟶
      (y.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj)}
    {g : (y.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj) ⟶
      (z.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj)}
    (hf : f ∈ degM _ _ d) (hg : g ∈ degM _ _ d') : f ≫ g ∈ degM _ _ (d + d') :=
  comp_mem_degM hf hg

/-- Degrees add under the tensor product of maps between Bott–Samelson objects of the model. -/
theorem SoergelGenerators.gradedA1_tensorHom_mem {x y x' y' : List (Fin 1)} {d d' : ℤ}
    {f : (x.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj) ⟶
      (y.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj)}
    {g : (x'.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj) ⟶
      (y'.map gradedA1.obj).foldr (· ⊗ ·) (𝟙_ GradedA1.Obj)}
    (hf : f ∈ degM _ _ d) (hg : g ∈ degM _ _ d') : f ⊗ₘ g ∈ degM _ _ (d + d') :=
  tensorHom_mem_degM hf hg

/-- The box of a linear form `x ≠ 0` is homogeneous of degree `2` and of no other degree: the
linear forms have degree `2`. -/
theorem SoergelGenerators.gradedA1_box_ι_mem_iff {x : Dual ℚ ℚ} (hx : x ≠ 0) (d : ℤ) :
    (gradedA1.box (SymmetricAlgebra.ι ℚ _ x) : 𝟙_ GradedA1.Obj ⟶ 𝟙_ GradedA1.Obj) ∈
      degM _ _ d ↔ d = 2 := by
  refine ⟨fun h ↦ eq_of_mem_degM h (A1.boxM_ι_mem x) fun h0 ↦ ?_, fun h ↦ h ▸ A1.boxM_ι_mem x⟩
  exact GradedA1.ι_ne_zero hx
    (SoergelGenerators.gradedA1_box_injective (h0.trans (map_zero gradedA1.box).symm))

/-- The start dot is homogeneous of degree `1` and of no other degree. -/
theorem SoergelGenerators.gradedA1_startDot_mem_iff (s : Fin 1) (d : ℤ) :
    gradedA1.startDot s ∈ degM _ _ d ↔ d = 1 :=
  ⟨fun h ↦ eq_of_mem_degM h A1.startDotM_mem A1.startDotM_ne_zero, fun h ↦ h ▸ A1.startDotM_mem⟩

/-- The end dot is homogeneous of degree `1` and of no other degree. -/
theorem SoergelGenerators.gradedA1_endDot_mem_iff (s : Fin 1) (d : ℤ) :
    gradedA1.endDot s ∈ degM _ _ d ↔ d = 1 :=
  ⟨fun h ↦ eq_of_mem_degM h A1.endDotM_mem A1.endDotM_ne_zero, fun h ↦ h ▸ A1.endDotM_mem⟩

/-- The merging trivalent vertex is homogeneous of degree `-1` and of no other degree. -/
theorem SoergelGenerators.gradedA1_merge_mem_iff (s : Fin 1) (d : ℤ) :
    gradedA1.merge s ∈ degM _ _ d ↔ d = -1 :=
  ⟨fun h ↦ eq_of_mem_degM h A1.mergeM_mem A1.mergeM_ne_zero, fun h ↦ h ▸ A1.mergeM_mem⟩

/-- The splitting trivalent vertex is homogeneous of degree `-1` and of no other degree. -/
theorem SoergelGenerators.gradedA1_split_mem_iff (s : Fin 1) (d : ℤ) :
    gradedA1.split s ∈ degM _ _ d ↔ d = -1 :=
  ⟨fun h ↦ eq_of_mem_degM h A1.splitM_mem A1.splitM_ne_zero, fun h ↦ h ▸ A1.splitM_mem⟩

end CoxeterMatrix.Realization
