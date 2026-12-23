import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.BoundaryLifts
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.StringSpace
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.HomNerveFibres

/-!
# Source and target fibre the iterated spaces of morphisms of strings of grids

Over one point source and target are Kan fibrations of the space of strings of grids and of its
iterated spaces of morphisms of the first three kinds, when the boundary of a square lifts.

## Main results

* `GridDiagram.hasFibrantEnds_stringSpace`, `hasFibrantEnds_hom`, `hasFibrantEnds_hom₂`,
  `hasFibrantEnds_hom₃`
-/

universe w

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.GridDiagram

open Canon Canon.MultiSimplicialSpace Universe Universe.GroupoidNerve

variable {G : GridDiagram.{w}}

/-- A lift of two isomorphisms prescribed up to `HEq` lifts them in the reversed order. -/
theorem exists_lift_rev {A B : Type w} [Category.{w} A] [Category.{w} B] (F : Fin 2 → A ⥤ B)
    (P : ∀ {x y : A}, (x ⟶ y) → Prop) (Q : ∀ {x y : B}, (x ⟶ y) → Prop)
    (H : ∀ (x : A) (v : Fin 2 → B) (e : ∀ i, (F i).obj x ≅ v i), (∀ i, Q (e i).hom) →
      ∃ (x' : A) (u : x ≅ x'), P u.hom ∧
        ∀ i, (F i).obj x' = v i ∧ HEq ((F i).map u.hom) (e i).hom)
    (x : A) (y : Fin 2 → B) (e : ∀ j : Fin 2, (F j.rev).obj x ≅ y j) (he : ∀ j, Q (e j).hom) :
    ∃ (x' : A) (u : x ≅ x'), P u.hom ∧ ∀ j : Fin 2, ∃ h : (F j.rev).obj x' = y j,
      (F j.rev).map u.hom ≫ eqToHom h = (e j).hom := by
  obtain ⟨x', u, hP, hu⟩ := H x ![y 1, y 0] (Fin.cons (e 1) (Fin.cons (e 0) finZeroElim))
    fun i ↦ by fin_cases i; exacts [he 1, he 0]
  have key : ∀ {a b b' : B} (p : a ⟶ b) (q : a ⟶ b') (hb : b = b'), HEq p q →
      p ≫ eqToHom hb = q := by
    rintro a b _ p q rfl hpq
    exact (Category.comp_id p).trans (eq_of_heq hpq)
  refine ⟨x', u, hP, fun j ↦ ?_⟩
  fin_cases j
  exacts [⟨(hu 1).1, key _ _ _ (hu 1).2⟩, ⟨(hu 0).1, key _ _ _ (hu 0).2⟩]

variable (G) in
/-- Restriction along identities is the identity functor. -/
theorem restr_identities (p q l : SimplexCategory) :
    (G.map (X := (Canon.SegalGamma.mk 1, op p, op q, op l))
      (Y := (Canon.SegalGamma.mk 1, op p, op q, op l)) (𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _)).toFunctor = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (G.map_id _)

/-- A functor equal to the identity lifts isomorphisms, keeping what other functors make of
them. -/
theorem exists_lift_of_eq_id {A : Type w} [Category.{w} A] {R : A ⥤ A} (hR : R = 𝟭 A) {x y : A}
    (e : R.obj x ≅ y) : ∃ u : x ≅ y, (∀ {B : Type w} [Category.{w} B] (S : A ⥤ B),
      IsEqToHom (S.map e.hom) → IsEqToHom (S.map u.hom)) ∧
        ∃ h : R.obj y = y, R.map u.hom ≫ eqToHom h = e.hom := by
  subst hR
  exact ⟨e, fun _ h ↦ h, rfl, Category.comp_id _⟩

variable (G) in
/-- The chart of the space of strings of grids over one point in nerves of groupoids of chains. -/
def stringChart : NerveChart (G.stringSpace.level 1) where
  chains j := Cat.of (Core (ComposableArrows
    (G.obj (Canon.SegalGamma.mk 1, op (j 0), op (j 1), op (j 2))) (j 3).len))
  isGroupoid _ := inferInstanceAs (IsGroupoid (Core _))
  incl _ := 𝟙 _
  injective _ _ _ _ h := h
  restrict {j j'} f :=
    (chainsFunctor (G.map (X := (Canon.SegalGamma.mk 1, op (j 0), op (j 1), op (j 2)))
      (Y := (Canon.SegalGamma.mk 1, op (j' 0), op (j' 1), op (j' 2)))
      (𝟙 _, (f 0).op, (f 1).op, (f 2).op)) (f 3)).core
  natural f := (Category.comp_id _).trans
    (Eq.trans (show (G.stringSpace.level 1).map f.op = _ from rfl) (Category.id_comp _).symm)
  Fixed _ {_ _} _ := True
  fixed_edge _ _ := trivial
  fixed_comp _ _ _ := trivial
  fixed_inv _ _ := trivial
  exists_edge _ _ σ _ _ := ⟨σ, rfl⟩

/-- Over one point source and target fibre the space of strings of grids. -/
theorem hasFibrantEnds_stringSpace (hG : G.IsSegalGrid) :
    HasFibrantEnds (G.stringSpace.level 1) := by
  intro k
  induction k using Opposite.rec with | _ k =>
  have := G.kanComplex_stringSpace
    (Canon.SegalGamma.mk 1, op ((MultiSimplex.cons 3).obj (⦋1⦌, k)))
  refine G.stringChart.fibration_ends k (hS := this) fun x₀ y e _ ↦ ?_
  obtain ⟨x', u, -, hu⟩ := exists_lift_coreChains (L := Empty)
    (C := fun _ ↦ PUnit.{w + 1}) (n := (k 2).len)
    (fun j : Fin 2 ↦ G.restrP 1 (SimplexCategory.δ j.rev) (k 0).len (k 1).len)
    (fun l ↦ l.elim) x₀ y e fun a ↦ by
      obtain ⟨x', u, -, hu⟩ := exists_lift_rev
        (fun i : Fin 2 ↦ G.restrP 1 (SimplexCategory.δ i) (k 0).len (k 1).len)
        (fun _ ↦ True) (fun _ ↦ True)
        (fun x v e _ ↦ by
          obtain ⟨x', u, hu⟩ :=
            (hG.isSegalDiagram_atSecond (k 0)).exists_lift (b := (k 1).len) x v e
          exact ⟨x', u, trivial, hu⟩)
        (x₀.of.obj a) (fun j ↦ (y j).of.obj a) (fun j ↦ (e j).hom.iso.app a) fun _ ↦ trivial
      exact ⟨x', u, Empty.rec, hu⟩
  exact ⟨x', u, trivial, hu⟩

variable (hG : G.IsSegalGrid) (hB : G.HasBoundaryLifts) {x y : (G.stringSpace.level 1).Object}

include hG hB in
/-- Source and target fibre the spaces of morphisms of the space of strings of grids. -/
theorem hasFibrantEnds_hom : HasFibrantEnds (Hom x y) := by
  intro k
  induction k using Opposite.rec with | _ k =>
  have := hasFibrantEnds_stringSpace hG (op ((MultiSimplex.cons 2).obj (⦋1⦌, k)))
  have := kanComplex_hom_of_fibration x y (op ((MultiSimplex.cons 2).obj (⦋1⦌, k)))
  refine (G.stringChart.hom x y).fibration_ends k (hS := this) fun x₀ z e he ↦ ?_
  obtain ⟨x', u, hE, hu⟩ := exists_lift_coreChains (n := (k 1).len)
    (fun j : Fin 2 ↦ G.restrQ 1 1 (SimplexCategory.δ j.rev) (k 0).len)
    (fun i : Fin 2 ↦ G.restrP 1 (SimplexCategory.δ i) 1 (k 0).len) x₀ z e fun a ↦ by
      obtain ⟨x', u, hP, hu⟩ := exists_lift_rev
        (fun i : Fin 2 ↦ G.restrQ 1 1 (SimplexCategory.δ i) (k 0).len)
        (fun v ↦ FixesP v) (fun v ↦ FixesP v)
        (fun x v e he ↦ hB.exists_lift_sides x v e he)
        (x₀.of.obj a) (fun j ↦ (z j).of.obj a) (fun j ↦ (e j).hom.iso.app a)
        fun j i ↦ IsEqToHom.app (isEqToHom_core_iff.1 ((he j).2 i)) a
      exact ⟨x', u, hP, hu⟩
  exact ⟨x', u, ⟨trivial, hE⟩, hu⟩

include hG hB in
/-- Source and target fibre the spaces of morphisms between morphisms of strings of grids. -/
theorem hasFibrantEnds_hom₂ (f g : (Hom x y).Object) : HasFibrantEnds (Hom f g) := by
  intro k
  induction k using Opposite.rec with | _ k =>
  refine @NerveChart.fibration_ends _ _ ((G.stringChart.hom x y).hom f g) k
    (@kanComplex_hom_of_fibration _ _ f g _ (hasFibrantEnds_hom hG hB _)) fun x₀ z e he ↦ ?_
  obtain ⟨x', u, hE, hu⟩ := exists_lift_coreChains (n := (k 0).len) (L := Fin 2 ⊕ Fin 2)
    (C := Sum.elim (fun _ ↦ G.cat 1 0 1 1) fun _ ↦ G.cat 1 1 0 1)
    (fun j : Fin 2 ↦ G.restrS 1 1 1 (SimplexCategory.δ j.rev))
    (fun l ↦ l.rec (fun i ↦ G.restrP 1 (SimplexCategory.δ i) 1 1)
      fun i ↦ G.restrQ 1 1 (SimplexCategory.δ i) 1) x₀ z e fun a ↦ by
      obtain ⟨x', u, hPQ, hu⟩ := exists_lift_rev
        (fun i : Fin 2 ↦ G.restrS 1 1 1 (SimplexCategory.δ i))
        (fun v ↦ FixesP v ∧ FixesQ v) (fun v ↦ FixesP v ∧ FixesQ v)
        (fun x v e he ↦ by
          obtain ⟨x', u, hP, hQ, hu⟩ :=
            hB.exists_lift_ends x v e (fun i ↦ (he i).1) fun i ↦ (he i).2
          exact ⟨x', u, ⟨hP, hQ⟩, hu⟩)
        (x₀.of.obj a) (fun j ↦ (z j).of.obj a) (fun j ↦ (e j).hom.iso.app a)
        fun j ↦ ⟨fun i ↦ IsEqToHom.app (isEqToHom_core_iff.1 ((he j).1.2 i)) a,
          fun i ↦ IsEqToHom.app (isEqToHom_core_iff.1 ((he j).2 i)) a⟩
      exact ⟨x', u, fun l ↦ l.rec hPQ.1 hPQ.2, hu⟩
  exact ⟨x', u, ⟨⟨trivial, fun i ↦ hE (.inl i)⟩, fun i ↦ hE (.inr i)⟩, hu⟩

include hG hB in
/-- Source and target fibre the spaces of morphisms between 2-morphisms of strings of grids. -/
theorem hasFibrantEnds_hom₃ {f g : (Hom x y).Object} (α β : (Hom f g).Object) :
    HasFibrantEnds (Hom α β) := by
  intro k
  induction k using Opposite.rec with | _ k =>
  refine @NerveChart.fibration_ends _ _ (((G.stringChart.hom x y).hom f g).hom α β) k
    (@kanComplex_hom_of_fibration _ _ α β _ (hasFibrantEnds_hom₂ hG hB f g _)) fun x₀ z e he ↦ ?_
  let R : G.cat 1 1 1 1 ⥤ G.cat 1 1 1 1 :=
    (G.map (X := (Canon.SegalGamma.mk 1, op ⦋1⦌, op ⦋1⦌, op ⦋1⦌))
      (Y := (Canon.SegalGamma.mk 1, op ⦋1⦌, op ⦋1⦌, op ⦋1⦌)) (𝟙 _, 𝟙 _, 𝟙 _, 𝟙 _)).toFunctor
  let e₀ : R.obj (x₀.of.obj 0) ≅ (z 0).of.obj (0 : Fin 1) := (e 0).hom.iso.app (0 : Fin 1)
  let e₁ : R.obj (x₀.of.obj 1) ≅ (z 1).of.obj (0 : Fin 1) := (e 1).hom.iso.app (0 : Fin 1)
  obtain ⟨u₀, hS₀, hR₀, hu₀⟩ := exists_lift_of_eq_id (G.restr_identities ⦋1⦌ ⦋1⦌ ⦋1⦌) e₀
  obtain ⟨u₁, hS₁, hR₁, hu₁⟩ := exists_lift_of_eq_id (G.restr_identities ⦋1⦌ ⦋1⦌ ⦋1⦌) e₁
  let u : ∀ a : Fin 2, x₀.of.obj a ≅ ![(z 0).of.obj (0 : Fin 1), (z 1).of.obj (0 : Fin 1)] a :=
    Fin.cons u₀ (Fin.cons u₁ finZeroElim)
  let w : x₀ ≅ (⟨x₀.of.copyObj _ u⟩ : Core (ComposableArrows (G.cat 1 1 1 1) 1)) :=
    Core.isoMk (x₀.of.isoCopyObj _ u)
  refine ⟨_, w, ⟨⟨⟨trivial, fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩,
      fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩,
      fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩, fun j ↦ ?_⟩
  · fin_cases a
    · exact hS₀ (G.restrP 1 (SimplexCategory.δ i) 1 1)
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 0).1.1.2 i)) (0 : Fin 1))
    · exact hS₁ (G.restrP 1 (SimplexCategory.δ i) 1 1)
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 1).1.1.2 i)) (0 : Fin 1))
  · fin_cases a
    · exact hS₀ (G.restrQ 1 1 (SimplexCategory.δ i) 1)
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 0).1.2 i)) (0 : Fin 1))
    · exact hS₁ (G.restrQ 1 1 (SimplexCategory.δ i) 1)
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 1).1.2 i)) (0 : Fin 1))
  · fin_cases a
    · exact hS₀ (G.restrS 1 1 1 (SimplexCategory.δ i))
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 0).2 i)) (0 : Fin 1))
    · exact hS₁ (G.restrS 1 1 1 (SimplexCategory.δ i))
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 1).2 i)) (0 : Fin 1))
  obtain ⟨h', hh⟩ : IsEqToHom ((e j).inv ≫
      ((((G.stringChart.hom x y).hom f g).hom α β).ends k j.rev).map w.hom) := by
    refine isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
    have key : ∀ {A B B' : G.cat 1 1 1 1} (p : A ⟶ B) (q : A ⟶ B') (p' : B ⟶ A) (q₀ : B' = B),
        p' ≫ p = 𝟙 B → q ≫ eqToHom q₀ = p → IsEqToHom (p' ≫ q) := by
      rintro A B _ p q p' rfl hp hq
      rw [eqToHom_refl, Category.comp_id] at hq
      exact ⟨rfl, hq ▸ hp⟩
    have inv := congrArg (fun t ↦ t.iso.hom.app (0 : Fin 1)) (e j).inv_hom_id
    fin_cases j
    · exact key _ (R.map u₀.hom) _ hR₀ inv hu₀
    · exact key _ (R.map u₁.hom) _ hR₁ inv hu₁
  refine ⟨h'.symm, ?_⟩
  rw [comp_eqToHom_iff, ← hh, Iso.hom_inv_id_assoc]

end BraidedDualizability.BrTensModel.GridDiagram
