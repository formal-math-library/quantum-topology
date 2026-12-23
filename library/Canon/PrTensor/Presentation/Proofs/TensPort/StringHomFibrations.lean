import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomInvariance
import Canon.PrTensor.Presentation.Proofs.TensPort.StringCharts

/-!
# Source and target fibre the spaces of morphisms of strings

Over one point source and target are Kan fibrations of the space of strings, of its spaces of
morphisms and of theirs.

See more: Rezk, *A model for the homotopy theory of homotopy theory*, Section 5.
-/

universe w

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe

open Canon

open MultiSimplicialSpace GroupoidNerve

namespace TensorMoritaDiagram



variable {P : TensorMoritaDiagram.{w}}

/-- Restriction to the ends of a string and to those of an edge commute on objects. -/
theorem restrA_restrB_obj {m a a' b b' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) (x : P.cat m a b) :
    (P.restrA m f b').obj ((P.restrB m a g).obj x) =
      (P.restrB m a' g).obj ((P.restrA m f b).obj x) :=
  (Functor.congr_obj (restrA_restrB f g) x).symm

/-- Over one point isomorphisms of the vertices of an edge of strings lift, in either order. -/
theorem IsSegalDiagram.isJointIsofibration_endsA_rev (hs : P.IsSegalDiagram) {b : ℕ} :
    IsJointIsofibration fun j : Fin 2 ↦ P.restrA 1 (SimplexCategory.δ j.rev) b := by
  intro x y e
  obtain ⟨x', u, hu⟩ := hs.isJointIsofibration_endsA x ![y 1, y 0]
    (Fin.cons (e 1) (Fin.cons (e 0) finZeroElim))
  exact ⟨x', u, fun j ↦ by fin_cases j; exacts [hu 1, hu 0]⟩

/-- Over one point source and target fibre the space of strings. -/
theorem IsSegalDiagram.hasFibrantEnds_stringSpace (hs : P.IsSegalDiagram) :
    HasFibrantEnds (P.stringSpace.level 1) := by
  intro k
  induction k using Opposite.rec with | _ k =>
  have := P.kanComplex_stringSpace
    (SegalGamma.mk 1, op ((MultiSimplex.cons 2).obj (⦋1⦌, k)))
  refine P.stringChart.fibration_ends k (hS := this) fun x₀ y e _ ↦ ?_
  obtain ⟨x', u, -, hu⟩ := exists_lift_coreChains.{w} (L := Empty)
      (C := fun _ ↦ Discrete PUnit.{w + 1}) (n := (k 1).len)
    (fun j : Fin 2 ↦ (P.map (X := (SegalGamma.mk 1, op ⦋1⦌, op (k 0)))
      (Y := (SegalGamma.mk 1, op ⦋0⦌, op (k 0)))
      (𝟙 _, (SimplexCategory.δ j.rev).op, 𝟙 _)).toFunctor) (fun l ↦ l.elim) x₀ y e fun i ↦ by
    obtain ⟨x', u, hu⟩ := hs.isJointIsofibration_endsA_rev (x₀.of.obj i)
      (fun j ↦ (y j).of.obj i) fun j ↦ (e j).hom.iso.app i
    exact ⟨x', u, Empty.rec, hu⟩
  exact ⟨x', u, trivial, hu⟩

variable {x y : (P.stringSpace.level 1).Object}

/-- Source and target fibre the spaces of morphisms of the space of strings. -/
theorem IsSegalDiagram.hasFibrantEnds_hom (hs : P.IsSegalDiagram) (h : P.IsStringDiagram) :
    HasFibrantEnds (Hom x y) := by
  intro k
  induction k using Opposite.rec with | _ k =>
  have := hs.hasFibrantEnds_stringSpace (op ((MultiSimplex.cons 1).obj (⦋1⦌, k)))
  have := kanComplex_hom_of_fibration x y (op ((MultiSimplex.cons 1).obj (⦋1⦌, k)))
  refine (P.stringChart.hom x y).fibration_ends k (hS := this) fun x₀ z e he ↦ ?_
  obtain ⟨x', u, hE, hu⟩ := exists_lift_coreChains (n := (k 0).len)
    (fun j : Fin 2 ↦ P.restrB 1 1 (SimplexCategory.δ j.rev))
    (fun i : Fin 2 ↦ P.restrA 1 (SimplexCategory.δ i) 1) x₀ z e fun a ↦ by
    obtain ⟨x', u, hz, hA⟩ := hs.exists_lift_vertices (x₀.of.obj a)
      (fun i ↦ (z i.rev).of.obj a)
      (fun i j ↦ by
        have hc := (IsEqToHom.app (isEqToHom_core_iff.1 ((he i.rev).2 j)) a).choose
        exact hc.symm.trans ((restrA_restrB_obj _ _ _).trans (by rw [Fin.rev_rev]; rfl)))
      (fun i ↦ ⟨eqToIso (by rw [Fin.rev_rev]; rfl) ≪≫ (e i.rev).hom.iso.app a⟩)
    refine ⟨x', u, fun j ↦ isEqToHom_of_heq_id (hA j).1 (hA j).2,
      fun j ↦ ⟨(hz j.rev).trans (by rw [Fin.rev_rev]),
        ((h.isStringColumn (SegalGamma.mk 1) (op ⦋1⦌)).isThin _ _).elim _ _⟩⟩
  exact ⟨x', u, ⟨trivial, hE⟩, hu⟩

/-- A functor equal to the identity lifts isomorphisms, keeping what other functors make of
them. -/
theorem exists_lift_of_eq_id {A : Type w} [Category.{w} A] {R : A ⥤ A} (hR : R = 𝟭 A) {x y : A}
    (e : R.obj x ≅ y) : ∃ u : x ≅ y, (∀ {B : Type w} [Category.{w} B] (S : A ⥤ B),
      IsEqToHom (S.map e.hom) → IsEqToHom (S.map u.hom)) ∧
        ∃ h : R.obj y = y, R.map u.hom ≫ eqToHom h = e.hom := by
  subst hR
  exact ⟨e, fun _ h ↦ h, rfl, Category.comp_id _⟩

/-- Source and target fibre the spaces of morphisms between morphisms of the space of strings. -/
theorem IsSegalDiagram.hasFibrantEnds_hom₂ (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (f g : (Hom x y).Object) : HasFibrantEnds (Hom f g) := by
  intro k
  induction k using Opposite.rec with | _ k =>
  refine @NerveChart.fibration_ends _ _ ((P.stringChart.hom x y).hom f g) k
    (@kanComplex_hom_of_fibration _ _ f g _ (hs.hasFibrantEnds_hom h _)) fun x₀ z e he ↦ ?_
  let R : P.cat 1 1 1 ⥤ P.cat 1 1 1 :=
    P.restr (𝟙 _) (𝟙 (⦋1⦌ : SimplexCategory)) (𝟙 (⦋1⦌ : SimplexCategory))
  let e₀ : R.obj (x₀.of.obj 0) ≅ (z 0).of.obj (0 : Fin 1) := (e 0).hom.iso.app (0 : Fin 1)
  let e₁ : R.obj (x₀.of.obj 1) ≅ (z 1).of.obj (0 : Fin 1) := (e 1).hom.iso.app (0 : Fin 1)
  obtain ⟨u₀, hS₀, hR₀, hu₀⟩ := exists_lift_of_eq_id (restr_id (P := P)) e₀
  obtain ⟨u₁, hS₁, hR₁, hu₁⟩ := exists_lift_of_eq_id (restr_id (P := P)) e₁
  let u : ∀ a : Fin 2, x₀.of.obj a ≅ ![(z 0).of.obj (0 : Fin 1), (z 1).of.obj (0 : Fin 1)] a :=
    Fin.cons u₀ (Fin.cons u₁ finZeroElim)
  let w : x₀ ≅ (⟨x₀.of.copyObj _ u⟩ : Core (ComposableArrows (P.cat 1 1 1) 1)) :=
    Core.isoMk (x₀.of.isoCopyObj _ u)
  refine ⟨_, w, ⟨⟨trivial, fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩,
      fun i ↦ isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)⟩, fun j ↦ ?_⟩
  · fin_cases a
    · exact hS₀ (P.restrA 1 (SimplexCategory.δ i) 1)
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 0).1.2 i)) (0 : Fin 1))
    · exact hS₁ (P.restrA 1 (SimplexCategory.δ i) 1)
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 1).1.2 i)) (0 : Fin 1))
  · fin_cases a
    · exact hS₀ (P.restrB 1 1 (SimplexCategory.δ i))
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 0).2 i)) (0 : Fin 1))
    · exact hS₁ (P.restrB 1 1 (SimplexCategory.δ i))
        (IsEqToHom.app (isEqToHom_core_iff.1 ((he 1).2 i)) (0 : Fin 1))
  obtain ⟨h', hh⟩ : IsEqToHom ((e j).inv ≫
      (((P.stringChart.hom x y).hom f g).ends k j.rev).map w.hom) := by
    refine isEqToHom_core_iff.2 (IsEqToHom.of_app fun a ↦ ?_)
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) a 0
    have key : ∀ {A B B' : P.cat 1 1 1} (p : A ⟶ B) (q : A ⟶ B') (p' : B ⟶ A) (q₀ : B' = B),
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

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
