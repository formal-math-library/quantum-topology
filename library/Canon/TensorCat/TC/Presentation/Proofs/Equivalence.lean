import Canon.FusionFieldTheory.Proofs.LaxCoslice.CompleteOver
import Canon.FusionFieldTheory.Proofs.LaxCoslice.SquareComponents
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.TangleGeneral.Fibration.Trivial
import Canon.TensorCat.TC.Presentation.Proofs.Relabel

/-!
# Presentations along levelwise weak equivalences

A levelwise weak homotopy equivalence of functors on Segal's category with Kan levels is a section
of a levelwise trivial fibration followed by one, by its levelwise mapping path object.  So a
presentation of the target as the 3-category of finite tensor categories gives one of the source,
with any labels of objects over those of the target.

## Main results

* `FusionFieldTheory.exists_trivialFibration_factorisation`
* `FusionFieldTheory.exists_presentation_of_levelwise`
-/

universe u w

open CategoryTheory HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat BraidedDualizability.Transport
open FusionFieldTheory.Transport (oneMap twoMap)

namespace FusionFieldTheory

/-- A levelwise weak equivalence of functors on Segal's category with Kan levels is a section of a
levelwise trivial fibration followed by a levelwise trivial fibration. -/
theorem exists_trivialFibration_factorisation {n : ℕ}
    {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (r : A ⟶ B)
    (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K)) :
    ∃ (E : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (s : A ⟶ E) (a : E ⟶ A) (b : E ⟶ B),
      s ≫ a = 𝟙 A ∧ s ≫ b = r ∧ (∀ m K, SSet.KanComplex ((E.obj m).obj K)) ∧
        (∀ m, IsLevelTrivialFibration (a.app m)) ∧ ∀ m, IsLevelTrivialFibration (b.app m) := by
  let β := Functor.uncurry.map r
  let eA := Functor.currying.unitIso.app A
  let eB := Functor.currying.unitIso.app B
  have w : 𝟙 (Functor.uncurry.obj A) ≫ β = β ≫ 𝟙 (Functor.uncurry.obj B) := by
    rw [Category.id_comp, Category.comp_id]
  let s := hoPullbackFunctor.lift w
  let a := hoPullbackFunctor.fst β (𝟙 (Functor.uncurry.obj B))
  let b : hoPullbackFunctor β (𝟙 (Functor.uncurry.obj B)) ⟶ Functor.uncurry.obj B :=
    { app := fun d => hoPullback.snd (β.app d) ((𝟙 (Functor.uncurry.obj B) : _ ⟶ _).app d)
      naturality := fun _ _ φ => hoPullback.map_snd _ _ _ (β.naturality φ).symm
        ((𝟙 (Functor.uncurry.obj B) : _ ⟶ _).naturality φ).symm }
  have hsa : s ≫ a = 𝟙 _ :=
    NatTrans.ext (funext fun d => hoPullback.lift_fst (NatTrans.congr_app w d))
  have hsb : s ≫ b = β :=
    NatTrans.ext (funext fun d => hoPullback.lift_snd (NatTrans.congr_app w d))
  refine ⟨Functor.curry.obj (hoPullbackFunctor β (𝟙 _)), eA.hom ≫ Functor.curry.map s,
    Functor.curry.map a ≫ eA.inv, Functor.curry.map b ≫ eB.inv, ?_, ?_, fun m M => ?_,
    fun m M => ?_, fun m M => ?_⟩
  · rw [Category.assoc, ← Functor.map_comp_assoc, hsa]
    exact (congrArg (fun t => eA.hom ≫ t ≫ eA.inv) (Functor.curry.map_id _)).trans
      ((congrArg (eA.hom ≫ ·) (Category.id_comp _)).trans eA.hom_inv_id)
  · rw [Category.assoc, ← Functor.map_comp_assoc, hsb]
    exact (Functor.currying.unitIso.hom.naturality_assoc r eB.inv).symm.trans
      ((congrArg (r ≫ ·) eB.hom_inv_id).trans (Category.comp_id r))
  all_goals
    have iA : SSet.KanComplex ((Functor.uncurry.obj A).obj (m, M)) := kA m M
    have iB : SSet.KanComplex ((Functor.uncurry.obj B).obj (m, M)) := kB m M
  · exact kanComplex_hoPullback _ _
  · have : Fibration (a.app (m, M)) := fibration_hoPullback_fst _ _
    have t := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := a.app (m, M))
      (isWeakEquivalence_hoPullback_fst_of_right _ (isWeakEquivalence_id _))
    exact MorphismProperty.comp_mem _ _ _ t (MorphismProperty.of_isIso _ ((eA.inv.app m).app M))
  · have : Fibration (b.app (m, M)) := fibration_hoPullback_snd _ _
    have t := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence (p := b.app (m, M))
      (isWeakEquivalence_hoPullback_snd_of_left _ (hr m M))
    exact MorphismProperty.comp_mem _ _ _ t (MorphismProperty.of_isIso _ ((eB.inv.app m).app M))

variable {k : Type w} [Field k] [PerfectField k]

/-- A presentation lifts along a levelwise trivial fibration, with any labels of objects over the
given ones. -/
theorem exists_presentation_of_fibration {E B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} {b : E ⟶ B}
    (hb : ∀ m, IsLevelTrivialFibration (b.app m)) (hE : IsSymmetricMonoidalComplete E)
    (P : TCPresentation k B) (obj : FinTensorCat.{w, w, w + 1} k → (E.obj (1 : ℕ)).Obj)
    (hobj : ∀ C, objMap (b.app (1 : ℕ)) (obj C) = P.obj C) :
    ∃ Q : TCPresentation k E, Q.obj = obj := by
  have t₁ : ∀ C D, IsLevelTrivialFibration (oneMap (b.app (1 : ℕ)) (hobj C) (hobj D)) :=
    fun C D => (hb (1 : ℕ)).homSpaceMapOfEq _ _
  obtain ⟨one, hone⟩ : ∃ o : ∀ {C D}, FinBimodCat k C D →
      (oneHom (E.obj (1 : ℕ)) (obj C) (obj D)).Obj,
      ∀ {C D} (M : FinBimodCat k C D),
        objMap (oneMap (b.app (1 : ℕ)) (hobj C) (hobj D)) (o M) = P.one M :=
    ⟨fun M => ((t₁ _ _).exists_objMap_eq (P.one M)).choose,
      fun M => ((t₁ _ _).exists_objMap_eq (P.one M)).choose_spec⟩
  let R := FinBimodCat.regular (FinTensorCat.vect k)
  have t₂ : IsLevelTrivialFibration (twoMap (b.app (1 : ℕ)) (hobj _) (hobj _) (hone R) (hone R)) :=
    (t₁ _ _).homSpaceMapOfEq _ _
  obtain ⟨G, hG⟩ := t₂.exists_objMap_eq (P.two (𝟙 R))
  obtain ⟨two, three, L, -⟩ := exists_lifts_two_three (hb (1 : ℕ)) P hobj hone (𝟙 R) G hG
  exact ⟨presentationOfLifts hb hE P L, rfl⟩

/-- A presentation of the target of a levelwise weak equivalence gives one of the source, with any
labels of objects over the given ones. -/
theorem exists_presentation_of_levelwise {A B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (r : A ⟶ B)
    (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K)) (hA : IsSymmetricMonoidalComplete A)
    (P : TCPresentation k B) (obj : FinTensorCat.{w, w, w + 1} k → (A.obj (1 : ℕ)).Obj)
    (hobj : ∀ C, objMap (r.app (1 : ℕ)) (obj C) = P.obj C) :
    ∃ Q : TCPresentation k A, Q.obj = obj := by
  obtain ⟨E, s, a, b, hsa, rfl, kE, ha, hb⟩ := exists_trivialFibration_factorisation r hr
    (fun m K => (hA.2 m).2.1 K.unop) fun m K => (P.monoidal.2 m).2.1 K.unop
  obtain ⟨Q, hQ⟩ := exists_presentation_of_fibration hb (isSymmetricMonoidalComplete_of_levelwise a
    kE (fun m => (ha m).isWeakEquivalence_app) hA) P (fun C => objMap (s.app (1 : ℕ)) (obj C)) hobj
  have h : ∀ C, objMap (a.app (1 : ℕ)) (Q.obj C) = obj C := fun C => by
    rw [hQ]
    exact congrArg (fun t : A ⟶ A => objMap (t.app (1 : ℕ)) (obj C)) hsa
  exact exists_presentation_of_image (fun M => (ha _).isWeakEquivalence_app M) hA Q h

end FusionFieldTheory
