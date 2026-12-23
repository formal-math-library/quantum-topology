import Canon.Bridge.Proofs.HigherCat.Components
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularHom
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularSection
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.UnderlyingHom
import Canon.TensorCat.TC.Presentation

/-!
# Label maps into a completion of the underlying fold Segal space

A *label map* carries a subspace `W` of an injectively fibrant uple space `X`, large enough to
contain the globular part, into a complete fold Segal space `B` that is a completion of the
underlying fold Segal space of `X`, up to the iterated spaces of morphisms.  Spaces of strict
morphisms inherit label maps, and a label map reaches, reflects and detects what `X` does.

## Main definitions and results

* `BraidedDualizability.BrTensModel.IsGlobularSource`
* `BraidedDualizability.BrTensModel.IsLabelMap`, `IsLabelMap.homToMap`, `isLabelMap_globularι`
* `IsLabelMap.exists_isEquivalentObj`, `IsLabelMap.isHomotopyDiscrete`
-/

universe u

noncomputable section

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace BraidedDualizability.BrTensModel

open Canon.MultiSimplicialSpace (Hom mapHom)

variable {n : ℕ}

/-- A levelwise injective map through which the inclusion of the globular part factors. -/
structure IsGlobularSource {W X : NUpleSimplicialSpace.{u} n} (incl : W ⟶ X) : Prop where
  /-- The map is injective in every degree. -/
  injective : ∀ k d, Function.Injective ((incl.app k).app d)
  /-- The globular part lifts along the map. -/
  exists_section : ∃ s : globularObj X ⟶ W, s ≫ incl = globularι X

namespace IsGlobularSource

variable {W X : NUpleSimplicialSpace.{u} n} {incl : W ⟶ X}

/-- The inclusion of the globular part is a globular source. -/
protected theorem globularι (X : NUpleSimplicialSpace.{u} n) :
    IsGlobularSource (globularι X) :=
  ⟨fun _ _ _ _ e => Subtype.ext e, ⟨𝟙 _, Category.id_comp _⟩⟩

/-- The spaces of morphisms of a globular source are globular sources. -/
protected theorem mapHom {W X : NUpleSimplicialSpace.{u} (n + 1)} {incl : W ⟶ X}
    (h : IsGlobularSource incl) (x y : W.Obj) : IsGlobularSource (mapHom incl x y) := by
  refine ⟨fun k d _ _ e => Subtype.ext (h.injective _ _ (congrArg Subtype.val e)), ?_⟩
  obtain ⟨s, hs⟩ := h.exists_section
  have key : ∀ z : W.Obj, ∃ c, objMap s (globularObject c) = z := fun z =>
    ⟨objMap incl z, h.injective _ _ (congrArg (fun t => objMap t (globularObject _)) hs)⟩
  obtain ⟨c, rfl⟩ := key x
  obtain ⟨c', rfl⟩ := key y
  have lift : ∀ t, t = globularι X →
      ∃ r : globularObj (Hom (objMap t (globularObject c)) (objMap t (globularObject c'))) ⟶
        Hom (globularObject c) (globularObject c'),
        r ≫ mapHom t (globularObject c) (globularObject c') = globularι _ := fun t ht => by
    subst ht
    exact ⟨homLift _ _, homLift_mapHom _ _⟩
  obtain ⟨r, hr⟩ := lift (s ≫ incl) hs
  exact ⟨r ≫ mapHom s _ _, hr⟩

/-- With no direction left a globular source is the whole space. -/
theorem isIso_app_zeroIndex {W X : NUpleSimplicialSpace.{u} 0} {incl : W ⟶ X}
    (h : IsGlobularSource incl) : IsIso (incl.app (op (zeroIndex 0))) := by
  obtain ⟨s, hs⟩ := h.exists_section
  have : ∀ d, IsIso ((incl.app (op (zeroIndex 0))).app d) := fun d =>
    (isIso_iff_bijective _).2 ⟨h.injective _ d, fun σ =>
      ⟨(s.app _).app d ⟨σ, fun i => i.elim0⟩,
        congrArg (fun t : globularObj X ⟶ X =>
          (t.app (op (zeroIndex 0))).app d ⟨σ, fun i => i.elim0⟩) hs⟩⟩
  exact NatIso.isIso_of_isIso_app _

end IsGlobularSource

/-- A map `φ` from a globular source of an injectively fibrant uple space into a complete fold
Segal space that factors through a space underlying-equivalent to that space and a Dwyer–Kan
equivalence. -/
structure IsLabelMap {W X B : NUpleSimplicialSpace.{u} n} (incl : W ⟶ X) (φ : W ⟶ B) :
    Prop where
  /-- The source contains the globular part. -/
  isGlobularSource : IsGlobularSource incl
  /-- The ambient space is injectively fibrant. -/
  isInjectivelyFibrant : Canon.IsInjectivelyFibrant X
  /-- The target is complete. -/
  isComplete : IsCompleteNFoldSegal B
  /-- The factorisation. -/
  exists_factorisation : ∃ (V X' : NUpleSimplicialSpace.{u} n) (e : X ⟶ X') (u : V ⟶ X')
    (g : W ⟶ V) (i : V ⟶ B), (∀ k, IsWeakEquivalence (e.app k)) ∧ IsUnderlyingEquivalence u ∧
      IsDwyerKanEquivalence i ∧ g ≫ u = incl ≫ e ∧ g ≫ i = φ

/-- The globular part of an injectively fibrant uple space labels a completion of its underlying
fold Segal space. -/
theorem isLabelMap_globularι {X B : NUpleSimplicialSpace.{u} n}
    (hX : Canon.IsInjectivelyFibrant X) {i : (underlyingSegal n).obj X ⟶ B}
    (hi : IsCompletion i) :
    IsLabelMap (globularι X) ((globularToUnderlying n).app X ≫ i) :=
  ⟨.globularι X, hX, hi.2.1, _, X, 𝟙 X, (underlyingSegalCounit n).app X, _, i,
    fun _ => isWeakEquivalence_id _,
    isUnderlyingEquivalence_counit X (kanComplex_of_isInjectivelyFibrant hX), hi.2.2,
    (globularToUnderlying_counit n X).trans (Category.comp_id _).symm, rfl⟩

namespace IsLabelMap

/-- Equal maps induce the same map on strict morphisms, up to the equality of their targets. -/
theorem homToMap_congr {W Y : NUpleSimplicialSpace.{u} (n + 1)} {s t : W ⟶ Y} (h : s = t)
    (x y : W.Obj) :
    HigherCat.homToMap s x y ≫ eqToHom (by rw [h]) = HigherCat.homToMap t x y := by
  subst h
  exact Category.comp_id _

/-- The map induced on strict morphisms by a composite. -/
theorem homToMap_comp {W Y Z : NUpleSimplicialSpace.{u} (n + 1)} (s : W ⟶ Y) (t : Y ⟶ Z)
    (x y : W.Obj) :
    HigherCat.homToMap (s ≫ t) x y = HigherCat.homToMap s x y ≫ homSpaceMap t _ _ :=
  (congrArg (homTo W x y ≫ ·) (homSpaceMap_comp s t x y)).trans (Category.assoc _ _ _).symm

/-- The map induced on strict morphisms by a composite with a first map. -/
theorem mapHom_comp_homToMap {W X Z : NUpleSimplicialSpace.{u} (n + 1)} (s : W ⟶ X) (t : X ⟶ Z)
    (x y : W.Obj) :
    mapHom s x y ≫ HigherCat.homToMap t (objMap s x) (objMap s y) =
      HigherCat.homToMap (s ≫ t) x y := by
  rw [homToMap_comp]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ homSpaceMap t _ _) (mapHom_comp_homTo s x y)))

/-- A levelwise weak equivalence followed by an equality is one. -/
theorem isWeakEquivalence_comp_eqToHom {m : ℕ} {A B C : NUpleSimplicialSpace.{u} m} (f : A ⟶ B)
    (c : B = C) (hf : ∀ k, IsWeakEquivalence (f.app k)) (k : (Fin m → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((f ≫ eqToHom c).app k) := by
  subst c
  rw [eqToHom_refl, Category.comp_id]
  exact hf k

/-- A label map induces label maps on the spaces of strict morphisms. -/
protected theorem homToMap {W X B : NUpleSimplicialSpace.{u} (n + 1)} {incl : W ⟶ X} {φ : W ⟶ B}
    (h : IsLabelMap incl φ) (x y : W.Obj) :
    IsLabelMap (mapHom incl x y) (HigherCat.homToMap φ x y) := by
  obtain ⟨V, X', e, u, g, i, he, hu, hi, hgu, hgi⟩ := h.exists_factorisation
  subst hgi
  refine ⟨h.isGlobularSource.mapHom x y,
    Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom _ _ h.isInjectivelyFibrant,
    isCompleteNFoldSegal_homSpace h.isComplete _ _, ?_⟩
  have c : X'.homSpace (objMap e (objMap incl x)) (objMap e (objMap incl y)) =
      X'.homSpace (objMap u (objMap g x)) (objMap u (objMap g y)) := by
    have hp : ∀ z : W.Obj, objMap e (objMap incl z) = objMap u (objMap g z) := fun z =>
      congrArg (fun t : W ⟶ X' => objMap t z) hgu.symm
    rw [hp x, hp y]
  refine ⟨_, _, HigherCat.homToMap e (objMap incl x) (objMap incl y) ≫ eqToHom c,
    homSpaceMap u (objMap g x) (objMap g y), HigherCat.homToMap g x y,
    homSpaceMap i (objMap g x) (objMap g y), fun k => ?_, hu.homSpaceMap _ _, hi.2 _ _, ?_,
    (homToMap_comp g i x y).symm⟩
  · exact isWeakEquivalence_comp_eqToHom _ c (fun l =>
      isWeakEquivalence_homToMap e h.isInjectivelyFibrant hu.kan_target he
        (objMap incl x) (objMap incl y) l) k
  · refine (homToMap_comp g u x y).symm.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [mapHom_comp_homToMap]
    exact (homToMap_congr hgu.symm x y).symm

/-- Over a complete space a Dwyer–Kan equivalence reaches every component of objects. -/
theorem exists_π₀_mk_objMap_eq {V B : NUpleSimplicialSpace.{u} n} {i : V ⟶ B}
    (hB : IsCompleteNFoldSegal B) (hi : IsDwyerKanEquivalence i) (y : B.Obj) :
    ∃ v, SSet.π₀.mk (objMap i v) = SSet.π₀.mk y := by
  cases n with
  | zero =>
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ hi).2 (SSet.π₀.mk y)
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨v, hc⟩
  | succ n =>
    obtain ⟨v, hv⟩ := hi.1 y
    exact ⟨v, (isEquivalentObj_iff_of_isCompleteNFoldSegal hB _ _).1 hv⟩

variable {W X B : NUpleSimplicialSpace.{u} n} {incl : W ⟶ X} {φ : W ⟶ B}

/-- Objects that reach every component of the ambient space reach every object of the target
up to equivalence. -/
theorem exists_isEquivalentObj (h : IsLabelMap incl φ) {ι : Sort*} {P : ι → W.Obj}
    (hP : Function.Surjective fun a => SSet.π₀.mk (objMap incl (P a))) (y : B.Obj) :
    ∃ a, IsEquivalentObj B (objMap φ (P a)) y := by
  obtain ⟨V, X', e, u, g, i, he, hu, hi, hgu, hgi⟩ := h.exists_factorisation
  obtain ⟨v, hv⟩ := exists_π₀_mk_objMap_eq h.isComplete hi y
  obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ (he _)).2 (SSet.π₀.mk (objMap u v))
  obtain ⟨a, rfl⟩ := hP c
  have hg : SSet.π₀.mk (objMap g (P a)) = SSet.π₀.mk v :=
    (IsWeakEquivalence.bijective_mapπ₀ hu.isWeakEquivalence_zeroIndex).1
      ((congrArg (fun t => SSet.π₀.mk (objMap t (P a))) hgu).trans hc)
  refine ⟨a, (isEquivalentObj_iff_of_isCompleteNFoldSegal h.isComplete _ _).2 (Eq.trans ?_ hv)⟩
  exact (congrArg (fun t => SSet.π₀.mk (objMap t (P a))) hgi).symm.trans
    (congrArg (SSet.mapπ₀ (i.app (op (zeroIndex n)))) hg)

section Zero

variable {W X B : NUpleSimplicialSpace.{u} 0} {incl : W ⟶ X} {φ : W ⟶ B}

/-- With no direction left a label map is a weak equivalence. -/
theorem isWeakEquivalence_app_zeroIndex (h : IsLabelMap incl φ) :
    IsWeakEquivalence (φ.app (op (zeroIndex 0))) := by
  obtain ⟨V, X', e, u, g, i, he, hu, hi, hgu, hgi⟩ := h.exists_factorisation
  have := h.isGlobularSource.isIso_app_zeroIndex
  have hg : IsWeakEquivalence (g.app (op (zeroIndex 0))) := by
    refine hu.isWeakEquivalence_zeroIndex.of_comp_right ?_
    rw [← NatTrans.comp_app, hgu, NatTrans.comp_app]
    exact (isWeakEquivalence_of_isIso _).comp (he _)
  rw [← hgi, NatTrans.comp_app]
  exact hg.comp hi

/-- Objects in different components of the ambient space have inequivalent labels. -/
theorem eq_of_isEquivalentObj (h : IsLabelMap incl φ) {ι : Sort*} {P : ι → W.Obj}
    (hP : Function.Injective fun a => SSet.π₀.mk (objMap incl (P a))) {a b : ι}
    (hab : IsEquivalentObj B (objMap φ (P a)) (objMap φ (P b))) : a = b :=
  hP (congrArg (SSet.mapπ₀ (incl.app (op (zeroIndex 0))))
    (@(IsWeakEquivalence.bijective_mapπ₀ h.isWeakEquivalence_app_zeroIndex).1
      (SSet.π₀.mk (P a)) (SSet.π₀.mk (P b))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal h.isComplete _ _).1 hab)))

/-- If the components of the ambient space are contractible, the target is homotopy discrete. -/
theorem isHomotopyDiscrete (h : IsLabelMap incl φ)
    (hc : ∀ c : SSet.π₀ (X.obj (op (zeroIndex 0))), Canon.IsWeakEquivalence
      (terminal.from (Canon.componentsSubcomplex (X.obj (op (zeroIndex 0))) {c} : SSet))) :
    TensorCat.IsHomotopyDiscrete B.core := by
  have := h.isGlobularSource.isIso_app_zeroIndex
  have := kanComplex_of_isInjectivelyFibrant h.isInjectivelyFibrant (op (zeroIndex 0))
  exact (isWeakEquivalence_toComponents_iff_exists _).1
    ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
        h.isWeakEquivalence_app_zeroIndex).1
      ((isWeakEquivalence_toComponents_iff_of_isWeakEquivalence
          (isWeakEquivalence_of_isIso (incl.app (op (zeroIndex 0))))).2
        (isWeakEquivalence_toComponents_of_components hc)))

end Zero

end IsLabelMap

end BraidedDualizability.BrTensModel

end
