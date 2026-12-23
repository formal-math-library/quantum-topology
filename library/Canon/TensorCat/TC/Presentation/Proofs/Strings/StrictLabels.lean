import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.Replacement
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.LabelMap

/-!
# Label maps into injectively fibrant spaces

A map into an injectively fibrant space is a *strict* label map when a levelwise weak equivalence
makes it one.  Strict label maps induce strict label maps on strict spaces of morphisms.

## Main definitions and results

* `BraidedDualizability.BrTensModel.IsStrictLabelMap`, `IsStrictLabelMap.mapHom`
-/

universe u w

noncomputable section

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace BraidedDualizability.BrTensModel

open Canon.MultiSimplicialSpace (Hom mapHom)

variable {n : ℕ}

/-- A map `φ` into an injectively fibrant space that a levelwise weak equivalence makes a label
map. -/
structure IsStrictLabelMap {W X Z : NUpleSimplicialSpace.{u} n} (incl : W ⟶ X) (φ : W ⟶ Z) :
    Prop where
  /-- The target is injectively fibrant. -/
  isInjectivelyFibrant : Canon.IsInjectivelyFibrant Z
  /-- The label map. -/
  exists_isLabelMap : ∃ (B : NUpleSimplicialSpace.{u} n) (e : Z ⟶ B),
    (∀ K, IsWeakEquivalence (e.app K)) ∧ IsLabelMap incl (φ ≫ e)

namespace IsStrictLabelMap

/-- A strict label map induces strict label maps on the spaces of strict morphisms. -/
protected theorem mapHom {W X Z : NUpleSimplicialSpace.{u} (n + 1)} {incl : W ⟶ X} {φ : W ⟶ Z}
    (h : IsStrictLabelMap incl φ) (x y : W.Obj) :
    IsStrictLabelMap (mapHom incl x y) (mapHom φ x y) := by
  obtain ⟨B, e, he, hφ⟩ := h.exists_isLabelMap
  refine ⟨Canon.MultiSimplicialSpace.isInjectivelyFibrant_hom _ _ h.isInjectivelyFibrant, _,
    HigherCat.homToMap e (objMap φ x) (objMap φ y), fun K =>
      isWeakEquivalence_homToMap e h.isInjectivelyFibrant (fun L => hφ.isComplete.2.1 L.unop) he
        _ _ K, ?_⟩
  exact (congrArg (IsLabelMap (mapHom incl x y)) (IsLabelMap.mapHom_comp_homToMap φ e x y)).mpr
    (hφ.homToMap x y)

variable {W X Z : NUpleSimplicialSpace.{u} n} {incl : W ⟶ X} {φ : W ⟶ Z}

/-- Objects that reach every component of the ambient space reach every component of the
target. -/
theorem surjective_π₀_mk (h : IsStrictLabelMap incl φ) {ι : Sort*} {P : ι → W.Obj}
    (hP : Function.Surjective fun a => SSet.π₀.mk (objMap incl (P a))) :
    Function.Surjective fun a => SSet.π₀.mk (objMap φ (P a)) := fun c => by
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨B, e, he, hφ⟩ := h.exists_isLabelMap
  obtain ⟨a, ha⟩ := hφ.exists_isEquivalentObj hP (objMap e z)
  exact ⟨a, (IsWeakEquivalence.bijective_mapπ₀ (he _)).1
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hφ.isComplete _ _).1 ha)⟩

/-- With no direction left the map factors through a weak equivalence of the ambient space. -/
theorem exists_weakEquivalence {W X Z : NUpleSimplicialSpace.{u} 0} {incl : W ⟶ X} {φ : W ⟶ Z}
    (h : IsStrictLabelMap incl φ) :
    ∃ Φ : X.obj (op (zeroIndex 0)) ⟶ Z.obj (op (zeroIndex 0)), Canon.IsWeakEquivalence Φ ∧
      incl.app (op (zeroIndex 0)) ≫ Φ = φ.app (op (zeroIndex 0)) := by
  obtain ⟨B, e, he, hφ⟩ := h.exists_isLabelMap
  have := hφ.isGlobularSource.isIso_app_zeroIndex
  refine ⟨inv (incl.app _) ≫ φ.app _, (isWeakEquivalence_iff _).2
    ((isWeakEquivalence_of_isIso _).comp (IsWeakEquivalence.of_comp_right (he _) ?_)),
    IsIso.hom_inv_id_assoc _ _⟩
  exact hφ.isWeakEquivalence_app_zeroIndex

section Zero

variable {W X Z : NUpleSimplicialSpace.{u} 0} {incl : W ⟶ X} {φ : W ⟶ Z}

/-- With no direction left objects in bijection with the components of the ambient space are in
bijection with those of the target. -/
theorem bijective_π₀_mk (h : IsStrictLabelMap incl φ) {ι : Sort*} {P : ι → W.Obj}
    (hP : Function.Bijective fun a => SSet.π₀.mk (objMap incl (P a))) :
    Function.Bijective fun a => SSet.π₀.mk (objMap φ (P a)) := by
  obtain ⟨Φ, hΦ, e⟩ := h.exists_weakEquivalence
  have key : ∀ a, SSet.mapπ₀ Φ (SSet.π₀.mk (objMap incl (P a))) = SSet.π₀.mk (objMap φ (P a)) :=
    fun a => (SSet.mapπ₀_mk Φ _).trans
      (congrArg (fun Ψ => SSet.π₀.mk (Ψ.app (op ⦋0⦌) (P a))) e)
  exact (congrArg Function.Bijective (funext key)).mp (hΦ.bijective_mapπ₀.comp hP)

/-- With no direction left an object in a contractible component of the ambient space goes to one
in the target. -/
theorem isWeakEquivalence_component (h : IsStrictLabelMap incl φ)
    (hX : Canon.IsInjectivelyFibrant X) (x : W.Obj)
    (hx : Canon.IsWeakEquivalence (terminal.from (Canon.componentsSubcomplex _
      {SSet.π₀.mk (objMap incl x)} : SSet))) :
    Canon.IsWeakEquivalence (terminal.from (Canon.componentsSubcomplex _
      {SSet.π₀.mk (objMap φ x)} : SSet)) := by
  obtain ⟨Φ, hΦ, e⟩ := h.exists_weakEquivalence
  have := kanComplex_of_isInjectivelyFibrant hX (op (zeroIndex 0))
  have := kanComplex_of_isInjectivelyFibrant h.isInjectivelyFibrant (op (zeroIndex 0))
  have e' : Φ.app (op ⦋0⦌) (objMap incl x) = objMap φ x :=
    congrArg (fun Ψ => Ψ.app (op ⦋0⦌) x) e
  rw [← e']
  exact Canon.TensorMoritaCells.isWeakEquivalence_terminal_componentsSubcomplex hΦ _ hx

end Zero

end IsStrictLabelMap

end BraidedDualizability.BrTensModel

end
