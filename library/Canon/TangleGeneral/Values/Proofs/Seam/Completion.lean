import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.TangleGeneral.Values.Proofs.Plane
import Canon.TangleGeneral.Values.Proofs.Seam.Basic
import Canon.TangleGeneral.Values.Proofs.Seam.Vertices

/-!
# Completion of a plane

A plane is complete in the second direction, so its spaces of arrows are complete, and a
Dwyer–Kan equivalence into a complete Segal space in two directions is a weak equivalence on them.
Such a map is therefore a seam; every plane has one.

## Main statements

* `TangleGeneral.Values.isSeam_of_isCompletion`
* `TangleGeneral.Values.exists_seam`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Values

variable {Y Z : Local.Diagram 2}

/-- The spaces of arrows of a plane are complete. -/
theorem IsPlane.isCompleteNFoldSegal_homSpace (hY : IsPlane Y)
    (x y : NUpleSimplicialSpace.Obj Y) :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.homSpace (n := 1) Y x y) := by
  have hs : ∀ a : SimplexCategory,
      SatisfiesCSS ((NUpleSimplicialSpace.curry (n := 1) Y).obj (op a)) 0 := fun a =>
    SatisfiesCSS.curry_obj (n := 1) (i := 0) (X := Y) hY.complete a
  refine ⟨hY.segal.homSpace (n := 1) x y, fun K =>
    kanComplex_homSpace_obj (n := 1) (fun M => hY.fibrant.kanComplex_obj M) x y (op K), fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact SatisfiesCSS.hoPullbackFunctor _ _ (hs ⦋1⦌) ((hs ⦋0⦌).tensor (hs ⦋0⦌))
    (satisfiesCSS_const_point 0)

/-- A completion of a plane is a seam. -/
theorem isSeam_of_isCompletion (hY : IsPlane Y) {c : Y ⟶ Z} (hc : HigherCat.IsCompletion c) :
    IsSeam c := by
  have hf : ∀ x y K, IsWeakEquivalence
      ((NUpleSimplicialSpace.homSpaceMap (n := 1) c x y).app K) := fun x y =>
    (hc.2.2.2 x y).isWeakEquivalence_app_of_isCompleteNFoldSegal
      (hY.isCompleteNFoldSegal_homSpace x y)
      (HigherCat.isCompleteNFoldSegal_homSpace (n := 1) hc.2.1 _ _)
  refine ⟨fun K => ?_⟩
  have := fun M : Fin 2 → SimplexCategory => hY.fibrant.kanComplex_obj (op M)
  have := hc.2.1.2.1
  have := kanComplex_vertexPower (op (K 0)) (Y.obj (op (zeroIndex 2)))
  have := kanComplex_vertexPower (op (K 0)) (Z.obj (op (zeroIndex 2)))
  refine IsHomotopyPullback.of_isWeakEquivalence_lift (vertices_naturality c K) ?_
  obtain ⟨a, k, rfl⟩ : ∃ a k, K = (consFunctor 1).obj (a, k) :=
    ⟨K 0, Fin.tail K, funext (Fin.cases rfl fun _ => rfl)⟩
  induction a using SimplexCategory.rec with | _ m => ?_
  exact isWeakEquivalence_lift_frontVertices (n := 1) hc.1 hc.2.1.1 hf k m

/-- Every plane has a seam to an injectively fibrant complete Segal space in two directions, which
is a completion. -/
theorem exists_seam (hY : IsPlane Y) : ∃ (Z : Local.Diagram 2) (c : Y ⟶ Z),
    Canon.IsInjectivelyFibrant Z ∧ IsCompleteNFoldSegal Z ∧ IsSeam c ∧
      HigherCat.IsCompletion c := by
  have kY := hY.fibrant.kanComplex_obj
  obtain ⟨Z₀, η, h⟩ := Canon.MultiSimplicialSpace.exists_isCompletion
    (Bridge.canon_isNFoldSegalSpace hY.segal kY)
  have cZ₀ := Bridge.isCompleteNFoldSegal_of_canon h.isComplete
  have kZ₀ : ∀ K, SSet.KanComplex (Z₀.obj K) := fun K => cZ₀.2.1 K.unop
  have hZ : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj Z₀) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant kZ₀
  let u := Canon.InjectiveReplacement.unit Z₀
  have hu : ∀ K, IsWeakEquivalence (u.app K) := fun K =>
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Z₀ K)
  have cZ := (isCompleteNFoldSegal_iff_of_isWeakEquivalence u hu kZ₀ hZ.kanComplex_obj).1 cZ₀
  have hc : HigherCat.IsCompletion (η ≫ u) :=
    ⟨hY.segal, cZ, (isDwyerKanEquivalence_iff_of_levelwise (f := η) (a := 𝟙 Y) (b := u)
      (Category.id_comp _).symm hY.segal cZ₀.1 hY.segal cZ.1 (fun _ => isWeakEquivalence_id _) hu
      kY kZ₀ kY hZ.kanComplex_obj).1 (isDwyerKanEquivalence_of_universal h)⟩
  exact ⟨_, η ≫ u, hZ, cZ, isSeam_of_isCompletion hY hc, hc⟩

end TangleGeneral.Values
