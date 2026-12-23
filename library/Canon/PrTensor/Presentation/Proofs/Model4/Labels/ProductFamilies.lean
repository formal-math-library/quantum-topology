import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.Lemmas.HigherCat.HoCat
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowSquares

/-!
# Families of monoidal products from witnesses with exact images

An object over two points with given images, and arrows between two of these whose images have
given classes, make a symmetric family of monoidal products. Squares of maps from spaces of higher
morphisms with named ends to the spaces of all morphisms of that dimension pass one dimension up.

* `BraidedDualizability.BrTensModel.isSymmetricTensorFamily_of_images`: the criterion;
* `BraidedDualizability.BrTensModel.arrowsOver_comp_curryMap`: one more level of arrows.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat (IsSymmetricTensorFamily foldMorphism swapMorphism)
open TensorCat.TCPresentation (homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.BrTensModel

section Maps

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- A map sends a class to the class of the image, up to names of the ends. -/
theorem hoCat_map_homMk_comp_eqToHom (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (a : (X.homSpace x y).Obj) :
    (hoCat.map f).map (hoCat.homMk a) ≫ eqToHom (congrArg hoCat.mk hy) =
      eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) a) := by
  subst hx hy
  rw [homSpaceMapOfEq_rfl, hoCat.map_map_homMk]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A square of maps gives one between the spaces of morphisms one dimension higher, with named
ends, and the spaces of all morphisms of that dimension. -/
theorem arrowsOver_comp_curryMap {U V X' Y' : NUpleSimplicialSpace.{u} (n + 1)} {πX : U ⟶ X'}
    {πY : V ⟶ Y'} {φ : X' ⟶ Y'} {ψ : U ⟶ V} (h : πX ≫ φ = ψ ≫ πY) {x y : U.Obj} {x' y' : V.Obj}
    (hx : objMap ψ x = x') (hy : objMap ψ y = y') :
    arrowsOver πX x y ≫ (curryMap φ).app (op ⦋1⦌) =
      homSpaceMapOfEq ψ hx hy ≫ arrowsOver πY x' y' := by
  change (homSpaceArrow U x y ≫ (curryMap πX).app (op ⦋1⦌)) ≫ (curryMap φ).app (op ⦋1⦌) =
    homSpaceMapOfEq ψ hx hy ≫ homSpaceArrow V x' y' ≫ (curryMap πY).app (op ⦋1⦌)
  rw [← Category.assoc (homSpaceMapOfEq ψ hx hy), homSpaceMapOfEq_homSpaceArrow ψ hx hy,
    Category.assoc, Category.assoc]
  exact congrArg (homSpaceArrow U x y ≫ ·)
    (congrArg (fun f => (curryMap f).app (op ⦋1⦌)) h)

end Maps

section Families

variable {n : ℕ} {Φ : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {T : Type*}
  {S : T → T → Type*}

/-- Objects over two points with the given images, arrows between them and from their exchanges
whose images have the classes of the given arrows, make a symmetric family of monoidal
products. -/
theorem isSymmetricTensorFamily_of_images (hΦ : IsSymmetricMonoidal Φ) {B : Type*} {l r : B → T}
    {F G K : T → (Φ.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((Φ.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((Φ.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((Φ.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    {Fb : ∀ β : B, ((Φ.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
    {Gb : ∀ β : B, ((Φ.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
    {Kb : ∀ β : B, ((Φ.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}
    (t : T → (Φ.obj (2 : ℕ)).Obj)
    (hF : ∀ τ, objMap (Φ.map (SegalGamma.segalMorphism 2 0)) (t τ) = F τ)
    (hG : ∀ τ, objMap (Φ.map (SegalGamma.segalMorphism 2 1)) (t τ) = G τ)
    (hK : ∀ τ, objMap (Φ.map foldMorphism) (t τ) = K τ)
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : ((Φ.obj (2 : ℕ)).homSpace (t τ) (t τ')).Obj,
      hoCat.homMk (objMap (homSpaceMapOfEq _ (hF τ) (hF τ')) u) = hoCat.homMk (Fm s) ∧
        hoCat.homMk (objMap (homSpaceMapOfEq _ (hG τ) (hG τ')) u) = hoCat.homMk (Gm s) ∧
          hoCat.homMk (objMap (homSpaceMapOfEq _ (hK τ) (hK τ')) u) = hoCat.homMk (Km s))
    (hb : ∀ β : B, ∃ u : ((Φ.obj (2 : ℕ)).homSpace (objMap (Φ.map swapMorphism) (t (l β)))
        (t (r β))).Obj,
      hoCat.homMk (objMap (homSpaceMapOfEq _
          ((TensorCat.objMap_swapMorphism_segalMorphism_zero Φ _).trans (hG _)) (hF _)) u) =
          hoCat.homMk (Fb β) ∧
        hoCat.homMk (objMap (homSpaceMapOfEq _
            ((TensorCat.objMap_swapMorphism_segalMorphism_one Φ _).trans (hF _)) (hG _)) u) =
            hoCat.homMk (Gb β) ∧
          hoCat.homMk (objMap (homSpaceMapOfEq _
            ((TensorCat.objMap_swapMorphism_foldMorphism Φ _).trans (hK _)) (hK _)) u) =
            hoCat.homMk (Kb β)) :
    IsSymmetricTensorFamily Φ l r F G K Fm Gm Km Fb Gb Kb := by
  refine ⟨hΦ, fun τ => hoCat.mk (t τ), fun τ => eqToIso (congrArg hoCat.mk (hF τ)),
    fun τ => eqToIso (congrArg hoCat.mk (hG τ)), fun τ => eqToIso (congrArg hoCat.mk (hK τ)),
    fun {τ τ'} s => ?_, fun β => ?_⟩
  · obtain ⟨u, h₁, h₂, h₃⟩ := hs s
    exact ⟨hoCat.homMk u,
      (hoCat_map_homMk_comp_eqToHom _ (hF τ) (hF τ') u).trans (congrArg (_ ≫ ·) h₁),
      (hoCat_map_homMk_comp_eqToHom _ (hG τ) (hG τ') u).trans (congrArg (_ ≫ ·) h₂),
      (hoCat_map_homMk_comp_eqToHom _ (hK τ) (hK τ') u).trans (congrArg (_ ≫ ·) h₃)⟩
  · obtain ⟨u, h₁, h₂, h₃⟩ := hb β
    refine ⟨hoCat.homMk u, ?_, ?_, ?_⟩
    · refine ((hoCat_map_homMk_comp_eqToHom _ _ (hF _) u).trans (congrArg (_ ≫ ·) h₁)).trans ?_
      exact (congrArg (· ≫ _) (eqToHom_trans _ (congrArg hoCat.mk (hG (l β)))).symm).trans
        (Category.assoc _ _ _)
    · refine ((hoCat_map_homMk_comp_eqToHom _ _ (hG _) u).trans (congrArg (_ ≫ ·) h₂)).trans ?_
      exact (congrArg (· ≫ _) (eqToHom_trans _ (congrArg hoCat.mk (hF (l β)))).symm).trans
        (Category.assoc _ _ _)
    · refine ((hoCat_map_homMk_comp_eqToHom _ _ (hK _) u).trans (congrArg (_ ≫ ·) h₃)).trans ?_
      exact (congrArg (· ≫ _) (eqToHom_trans _ (congrArg hoCat.mk (hK (l β)))).symm).trans
        (Category.assoc _ _ _)

end Families

end BraidedDualizability.BrTensModel

end
