import Canon.PrTensor.Presentation.Proofs.TensPort.DoubleTriangle
import Canon.PrTensor.Presentation.Proofs.TensPort.TriangleComposite
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.SpanLift

/-!
# Images of strict cells in spaces of arrows with named ends

Along a commuting square `p ≫ π = face ≫ ψ` a strict morphism goes to the arrow of its face,
between named ends, in two successive dimensions. Invertible arrows and commuting squares go
along maps between complete spaces.

## Main results

* `BraidedDualizability.TensModel.objMap_homSpaceMapOfEq_homToMap`,
  `BraidedDualizability.TensModel.objMap_homSpaceMapOfEq_homToMap₂`: the images;
* `BraidedDualizability.TensModel.exists_squares_map`: squares along a map.
-/

universe v

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapHom mapCell₁ mapCell₂ cell)
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare homSpaceArrow)

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

section

variable {n : ℕ} {T A W V : NUpleSimplicialSpace.{v} (n + 1)}

variable (p : T ⟶ W) (π : W ⟶ V) (face : T ⟶ A) (ψ : A ⟶ V)

/-- Along a commuting square the strict morphisms of the source go to those of the faces. -/
theorem homToMap_comp_homSpaceMapOfEq (e : p ≫ π = face ≫ ψ) (s t : T.Obj)
    (h₀ : objMap π (objMap p s) = objMap ψ (objMap face s))
    (h₁ : objMap π (objMap p t) = objMap ψ (objMap face t)) :
    homToMap p s t ≫ homSpaceMapOfEq π h₀ h₁ =
      mapHom face s t ≫ homToMap ψ (objMap face s) (objMap face t) := by
  have e₁ : homSpaceMap p s t ≫ homSpaceMapOfEq π h₀ h₁ =
      homSpaceMap face s t ≫ homSpaceMap ψ (objMap face s) (objMap face t) :=
    ((homSpaceMapOfEq_comp p π rfl rfl h₀ h₁ h₀ h₁).symm.trans
      (homSpaceMapOfEq_congr e h₀ h₁ rfl rfl)).trans
      (homSpaceMapOfEq_comp face ψ rfl rfl rfl rfl rfl rfl)
  exact (Category.assoc _ _ _).trans ((congrArg (homTo T s t ≫ ·) e₁).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (mapHom_comp_homTo face s t).symm).trans
      (Category.assoc _ _ _))))

/-- Along a commuting square a strict morphism with a given face goes to the arrow of the
face. -/
theorem objMap_homSpaceMapOfEq_homToMap (e : p ≫ π = face ≫ ψ) {s t : T.Obj} {a b : A.Obj}
    (hs : objMap face s = a) (ht : objMap face t = b)
    (h₀ : objMap π (objMap p s) = objMap ψ a) (h₁ : objMap π (objMap p t) = objMap ψ b)
    (v : (Hom s t).Object) (F : (Hom a b).Object) (hv : mapCell₁ face v.1 = F.1) :
    objMap (homSpaceMapOfEq π h₀ h₁) (objMap (homToMap p s t) v) =
      objMap (homToMap ψ a b) F := by
  subst hs ht
  exact (congrArg (fun φ => objMap φ v)
    (homToMap_comp_homSpaceMapOfEq p π face ψ e s t h₀ h₁)).trans
    (congrArg (objMap (homToMap ψ _ _)) (Subtype.ext hv))

end

/-- In the second dimension too, a strict cell with a given face goes along a commuting square
to the arrow of the face. -/
theorem objMap_homSpaceMapOfEq_homToMap₂ {T A W V : NUpleSimplicialSpace.{v} 2}
    (p : T ⟶ W) (π : W ⟶ V) (face : T ⟶ A) (ψ : A ⟶ V) (e : p ≫ π = face ≫ ψ) {s t : T.Obj}
    {a b : A.Obj} (hs : objMap face s = a) (ht : objMap face t = b)
    (h₀ : objMap π (objMap p s) = objMap ψ a) (h₁ : objMap π (objMap p t) = objMap ψ b)
    {v v' : (Hom s t).Object} {F F' : (Hom a b).Object} (hv : mapCell₁ face v.1 = F.1)
    (hv' : mapCell₁ face v'.1 = F'.1)
    (k₀ : objMap (homSpaceMapOfEq π h₀ h₁) (objMap (homToMap p s t) v) =
      objMap (homToMap ψ a b) F)
    (k₁ : objMap (homSpaceMapOfEq π h₀ h₁) (objMap (homToMap p s t) v') =
      objMap (homToMap ψ a b) F')
    (w : (Hom v v').Object) (η : (Hom F F').Object)
    (hw : mapCell₂ face (cell w) = cell η) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq π h₀ h₁) k₀ k₁)
        (objMap (homToMap (homToMap p s t) v v') w) =
      objMap (homToMap (homToMap ψ a b) F F') η := by
  subst hs ht
  exact objMap_homSpaceMapOfEq_homToMap (homToMap p s t) (homSpaceMapOfEq π h₀ h₁)
    (mapHom face s t) (homToMap ψ _ _) (homToMap_comp_homSpaceMapOfEq p π face ψ e s t h₀ h₁)
    (Subtype.ext hv) (Subtype.ext hv') k₀ k₁ w η (Subtype.ext hw)

section

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)}

/-- Forgetting the paths of arrows with named ends commutes with maps. -/
theorem homSpaceMapOfEq_comp_homSpaceArrow (π : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap π x = x') (hy : objMap π y = y') :
    homSpaceMapOfEq π hx hy ≫ homSpaceArrow Y x' y' =
      homSpaceArrow X x y ≫ (curryMap π).app (op ⦋1⦌) := by
  subst hx hy
  exact NatTrans.ext (funext fun k => homSpaceMap_app_comp_fst π x y k)

variable {P A A' : NUpleSimplicialSpace.{v} (n + 1)}

/-- Invertible arrows and commuting squares over a family of arrows go along a map to a complete
space. -/
theorem exists_squares_map (θ : A ⟶ A') (hA' : IsCompleteNFoldSegal A') (α : P ⟶ A) {α' : P ⟶ A'}
    (e : α ≫ θ = α') {T : Type*} {S : T → T → Type*} (F : T → A.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ) (F τ')).Obj) (t : T → P.Obj)
    (u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj)
    (a : ∀ τ, (A.homSpace (objMap α (t τ)) (F τ)).Obj) (ha : ∀ τ, IsInvertibleArrow A (a τ))
    (hsq : ∀ {τ τ' : T} (s : S τ τ'),
      IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) (u s)) (a τ') (a τ) (Fm s)) :
    ∃ a' : ∀ τ, (A'.homSpace (objMap α' (t τ)) (objMap θ (F τ))).Obj,
      (∀ τ, IsInvertibleArrow A' (a' τ)) ∧
        ∀ {τ τ' : T} (s : S τ τ'),
          IsCommutingSquare A' (objMap (homSpaceMap α' (t τ) (t τ')) (u s)) (a' τ') (a' τ)
            (objMap (homSpaceMap θ (F τ) (F τ')) (Fm s)) := by
  subst e
  have hi : ∀ τ, IsIso (hoCat.homMk (a τ)) := fun τ =>
    isIso_hoCat_homMk_of_isInvertibleArrow (ha τ)
  choose a' ha' ea' using fun τ => exists_isInvertibleArrow hA'
    ((hoCat.map θ).mapIso (@asIso _ _ _ _ (hoCat.homMk (a τ)) (hi τ)))
  refine ⟨a', ha', fun {τ τ'} s => isCommutingSquare_of_homMk_comp_eq hA' ?_⟩
  have hu : hoCat.homMk (objMap (homSpaceMap (α ≫ θ) (t τ) (t τ')) (u s)) =
      (hoCat.map θ).map (hoCat.homMk (objMap (homSpaceMap α (t τ) (t τ')) (u s))) := by
    rw [hoCat.map_map_homMk, homSpaceMap_comp]
    rfl
  refine (congrArg₂ (fun p q => p ≫ q) hu (ea' τ')).trans ?_
  refine ((hoCat.map θ).map_comp _ _).symm.trans ?_
  refine (congrArg (hoCat.map θ).map (hoCat_homMk_comp_eq_of_isCommutingSquare (hsq s))).trans ?_
  exact ((hoCat.map θ).map_comp _ _).trans
    (congrArg₂ (fun p q => p ≫ q) (ea' τ).symm (hoCat.map_map_homMk θ (Fm s)))

end

end BraidedDualizability.TensModel

end
