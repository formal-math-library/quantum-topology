import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ProductFamilies
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictImages

/-!
# Squares of strict cells over two points

Along squares from auxiliary spaces to the values at two points and at one point of a functor from
Segal's category, strict morphisms with prescribed faces give families of monoidal products in
the sense of `TensorCat.IsSymmetricTensorFamily`. The squares pass to spaces of all arrows, one
dimension at a time.

## Main results

* `BraidedDualizability.BrTensModel.objMap_homToMap_square`: images of the arrows of strict
  witnesses;
* `BraidedDualizability.BrTensModel.isSymmetricTensorFamily_of_strictSquares`: families from
  strict witnesses, with no exchange prescribed.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapCell₁ mapCell₂ mapCell₃ mapCell₄ cell cell₃ cell₄)
open TensorCat (foldMorphism)

namespace BraidedDualizability.BrTensModel

section Faces

variable {n : ℕ} {P A : NUpleSimplicialSpace.{u} (n + 2)} {α : P ⟶ A} {s t : P.Obj} {a b : A.Obj}
  {ha : objMap α s = a} {hb : objMap α t = b}

/-- The face of a strict 2-morphism, known by its cell. -/
theorem mapCell₁_strictFace {v v' : (Hom s t).Object} {w w' : (Hom a b).Object}
    (x : (Hom v v').Object) (y : (Hom w w').Object) (h : mapCell₂ α (cell x) = cell y) :
    mapCell₁ (strictFace α ha hb) x.1 = y.1 :=
  Subtype.ext h

end Faces

section HigherFaces

/-- The face of a face of a strict 3-morphism, in a 4-uple space, known by its cell. -/
theorem mapCell₁_strictFace₂ {P A : NUpleSimplicialSpace.{u} 4} {α : P ⟶ A} {s t : P.Obj}
    {a b : A.Obj} {ha : objMap α s = a} {hb : objMap α t = b} {v v' : (Hom s t).Object}
    {w w' : (Hom a b).Object} {hv : objMap (strictFace α ha hb) v = w}
    {hv' : objMap (strictFace α ha hb) v' = w'} {u u' : (Hom v v').Object}
    {z z' : (Hom w w').Object} (x : (Hom u u').Object) (y : (Hom z z').Object)
    (h : mapCell₃ α (cell₃ x) = cell₃ y) :
    mapCell₁ (strictFace (strictFace α ha hb) hv hv') x.1 = y.1 :=
  Subtype.ext (Subtype.ext h)

/-- The face of a face of a face of a strict 4-morphism, in a 4-uple space, known by its cell. -/
theorem mapCell₁_strictFace₃ {P A : NUpleSimplicialSpace.{u} 4} {α : P ⟶ A} {s t : P.Obj}
    {a b : A.Obj} {ha : objMap α s = a} {hb : objMap α t = b} {v v' : (Hom s t).Object}
    {w w' : (Hom a b).Object} {hv : objMap (strictFace α ha hb) v = w}
    {hv' : objMap (strictFace α ha hb) v' = w'} {u u' : (Hom v v').Object}
    {z z' : (Hom w w').Object} {hu : objMap (strictFace (strictFace α ha hb) hv hv') u = z}
    {hu' : objMap (strictFace (strictFace α ha hb) hv hv') u' = z'} {q q' : (Hom u u').Object}
    {r r' : (Hom z z').Object} (x : (Hom q q').Object) (y : (Hom r r').Object)
    (h : mapCell₄ α (cell₄ x) = cell₄ y) :
    mapCell₁ (strictFace (strictFace (strictFace α ha hb) hv hv') hu hu') x.1 = y.1 :=
  Subtype.ext (Subtype.ext (Subtype.ext h))

end HigherFaces

section Squares

variable {n : ℕ} {T P A W Y : NUpleSimplicialSpace.{u} (n + 1)} {p : T ⟶ P} {π : P ⟶ W}
  {α : T ⟶ A} {ψ : A ⟶ Y} {χ : Y ⟶ W} {s t : T.Obj} {a b : A.Obj}

/-- The image of a strict witness in the target of a square, between named ends, is the arrow of
its face. -/
theorem objMap_homSpaceMapOfEq_homTo_square {ψ : A ⟶ W} (e : p ≫ π = α ≫ ψ) (ha : objMap α s = a)
    (hb : objMap α t = b) {x y : P.Obj} (hs : objMap p s = x) (ht : objMap p t = y)
    (hx : objMap π x = objMap ψ a) (hy : objMap π y = objMap ψ b) (v : (Hom s t).Object)
    (F : (Hom a b).Object) (h : mapCell₁ α v.1 = F.1) :
    objMap (homSpaceMapOfEq π hx hy) (objMap (homSpaceMapOfEq p hs ht) (objMap (homTo T s t) v)) =
      objMap (homToMap ψ a b) F :=
  (congrArg (fun f => objMap f (objMap (homTo T s t) v))
    (homSpaceMapOfEq_square e hs ht hx hy ha hb rfl rfl)).trans
    (congrArg (objMap (homSpaceMap ψ a b)) (objMap_homSpaceMapOfEq_homTo α ha hb v F h))

/-- Over a square through a named image, the image of a strict witness is that of its face. -/
theorem objMap_eq_of_square (e : p ≫ π = α ≫ ψ ≫ χ) (ha : objMap α s = a) {x : Y.Obj}
    (hx : MapsObj ψ a x) : objMap π (objMap p s) = objMap χ x :=
  (congrArg (fun f => objMap f s) e).trans
    (congrArg (objMap χ) ((congrArg (objMap ψ) ha).trans hx))

/-- Over a square through named images, the image of the arrow of a strict witness is that of the
named arrow of its face. -/
theorem objMap_homToMap_square (e : p ≫ π = α ≫ ψ ≫ χ) (ha : objMap α s = a)
    (hb : objMap α t = b) {x y : Y.Obj} (hx : MapsObj ψ a x) (hy : MapsObj ψ b y)
    (v : (Hom s t).Object) {F : (Hom a b).Object} {M : (Y.homSpace x y).Obj}
    (hM : MapsObj (homToMapOfEq ψ hx hy) F M) (h : mapCell₁ α v.1 = F.1) :
    objMap (homSpaceMapOfEq π (objMap_eq_of_square e ha hx) (objMap_eq_of_square e hb hy))
      (objMap (homToMap p s t) v) = objMap (homSpaceMap χ x y) M := by
  subst hx hy hM
  exact (objMap_homSpaceMapOfEq_homTo_square e ha hb rfl rfl _ _ v F h).trans
    (congrArg (fun f => objMap f (objMap (homTo A a b) F)) (homSpaceMap_comp ψ χ a b))

end Squares

section Images

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

variable {P' A₁ A₂ A₃ Y₁ Y₂ Y₃ : NUpleSimplicialSpace.{u} (n + 1)} {p : P' ⟶ A.obj (2 : ℕ)}
  {α₁ : P' ⟶ A₁} {α₂ : P' ⟶ A₂} {α₃ : P' ⟶ A₃} {ψ₁ : A₁ ⟶ Y₁} {ψ₂ : A₂ ⟶ Y₂} {ψ₃ : A₃ ⟶ Y₃}
  {χ₁ : Y₁ ⟶ A.obj (1 : ℕ)} {χ₂ : Y₂ ⟶ A.obj (1 : ℕ)} {χ₃ : Y₃ ⟶ A.obj (1 : ℕ)}

/-- Over squares to the two Segal maps and the product, strict witnesses with given faces make
the named arrows of the faces a family of monoidal products, with no exchange prescribed. -/
theorem isSymmetricTensorFamily_of_strictSquares (hA : IsSymmetricMonoidal A)
    (e₁ : p ≫ A.map (SegalGamma.segalMorphism 2 0) = α₁ ≫ ψ₁ ≫ χ₁)
    (e₂ : p ≫ A.map (SegalGamma.segalMorphism 2 1) = α₂ ≫ ψ₂ ≫ χ₂)
    (e₃ : p ≫ A.map foldMorphism = α₃ ≫ ψ₃ ≫ χ₃)
    {T : Type*} {S : T → T → Type*} (t : T → P'.Obj)
    {a₁ : T → A₁.Obj} {a₂ : T → A₂.Obj} {a₃ : T → A₃.Obj}
    {L₁ : T → Y₁.Obj} {L₂ : T → Y₂.Obj} {L₃ : T → Y₃.Obj}
    (h₁ : ∀ τ, objMap α₁ (t τ) = a₁ τ) (h₂ : ∀ τ, objMap α₂ (t τ) = a₂ τ)
    (h₃ : ∀ τ, objMap α₃ (t τ) = a₃ τ) (k₁ : ∀ τ, MapsObj ψ₁ (a₁ τ) (L₁ τ))
    (k₂ : ∀ τ, MapsObj ψ₂ (a₂ τ) (L₂ τ)) (k₃ : ∀ τ, MapsObj ψ₃ (a₃ τ) (L₃ τ))
    {m₁ : ∀ {τ τ' : T}, S τ τ' → (Hom (a₁ τ) (a₁ τ')).Object}
    {m₂ : ∀ {τ τ' : T}, S τ τ' → (Hom (a₂ τ) (a₂ τ')).Object}
    {m₃ : ∀ {τ τ' : T}, S τ τ' → (Hom (a₃ τ) (a₃ τ')).Object}
    {M₁ : ∀ {τ τ' : T}, S τ τ' → (Y₁.homSpace (L₁ τ) (L₁ τ')).Obj}
    {M₂ : ∀ {τ τ' : T}, S τ τ' → (Y₂.homSpace (L₂ τ) (L₂ τ')).Obj}
    {M₃ : ∀ {τ τ' : T}, S τ τ' → (Y₃.homSpace (L₃ τ) (L₃ τ')).Obj}
    (n₁ : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₁ (k₁ τ) (k₁ τ')) (m₁ s) (M₁ s))
    (n₂ : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₂ (k₂ τ) (k₂ τ')) (m₂ s) (M₂ s))
    (n₃ : ∀ {τ τ' : T} (s : S τ τ'), MapsObj (homToMapOfEq ψ₃ (k₃ τ) (k₃ τ')) (m₃ s) (M₃ s))
    (hs : ∀ {τ τ' : T} (s : S τ τ'), ∃ v : (Hom (t τ) (t τ')).Object,
      mapCell₁ α₁ v.1 = (m₁ s).1 ∧ mapCell₁ α₂ v.1 = (m₂ s).1 ∧ mapCell₁ α₃ v.1 = (m₃ s).1)
    {B : Type*} [IsEmpty B] {l r : B → T} {Fb Gb Kb} :
    TensorCat.IsSymmetricTensorFamily A (T := T) (S := S) (B := B) l r
      (fun τ => objMap χ₁ (L₁ τ)) (fun τ => objMap χ₂ (L₂ τ)) (fun τ => objMap χ₃ (L₃ τ))
      (fun s => objMap (homSpaceMap χ₁ _ _) (M₁ s)) (fun s => objMap (homSpaceMap χ₂ _ _) (M₂ s))
      (fun s => objMap (homSpaceMap χ₃ _ _) (M₃ s)) Fb Gb Kb := by
  refine isSymmetricTensorFamily_of_images hA (fun τ => objMap p (t τ))
    (fun τ => objMap_eq_of_square e₁ (h₁ τ) (k₁ τ)) (fun τ => objMap_eq_of_square e₂ (h₂ τ) (k₂ τ))
    (fun τ => objMap_eq_of_square e₃ (h₃ τ) (k₃ τ)) (fun {τ τ'} s => ?_) fun β => isEmptyElim β
  obtain ⟨v, c₁, c₂, c₃⟩ := hs s
  exact ⟨objMap (homToMap p (t τ) (t τ')) v,
    congrArg _ (objMap_homToMap_square e₁ (h₁ τ) (h₁ τ') _ _ v (n₁ s) c₁),
    congrArg _ (objMap_homToMap_square e₂ (h₂ τ) (h₂ τ') _ _ v (n₂ s) c₂),
    congrArg _ (objMap_homToMap_square e₃ (h₃ τ) (h₃ τ') _ _ v (n₃ s) c₃)⟩

end Images

end BraidedDualizability.BrTensModel

end
