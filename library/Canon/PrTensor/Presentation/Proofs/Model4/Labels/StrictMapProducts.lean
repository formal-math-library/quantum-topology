import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictMapComposites

/-!
# Products of strict cells along a map of diagrams of spaces

Products of strict cells have images along every map of diagrams of spaces, since such a map
commutes with the two projections, the product and the exchange of a pair.

## Main definitions

* `BraidedDualizability.BrTensModel.StrictCells4.Products.map`: the images of the products.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor

section Squares

variable {n : ℕ}

/-- A commuting square of maps gives one of objects. -/
theorem objectMap_square {A B A' B' : MultiSimplicialSpace.{u} n} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : p ≫ f' = f ≫ q) (x : A.Object) :
    Object.map q (Object.map f x) = Object.map f' (Object.map p x) :=
  congrArg (fun t ↦ Object.map t x) h.symm

/-- A commuting square of maps gives one of cells of degree `1` in four directions. -/
theorem mapCell₄_square {A B A' B' : MultiSimplicialSpace.{u} (n + 4)} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : p ≫ f' = f ≫ q)
    (x : Simplices (((A.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1) :
    mapCell₄ q (mapCell₄ f x) = mapCell₄ f' (mapCell₄ p x) :=
  congrArg (fun t ↦ mapCell₄ t x) h.symm

/-- A morphism has an image out of every object equal to the image of its source. -/
theorem exists_hom_image {A B : MultiSimplicialSpace.{u} (n + 1)} (F : A ⟶ B) {a b : A.Object}
    {a' : B.Object} (e : Object.map F a = a') (v : (Hom a b).Object) :
    ∃ v' : (Hom a' (Object.map F b)).Object, v'.1 = mapCell₁ F v.1 := by
  subst e
  exact ⟨Object.map (mapHom F a b) v, rfl⟩

end Squares

namespace StrictCells4.Products

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : GammaSpace.{u + 1} 4}
  {K : StrictCells4 S X}

/-- The images of products of strict cells along a map of diagrams of spaces. -/
def map (H : K.Products) (η : X ⟶ Y) : (K.map η).Products :=
  let N := Functor.curry.map η
  let F := N.app (Canon.SegalGamma.mk 2)
  let F₁ := N.app (Canon.SegalGamma.mk 1)
  { objProd := fun T ↦ Object.map F (H.objProd T)
    faces_objProd := fun T ↦
      ⟨(objectMap_square (N.naturality _) _).trans
          (congrArg (Object.map F₁) (H.faces_objProd T).1),
        (objectMap_square (N.naturality _) _).trans
          (congrArg (Object.map F₁) (H.faces_objProd T).2.1),
        (objectMap_square (N.naturality _) _).trans
          (congrArg (Object.map F₁) (H.faces_objProd T).2.2)⟩
    oneProd := fun PC ↦ Object.map (mapHom F _ _) (H.oneProd PC)
    faces_oneProd := fun PC ↦
      ⟨(mapCell₁_square (N.naturality _) _).trans
          (congrArg (mapCell₁ F₁) (H.faces_oneProd PC).1),
        (mapCell₁_square (N.naturality _) _).trans
          (congrArg (mapCell₁ F₁) (H.faces_oneProd PC).2.1),
        (mapCell₁_square (N.naturality _) _).trans
          (congrArg (mapCell₁ F₁) (H.faces_oneProd PC).2.2)⟩
    exists_flip := fun {_ _ _ P _} h ↦ (H.exists_flip h).elim fun v hv ↦
      (exists_hom_image F (objectMap_square (N.naturality GridDiagram.swapMap) (H.objProd P)).symm
        v).elim fun v' hv' ↦
          ⟨v',
            (congrArg (mapCell₁ Y.pairFst) hv').trans ((mapCell₁_square (N.naturality _) _).trans
              (congrArg (mapCell₁ F₁) hv.1)),
            (congrArg (mapCell₁ Y.pairSnd) hv').trans ((mapCell₁_square (N.naturality _) _).trans
              (congrArg (mapCell₁ F₁) hv.2.1)),
            (congrArg (mapCell₁ Y.pairMul) hv').trans ((mapCell₁_square (N.naturality _) _).trans
              (congrArg (mapCell₁ F₁) hv.2.2))⟩
    twoProd := fun E ↦ Object.map (mapHom (mapHom F _ _) _ _) (H.twoProd E)
    faces_twoProd := fun E ↦
      ⟨(mapCell₂_square (N.naturality _) _).trans
          (congrArg (mapCell₂ F₁) (H.faces_twoProd E).1),
        (mapCell₂_square (N.naturality _) _).trans
          (congrArg (mapCell₂ F₁) (H.faces_twoProd E).2.1),
        (mapCell₂_square (N.naturality _) _).trans
          (congrArg (mapCell₂ F₁) (H.faces_twoProd E).2.2)⟩
    threeProd := fun e he ↦
      Object.map (mapHom (mapHom (mapHom F _ _) _ _) _ _) (H.threeProd e he)
    faces_threeProd := fun e he ↦
      ⟨(mapCell₃_square (N.naturality _) _).trans
          (congrArg (mapCell₃ F₁) (H.faces_threeProd e he).1),
        (mapCell₃_square (N.naturality _) _).trans
          (congrArg (mapCell₃ F₁) (H.faces_threeProd e he).2.1),
        (mapCell₃_square (N.naturality _) _).trans
          (congrArg (mapCell₃ F₁) (H.faces_threeProd e he).2.2)⟩
    exists_fourProd := fun e e₁ u u' z hz ↦ (H.exists_fourProd e e₁ u u' z hz).elim fun ω hω ↦
      ⟨Object.map (mapHom (mapHom (mapHom (mapHom F _ _) _ _) _ _) _ _) ω,
        (mapCell₄_square (N.naturality _) _).trans (congrArg (mapCell₄ F₁) hω.1),
        (mapCell₄_square (N.naturality _) _).trans (congrArg (mapCell₄ F₁) hω.2.1),
        (mapCell₄_square (N.naturality _) _).trans (congrArg (mapCell₄ F₁) hω.2.2)⟩ }

end StrictCells4.Products

end BraidedDualizability.BrTensModel

end
