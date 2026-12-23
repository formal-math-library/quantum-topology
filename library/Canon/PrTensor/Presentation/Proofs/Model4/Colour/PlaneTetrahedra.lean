import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneTriangles
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.TetrahedronStrings

/-!
# Composites of three morphisms of planes in the diagram of Morita grids

Three composable morphisms of Morita planes with associative comparisons of their composites give
a string of length three, whose faces are the strings of the comparisons.

## Main results

* `BraidedDualizability.BrTensModel.exists_planeAssocObj`: the string.
* `BraidedDualizability.BrTensModel.cat_ext_faces`: strings of length three with the same faces.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

universe u

variable {k : Type u} [Field k] {p q : ℕ}

/-- Strings of length three with the same faces are equal. -/
theorem cat_ext_faces {m : ℕ} {X Y : (moritaGrids k).cat m p q 3}
    (h : ∀ i : Fin 4, ((moritaGrids k).restrS m p q (SimplexCategory.δ i)).obj X =
      ((moritaGrids k).restrS m p q (SimplexCategory.δ i)).obj Y) : X = Y :=
  stringCat_ext_faces (C := moritaGridCondition k) fun i ↦
    (Functor.congr_obj ((moritaGridCondition k).map_lengths (SegalGamma.mk m) (op ⦋p⦌) (op ⦋q⦌)
      (SimplexCategory.δ i)) X).symm.trans ((h i).trans
        (Functor.congr_obj ((moritaGridCondition k).map_lengths (SegalGamma.mk m) (op ⦋p⦌)
          (op ⦋q⦌) (SimplexCategory.δ i)) Y))

/-- An equality of the composite does not change the string of a composite. -/
theorem planeCompObj_trans_eqToIso {A B C : Plane k (Fin (p + 1)) (Fin (q + 1))}
    {F : PlaneHom A B} {G : PlaneHom B C} {H H' : PlaneHom A C} (hA : A.IsMorita)
    (hB : B.IsMorita) (hC : C.IsMorita) (τ : F.comp G ≅ H) (E : H = H') :
    planeCompObj hA hB hC (τ ≪≫ eqToIso E) = planeCompObj hA hB hC τ := by
  subst E
  rw [eqToIso_refl, Iso.trans_refl]

variable {A B C D : Plane k (Fin (p + 1)) (Fin (q + 1))} {F : PlaneHom A B} {G : PlaneHom B C}
  {K : PlaneHom C D} {H : PlaneHom A C} {J : PlaneHom B D} {M : PlaneHom A D} (hA : A.IsMorita)
  (hB : B.IsMorita) (hC : C.IsMorita) (hD : D.IsMorita)

/-- Associative comparisons of composites of three morphisms of Morita planes are the faces of a
string of length three. -/
theorem exists_planeAssocObj (τ₃ : F.comp G ≅ H) (τ₁ : H.comp K ≅ M) (τ₂ : F.comp J ≅ M)
    (τ₀ : G.comp K ≅ J)
    (w : ∀ {s t : Fin (q + 1)} (g : s ≤ t) {i j : Fin (p + 1)} (h : i ≤ j) (X : A.Cell i j h s t g),
      (K.box g h).map (PlaneHom.Icon.cellApp τ₃.hom g h X) ≫ PlaneHom.Icon.cellApp τ₁.hom g h X =
        PlaneHom.Icon.cellApp τ₀.hom g h ((F.box g h).obj X) ≫
          PlaneHom.Icon.cellApp τ₂.hom g h X) :
    ∃ X : (moritaGrids k).cat 1 p q 3,
      ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 3)).obj X = planeCompObj hA hB hC τ₃ ∧
        ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 0)).obj X = planeCompObj hB hC hD τ₀ ∧
        ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 2)).obj X = planeCompObj hA hB hD τ₂ ∧
        ((moritaGrids k).restrS 1 p q (SimplexCategory.δ 1)).obj X = planeCompObj hA hC hD τ₁ := by
  let σ₃ := GridHom.ofPointIso (F := (GridHom.ofPlaneHom F).comp (GridHom.ofPlaneHom G))
    (G := GridHom.ofPlaneHom H) τ₃
  let σ₁ := GridHom.ofPointIso (F := (GridHom.ofPlaneHom H).comp (GridHom.ofPlaneHom K))
    (G := GridHom.ofPlaneHom M) τ₁
  let σ₀ := GridHom.ofPointIso (F := (GridHom.ofPlaneHom G).comp (GridHom.ofPlaneHom K))
    (G := GridHom.ofPlaneHom J) τ₀
  let σ₂ := GridHom.ofPointIso (F := (GridHom.ofPlaneHom F).comp (GridHom.ofPlaneHom J))
    (G := GridHom.ofPlaneHom M) τ₂
  have key : GridHom.hcomp σ₃.hom (𝟙 (GridHom.ofPlaneHom K)) ≫ σ₁.hom =
      (GridHom.assocIso (GridHom.ofPlaneHom F) (GridHom.ofPlaneHom G) (GridHom.ofPlaneHom K)).hom ≫
        GridHom.hcomp (𝟙 (GridHom.ofPlaneHom F)) σ₀.hom ≫ σ₂.hom := by
    refine GridHom.ext_atPoint (PlaneHom.hom_ext_cell fun g i j h X ↦ ?_)
    have e₃ : σ₃.hom.app (fullColour 1) = τ₃.hom := GridHom.ofPointIso_app _
    have e₁ : σ₁.hom.app (fullColour 1) = τ₁.hom := GridHom.ofPointIso_app _
    have e₀ : σ₀.hom.app (fullColour 1) = τ₀.hom := GridHom.ofPointIso_app _
    have e₂ : σ₂.hom.app (fullColour 1) = τ₂.hom := GridHom.ofPointIso_app _
    change (𝟙 _ ≫ (K.box g h).map (PlaneHom.Icon.cellApp (σ₃.hom.app (fullColour 1)) g h X)) ≫
        PlaneHom.Icon.cellApp (σ₁.hom.app (fullColour 1)) g h X =
      𝟙 _ ≫ (PlaneHom.Icon.cellApp (σ₀.hom.app (fullColour 1)) g h ((F.box g h).obj X) ≫
        (J.box g h).map (𝟙 _)) ≫ PlaneHom.Icon.cellApp (σ₂.hom.app (fullColour 1)) g h X
    rw [e₃, e₁, e₀, e₂]
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans ((w g h X).trans
      ((Category.id_comp _).trans (congrArg (· ≫ _)
        ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.comp_id _)))).symm)
  have hτ : GridString.IsTetrahedron
      (W := fun β ↦ ((![moritaGridCondition.ofPlane A hA, moritaGridCondition.ofPlane B hB,
        moritaGridCondition.ofPlane C hC, moritaGridCondition.ofPlane D hD] :
          Fin 4 → (moritaGridCondition k).Obj 1 (Fin (p + 1)) (Fin (q + 1))) β).1)
      σ₃ σ₁ σ₂ σ₀ := by
    intro S s t g i j h X
    exact (congrArg (· ≫ _) (Category.id_comp _).symm).trans
      ((congrArg (fun v ↦ GridHom.Icon.cellApp v S g h X) key).trans
        ((Category.id_comp _).trans (congrArg (· ≫ _)
          ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)))))
  obtain ⟨X, h₃, h₀, h₂, h₁⟩ := exists_tetrahedronString (C := moritaGridCondition k) hτ
  have hs (i : Fin 4) := Functor.congr_obj ((moritaGridCondition k).map_lengths (SegalGamma.mk 1)
    (op ⦋p⦌) (op ⦋q⦌) (SimplexCategory.δ i)) X
  exact ⟨X, (hs 3).trans h₃, (hs 0).trans h₀, (hs 2).trans h₂, (hs 1).trans h₁⟩

end BraidedDualizability.BrTensModel

end
