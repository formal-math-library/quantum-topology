import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictImages

/-!
# Cells of the space of strict triangles from their faces

A morphism between two strict triangles, and a morphism between such morphisms, whose faces are
cells of morphisms lie in the space of strict triangles, with these faces.

## Main results

* `BraidedDualizability.BrTensModel.exists_triHom`, `exists_triHom₂`, `exists_triHom₃`
-/

universe v

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapHom mapCell₁ mapCell₂ mapCell₃ faceMap cell cell₃ cell₄)

namespace BraidedDualizability.BrTensModel

section One

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} {x y z : X.Obj}

/-- A morphism between two strict triangles with three morphisms as faces lifts to the space of
strict triangles, with these faces. -/
theorem exists_triHom (s t : (triSpace x y z).Obj)
    (ω : (Hom (objMap (triι x y z) s) (objMap (triι x y z) t)).Object)
    {a₂ b₂ : (Hom x y).Object} {a₀ b₀ : (Hom y z).Object} {a₁ b₁ : (Hom x z).Object}
    {F : (Hom a₂ b₂).Object} {G : (Hom a₀ b₀).Object} {H : (Hom a₁ b₁).Object}
    (h₂ : mapCell₁ (faceMap X 2) ω.1 = cell F) (h₀ : mapCell₁ (faceMap X 0) ω.1 = cell G)
    (h₁ : mapCell₁ (faceMap X 1) ω.1 = cell H) :
    ∃ v : (Hom s t).Object, objMap (mapHom (triι x y z) s t) v = ω ∧
      mapCell₁ (triFace₂ x y z) v.1 = F.1 ∧
      mapCell₁ (triFace₀ x y z) v.1 = G.1 ∧ mapCell₁ (triFace₁ x y z) v.1 = H.1 := by
  obtain ⟨v, rfl⟩ := exists_strictHom (isDegreewiseInjective_triι x y z) ω
    ⟨ω.1, (congrArg (· ∈ _) h₂).mpr F.1.2, (congrArg (· ∈ _) h₀).mpr G.1.2,
      (congrArg (· ∈ _) h₁).mpr H.1.2⟩ rfl
  exact ⟨v, rfl, Subtype.ext h₂, Subtype.ext h₀, Subtype.ext h₁⟩

end One

section Two

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {x y z : X.Obj}

/-- A morphism between morphisms of strict triangles with three 2-morphisms as faces lifts to the
space of strict triangles, with these faces. -/
theorem exists_triHom₂ {s t : (triSpace x y z).Obj} (v v' : (Hom s t).Object)
    (ω : (Hom (objMap (mapHom (triι x y z) s t) v) (objMap (mapHom (triι x y z) s t) v')).Object)
    {a₂ b₂ : (Hom x y).Object} {a₀ b₀ : (Hom y z).Object} {a₁ b₁ : (Hom x z).Object}
    {f₂ g₂ : (Hom a₂ b₂).Object} {f₀ g₀ : (Hom a₀ b₀).Object} {f₁ g₁ : (Hom a₁ b₁).Object}
    {F : (Hom f₂ g₂).Object} {G : (Hom f₀ g₀).Object} {H : (Hom f₁ g₁).Object}
    (h₂ : mapCell₂ (faceMap X 2) (cell ω) = cell₃ F)
    (h₀ : mapCell₂ (faceMap X 0) (cell ω) = cell₃ G)
    (h₁ : mapCell₂ (faceMap X 1) (cell ω) = cell₃ H) :
    ∃ w : (Hom v v').Object, objMap (mapHom (mapHom (triι x y z) s t) v v') w = ω ∧
      mapCell₂ (triFace₂ x y z) (cell w) = cell F ∧
      mapCell₂ (triFace₀ x y z) (cell w) = cell G ∧
      mapCell₂ (triFace₁ x y z) (cell w) = cell H := by
  obtain ⟨w, rfl⟩ := exists_strictHom₂ (isDegreewiseInjective_triι x y z) v v' ω
    ⟨cell ω, (congrArg (· ∈ _) h₂).mpr (cell F).2, (congrArg (· ∈ _) h₀).mpr (cell G).2,
      (congrArg (· ∈ _) h₁).mpr (cell H).2⟩ rfl
  exact ⟨w, rfl, Subtype.ext h₂, Subtype.ext h₀, Subtype.ext h₁⟩

/-- The same, between named morphisms of strict triangles. -/
theorem exists_triHom₂_of_eq {s t : (triSpace x y z).Obj} (v v' : (Hom s t).Object)
    {r r' : (Hom (objMap (triι x y z) s) (objMap (triι x y z) t)).Object}
    (hr : objMap (mapHom (triι x y z) s t) v = r) (hr' : objMap (mapHom (triι x y z) s t) v' = r')
    (ω : (Hom r r').Object)
    {a₂ b₂ : (Hom x y).Object} {a₀ b₀ : (Hom y z).Object} {a₁ b₁ : (Hom x z).Object}
    {f₂ g₂ : (Hom a₂ b₂).Object} {f₀ g₀ : (Hom a₀ b₀).Object} {f₁ g₁ : (Hom a₁ b₁).Object}
    {F : (Hom f₂ g₂).Object} {G : (Hom f₀ g₀).Object} {H : (Hom f₁ g₁).Object}
    (h₂ : mapCell₂ (faceMap X 2) (cell ω) = cell₃ F)
    (h₀ : mapCell₂ (faceMap X 0) (cell ω) = cell₃ G)
    (h₁ : mapCell₂ (faceMap X 1) (cell ω) = cell₃ H) :
    ∃ w : (Hom v v').Object, mapCell₂ (triFace₂ x y z) (cell w) = cell F ∧
      mapCell₂ (triFace₀ x y z) (cell w) = cell G ∧
      mapCell₂ (triFace₁ x y z) (cell w) = cell H := by
  subst hr hr'
  obtain ⟨w, -, h⟩ := exists_triHom₂ v v' ω h₂ h₀ h₁
  exact ⟨w, h⟩

end Two

section Three

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 4)} {x y z : X.Obj}

/-- A morphism one dimension up, with three 3-morphisms as faces, lifts to the space of strict
triangles, with these faces. -/
theorem exists_triHom₃ {s t : (triSpace x y z).Obj} {v v' : (Hom s t).Object}
    (w w' : (Hom v v').Object)
    {r r' : (Hom (objMap (mapHom (triι x y z) s t) v)
      (objMap (mapHom (triι x y z) s t) v')).Object}
    (hr : objMap (mapHom (mapHom (triι x y z) s t) v v') w = r)
    (hr' : objMap (mapHom (mapHom (triι x y z) s t) v v') w' = r') (ω : (Hom r r').Object)
    {a₂ b₂ : (Hom x y).Object} {a₀ b₀ : (Hom y z).Object} {a₁ b₁ : (Hom x z).Object}
    {f₂ g₂ : (Hom a₂ b₂).Object} {f₀ g₀ : (Hom a₀ b₀).Object} {f₁ g₁ : (Hom a₁ b₁).Object}
    {p₂ q₂ : (Hom f₂ g₂).Object} {p₀ q₀ : (Hom f₀ g₀).Object} {p₁ q₁ : (Hom f₁ g₁).Object}
    {F : (Hom p₂ q₂).Object} {G : (Hom p₀ q₀).Object} {H : (Hom p₁ q₁).Object}
    (h₂ : mapCell₃ (faceMap X 2) (cell₃ ω) = cell₄ F)
    (h₀ : mapCell₃ (faceMap X 0) (cell₃ ω) = cell₄ G)
    (h₁ : mapCell₃ (faceMap X 1) (cell₃ ω) = cell₄ H) :
    ∃ u : (Hom w w').Object, mapCell₃ (triFace₂ x y z) (cell₃ u) = cell₃ F ∧
      mapCell₃ (triFace₀ x y z) (cell₃ u) = cell₃ G ∧
      mapCell₃ (triFace₁ x y z) (cell₃ u) = cell₃ H := by
  subst hr hr'
  obtain ⟨u, rfl⟩ := exists_strictHom₃ (isDegreewiseInjective_triι x y z) w w' ω
    ⟨cell₃ ω, (congrArg (· ∈ _) h₂).mpr (cell₃ F).2, (congrArg (· ∈ _) h₀).mpr (cell₃ G).2,
      (congrArg (· ∈ _) h₁).mpr (cell₃ H).2⟩ rfl
  exact ⟨u, Subtype.ext h₂, Subtype.ext h₀, Subtype.ext h₁⟩

end Three

end BraidedDualizability.BrTensModel

end
