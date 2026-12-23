import Canon.PrTensor.Presentation.Proofs.Model.Bridge.CompositionHorizontal
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.StrictFamily

/-!
# The functorial family of composites along an object of a model

Between three tensor categories a model has one family of composition witnesses in all three
dimensions: the triangles of the presented relative products, the squares of induced triples of
bimodule functors and the cubes of induced triples of transformations. The two short sides
determine the arrows between witnesses, so the family is functorial.

## Main results

* `BraidedDualizability.TensModel.TensCells.matchesComposition`: with the families along a bimodule
  category, the labels compose as in `Tens`.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom mapHom mapCell₁ mapCell₂ faceMap cell)
open PrTensor (TensCat BimodCatB TensPresentation)

namespace BraidedDualizability.TensModel.TensCells

open BrTensModel.Universe

variable {k : Type u} [Field k] {X : Canon.GammaSpace.{u + 1} 3} {A : TensCells k X}
  {C D E : TensCat k}

/-- Bimodule functors between the factors and the products of two presented relative products,
with comparisons that exhibit the third as induced by the other two. -/
abbrev ComparedTriple {C D E : TensCat k}
    (τ τ' : TensPresentation.PresentedComposite C D E) : Type _ :=
  Σ s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) × (τ.1.2.2 ⟶ τ'.1.2.2),
    {e : InducedComparison τ.2 τ'.2 s.1 s.2.1 s.2.2 // e.IsInduced}

/-- The induced triple underlying a triple with comparison isomorphisms. -/
abbrev ComparedTriple.toInducedTriple {C D E : TensCat k}
    {τ τ' : TensPresentation.PresentedComposite C D E} (j : ComparedTriple τ τ') :
    TensPresentation.InducedTriple τ τ' :=
  ⟨j.1, j.2.1, j.2.2⟩

/-- Triples of bimodule transformations between two compared triples whose third is induced by
the other two through the comparisons. -/
abbrev InducedCells {C D E : TensCat k} {τ τ' : TensPresentation.PresentedComposite C D E}
    (j j' : ComparedTriple τ τ') : Type _ :=
  {σ : (j.1.1 ⟶ j'.1.1) × (j.1.2.1 ⟶ j'.1.2.1) × (j.1.2.2 ⟶ j'.1.2.2) //
    InducedComparison.IsInducedTransformation j.2.1 j'.2.1 σ.1 σ.2.1 σ.2.2}

variable (hc : IsCompleteNFoldSegal ((ofGammaSpace X).obj (1 : ℕ))) (hF : A.FunctorComposites)

include hc hF in
/-- The classes of the labels of bimodule functors compose as the functors. -/
theorem homMk_two_comp {M N Q : BimodCatB C D} (f : M ⟶ N) (g : N ⟶ Q) :
    hoCat.homMk (A.two f) ≫ hoCat.homMk (A.two g) = hoCat.homMk (A.two (f ≫ g)) :=
  hoCat_homMk_comp_of_isCompositeArrow (isCompositeArrow_of_isComposite
    (homTo ((ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D))
      (isCompleteNFoldSegal_homSpace hc _ _)
    (hF.isComposite_comp f g))

include hc hF in
/-- The classes of the labels of transformations compose as the transformations. -/
theorem homMk_three_comp {M N : BimodCatB C D} {f g h : M ⟶ N} (η : f ⟶ g) (θ : g ⟶ h) :
    hoCat.homMk (A.three η) ≫ hoCat.homMk (A.three θ) = hoCat.homMk (A.three (η ≫ θ)) :=
  hoCat_homMk_comp_of_isCompositeArrow (isCompositeArrow_three hc hF η θ)

variable (hK : A.BimoduleComposites)

/-- The strict triangle of a presented relative product. -/
def compositeTriangle
    (τ : TensPresentation.PresentedComposite C D E) :
    (triSpace (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E)).Obj :=
  triObj (X := (ofGammaSpace X).obj (1 : ℕ)) (hK.comp τ.2) (hK.isComposite_comp τ.2)

variable {τ τ' : TensPresentation.PresentedComposite C D E}

/-- An induced triple with a choice of comparisons. -/
def comparedOfInduced (s : TensPresentation.InducedTriple τ τ') :
    ComparedTriple τ τ' :=
  ⟨s.1, s.2.choose, s.2.choose_spec⟩

/-- A comparison gives a morphism of strict triangles that goes to its square. -/
theorem exists_triangleHom (j : ComparedTriple τ τ') :
    ∃ v : (Hom (compositeTriangle hK τ) (compositeTriangle hK τ')).Object,
      objMap (mapHom (triι (X := (ofGammaSpace X).obj (1 : ℕ)) _ _ _) _ _) v =
        hK.square (c := τ.2) (c' := τ'.2) j.2.1 j.2.2 := by
  obtain ⟨h₂, h₀, h₁⟩ := hK.faces_square (c := τ.2) (c' := τ'.2) j.2.1 j.2.2
  exact exists_hom_triSpace (compositeTriangle hK τ) (compositeTriangle hK τ') _ h₂ h₀ h₁

/-- The morphism of strict triangles of a comparison. -/
def triangleHom (j : ComparedTriple τ τ') :
    (Hom (compositeTriangle hK τ) (compositeTriangle hK τ')).Object :=
  (exists_triangleHom hK j).choose

/-- The faces of the morphism of triangles of a comparison are the three functors. -/
theorem face_triangleHom (j : ComparedTriple τ τ') :
    mapCell₁ (triFace₂ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
        (triangleHom hK j).1 = (A.functor j.1.1).1 ∧
      mapCell₁ (triFace₀ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
        (triangleHom hK j).1 = (A.functor j.1.2.1).1 ∧
      mapCell₁ (triFace₁ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
        (triangleHom hK j).1 = (A.functor j.1.2.2).1 := by
  obtain ⟨h₂, h₀, h₁⟩ := hK.faces_square (c := τ.2) (c' := τ'.2) j.2.1 j.2.2
  have e := (exists_triangleHom hK j).choose_spec
  exact ⟨mapHom_face_cell _ 2 rfl _ _
      ((congrArg (fun u => mapCell₁ (faceMap _ 2) u.1) e).trans h₂),
    mapHom_face_cell _ 0 rfl _ _
      ((congrArg (fun u => mapCell₁ (faceMap _ 0) u.1) e).trans h₀),
    mapHom_face_cell _ 1 rfl _ _
      ((congrArg (fun u => mapCell₁ (faceMap _ 1) u.1) e).trans h₁)⟩

/-- Induced transformations give a cell between the morphisms of triangles of two comparisons,
with the three transformations as faces. -/
theorem exists_triangleCell {i j : ComparedTriple τ τ'}
    (σ : InducedCells i j) :
    ∃ w : (Hom (triangleHom hK i) (triangleHom hK j)).Object,
      mapCell₂ (triFace₂ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
        (cell w) = cell (A.transformation σ.1.1) ∧
        mapCell₂ (triFace₀ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
          (cell w) = cell (A.transformation σ.1.2.1) ∧
        mapCell₂ (triFace₁ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
          (cell w) = cell (A.transformation σ.1.2.2) := by
  have h := hK.exists_cube (c := τ.2) (c' := τ'.2) (F := i.1.1) (G := i.1.2.1) (H := i.1.2.2)
    (F' := j.1.1) (G' := j.1.2.1) (H' := j.1.2.2) i.2.1 i.2.2 j.2.1 j.2.2
    σ.1.1 σ.1.2.1 σ.1.2.2 fun m n => σ.2 m n
  refine Exists.elim h fun ω hω => ?_
  obtain ⟨w, hw⟩ := exists_hom₂_triSpace (triangleHom hK i) (triangleHom hK j)
    (exists_triangleHom hK i).choose_spec (exists_triangleHom hK j).choose_spec ω hω.1 hω.2.1
    hω.2.2
  exact ⟨w, mapCell₂_face_cell _ 2 rfl w _ ((congrArg (mapCell₂ (faceMap _ 2)) hw).trans hω.1),
    mapCell₂_face_cell _ 0 rfl w _ ((congrArg (mapCell₂ (faceMap _ 0)) hw).trans hω.2.1),
    mapCell₂_face_cell _ 1 rfl w _ ((congrArg (mapCell₂ (faceMap _ 1)) hw).trans hω.2.2)⟩

variable (hI : TensPresentation.LabelsIdentities
  (W := (ofGammaSpace X).obj (1 : ℕ)) A.obj @A.one @A.two @A.three)

-- The clause names iterated spaces of arrows in three dimensions.
set_option maxHeartbeats 1000000 in
include hc hF hK hI in
/-- The labels of a model compose as in `Tens`. -/
theorem matchesComposition (hX : Canon.IsInjectivelyFibrant X) :
    TensPresentation.MatchesComposition (W := (ofGammaSpace X).obj (1 : ℕ)) A.obj @A.one @A.two
      @A.three := by
  refine ⟨hc, fun C D E => ?_, fun M N Q => exists_horizontalFamily hX hc hF M N Q,
    fun η θ => isCompositeArrow_three hc hF η θ⟩
  have hS := isCompleteNFoldSegal_homSpace hc
  have key := exists_strictFamily
    (triTo (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
    (((ofGammaSpace X).obj (1 : ℕ)).compFirst (A.obj C) (A.obj D) (A.obj E))
    (((ofGammaSpace X).obj (1 : ℕ)).compSecond (A.obj C) (A.obj D) (A.obj E))
    (((ofGammaSpace X).obj (1 : ℕ)).compComposite (A.obj C) (A.obj D) (A.obj E))
    (triFace₂ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
    (triFace₀ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
    (triFace₁ (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
    (homTo ((ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D))
      (homTo ((ofGammaSpace X).obj (1 : ℕ)) (A.obj D) (A.obj E))
    (homTo ((ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj E))
    (triTo_comp_compFirst (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
    (triTo_comp_compSecond (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
    (triTo_comp_compComposite (X := (ofGammaSpace X).obj (1 : ℕ)) (A.obj C) (A.obj D) (A.obj E))
    (Reading.isPairSpan_comp hc (A.obj C) (A.obj D) (A.obj E)) (hS (A.obj C) (A.obj D))
    (hS (A.obj D) (A.obj E)) (hS (A.obj C) (A.obj E))
    (T := TensPresentation.PresentedComposite C D E)
    (compositeTriangle hK) (fun τ => A.bimodule τ.1.1) (fun τ => A.bimodule τ.1.2.1)
    (fun τ => A.bimodule τ.1.2.2)
    (fun τ => objMap_triFace₂_triObj (X := (ofGammaSpace X).obj (1 : ℕ)) _
      (hK.isComposite_comp τ.2))
    (fun τ => objMap_triFace₀_triObj (X := (ofGammaSpace X).obj (1 : ℕ)) _
      (hK.isComposite_comp τ.2))
    (fun τ => objMap_triFace₁_triObj (X := (ofGammaSpace X).obj (1 : ℕ)) _
      (hK.isComposite_comp τ.2))
    (S := fun τ τ' => TensPresentation.InducedTriple τ τ')
    (J := fun τ τ' => ComparedTriple τ τ')
    (fun j => j.toInducedTriple) (fun s => comparedOfInduced s) (fun _ => rfl)
    (fun s => A.functor s.1.1) (fun s => A.functor s.1.2.1) (fun s => A.functor s.1.2.2)
    (fun j => triangleHom hK j) (fun j => face_triangleHom hK j)
    (R := fun i j => InducedCells i j)
    (fun σ => A.transformation σ.1.1) (fun σ => A.transformation σ.1.2.1)
    (fun σ => A.transformation σ.1.2.2)
    (fun σ => exists_triangleCell hK σ)
  obtain ⟨t, u, hu, hcomp, hid, hw⟩ := key
  refine ⟨t, @u, hu, fun s s' s'' e => hcomp s s' s'' ?_ ?_, fun s e => hid s ?_ ?_,
    fun τ τ' J _ Φ₁ Φ₂ Φ₃ h => ?_⟩
  · exact (homMk_two_comp hc hF _ _).trans
      (congrArg (fun f => hoCat.homMk (A.two f)) (congrArg Prod.fst e).symm)
  · exact (homMk_two_comp hc hF _ _).trans
      (congrArg (fun f => hoCat.homMk (A.two f)) (congrArg (fun p => p.2.1) e).symm)
  · exact (congrArg (fun f => hoCat.homMk (A.two f)) (congrArg Prod.fst e)).trans
      ((hoCat.homMk_eq_of_isEquivalentObj (hI.2.1 _)).trans (hoCat.homMk_idHom _))
  · exact (congrArg (fun f => hoCat.homMk (A.two f)) (congrArg (fun p => p.2.1) e)).trans
      ((hoCat.homMk_eq_of_isEquivalentObj (hI.2.1 _)).trans (hoCat.homMk_idHom _))
  intro v
  obtain ⟨e, he, hcell⟩ := id h
  let φ : J → ComparedTriple τ τ' := fun i => ⟨(Φ₁.obj i, Φ₂.obj i, Φ₃.obj i), e i, he i⟩
  let ψ : ∀ {i j : J}, (i ⟶ j) → InducedCells (φ i) (φ j) := fun s =>
    ⟨(Φ₁.map s, Φ₂.map s, Φ₃.map s), fun m n => hcell s m n⟩
  obtain ⟨w, ⟨a, b, c, hinv, hnat⟩, hwcomp, hwid⟩ := hw τ τ'
  have hv : v = fun i => u (φ i).toInducedTriple := rfl
  clear_value v
  subst hv
  refine ⟨fun s => w (ψ s), ⟨fun i => a (φ i), fun i => b (φ i), fun i => c (φ i),
    fun i => hinv (φ i), fun s => hnat (ψ s)⟩,
    fun s s' => hwcomp (ψ s) (ψ s') (ψ (s ≫ s')) ?_ ?_, fun i => hwid (ψ (𝟙 i)) ?_ ?_⟩
  · exact (homMk_three_comp hc hF _ _).trans
      (congrArg (fun f => hoCat.homMk (A.three f)) (Φ₁.map_comp s s').symm)
  · exact (homMk_three_comp hc hF _ _).trans
      (congrArg (fun f => hoCat.homMk (A.three f)) (Φ₂.map_comp s s').symm)
  · exact (congrArg (fun f => hoCat.homMk (A.three f)) (Φ₁.map_id i)).trans
      ((hoCat.homMk_eq_of_isEquivalentObj (hI.2.2 _)).trans (hoCat.homMk_idHom _))
  · exact (congrArg (fun f => hoCat.homMk (A.three f)) (Φ₂.map_id i)).trans
      ((hoCat.homMk_eq_of_isEquivalentObj (hI.2.2 _)).trans (hoCat.homMk_idHom _))

end BraidedDualizability.TensModel.TensCells

end
