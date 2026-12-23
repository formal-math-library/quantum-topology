import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictMap

/-!
# Composites of strict cells along a map of diagrams of spaces

Composites of strict cells have images along every map of diagrams of spaces, since such a map
commutes with identities and faces.

## Main definitions

* `BraidedDualizability.BrTensModel.StrictCells4.Composites.map`: the images of the composites.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor

section Squares

variable {n : ℕ}

/-- A commuting square of maps gives one of cells of degree `1`. -/
theorem mapCell₁_square {A B A' B' : MultiSimplicialSpace.{u} (n + 1)} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : p ≫ f' = f ≫ q) (x : Simplices A 1) :
    mapCell₁ q (mapCell₁ f x) = mapCell₁ f' (mapCell₁ p x) :=
  congrArg (fun t ↦ mapCell₁ t x) h.symm

/-- A commuting square of maps gives one of cells of bidegree `(1, 1)`. -/
theorem mapCell₂_square {A B A' B' : MultiSimplicialSpace.{u} (n + 2)} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : p ≫ f' = f ≫ q)
    (x : Simplices (A.slice.obj (op ⦋1⦌)) 1) :
    mapCell₂ q (mapCell₂ f x) = mapCell₂ f' (mapCell₂ p x) :=
  congrArg (fun t ↦ mapCell₂ t x) h.symm

/-- A commuting square of maps gives one of cells of tridegree `(1, 1, 1)`. -/
theorem mapCell₃_square {A B A' B' : MultiSimplicialSpace.{u} (n + 3)} {p : A ⟶ A'} {q : B ⟶ B'}
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : p ≫ f' = f ≫ q)
    (x : Simplices ((A.slice.obj (op ⦋1⦌)).slice.obj (op ⦋1⦌)) 1) :
    mapCell₃ q (mapCell₃ f x) = mapCell₃ f' (mapCell₃ p x) :=
  congrArg (fun t ↦ mapCell₃ t x) h.symm

/-- A cell between triangles has an image along a map, with the images of its faces as faces. -/
theorem exists_map_homCell {A B : MultiSimplicialSpace.{u} (n + 2)} (G : A ⟶ B)
    {σ σ' : Simplices A 2} {a b c : Simplices (A.slice.obj (op ⦋1⦌)) 1}
    (h : ∃ ω : (Hom σ σ').Object, mapCell₁ (faceMap A 2) ω.1 = a ∧
      mapCell₁ (faceMap A 0) ω.1 = b ∧ mapCell₁ (faceMap A 1) ω.1 = c) :
    ∃ ω : (Hom (Object.map (sliceMap G _) σ) (Object.map (sliceMap G _) σ')).Object,
      mapCell₁ (faceMap B 2) ω.1 = mapCell₁ (sliceMap G _) a ∧
        mapCell₁ (faceMap B 0) ω.1 = mapCell₁ (sliceMap G _) b ∧
          mapCell₁ (faceMap B 1) ω.1 = mapCell₁ (sliceMap G _) c := by
  obtain ⟨ω, h₂, h₀, h₁⟩ := h
  exact ⟨Object.map (mapHom (sliceMap G _) σ σ') ω,
    (mapCell₁_square (faceMap_comp_sliceMap G 2) _).trans (congrArg _ h₂),
    (mapCell₁_square (faceMap_comp_sliceMap G 0) _).trans (congrArg _ h₀),
    (mapCell₁_square (faceMap_comp_sliceMap G 1) _).trans (congrArg _ h₁)⟩

end Squares

namespace StrictCells4.Composites

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : GammaSpace.{u + 1} 4}
  {K : StrictCells4 S X}

/-- Horizontal composites of transformations have images along a map of diagrams. -/
theorem exists_map_whisker (H : K.Composites) (η : X ⟶ Y) {A B : S.Obj} {C D : S.One A B}
    {M N Q : S.Two C D} {F F₁ : S.Three M N} {F' F'₁ : S.Three N Q} (v : F.1 ⟶ F₁.1)
    (w : F'.1 ⟶ F'₁.1) :
    let G : Hom (K.one C) (K.one D) ⟶ Hom ((K.map η).one C) ((K.map η).one D) :=
      mapHom (mapHom ((Functor.curry.map η).app (Canon.SegalGamma.mk 1)) (K.obj A) (K.obj B))
        (K.one C) (K.one D)
    ∃ ω : (Hom (Object.map (sliceMap G _) (H.threeCompose F F'))
        (Object.map (sliceMap G _) (H.threeCompose F₁ F'₁))).Object,
      mapCell₁ (faceMap _ 2) ω.1 = cell ((K.map η).four v) ∧
        mapCell₁ (faceMap _ 0) ω.1 = cell ((K.map η).four w) ∧
        mapCell₁ (faceMap _ 1) ω.1 =
          cell ((K.map η).four (F := ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩)
            (F' := ⟨F₁.1 ≫ F'₁.1, S.three_comp F₁.2 F'₁.2⟩)
            (Bicategory.whiskerRight v F'.1 ≫ Bicategory.whiskerLeft F₁.1 w)) :=
  exists_map_homCell (n := 0) _ (H.exists_whisker v w)

-- Nested spaces of morphisms make the unifications long.
set_option maxHeartbeats 800000 in
/-- The images of composites of strict cells along a map of diagrams of spaces. -/
def map (H : K.Composites) (η : X ⟶ Y) : (K.map η).Composites :=
  let F : X.level 1 ⟶ Y.level 1 := (Functor.curry.map η).app (Canon.SegalGamma.mk 1)
  { identity_three := fun {A B C D M N} f ↦
      (map_identity (mapHom (mapHom (mapHom F (K.obj A) (K.obj B)) (K.one C) (K.one D))
          (K.two M) (K.two N)) (K.three f)).symm.trans
        (congrArg (Object.map (mapHom (mapHom (mapHom (mapHom F (K.obj A) (K.obj B)) (K.one C)
          (K.one D)) (K.two M) (K.two N)) (K.three f) (K.three f))) (H.identity_three f))
    exists_fourComp := fun {A B C D M N _ _ _} v w ↦ (H.exists_fourComp v w).elim fun _ hσ ↦
      ⟨_, hσ.map (mapHom (mapHom (mapHom F (K.obj A) (K.obj B)) (K.one C) (K.one D))
        (K.two M) (K.two N))⟩
    oneComp := fun c ↦ Object.map (sliceMap F _) (H.oneComp c)
    isComposite_oneComp := fun c ↦ (H.isComposite_oneComp c).map F
    twoHComp := fun c ↦ Object.map (mapHom (sliceMap F _) _ _) (H.twoHComp c)
    faces_twoHComp := fun c ↦
      ⟨(mapCell₁_square (faceMap_comp_sliceMap F 2) _).trans
          (congrArg (mapCell₁ (sliceMap F _)) (H.faces_twoHComp c).1),
        (mapCell₁_square (faceMap_comp_sliceMap F 0) _).trans
          (congrArg (mapCell₁ (sliceMap F _)) (H.faces_twoHComp c).2.1),
        (mapCell₁_square (faceMap_comp_sliceMap F 1) _).trans
          (congrArg (mapCell₁ (sliceMap F _)) (H.faces_twoHComp c).2.2)⟩
    exists_threeHComp := fun h₁ h₂ h₃ h ↦
      (H.exists_threeHComp h₁ h₂ h₃ h).elim fun x hx ↦
        ⟨fun j ↦ Object.map (mapHom (mapHom (sliceMap F _) _ _) _ _) (x j), fun j ↦
          ⟨(mapCell₂_square (faceMap_comp_sliceMap F 2) _).trans
              (congrArg (mapCell₂ (sliceMap F _)) (hx.1 j).1),
            (mapCell₂_square (faceMap_comp_sliceMap F 0) _).trans
              (congrArg (mapCell₂ (sliceMap F _)) (hx.1 j).2.1),
            (mapCell₂_square (faceMap_comp_sliceMap F 1) _).trans
              (congrArg (mapCell₂ (sliceMap F _)) (hx.1 j).2.2)⟩,
          fun {_ _} s ↦ (hx.2 s).elim fun ω hω ↦
            ⟨Object.map (mapHom (mapHom (mapHom (sliceMap F _) _ _) _ _) _ _) ω,
              (mapCell₃_square (faceMap_comp_sliceMap F 2) _).trans
                (congrArg (mapCell₃ (sliceMap F _)) hω.1),
              (mapCell₃_square (faceMap_comp_sliceMap F 0) _).trans
                (congrArg (mapCell₃ (sliceMap F _)) hω.2.1),
              (mapCell₃_square (faceMap_comp_sliceMap F 1) _).trans
                (congrArg (mapCell₃ (sliceMap F _)) hω.2.2)⟩⟩
    twoComp := fun c ↦ Object.map (sliceMap (mapHom F _ _) _) (H.twoComp c)
    isComposite_twoComp := fun c ↦ (H.isComposite_twoComp c).map (mapHom F _ _)
    exists_threeComp := fun {A B} {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} h₁ h₂ h₃ h ↦
      (H.exists_threeComp h₁ h₂ h₃ h).elim fun x hx ↦
        ⟨fun j ↦ Object.map (mapHom (sliceMap (mapHom F (K.obj A) (K.obj B)) _) _ _) (x j),
          fun j ↦
          ⟨(mapCell₁_square (faceMap_comp_sliceMap (mapHom F _ _) 2) _).trans
              (congrArg (mapCell₁ (sliceMap (mapHom F _ _) _)) (hx.1 j).1),
            (mapCell₁_square (faceMap_comp_sliceMap (mapHom F _ _) 0) _).trans
              (congrArg (mapCell₁ (sliceMap (mapHom F _ _) _)) (hx.1 j).2.1),
            (mapCell₁_square (faceMap_comp_sliceMap (mapHom F _ _) 1) _).trans
              (congrArg (mapCell₁ (sliceMap (mapHom F _ _) _)) (hx.1 j).2.2)⟩,
          fun {_ _} s ↦ (hx.2 s).elim fun ω hω ↦
            ⟨Object.map (mapHom (mapHom (sliceMap (mapHom F _ _) _) _ _) _ _) ω,
              (mapCell₂_square (faceMap_comp_sliceMap (mapHom F _ _) 2) _).trans
                (congrArg (mapCell₂ (sliceMap (mapHom F _ _) _)) hω.1),
              (mapCell₂_square (faceMap_comp_sliceMap (mapHom F _ _) 0) _).trans
                (congrArg (mapCell₂ (sliceMap (mapHom F _ _) _)) hω.2.1),
              (mapCell₂_square (faceMap_comp_sliceMap (mapHom F _ _) 1) _).trans
                (congrArg (mapCell₂ (sliceMap (mapHom F _ _) _)) hω.2.2)⟩⟩
    threeCompose := fun f g ↦
      Object.map (sliceMap (mapHom (mapHom F _ _) _ _) _) (H.threeCompose f g)
    isComposite_threeCompose := fun f g ↦
      (H.isComposite_threeCompose f g).map (mapHom (mapHom F _ _) _ _)
    exists_whisker := fun v w ↦ H.exists_map_whisker η v w }

end StrictCells4.Composites

end BraidedDualizability.BrTensModel

end
