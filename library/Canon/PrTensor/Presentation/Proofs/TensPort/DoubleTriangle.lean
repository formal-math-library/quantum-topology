import Canon.PrTensor.Presentation.Proofs.TensPort.Arrows

/-!
# Strict 3-cells between strict triangles

In a 3-uple simplicial space the strict morphisms between two triangles, and the morphisms
between these, are cells of the space of strict triangles as soon as their faces are cells of
morphisms.

* `BraidedDualizability.BrTensModel.Universe.exists_hom_triSpace`, `exists_hom₂_triSpace`: the
  lifts to the space of strict triangles.
* `BraidedDualizability.BrTensModel.Universe.isNaturalComposite_of_strictArrowImage`: natural
  composition from strict morphisms along a map.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open Canon.MultiSimplicialSpace (faceMap mapHom mapCell₁ mapCell₂ sliceMap homι cell cell₃)
open TensorCat.TCPresentation (IsNaturalComposite homSpaceArrow)

namespace BraidedDualizability.BrTensModel.Universe

open Canon HigherCat

open NUpleSimplicialSpace

/-- Composition is natural when the witnesses and the arrows between them come from the strict
morphisms of a space along a map. -/
theorem isNaturalComposite_of_strictArrowImage
    {A W V₁ V₂ V₃ : NUpleSimplicialSpace.{u} 1} (θ : A ⟶ W) (φ₁ : W ⟶ V₁) (φ₂ : W ⟶ V₂)
    (φ₃ : W ⟶ V₃) (hV₁ : IsCompleteNFoldSegal V₁) (hV₂ : IsCompleteNFoldSegal V₂)
    (hV₃ : IsCompleteNFoldSegal V₃) {T : Type*} {S : T → T → Type*}
    (F : T → V₁.Obj) (G : T → V₂.Obj) (K : T → V₃.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (V₁.homSpace (F τ) (F τ')).Obj)
    (Gm : ∀ {τ τ' : T}, S τ τ' → (V₂.homSpace (G τ) (G τ')).Obj)
    (Km : ∀ {τ τ' : T}, S τ τ' → (V₃.homSpace (K τ) (K τ')).Obj)
    (v : T → Canon.MultiSimplicialSpace.Object A)
    (h₁ : ∀ τ, objMap φ₁ (objMap θ (v τ)) = F τ) (h₂ : ∀ τ, objMap φ₂ (objMap θ (v τ)) = G τ)
    (h₃ : ∀ τ, objMap φ₃ (objMap θ (v τ)) = K τ)
    (hu : ∀ {τ τ' : T} (s : S τ τ'),
      ∃ z : (Canon.MultiSimplicialSpace.Hom (v τ) (v τ')).Object,
        (∃ a, arrowImage φ₁ (strictArrowImage θ ⟨v τ, v τ', z⟩) = ⟨F τ, F τ', a⟩ ∧
            IsEquivalentObj (V₁.homSpace (F τ) (F τ')) a (Fm s)) ∧
          (∃ a, arrowImage φ₂ (strictArrowImage θ ⟨v τ, v τ', z⟩) = ⟨G τ, G τ', a⟩ ∧
            IsEquivalentObj (V₂.homSpace (G τ) (G τ')) a (Gm s)) ∧
          (∃ a, arrowImage φ₃ (strictArrowImage θ ⟨v τ, v τ', z⟩) = ⟨K τ, K τ', a⟩ ∧
            IsEquivalentObj (V₃.homSpace (K τ) (K τ')) a (Km s))) :
    IsNaturalComposite φ₁ φ₂ φ₃ F G K (fun s => Fm s) (fun s => Gm s) (fun s => Km s) :=
  isNaturalComposite_of_arrowImage φ₁ φ₂ φ₃ hV₁ hV₂ hV₃ F G K Fm Gm Km
    (fun τ => objMap θ (v τ)) h₁ h₂ h₃ fun {τ τ'} s =>
    let ⟨z, hz⟩ := hu s
    ⟨(strictArrowImage θ ⟨v τ, v τ', z⟩).2.2, hz⟩

/-- An injective map induces an injective map of strict morphisms in every degree. -/
theorem mapHom_injective {n : ℕ} {A B : NUpleSimplicialSpace.{u} (n + 1)} (ι : A ⟶ B)
    (hι : ∀ k l, Function.Injective ((ι.app k).app l)) (x y : A.Obj) (k l) :
    Function.Injective (((mapHom ι x y).app k).app l) := fun _ _ e =>
  Subtype.ext (hι _ _ (congrArg Subtype.val e))

/-- A morphism between the images of two morphisms under an injective map whose cell is the
image of a cell is the image of a morphism. -/
theorem exists_hom₂_of_injective {A B : NUpleSimplicialSpace.{u} 2} (ι : A ⟶ B)
    (hι : ∀ k l, Function.Injective ((ι.app k).app l)) {s t : A.Obj}
    (v v' : (Canon.MultiSimplicialSpace.Hom s t).Object)
    (ω : (Canon.MultiSimplicialSpace.Hom (objMap (mapHom ι s t) v)
      (objMap (mapHom ι s t) v')).Object)
    (a : Canon.MultiSimplicialSpace.Simplices
      ((Canon.MultiSimplicialSpace.slice A).obj (op ⦋1⦌)) 1)
    (ha : mapCell₂ ι a = cell ω) :
    ∃ w : (Canon.MultiSimplicialSpace.Hom v v').Object,
      objMap (mapHom (mapHom ι s t) v v') w = ω := by
  have hm := mem_homSubcomplex_of_injective ι hι (s := s) (t := t)
    (k := (Canon.MultiSimplex.cons 0).obj (⦋1⦌, Canon.MultiSimplex.zero 0)) (l := op ⦋0⦌) a
  exact exists_hom_of_injective _ (mapHom_injective ι hι s t) ω
    ⟨a, hm ((congrArg (· ∈ _) ha).mpr ω.1.2)⟩ (Subtype.ext ha)

/-- The inclusion of strict triangles is injective in every degree. -/
theorem triι_injective {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} (x y z : X.Obj) (k l) :
    Function.Injective (((triι x y z).app k).app l) :=
  fun _ _ e => Subtype.ext e

section Lift

variable {X : NUpleSimplicialSpace.{u} 3} {x y z : X.Obj}

/-- A morphism between two strict triangles whose faces are cells of morphisms is one of the
space of strict triangles. -/
theorem exists_hom_triSpace (s t : (triSpace x y z).Obj)
    (u : (Canon.MultiSimplicialSpace.Hom (objMap (triι x y z) s) (objMap (triι x y z) t)).Object)
    {f f' : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g g' : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h h' : (Canon.MultiSimplicialSpace.Hom x z).Object}
    {F : (Canon.MultiSimplicialSpace.Hom f f').Object}
    {G : (Canon.MultiSimplicialSpace.Hom g g').Object}
    {K : (Canon.MultiSimplicialSpace.Hom h h').Object}
    (h₂ : mapCell₁ (faceMap X 2) u.1 = cell F) (h₀ : mapCell₁ (faceMap X 0) u.1 = cell G)
    (h₁ : mapCell₁ (faceMap X 1) u.1 = cell K) :
    ∃ v : (Canon.MultiSimplicialSpace.Hom s t).Object, objMap (mapHom (triι x y z) s t) v = u :=
  exists_hom_of_injective _ (triι_injective x y z) u
    ⟨u.1, (congrArg (· ∈ _) h₂).mpr F.1.2, (congrArg (· ∈ _) h₀).mpr G.1.2,
      (congrArg (· ∈ _) h₁).mpr K.1.2⟩ rfl

/-- The cell of a morphism of the space of strict triangles goes to the faces of the cell of
its image. -/
theorem mapHom_face_cell {a b : X.Obj}
    (face : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom a b) (i : Fin 3)
    (hface : face ≫ homι a b = triι x y z ≫ faceMap X i) {s t : (triSpace x y z).Obj}
    (v : (Canon.MultiSimplicialSpace.Hom s t).Object)
    {A A' : (Canon.MultiSimplicialSpace.Hom a b).Object}
    (F : (Canon.MultiSimplicialSpace.Hom A A').Object)
    (h : mapCell₁ (faceMap X i) (objMap (mapHom (triι x y z) s t) v).1 = cell F) :
    mapCell₁ face v.1 = F.1 :=
  Subtype.ext ((congrArg (fun φ => mapCell₁ φ v.1) hface).trans
    (show mapCell₁ (triι x y z ≫ faceMap X i) v.1 = cell F from h))

end Lift

section Lift₂

variable {X : NUpleSimplicialSpace.{u} 3} {x y z : X.Obj}

/-- A morphism between morphisms of strict triangles whose faces are cells of 2-morphisms is
one in the space of strict triangles. -/
theorem exists_hom₂_triSpace {s t : (triSpace x y z).Obj}
    (v v' : (Canon.MultiSimplicialSpace.Hom s t).Object)
    {u u' : (Canon.MultiSimplicialSpace.Hom (objMap (triι x y z) s) (objMap (triι x y z) t)).Object}
    (hv : objMap (mapHom (triι x y z) s t) v = u) (hv' : objMap (mapHom (triι x y z) s t) v' = u')
    (ω : (Canon.MultiSimplicialSpace.Hom u u').Object)
    {f f' : (Canon.MultiSimplicialSpace.Hom x y).Object}
    {g g' : (Canon.MultiSimplicialSpace.Hom y z).Object}
    {h h' : (Canon.MultiSimplicialSpace.Hom x z).Object}
    {F F' : (Canon.MultiSimplicialSpace.Hom f f').Object}
    {G G' : (Canon.MultiSimplicialSpace.Hom g g').Object}
    {K K' : (Canon.MultiSimplicialSpace.Hom h h').Object}
    {η : (Canon.MultiSimplicialSpace.Hom F F').Object}
    {θ : (Canon.MultiSimplicialSpace.Hom G G').Object}
    {ζ : (Canon.MultiSimplicialSpace.Hom K K').Object}
    (h₂ : mapCell₂ (faceMap X 2) (cell ω) = cell₃ η)
    (h₀ : mapCell₂ (faceMap X 0) (cell ω) = cell₃ θ)
    (h₁ : mapCell₂ (faceMap X 1) (cell ω) = cell₃ ζ) :
    ∃ w : (Canon.MultiSimplicialSpace.Hom v v').Object,
      cell (objMap (mapHom (mapHom (triι x y z) s t) v v') w) = cell ω := by
  subst hv hv'
  obtain ⟨w, hw⟩ := exists_hom₂_of_injective (triι x y z) (triι_injective x y z) v v' ω
    ⟨cell ω, (congrArg (· ∈ _) h₂).mpr (cell η).2, (congrArg (· ∈ _) h₀).mpr (cell θ).2,
      (congrArg (· ∈ _) h₁).mpr (cell ζ).2⟩ rfl
  exact ⟨w, congrArg cell hw⟩

/-- The cell of a morphism between morphisms of strict triangles goes to the faces of the cell
of its image. -/
theorem mapCell₂_face_cell {a b : X.Obj}
    (face : triSpace x y z ⟶ Canon.MultiSimplicialSpace.Hom a b) (i : Fin 3)
    (hface : face ≫ homι a b = triι x y z ≫ faceMap X i) {s t : (triSpace x y z).Obj}
    {v v' : (Canon.MultiSimplicialSpace.Hom s t).Object}
    (w : (Canon.MultiSimplicialSpace.Hom v v').Object)
    {A A' : (Canon.MultiSimplicialSpace.Hom a b).Object}
    {F F' : (Canon.MultiSimplicialSpace.Hom A A').Object}
    (η : (Canon.MultiSimplicialSpace.Hom F F').Object)
    (h : mapCell₂ (faceMap X i) (cell (objMap (mapHom (mapHom (triι x y z) s t) v v') w)) =
      cell₃ η) :
    mapCell₂ face (cell w) = cell η :=
  Subtype.ext ((congrArg (fun φ => mapCell₂ φ (cell w)) hface).trans
    (show mapCell₂ (triι x y z ≫ faceMap X i) (cell w) = cell₃ η from h))

end Lift₂

end BraidedDualizability.BrTensModel.Universe
