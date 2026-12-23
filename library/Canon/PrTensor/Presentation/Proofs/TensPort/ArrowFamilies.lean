import Canon.PrTensor.Presentation.Proofs.TensPort.DoubleTriangle
import Canon.Bridge.Proofs.HigherCat.Cells.IteratedFst

/-
Natural families in spaces of arrows from families of strict cells over two points.
-/

/-!
# Natural families in spaces of arrows from strict cells

Three maps out of a 3-uple simplicial space carry a family of strict morphisms, and strict
2-morphisms between them, to given strict cells. Then the given cells, read in the spaces of all
arrows, are related naturally by the maps, in the sense of
`TensorCat.TCPresentation.IsNaturalComposite`; and the same one level up, for strict 2-morphisms
and 3-morphisms between them.

* `BraidedDualizability.BrTensModel.Universe.isNaturalComposite_arrows_of_strict`
* `BraidedDualizability.BrTensModel.Universe.isNaturalComposite_doubleArrows_of_strict`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (Hom mapHom mapCell₁ mapCell₂ mapCell₃ sliceMap homι cell cell₃)
open TensorCat.TCPresentation (IsNaturalComposite homSpaceArrow doubleArrowMap)

namespace BraidedDualizability.BrTensModel.Universe

open Canon HigherCat

open NUpleSimplicialSpace

variable {X Y : NUpleSimplicialSpace.{u} 3}

/-- A map carries the arrow of a strict 2-morphism to that of one with the image cell, with their
ends in the space of all arrows. -/
theorem arrowImage_curry_of_mapCell₂ (φ : Y ⟶ X) {p q : Y.Obj} {a b : X.Obj}
    {v v' : (Hom p q).Object} {F F' : (Hom a b).Object} (hv : mapCell₁ φ v.1 = F.1)
    (hv' : mapCell₁ φ v'.1 = F'.1) {u : (Hom v v').Object} {f : (Hom F F').Object}
    (hu : mapCell₂ φ (cell u) = cell f) :
    arrowImage ((curryMap φ).app (op ⦋1⦌))
        (strictArrowImage ((sliceIso Y).hom.app (op ⦋1⦌))
          (strictHomImage (homι p q) ⟨v, v', u⟩)) =
      arrowImage (homSpaceArrow X a b)
        ⟨objMap (homTo X a b) F, objMap (homTo X a b) F', objMap (homTo₂ X F F') f⟩ := by
  have hr : arrowImage (homSpaceArrow X a b) (strictArrowImage (homTo X a b) ⟨F, F', f⟩) =
      strictArrowImage ((sliceIso X).hom.app (op ⦋1⦌)) (strictHomImage (homι a b) ⟨F, F', f⟩) := by
    rw [← strictArrowImage_comp, ← homTo_comp_fst X a b]
    exact arrowImage_strictArrowImage _ _ _
  refine (arrowImage_strictArrowImage_of_comm _ _ (sliceMap φ (op ⦋1⦌)) _
    (sliceMap_comp_sliceIso φ (op ⦋1⦌)).symm _ ?_).trans hr.symm
  exact strictHom_sigma_ext _ _ hv hv' hu

/-- A map carries the arrow of a strict 3-morphism to that of one with the image cell, with their
ends in the space of all 2-morphisms. -/
theorem arrowImage_curry_of_mapCell₃ (φ : Y ⟶ X) {p q : Y.Obj} {a b : X.Obj}
    {m m' : (Hom p q).Object} {F F' : (Hom a b).Object} {v v' : (Hom m m').Object}
    {f f' : (Hom F F').Object} (hv : mapCell₂ φ (cell v) = cell f)
    (hv' : mapCell₂ φ (cell v') = cell f') {ω : (Hom v v').Object} {w : (Hom f f').Object}
    (hω : mapCell₃ φ (cell₃ ω) = cell₃ w) :
    arrowImage ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌))
        (strictArrowImage (cellTo₂ Y)
          (strictHomImage (homι m m' ≫ sliceMap (homι p q) (op ⦋1⦌)) ⟨v, v', ω⟩)) =
      arrowImage (doubleArrowMap X (objMap (homTo X a b) F) (objMap (homTo X a b) F'))
        ⟨objMap (homTo₂ X F F') f, objMap (homTo₂ X F F') f',
          objMap (homTo₃ X f f') w⟩ := by
  have hr : arrowImage (doubleArrowMap X (objMap (homTo X a b) F) (objMap (homTo X a b) F'))
        (strictArrowImage (homTo₂ X F F') ⟨f, f', w⟩) =
      strictArrowImage (cellTo₂ X)
        (strictHomImage (homι F F' ≫ sliceMap (homι a b) (op ⦋1⦌)) ⟨f, f', w⟩) := by
    rw [← strictArrowImage_comp, Category.assoc, ← homTo₂_comp_fst X F F']
    exact arrowImage_strictArrowImage _ _ _
  refine (arrowImage_strictArrowImage_of_comm _ _ (sliceMap (sliceMap φ (op ⦋1⦌)) (op ⦋1⦌)) _
    (sliceMap_comp_cellTo₂ φ).symm _ ?_).trans hr.symm
  exact strictHom_sigma_ext _ _ hv hv' hω

/-- Strict morphisms over two points whose images are given, with strict 2-morphisms between
them whose images are given, relate the given cells naturally in the spaces of arrows. -/
theorem isNaturalComposite_arrows_of_strict (hX : IsCompleteNFoldSegal X) (φ₁ φ₂ φ₃ : Y ⟶ X)
    {T : Type*} {S : T → T → Type*} {p q : Y.Obj} {a₁ b₁ a₂ b₂ a₃ b₃ : X.Obj}
    (v : T → (Hom p q).Object) (F : T → (Hom a₁ b₁).Object) (G : T → (Hom a₂ b₂).Object)
    (K : T → (Hom a₃ b₃).Object) (hv : ∀ τ, mapCell₁ φ₁ (v τ).1 = (F τ).1 ∧
      mapCell₁ φ₂ (v τ).1 = (G τ).1 ∧ mapCell₁ φ₃ (v τ).1 = (K τ).1)
    (f : ∀ {τ τ' : T}, S τ τ' → (Hom (F τ) (F τ')).Object)
    (g : ∀ {τ τ' : T}, S τ τ' → (Hom (G τ) (G τ')).Object)
    (h : ∀ {τ τ' : T}, S τ τ' → (Hom (K τ) (K τ')).Object)
    (hu : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (Hom (v τ) (v τ')).Object,
      mapCell₂ φ₁ (cell u) = cell (f s) ∧ mapCell₂ φ₂ (cell u) = cell (g s) ∧
        mapCell₂ φ₃ (cell u) = cell (h s)) :
    IsNaturalComposite ((curryMap φ₁).app (op ⦋1⦌)) ((curryMap φ₂).app (op ⦋1⦌))
      ((curryMap φ₃).app (op ⦋1⦌))
      (fun τ => objMap (homSpaceArrow X a₁ b₁) (objMap (homTo X a₁ b₁) (F τ)))
      (fun τ => objMap (homSpaceArrow X a₂ b₂) (objMap (homTo X a₂ b₂) (G τ)))
      (fun τ => objMap (homSpaceArrow X a₃ b₃) (objMap (homTo X a₃ b₃) (K τ)))
      (fun {τ τ'} s => objMap (homSpaceMap (homSpaceArrow X a₁ b₁) _ _)
        (objMap (homTo₂ X (F τ) (F τ')) (f s)))
      (fun {τ τ'} s => objMap (homSpaceMap (homSpaceArrow X a₂ b₂) _ _)
        (objMap (homTo₂ X (G τ) (G τ')) (g s)))
      (fun {τ τ'} s => objMap (homSpaceMap (homSpaceArrow X a₃ b₃) _ _)
        (objMap (homTo₂ X (K τ) (K τ')) (h s))) := by
  have hV := isCompleteNFoldSegal_curry_obj hX ⦋1⦌
  have hr : ∀ {x y : (X.curry.obj (op ⦋1⦌)).Obj} (z : ((X.curry.obj (op ⦋1⦌)).homSpace x y).Obj),
      IsEquivalentObj _ z z := fun z =>
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hV _ _) _ _).2 rfl
  have hobj : ∀ (φ : Y ⟶ X) {a b : X.Obj} (P : (Hom a b).Object) (τ : T),
      mapCell₁ φ (v τ).1 = P.1 →
        objMap ((curryMap φ).app (op ⦋1⦌))
            (objMap ((sliceIso Y).hom.app (op ⦋1⦌)) (objMap (homι p q) (v τ))) =
          objMap (homSpaceArrow X a b) (objMap (homTo X a b) P) := fun φ a b P τ hP =>
    (congrArg (fun χ => objMap χ (v τ).1) (sliceMap_comp_sliceIso φ (op ⦋1⦌))).symm.trans
      ((congrArg (objMap ((sliceIso X).hom.app (op ⦋1⦌))) hP).trans
        (congrArg (fun χ => objMap χ P) (homTo_comp_fst X a b)).symm)
  refine isNaturalComposite_of_arrowImage _ _ _ hV hV hV _ _ _ _ _ _
    (fun τ => objMap ((sliceIso Y).hom.app (op ⦋1⦌)) (objMap (homι p q) (v τ)))
    (fun τ => hobj φ₁ (F τ) τ (hv τ).1) (fun τ => hobj φ₂ (G τ) τ (hv τ).2.1)
    (fun τ => hobj φ₃ (K τ) τ (hv τ).2.2) fun {τ τ'} s => ?_
  obtain ⟨u, h₁, h₂, h₃⟩ := hu s
  exact ⟨(strictArrowImage ((sliceIso Y).hom.app (op ⦋1⦌))
      ⟨objMap (homι p q) (v τ), objMap (homι p q) (v τ'),
        objMap (mapHom (homι p q) (v τ) (v τ')) u⟩).2.2,
    ⟨_, arrowImage_curry_of_mapCell₂ φ₁ (hv τ).1 (hv τ').1 h₁, hr _⟩,
    ⟨_, arrowImage_curry_of_mapCell₂ φ₂ (hv τ).2.1 (hv τ').2.1 h₂, hr _⟩,
    ⟨_, arrowImage_curry_of_mapCell₂ φ₃ (hv τ).2.2 (hv τ').2.2 h₃, hr _⟩⟩

/-- Strict 2-morphisms over two points whose images are given, with strict 3-morphisms between
them whose images are given, the last up to a path, relate the given cells naturally in the
spaces of all 2-morphisms. -/
theorem isNaturalComposite_doubleArrows_of_strict (hX : IsCompleteNFoldSegal X)
    (φ₁ φ₂ φ₃ : Y ⟶ X) {T : Type*} {S : T → T → Type*} {p q : Y.Obj}
    {m m' : (Hom p q).Object} {a₁ b₁ a₂ b₂ a₃ b₃ : X.Obj} {F F' : (Hom a₁ b₁).Object}
    {G G' : (Hom a₂ b₂).Object} {K K' : (Hom a₃ b₃).Object} (v : T → (Hom m m').Object)
    (f : T → (Hom F F').Object) (g : T → (Hom G G').Object) (h : T → (Hom K K').Object)
    (hv : ∀ τ, mapCell₂ φ₁ (cell (v τ)) = cell (f τ) ∧ mapCell₂ φ₂ (cell (v τ)) = cell (g τ) ∧
      mapCell₂ φ₃ (cell (v τ)) = cell (h τ))
    (α : ∀ {τ τ' : T}, S τ τ' → (Hom (f τ) (f τ')).Object)
    (β : ∀ {τ τ' : T}, S τ τ' → (Hom (g τ) (g τ')).Object)
    (γ : ∀ {τ τ' : T}, S τ τ' → (Hom (h τ) (h τ')).Object)
    (hω : ∀ {τ τ' : T} (s : S τ τ'), ∃ (ω : (Hom (v τ) (v τ')).Object)
      (w : (Hom (h τ) (h τ')).Object), mapCell₃ φ₁ (cell₃ ω) = cell₃ (α s) ∧
        mapCell₃ φ₂ (cell₃ ω) = cell₃ (β s) ∧ mapCell₃ φ₃ (cell₃ ω) = cell₃ w ∧
          SSet.π₀.mk w = SSet.π₀.mk (γ s)) :
    IsNaturalComposite ((curryMap ((curryMap φ₁).app (op ⦋1⦌))).app (op ⦋1⦌))
      ((curryMap ((curryMap φ₂).app (op ⦋1⦌))).app (op ⦋1⦌))
      ((curryMap ((curryMap φ₃).app (op ⦋1⦌))).app (op ⦋1⦌))
      (fun τ => objMap (doubleArrowMap X (objMap (homTo X a₁ b₁) F) (objMap (homTo X a₁ b₁) F'))
        (objMap (homTo₂ X F F') (f τ)))
      (fun τ => objMap (doubleArrowMap X (objMap (homTo X a₂ b₂) G) (objMap (homTo X a₂ b₂) G'))
        (objMap (homTo₂ X G G') (g τ)))
      (fun τ => objMap (doubleArrowMap X (objMap (homTo X a₃ b₃) K) (objMap (homTo X a₃ b₃) K'))
        (objMap (homTo₂ X K K') (h τ)))
      (fun {τ τ'} s => objMap (homSpaceMap
          (doubleArrowMap X (objMap (homTo X a₁ b₁) F) (objMap (homTo X a₁ b₁) F')) _ _)
        (objMap (homTo₃ X (f τ) (f τ')) (α s)))
      (fun {τ τ'} s => objMap (homSpaceMap
          (doubleArrowMap X (objMap (homTo X a₂ b₂) G) (objMap (homTo X a₂ b₂) G')) _ _)
        (objMap (homTo₃ X (g τ) (g τ')) (β s)))
      (fun {τ τ'} s => objMap (homSpaceMap
          (doubleArrowMap X (objMap (homTo X a₃ b₃) K) (objMap (homTo X a₃ b₃) K')) _ _)
        (objMap (homTo₃ X (h τ) (h τ')) (γ s))) := by
  have hV := isCompleteNFoldSegal_curry_obj (isCompleteNFoldSegal_curry_obj hX ⦋1⦌) ⦋1⦌
  have hobj : ∀ (φ : Y ⟶ X) {a b : X.Obj} {P P' : (Hom a b).Object} (r : (Hom P P').Object)
      (τ : T), mapCell₂ φ (cell (v τ)) = cell r →
        objMap ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌)) (objMap (cellTo₂ Y)
            (objMap (homι m m' ≫ sliceMap (homι p q) (op ⦋1⦌)) (v τ))) =
          objMap (doubleArrowMap X (objMap (homTo X a b) P) (objMap (homTo X a b) P'))
            (objMap (homTo₂ X P P') r) := fun φ a b P P' r τ hr =>
    (congrArg (fun χ => objMap χ (cell (v τ))) (sliceMap_comp_cellTo₂ φ)).symm.trans
      ((congrArg (objMap (cellTo₂ X)) hr).trans
        (congrArg (fun χ => objMap χ r) (homTo₂_comp_fst X P P')).symm)
  refine isNaturalComposite_of_strictArrowImage (cellTo₂ Y) _ _ _ hV hV hV _ _ _ _ _ _
    (fun τ => objMap (homι m m' ≫ sliceMap (homι p q) (op ⦋1⦌)) (v τ))
    (fun τ => hobj φ₁ (f τ) τ (hv τ).1) (fun τ => hobj φ₂ (g τ) τ (hv τ).2.1)
    (fun τ => hobj φ₃ (h τ) τ (hv τ).2.2) fun {τ τ'} s => ?_
  obtain ⟨ω, w, h₁, h₂, h₃, hw⟩ := hω s
  exact ⟨objMap (mapHom (homι m m' ≫ sliceMap (homι p q) (op ⦋1⦌)) (v τ) (v τ')) ω,
    ⟨_, arrowImage_curry_of_mapCell₃ φ₁ (hv τ).1 (hv τ').1 h₁, rfl⟩,
    ⟨_, arrowImage_curry_of_mapCell₃ φ₂ (hv τ).2.1 (hv τ').2.1 h₂, rfl⟩,
    ⟨_, arrowImage_curry_of_mapCell₃ φ₃ (hv τ).2.2 (hv τ').2.2 h₃,
      congrArg (SSet.mapπ₀ ((homTo₃ X (h τ) (h τ') ≫ homSpaceMap
        (doubleArrowMap X (objMap (homTo X a₃ b₃) K) (objMap (homTo X a₃ b₃) K')) _ _).app _))
        hw⟩⟩

end BraidedDualizability.BrTensModel.Universe
