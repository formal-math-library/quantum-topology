/-
Adjoint pairs of classes whose units and counits have adjointable lifts.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.UnitClosure

/-!
# Good pairs of classes of arrows

In a complete 3-fold Segal space two classes of arrows in opposite directions are a good pair
when representatives are adjoint in the homotopy bicategory by a unit and a counit whose cells
have adjointable lifts. Invertible classes form good pairs with their inverses, and good pairs
compose.

* `BraidedDualizability.FFT.IsGoodPair`: the relation.
* `BraidedDualizability.FFT.IsGoodPair.comp`: composites.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras
open scoped Bicategory CategoryTheory.Prod

namespace BraidedDualizability.FFT

open Reading FramedPart

section Transport

variable {Y : SimplicialObject (SimplicialObject SSet.{v})}
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (h₁ : IsCompleteSegalSpace (Y.obj (op ⦋1⦌)))

include h₁

/-- An isomorphism after a 2-morphism keeps the underlying cell. -/
theorem underlyingCell_comp_iso {a b : MarkedBicat (isMarked_pinned hr hc)} {F G G' : a ⟶ b}
    (θ : F ⟶ G) (j : G ≅ G') : underlyingCell (θ ≫ j.hom) = underlyingCell θ := by
  simpa using underlyingCell_conj (hr := hr) (hc := hc) h₁ (Iso.refl F) θ j

/-- An isomorphism before a 2-morphism keeps the underlying cell. -/
theorem underlyingCell_iso_comp {a b : MarkedBicat (isMarked_pinned hr hc)} {F' F G : a ⟶ b}
    (i : F' ≅ F) (θ : F ⟶ G) : underlyingCell (i.hom ≫ θ) = underlyingCell θ := by
  simpa using underlyingCell_conj (hr := hr) (hc := hc) h₁ i θ (Iso.refl G)

/-- Adjunctions pass along isomorphisms with the cells of their units and counits. -/
theorem exists_adjunction_of_iso {a b : MarkedBicat (isMarked_pinned hr hc)} {f f' : a ⟶ b}
    {g g' : b ⟶ a} (adj : f ⊣ g) (i : f ≅ f') (j : g ≅ g') :
    ∃ adj' : f' ⊣ g', underlyingCell adj'.unit = underlyingCell adj.unit ∧
      underlyingCell adj'.counit = underlyingCell adj.counit :=
  ⟨(adj.ofIsoLeft i).ofIsoRight j,
    (underlyingCell_comp_iso hr hc h₁ _ (Bicategory.whiskerLeftIso f' j)).trans
      (underlyingCell_comp_iso hr hc h₁ _ (Bicategory.whiskerRightIso i g)),
    (underlyingCell_iso_comp hr hc h₁ (Bicategory.whiskerRightIso j.symm f') _).trans
      (underlyingCell_iso_comp hr hc h₁ (Bicategory.whiskerLeftIso g i.symm) _)⟩

/-- Adjunctions pass to 1-morphisms over edges in the same components, with the cells of their
units and counits. -/
theorem exists_adjunction_of_π₀_eq {a b a' b' : MarkedBicat (isMarked_pinned hr hc)} {f : a ⟶ b}
    {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'} (adj : f ⊣ g)
    (hf : SSet.π₀.mk f.edge = SSet.π₀.mk f'.edge) (hg : SSet.π₀.mk g.edge = SSet.π₀.mk g'.edge) :
    ∃ adj' : f' ⊣ g', underlyingCell adj'.unit = underlyingCell adj.unit ∧
      underlyingCell adj'.counit = underlyingCell adj.counit := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a = a' := f.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hf)).trans f'.start_eq)
  obtain rfl : b = b' := f.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hf)).trans f'.end_eq)
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_pinned hr hc).isPinned.segal 1) (p := f.point) (q := f'.point) hf
  obtain ⟨j⟩ := HoPoint.nonempty_iso_of_π₀_eq
    (hZ := (isMarked_pinned hr hc).isPinned.segal 1) (p := g.point) (q := g'.point) hg
  exact exists_adjunction_of_iso hr hc h₁ adj (isoOfCell i) (isoOfCell j)

end Transport

variable {H : NUpleSimplicialSpace.{v} 3} {x y z : H.Obj}

/-- Two classes in opposite directions with adjoint representatives whose unit and counit have
adjointable lifts. -/
def IsGoodPair (hH : IsCompleteNFoldSegal H) (φ : hoCat.mk x ⟶ hoCat.mk y)
    (ψ : hoCat.mk y ⟶ hoCat.mk x) : Prop :=
  ∃ (a : (H.homSpace x y).Obj) (b : (H.homSpace y x).Obj), hoCat.homMk a = φ ∧
    hoCat.homMk b = ψ ∧
    ∃ adj : Bicategory.Adjunction ((markedHom (n := 1) hH x y).obj (hoCat.mk a))
      ((markedHom (n := 1) hH y x).obj (hoCat.mk b)),
      HasAdjointCellLift (underlyingCell adj.unit) ∧
        HasAdjointCellLift (underlyingCell adj.counit)

variable {hH : IsCompleteNFoldSegal H}

/-- A pair of equal classes is a good pair. -/
theorem isGoodPair_congr {φ φ' : hoCat.mk x ⟶ hoCat.mk y} {ψ ψ' : hoCat.mk y ⟶ hoCat.mk x}
    (e : φ' = φ) (e' : ψ' = ψ) (h : IsGoodPair hH φ ψ) : IsGoodPair hH φ' ψ' :=
  e ▸ e' ▸ h

/-- Adjunctions of isomorphic 1-morphisms give good pairs. -/
theorem isGoodPair_of_iso {a : (H.homSpace x y).Obj} {b : (H.homSpace y x).Obj}
    {f : markedObj (n := 1) hH x ⟶ markedObj (n := 1) hH y}
    {g : markedObj (n := 1) hH y ⟶ markedObj (n := 1) hH x} (adj : f ⊣ g)
    (i : f ≅ (markedHom (n := 1) hH x y).obj (hoCat.mk a))
    (j : g ≅ (markedHom (n := 1) hH y x).obj (hoCat.mk b))
    (hη : HasAdjointCellLift (underlyingCell adj.unit))
    (hε : HasAdjointCellLift (underlyingCell adj.counit)) :
    IsGoodPair hH (hoCat.homMk a) (hoCat.homMk b) := by
  obtain ⟨adj', e, e'⟩ := exists_adjunction_of_iso (isSegalSpace_oneCells_row hH.1.1)
    (isSegalSpace_oneCells_column hH.1.1) (isCompleteSegalSpace_oneCells_one hH) adj i j
  exact ⟨a, b, rfl, rfl, adj', e.symm ▸ hη, e'.symm ▸ hε⟩

/-- A good pair has a good adjunction between any two representatives. -/
theorem IsGoodPair.exists_adjunction {a : (H.homSpace x y).Obj} {b : (H.homSpace y x).Obj}
    (h : IsGoodPair hH (hoCat.homMk a) (hoCat.homMk b)) :
    ∃ adj : Bicategory.Adjunction ((markedHom (n := 1) hH x y).obj (hoCat.mk a))
      ((markedHom (n := 1) hH y x).obj (hoCat.mk b)),
      HasAdjointCellLift (underlyingCell adj.unit) ∧
        HasAdjointCellLift (underlyingCell adj.counit) := by
  obtain ⟨a', b', ha, hb, A, hη, hε⟩ := h
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq (n := 1) hH ha
  obtain ⟨j⟩ := nonempty_iso_of_homMk_eq (n := 1) hH hb
  obtain ⟨adj, e, e'⟩ := exists_adjunction_of_iso (isSegalSpace_oneCells_row hH.1.1)
    (isSegalSpace_oneCells_column hH.1.1) (isCompleteSegalSpace_oneCells_one hH) A
    ((markedHom (n := 1) hH x y).mapIso i) ((markedHom (n := 1) hH y x).mapIso j)
  exact ⟨adj, e.symm ▸ hη, e'.symm ▸ hε⟩

/-- An invertible class is in a good pair with its inverse. -/
theorem isGoodPair_of_isIso (hH : IsCompleteNFoldSegal H) (φ : hoCat.mk x ⟶ hoCat.mk y)
    [IsIso φ] : IsGoodPair hH φ (inv φ) := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hH.1.isSegalSpace_zeroSlice φ
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hH.1.isSegalSpace_zeroSlice (inv φ)
  obtain ⟨i⟩ := nonempty_markedHom_comp_iso (n := 1) hH (a := a) (b := b) (c := H.idHom x)
    (by rw [ha, hb, IsIso.hom_inv_id, hoCat.homMk_idHom])
  obtain ⟨j⟩ := nonempty_markedHom_comp_iso (n := 1) hH (a := b) (b := a) (c := H.idHom y)
    (by rw [ha, hb, IsIso.inv_hom_id, hoCat.homMk_idHom])
  obtain ⟨i'⟩ := nonempty_iso_id_markedHom_idHom (n := 1) hH x
  obtain ⟨j'⟩ := nonempty_iso_id_markedHom_idHom (n := 1) hH y
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit (i ≪≫ i').symm (j ≪≫ j')
  exact ⟨a, b, ha, hb, ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩,
    hasAdjointCellLift_of_isIso hH E.unit.hom, hasAdjointCellLift_of_isIso hH E.counit.hom⟩

/-- Good pairs compose. -/
theorem IsGoodPair.comp {φ : hoCat.mk x ⟶ hoCat.mk y} {ψ : hoCat.mk y ⟶ hoCat.mk x}
    {φ' : hoCat.mk y ⟶ hoCat.mk z} {ψ' : hoCat.mk z ⟶ hoCat.mk y} (h : IsGoodPair hH φ ψ)
    (h' : IsGoodPair hH φ' ψ') : IsGoodPair hH (φ ≫ φ') (ψ' ≫ ψ) := by
  obtain ⟨a, b, rfl, rfl, A, hη, hε⟩ := h
  obtain ⟨a', b', rfl, rfl, A', hη', hε'⟩ := h'
  obtain ⟨c, hc⟩ := hoCat.exists_homMk_eq hH.1.isSegalSpace_zeroSlice
    (hoCat.homMk a ≫ hoCat.homMk a')
  obtain ⟨d, hd⟩ := hoCat.exists_homMk_eq hH.1.isSegalSpace_zeroSlice
    (hoCat.homMk b' ≫ hoCat.homMk b)
  obtain ⟨i⟩ := nonempty_markedHom_comp_iso (n := 1) hH hc.symm
  obtain ⟨j⟩ := nonempty_markedHom_comp_iso (n := 1) hH hd.symm
  have iso : ∀ {p q : H.Obj} {F G : markedObj (n := 1) hH p ⟶ markedObj (n := 1) hH q}
      (e : F ≅ G), HasAdjointCellLift (underlyingCell e.hom) :=
    fun e => hasAdjointCellLift_of_isIso hH e.hom
  refine isGoodPair_congr hc.symm hd.symm (isGoodPair_of_iso (A.comp A') i j ?_ ?_)
  · refine hη.comp hH ((iso _).comp hH (HasAdjointCellLift.comp hH
      ((hη'.whiskerRight hH _).whiskerLeft hH _) ((iso _).comp hH ?_)))
    exact hasAdjointCellLift_of_isIso hH _
  · refine HasAdjointCellLift.comp hH (hasAdjointCellLift_of_isIso hH _) ((iso _).comp hH
      (HasAdjointCellLift.comp hH ((hε.whiskerRight hH _).whiskerLeft hH _)
        ((iso _).comp hH hε')))

/-- Good pairs pass along isomorphisms of their ends. -/
theorem IsGoodPair.conj {x' y' : H.Obj} {φ : hoCat.mk x ⟶ hoCat.mk y}
    {ψ : hoCat.mk y ⟶ hoCat.mk x} (h : IsGoodPair hH φ ψ) (i : hoCat.mk x' ≅ hoCat.mk x)
    (j : hoCat.mk y' ≅ hoCat.mk y) :
    IsGoodPair hH (i.hom ≫ φ ≫ j.inv) (j.hom ≫ ψ ≫ i.inv) := by
  have hi := isGoodPair_of_isIso hH i.hom
  have hj := isGoodPair_of_isIso hH j.inv
  rw [IsIso.Iso.inv_hom] at hi
  rw [IsIso.Iso.inv_inv] at hj
  have := hi.comp (h.comp hj)
  rwa [Category.assoc] at this

end BraidedDualizability.FFT

end
