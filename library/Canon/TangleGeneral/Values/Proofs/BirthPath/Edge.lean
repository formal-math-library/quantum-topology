import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.TangleGeneral.Values.Proofs.BirthPath.FarEnd
import Canon.TangleGeneral.Values.Proofs.BirthPath.Unit
import Canon.TangleGeneral.Values.Proofs.BirthPath.UnitCell

/-!
# The cell of paths over an edge

The boundary of the cell times an edge relative to its two ends is the boundary relative to one
end with the cell attached at the other, and the former is local in the cell times the edge.  So
the pairs of fillers over a configuration of old data with a unit are contractible for the cell
with one interval in every direction times an edge.

## Main definitions

* `TangleGeneral.Values.endPart e`: one end of the edge.
* `TangleGeneral.Values.otherEndBoundary`, `otherEndCell`: the cell attached at the other end.

## Main results

* `TangleGeneral.Values.isPushout_otherEnd`
* `TangleGeneral.Values.isWeakEquivalence_toUnit_pairs_fibre_of_edge`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (toUnit)
open CobordismLow.Local (hullBoundary upperLeftVertices longVertices)
open CobordismGeneral.Generation (cubeBox cubeIndex cubeOld)
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (relBoundary relBoundary_mono)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.Values

/-- A vertex of the edge, as a map from the point. -/
abbrev edgeVertex (e : Fin 2) : Δ[0] ⟶ (Δ[1] : SSet.{0}) :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)

/-- One end of the edge. -/
def endPart (e : Fin 2) : (Δ[1] : SSet.{0}).Subcomplex :=
  Subfunctor.range (edgeVertex e)

/-- A vertex of the edge is constant. -/
theorem asOrderHom_edgeVertex (e : Fin 2) {l : SimplexCategoryᵒᵖ} (x : (Δ[0] : SSet.{0}).obj l)
    (i : Fin (l.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom ((edgeVertex e).app l x) i = e :=
  rfl

/-- A simplex lies at an end when it is constant there. -/
theorem mem_endPart_iff {e : Fin 2} {l : SimplexCategoryᵒᵖ} (y : (Δ[1] : SSet.{0}).obj l) :
    y ∈ (endPart e).obj l ↔ ∀ i, SSet.stdSimplex.asOrderHom y i = e := by
  refine ⟨?_, fun h ↦ ⟨ULift.up (SimplexCategory.const _ _ 0), ?_⟩⟩
  · rintro ⟨x, rfl⟩ i
    exact asOrderHom_edgeVertex e x i
  · exact ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
      (asOrderHom_edgeVertex e _ i).trans (h i).symm)))

/-- An end lies in the boundary. -/
theorem endPart_le_boundary (e : Fin 2) : endPart e ≤ SSet.boundary 1 := fun l y hy h ↦ by
  obtain ⟨i, hi⟩ := h (1 - e)
  rw [(mem_endPart_iff y).1 hy i] at hi
  exact (by decide : ∀ x : Fin 2, x ≠ 1 - x) e hi

/-- One end of the edge is all of it up to weak equivalence. -/
theorem isWeakEquivalence_endPart_ι (e : Fin 2) : Canon.IsWeakEquivalence (endPart e).ι := by
  let j := Subfunctor.toRange (edgeVertex e)
  have : IsIso j := by
    have : ∀ l, IsIso (j.app l) := fun l ↦ (isIso_iff_bijective _).2
      ⟨fun _ _ _ ↦ ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso j)).1
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_stdSimplex_one_vertex (edgeVertex e)))

/-- The other end, in the boundary of the edge. -/
def otherEnd (e : Fin 2) : Δ[0] ⟶ (SSet.boundary 1 : SSet.{0}) :=
  SSet.Subcomplex.lift (edgeVertex (1 - e)) (by
    rintro l y hy
    exact endPart_le_boundary (1 - e) l hy)

instance (e : Fin 2) : Mono (otherEnd e) :=
  have : ∀ l, Mono ((otherEnd e).app l) := fun _ ↦ (mono_iff_injective _).2 fun _ _ _ ↦
    ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _)))
  NatTrans.mono_of_mono_app _

/-- The boundary of the edge is its two ends, which do not meet. -/
theorem otherEnd_cases (e : Fin 2) {l : SimplexCategoryᵒᵖ} :
    (∀ x : (Δ[0] : SSet.{0}).obj l, ((otherEnd e).app l x).1 ∉ (endPart e).obj l) ∧
      ∀ y : (SSet.boundary 1 : SSet.{0}).obj l,
        y.1 ∈ (endPart e).obj l ∨ ∃ x, (otherEnd e).app l x = y := by
  refine ⟨fun x h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have h' := (asOrderHom_edgeVertex (1 - e) x 0).symm.trans ((mem_endPart_iff _).1 h 0)
    exact (by decide : ∀ x : Fin 2, 1 - x ≠ x) e h'
  · obtain ⟨b, hb⟩ := not_forall.1 (show ¬ Function.Surjective (SSet.stdSimplex.asOrderHom y)
      from hy)
    simp only [not_exists] at hb
    rcases (by decide : ∀ c d : Fin 2, c = d ∨ c = 1 - d) (1 - b) e with he | he
    · refine Or.inl ((mem_endPart_iff y).2 fun i ↦ ?_)
      have h₁ : ∀ c d : Fin 2, c ≠ d → c = 1 - d := by decide
      exact (h₁ _ _ (hb i)).trans he
    · refine Or.inr ?_
      obtain ⟨x, hx⟩ : y ∈ (endPart (1 - e)).obj l := (mem_endPart_iff y).2 fun i ↦ by
        have h₁ : ∀ c d : Fin 2, c ≠ d → c = 1 - d := by decide
        exact (h₁ _ _ (hb i)).trans he
      exact ⟨x, Subtype.ext hx⟩

variable {N : ℕ} (a : Fin N → SimplexCategory)

/-- The boundary of the cell, in the boundary relative to one end, at the other one. -/
def otherEndBoundary (e : Fin 2) :
    HigherCat.representableBoundary.{0} a ⟶ (relBoundary a (endPart e)).toDiagram :=
  (pointParamsIso _).hom ≫ nearBoundary a (endPart e) (otherEnd e ≫ (SSet.boundary 1).ι)

/-- The cell at the other end, in the boundary relative to both. -/
def otherEndCell (e : Fin 2) :
    HigherCat.representable.{0} a ⟶ (relBoundary a (SSet.boundary 1)).toDiagram :=
  (pointParamsIso _).hom ≫ nearCell a (otherEnd e)

/-- **The cell attached at the other end.** -/
theorem isPushout_otherEnd (e : Fin 2) :
    IsPushout (otherEndBoundary a e) (HigherCat.representableBoundaryι a)
      (Sub.homOfLE (relBoundary_mono a (endPart_le_boundary e))) (otherEndCell a e) := by
  refine (isPushout_nearCell a (otherEnd e) (endPart_le_boundary e)
    (fun {_} x ↦ (otherEnd_cases e).1 x) fun {_} y ↦ (otherEnd_cases e).2 y).of_iso
    (pointParamsIso _).symm (Iso.refl _) (pointParamsIso _).symm (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp [otherEndBoundary, otherEndCell]
  rfl

/-- Restriction to the boundary relative to one end is a weak equivalence. -/
theorem isWeakEquivalence_precomp_endPart {Z : Diagram N} (hZ : IsInjectivelyFibrant Z)
    (e : Fin 2) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Sub.homOfLE (relBoundary_mono a (endPart_le_boundary e)) ≫
        (relBoundary a (SSet.boundary 1)).ι) Z) :=
  Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
    (isWeakEquivalence_relBoundary_ι_app a _ (isWeakEquivalence_endPart_ι e)) hZ

/-- The cell with one interval in every direction, as a corepresented diagram. -/
def cellCorep (q : Fin N → SimplexCategory) :
    HigherCat.representable.{0} q ⟶ mapSpace.corep (op q) :=
  inv (corepToRepresentable q)

instance (q : Fin N → SimplexCategory) : IsIso (cellCorep q) :=
  inferInstanceAs (IsIso (inv (corepToRepresentable q)))

/-- The boundary of the cell, as the faces which miss an end. -/
def boundaryCorner (j : ℕ) :
    HigherCat.representableBoundary.{0} (cubeIndex (j + 2)) ⟶
      (shape (hullBoundary 1 (cubeIndex (j + 2)))).toDiagram :=
  have := isIso_cornerBoundaryMap (q := cubeIndex (j + 2)) fun _ ↦ rfl
  inv (cornerBoundaryMap (q := cubeIndex (j + 2)) fun _ ↦ rfl)

instance (j : ℕ) : IsIso (boundaryCorner j) :=
  have := isIso_cornerBoundaryMap (q := cubeIndex (j + 2)) fun _ ↦ rfl
  inferInstanceAs (IsIso (inv (cornerBoundaryMap (q := cubeIndex (j + 2)) fun _ ↦ rfl)))

/-- The two agree. -/
theorem boundaryCorner_ι (j : ℕ) :
    boundaryCorner j ≫ (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι =
      HigherCat.representableBoundaryι (cubeIndex (j + 2)) ≫ cellCorep (cubeIndex (j + 2)) := by
  have := isIso_cornerBoundaryMap (q := cubeIndex (j + 2)) fun _ ↦ rfl
  rw [boundaryCorner, cellCorep, IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv,
    cornerBoundaryMap_ι]

/-- **The pairs of fillers over old data with a unit, for the cell times an edge.**  The maximum
is attached along the boundary of the cell and the birth along that of the cell times an edge
relative to the two ends, `e` being the far one. -/
theorem isWeakEquivalence_toUnit_pairs_fibre_of_edge {j : ℕ} {Z : Diagram (j + 2)}
    (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z) (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    {Q : SSet.{0}} {β : Q ⟶ mapSpace (HigherCat.representableBoundary (cubeIndex (j + 2))) Z}
    {φ : pullback β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z) ⟶
      mapSpace (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).toDiagram Z}
    (a : Q _⦋0⦌) {o : (mapSpace (shape (cubeOld j)).toDiagram Z) _⦋0⦌}
    (ho : SSet.π₀.mk o ∈ cubeUnitClasses (isPlane_plane hf hS hc))
    {u : regionOver o ⟶ pullback
      (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z)
      (SSet.const (X := Δ[0]) (β.app _ a))} (hu : Canon.IsWeakEquivalence u)
    (e : Fin 2)
    {c : (mapSpace (relBoundary (cubeIndex (j + 2)) (endPart e)).toDiagram Z) _⦋0⦌}
    (hc₀ : (mapSpace.precomp (boundaryCorner j) Z).app _ ((mapSpace.precomp (faceBoxBoundary
      (cubeBox j longVertices) fun G hG ↦ (cubeBox_long.2.1 G).2 hG) Z).app _ o) =
        (mapSpace.precomp (otherEndBoundary (cubeIndex (j + 2)) e) Z).app _ c)
    (hψ : Canon.IsHomotopic
      (u ≫ fillersAt (HigherCat.representableBoundaryι (cubeIndex (j + 2))) β a ≫ φ)
      (regionLong o ≫ fillersMap (boundaryCorner_ι j) hc₀ ≫
        withFarEnd (isPushout_otherEnd (cubeIndex (j + 2)) e) c)) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (pullback.fst φ (mapSpace.precomp (relBoundary (cubeIndex (j + 2)) (SSet.boundary 1)).ι Z) ≫
        pullback.fst β (mapSpace.precomp (HigherCat.representableBoundaryι (cubeIndex (j + 2))) Z))
      (SSet.const (X := Δ[0]) a))) := by
  have : Mono (HigherCat.representableBoundaryι (cubeIndex (j + 2))) := by
    have : Mono (boundaryCorner j ≫ (shape (hullBoundary 1 (cubeIndex (j + 2)))).ι) :=
      mono_comp _ _
    exact @mono_of_mono _ _ _ _ _ _ (cellCorep (cubeIndex (j + 2)))
      (by rw [← boundaryCorner_ι]; infer_instance)
  exact isWeakEquivalence_toUnit_pairs_fibre_of_unit hf hS hc _ _
    (isWeakEquivalence_precomp_endPart _ hf e) a ho hu hc₀ hψ

end TangleGeneral.Values
