import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.CornerForm
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FanArcs
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.PlaceSigns
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.TriangleValues

/-!
# The negative places of the states of a normal diagram

A state of the pieces of a diagram in normal position is read as a set of negative places on the
sides of the faces. For a compatible state of a diagram with all signs `+` these places agree
across the edges and are absent on the boundary, and the exponent of the state is given by their
numbers.

## Main definitions

* `Canon.SurfaceGluing.SideCoordinates.negativePlaces`
* `Canon.SurfaceGluing.SideCoordinates.placeIndex`

## Main results

* `Canon.SurfaceGluing.SideCoordinates.negativePlaces_glue`
* `Canon.SurfaceGluing.SideCoordinates.not_negativePlaces_of_isBoundarySide`
* `Canon.SurfaceGluing.SideCoordinates.exponent_eq`
-/

noncomputable section

open scoped Manifold

namespace Canon.SurfaceGluing.SideCoordinates

open Skein TriangleGluing IdealTriangulation Finset

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ} (P : SideCoordinates G T Tp π β c)
  (s : ∀ k, (β k).End → ℤˣ)

/-- The places whose ends have the sign `-`. -/
def negativePlaces : Fin T.numFaces × Fin 3 → ℕ → Prop :=
  placesWhere P.place fun a => s a.1 a.2 = -1

lemma negativePlaces_iff (l : Fin T.numFaces × Fin 3) (i : Fin (sideCount c l)) :
    P.negativePlaces s l i ↔ s (P.piece l.1) (P.place l i).1 = -1 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩

/-- The number of the place of an end. -/
def placeIndex (a : Σ k, (β k).End) : ℕ :=
  (exists_place P.place a.1 a.2).choose_spec.choose

lemma placeIndex_endAt (l : Fin T.numFaces × Fin 3) (i : Fin (sideCount c l)) :
    P.placeIndex (P.endAt l i) = i := by
  have h := (exists_place P.place (P.endAt l i).1 (P.endAt l i).2).choose_spec.choose_spec
  exact (place_inj P.place h).2.symm

open scoped Classical in
/-- A sum over the negative places of a side is one over the negative ends on its edge. -/
lemma sum_negativePlaces {M : Type*} [AddCommMonoid M] (l : Fin T.numFaces × Fin 3)
    (w : ℕ → M) :
    ∑ q ∈ (range (sideCount c l)).filter (P.negativePlaces s l), w q =
      ∑ p ∈ univ.filter (fun p => (Tp (P.piece l.1)).endEdge (β (P.piece l.1)) p = P.edge l.1 l.2 ∧
        s (P.piece l.1) p = -1), w (P.placeIndex ⟨P.piece l.1, p⟩) := by
  rw [sum_filter, ← Fin.sum_univ_eq_sum_range
      (fun q => if P.negativePlaces s l q then w q else 0),
    ← filter_filter, sum_filter, Finset.sum_subtype _ (p := fun p =>
      (Tp (P.piece l.1)).endEdge (β (P.piece l.1)) p = P.edge l.1 l.2) (fun p => by simp),
    ← Equiv.sum_comp (P.place l)]
  refine sum_congr rfl fun i _ => if_congr (P.negativePlaces_iff s l i) ?_ rfl
  exact congrArg w (P.placeIndex_endAt l i).symm

open scoped Classical in
/-- The number of negative places of a side is that of the negative ends on its edge. -/
lemma card_negativePlaces (l : Fin T.numFaces × Fin 3) :
    ((range (sideCount c l)).filter (P.negativePlaces s l)).card =
      (univ.filter fun p => (Tp (P.piece l.1)).endEdge (β (P.piece l.1)) p = P.edge l.1 l.2 ∧
        s (P.piece l.1) p = -1).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones]
  exact P.sum_negativePlaces s l fun _ => 1

open scoped Classical in
/-- The exponent of a state counts the negative places of a side twice down from all. -/
lemma exponent_eq {a : Fin T.numEdges → ℤ}
    (ha : ∀ k, signSum ((Tp k).endEdge (β k)) (s k) = a ∘ π k) (l : Fin T.numFaces × Fin 3) :
    a (T.gluing.side l.1 l.2) = (sideCount c l : ℤ) -
      2 * ((range (sideCount c l)).filter (P.negativePlaces s l)).card := by
  have h := congrFun (ha (P.piece l.1)) (P.edge l.1 l.2)
  rw [Function.comp_apply, P.π_edge, signSum_eq_sub_two_mul (s (P.piece l.1)) (P.place l)] at h
  convert h.symm
  exacts [rfl, Iff.rfl]

/-- For a compatible state the negative places agree across the edges. -/
lemma negativePlaces_glue (hn : G.IsNormal Tp α.toTangle β) (hs : G.IsCompatibleState α β s)
    (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) (k d : Fin T.numFaces × Fin 3)
    (hd : T.gluing.NextCorner k d) (p : ℕ) (hp : p < sideCount c k) :
    P.negativePlaces s k p ↔ P.negativePlaces s (nextSide d) (sideCount c k - 1 - p) := by
  have hT : sideCount c (nextSide d) = sideCount c k := by
    have := IsHug.sideTotal_eq hc hd
    simp only [sideTotal, sideCount] at this ⊢
    omega
  have hmem : ∀ j q, G.thickProj j ((β j).endPoint q).proj ∈ α.toTangle.image := fun j q =>
    ⟨_, (hn.isPreimage j).subset ((β j).endPoint_mem_support q), rfl⟩
  have hp' : sideCount c k - 1 - p < sideCount c (nextSide d) := by omega
  have e := hs.1 (P.piece k.1) (P.place k ⟨p, hp⟩).1 (P.piece d.1)
    (P.place (nextSide d) ⟨_, hp'⟩).1 (hn.isEmbeddedDiagram.injOn_fst (hmem _ _) (hmem _ _)
      (P.glue k d hd ⟨p, hp⟩ ⟨_, hp'⟩ (by simp only; omega)))
  rw [P.negativePlaces_iff s k ⟨p, hp⟩, P.negativePlaces_iff s (nextSide d) ⟨_, hp'⟩]
  exact (Iff.of_eq (congrArg (· = -1) e) :)

/-- For a compatible state of a diagram with all signs `+` no boundary place is negative. -/
lemma not_negativePlaces_of_isBoundarySide (hn : G.IsNormal Tp α.toTangle β)
    (hG : G.IsCompatible T Tp π) (hα : α.IsPlus) (hs : G.IsCompatibleState α β s)
    (l : Fin T.numFaces × Fin 3) (hl : T.gluing.IsBoundarySide l) (p : ℕ) :
    ¬P.negativePlaces s l p := by
  rintro ⟨hp, h⟩
  obtain ⟨q, hq⟩ := hG.exists_endPoint_over hn.isPreimage
    ((Tp _).endOnEdge_endEdge (β (P.piece l.1)) (P.place l ⟨p, hp⟩).1) (by
      rw [(P.place l ⟨p, hp⟩).2, P.π_edge]
      exact hl)
  exact absurd (((hs.2 _ _ q hq).trans (hα q)).symm.trans h) (by decide)

/-- An end that comes before another on its edge in the direction of the boundary has the larger
place. -/
lemma placeIndex_lt (htri : ∀ k, (G.piece k).IsIdealTriangle) {k : Fin G.numPieces}
    {p q : (β k).End} (he : (Tp k).endEdge (β k) p = (Tp k).endEdge (β k) q)
    (h : (G.piece k).BoundaryPrecedes ((β k).endPoint q).proj.1.1 ((β k).endPoint p).proj.1.1) :
    P.placeIndex ⟨k, p⟩ < P.placeIndex ⟨k, q⟩ := by
  obtain ⟨l, i, hi⟩ := exists_place P.place k p
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj hi
  obtain rfl := eq_of_heq hp
  obtain ⟨j, rfl⟩ : ∃ j, (P.place l j).1 = q :=
    ⟨(P.place l).symm ⟨q, he.symm.trans (P.place l i).2⟩, by simp⟩
  have hij : P.placeIndex ⟨_, (P.place l i).1⟩ = i ∧ P.placeIndex ⟨_, (P.place l j).1⟩ = j :=
    ⟨P.placeIndex_endAt l i, P.placeIndex_endAt l j⟩
  rw [hij.1, hij.2]
  have hm := ((htri (P.piece l.1)).isPuncturedBordered (Tp _)).2 _
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      ((β (P.piece l.1)).isTangleBand.end_boundary (P.place l j).1.1 (P.place l j).1.2))
  refine lt_of_not_ge fun hle => ?_
  rcases hle.lt_or_eq with hlt | heq
  · exact MarkedSurface.not_boundaryPrecedes_symm hm h (P.boundaryPrecedes l j i hlt)
  · obtain rfl : j = i := Fin.ext heq
    exact MarkedSurface.not_boundaryPrecedes_self hm h

end Canon.SurfaceGluing.SideCoordinates

end
