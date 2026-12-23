import Canon.Other.Proofs.Lemmas.Skein.Layers.AvoidingGraph
import Canon.Other.Proofs.Lemmas.Skein.Layers.EdgeWalk
import Canon.Other.Proofs.Lemmas.Skein.Layers.WalkState

/-!
# The closed walk of an edge and a path back along edges

An edge followed by a list of edges along which some path returns from its end to its start makes a
closed walk.
-/

noncomputable section

open Set
open Fin.NatCast

namespace Canon.Skein.BandModel

namespace BandData.IsEdgeWalk

variable {F : Type*} [TopologicalSpace F] {G : BandData F} {v w : Fin G.numVertices}
  {L : List (Fin G.numEdges × Bool)} {γ : Path (G.center v) (G.center w)}

/-- After an edge into the first square, each edge of the list starts where the one before ends,
and the last ends in the last square. -/
lemma sideSquare_getElem (h : G.IsEdgeWalk L γ) :
    ∀ (s : Fin G.numEdges × Bool), G.sideSquare s = v → ∀ (i : ℕ) (hi : i < L.length + 1),
      G.sideSquare ((s :: L)[i]'(by simpa using hi)) =
        if h : i < L.length then G.sideSquare (L[i].1, !L[i].2) else w := by
  induction h with
  | nil γ h =>
    intro s hs i hi
    obtain rfl : i = 0 := by simpa using hi
    simpa using hs
  | @cons t v' α hα L δ hδ ε h ih =>
    intro s hs i hi
    cases i with
    | zero => simpa using hs
    | succ j => simpa using ih t rfl j (by simpa using hi)

end BandData.IsEdgeWalk

namespace ClosedWalk

variable {F : Type*} [TopologicalSpace F] {r : F} {G : BandData F} {c : ({r}ᶜ : Set F)}

/-- A band and a path back along edges in the surface without a point make a closed walk. -/
theorem exists_of_isEdgeWalk {e : Fin G.numEdges}
    {L : List (Fin (G.avoiding c).numEdges × Bool)}
    {γ : Path ((G.avoiding c).center (G.tgt e)) ((G.avoiding c).center (G.src e))}
    (h : (G.avoiding c).IsEdgeWalk L γ) :
    ∃ w : ClosedWalk G, w.step 0 = (e, true) ∧ L.length = w.size ∧
      ∀ i (hi : i < L.length), w.step ((i + 1 : ℕ) : Fin (w.size + 1)) = L[i] := by
  let f : Fin (L.length + 1) → Fin G.numEdges × Bool := fun i =>
    ((e, true) :: L)[(i : ℕ)]'(by simp [i.2])
  refine ⟨⟨L.length, f, rfl, fun i => ?_⟩, rfl, rfl, fun i hi => ?_⟩
  · have hs := h.sideSquare_getElem (e, true) rfl i i.2
    refine hs.trans ?_
    by_cases hi : (i : ℕ) < L.length
    · rw [dif_pos hi]
      have hv : ((i + 1 : Fin (L.length + 1)) : ℕ) = i + 1 :=
        Fin.val_add_one_of_lt (Fin.lt_def.2 (by simpa using hi))
      simp only [f, hv, List.getElem_cons_succ]
      rfl
    · rw [dif_neg hi]
      obtain rfl : i = Fin.last _ := Fin.ext (show (i : ℕ) = L.length by omega)
      simp only [f, Fin.last_add_one]
      rfl
  · show f _ = _
    simp only [f, Fin.val_natCast, Nat.mod_eq_of_lt (show i + 1 < L.length + 1 by omega),
      List.getElem_cons_succ]

end ClosedWalk

end Canon.Skein.BandModel
