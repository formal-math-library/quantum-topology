import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.StateSmoothing

/-!
# Surfaces between disoriented smoothings of diagrams

The maps of the disoriented complex are surfaces with regions of genus zero. Such a surface is
given by how its seams pair the marks at both ends and by links between points of the two
diagrams that lie on one region; the marks and intervals then say what its regions are.
-/

namespace Canon.ClarkMorrisonWalker

open Function LinkHomology Sum

variable {S T : DisorientedSmoothing}

/-- A pairing of the marks at both ends of a surface by seams: an involution that pairs entries
with exits. -/
def IsSeamPairing (mate : S.Mark ⊕ T.Mark → S.Mark ⊕ T.Mark) : Prop :=
  Involutive mate ∧ ∀ m, isEntry S T (mate m) = !isEntry S T m

/-- The seams of a pairing, named by their entries. -/
abbrev PairingSeam (S T : DisorientedSmoothing) : Type :=
  {m : S.Mark ⊕ T.Mark // isEntry S T m = true}

variable {mate : S.Mark ⊕ T.Mark → S.Mark ⊕ T.Mark}

/-- The seam that ends at a mark. -/
def IsSeamPairing.seamOf (h : IsSeamPairing mate) (m : S.Mark ⊕ T.Mark) : PairingSeam S T :=
  if hm : isEntry S T m = true then ⟨m, hm⟩ else ⟨mate m, by rw [h.2]; simpa using hm⟩

theorem IsSeamPairing.seamOf_eq_iff (h : IsSeamPairing mate) (m : S.Mark ⊕ T.Mark)
    (z : PairingSeam S T) : h.seamOf m = z ↔ m = z.1 ∨ m = mate z.1 := by
  obtain ⟨z, hz⟩ := z
  by_cases hm : isEntry S T m = true
  · rw [seamOf, dif_pos hm, Subtype.ext_iff]
    refine ⟨Or.inl, fun h' => h'.resolve_right fun he => ?_⟩
    rw [he, h.2, hz] at hm
    exact Bool.false_ne_true hm
  · rw [seamOf, dif_neg hm, Subtype.ext_iff]
    refine ⟨fun e => .inr ((h.1 m).symm.trans (congrArg mate e)), fun h' => ?_⟩
    rcases h' with e | e
    · exact absurd (e ▸ hz) hm
    · exact (congrArg mate e).trans (h.1 z)

theorem IsSeamPairing.filter_seamOf (h : IsSeamPairing mate) (z : PairingSeam S T) :
    (Finset.univ.filter fun m => h.seamOf m = z) = {z.1, mate z.1} := by
  ext m
  simp [h.seamOf_eq_iff]

theorem IsSeamPairing.card_entries (h : IsSeamPairing mate) (z : PairingSeam S T) :
    (Finset.univ.filter fun m => h.seamOf m = z ∧ isEntry S T m = true).card =
      (Finset.univ.filter fun m => h.seamOf m = z ∧ isEntry S T m = false).card := by
  have key : ∀ b, (Finset.univ.filter fun m => h.seamOf m = z ∧ isEntry S T m = b) =
      ({z.1, mate z.1} : Finset _).filter fun m => isEntry S T m = b := fun b => by
    rw [← h.filter_seamOf z, Finset.filter_filter]
  rw [key, key]
  simp [Finset.filter_insert, Finset.filter_singleton, z.2, h.2]

namespace DisorientedSurface

open scoped Classical in
/-- The atoms on one region with the given one, when intervals and links join regions. -/
noncomputable def linkPiece {Z : Type} [Fintype Z] [DecidableEq Z] (seamOf : S.Mark ⊕ T.Mark → Z)
    (link : SurfaceAtom S T Z → SurfaceAtom S T Z → Prop) (a : SurfaceAtom S T Z) :
    Finset (SurfaceAtom S T Z) :=
  {b | Relation.EqvGen (fun u v => IntervalStep seamOf u v ∨ link u v) a b}

open scoped Classical in
/-- The surface with the seams of a pairing and regions of genus zero, one for each class that
the intervals and the links generate. -/
noncomputable def ofLinks (h : IsSeamPairing mate)
    (link : SurfaceAtom S T (PairingSeam S T) → SurfaceAtom S T (PairingSeam S T) → Prop) :
    DisorientedSurface S T :=
  ofPieces h.seamOf (fun z => by rw [h.filter_seamOf]; exact Finset.card_le_two) h.card_entries
    (linkPiece h.seamOf link) fun x => by
      classical
      ext b
      simp only [linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
      have step : Relation.EqvGen (fun u v => IntervalStep h.seamOf u v ∨ link u v)
          (sideAtom h.seamOf x) (sideAtom h.seamOf (boundaryInterval S T x)) :=
        .rel _ _ (.inl ⟨x, rfl, rfl⟩)
      exact ⟨fun hb => .trans _ _ _ step hb, fun hb => .trans _ _ _ (.symm _ _ step) hb⟩

theorem isUndotted_ofLinks (h : IsSeamPairing mate)
    (link : SurfaceAtom S T (PairingSeam S T) → SurfaceAtom S T (PairingSeam S T) → Prop) :
    (ofLinks h link).IsUndotted := by
  intro p hp
  unfold ofLinks ofPieces at hp
  obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hp
  rfl

end DisorientedSurface

variable (D D' : LinkDiagram)

/-- A point of one of two diagrams. -/
abbrev EndPoint : Type :=
  MarkedPoint D.toUnorientedDiagram ⊕ MarkedPoint D'.toUnorientedDiagram

variable {D D'} (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings))

/-- The atom of a surface between two states at a circle or at the side of a mark of an end. -/
noncomputable def endAtom {Z : Type}
    (seamOf : StateMark D B ⊕ StateMark D' B' → Z) :
    ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
      ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool) →
    SurfaceAtom (disorientedSmoothing D B) (disorientedSmoothing D' B') Z :=
  Sum.elim (Sum.map id fun x => inr (seamOf (inl x.1), x.2))
    (Sum.elim (inr ∘ inl) fun x => inr (inr (seamOf (inr x.1), x.2)))

/-- The point stands for the cell of its end. -/
def EndLiesOn : EndPoint D D' →
    ((disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) ⊕
      ((disorientedSmoothing D' B').Circle ⊕ StateMark D' B' × Bool) → Prop
  | .inl p, .inl a => LiesOn D B p a
  | .inr q, .inr a => LiesOn D' B' q a
  | _, _ => False

variable {B B'}

/-- The surface between the smoothings of two diagrams at two states that has the seams of a
pairing, regions of genus zero, and one region on the two strands or circles at joined points.



-/
noncomputable def stateSurface
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
    (join : EndPoint D D' → EndPoint D D' → Prop) :
    DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B') :=
  DisorientedSurface.ofLinks h fun u v => ∃ p q a b, join p q ∧ EndLiesOn B B' p a ∧
    EndLiesOn B B' q b ∧ endAtom B B' h.seamOf a = u ∧ endAtom B B' h.seamOf b = v

end Canon.ClarkMorrisonWalker
